-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Core Definitions and Cited External Inputs for the Paper

This file collects all definitions appearing in the formal statements for this paper
(*Local square-root counts of both signs of coordination defect in Thomson minimizers*,
version 1.20):

1. Coulomb configurations, energy, minimizers (`Ground n`), radial tolerances (`Radial`),
   capped squared radial errors (`radialError`, `strainCost`), energy remainder (`remainder`),
   and Oxford's two cited theorems (`OxfordInputs`, commit `a1373260`).
2. Convex-hull faces (`IsHullFace`), hull edges (`IsHullEdge`), arbitrary diagonal
   triangulations of hull faces (`HullTriangulation`), vertex degrees (`degree`), and local
   defect vertex sets (`defectBelow6`, `defectAbove6`).
3. Explicit stereographic isothermal coordinates on `S²`, the pullback equilateral metric `H`
   on each projected hull triangle, its Beltrami coefficient `beltramiOfMetric`, and the
   2D Laplacian / Fourier integral.
4. Typed external input structures (`PoissonBallInput`, `BeltramiConformalInput`,
   `DiskFourierInput`) for classical potential theory, Ahlfors–Bers–Beurling / Zhang §6.1,
   and planar disk Fourier decay / Plancherel. Zero custom axioms are declared.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects

open Filter Topology MeasureTheory
open scoped Real ENNReal ContDiff Classical

/-! ### 1. Coulomb Configurations, Radial Errors, and Oxford Cited Inputs -/

/-- Ambient Euclidean three-space `ℝ³`. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Labelled configuration of `n` points in `ℝ³`. -/
abbrev Config (n : ℕ) := Fin n → Point

/-- A configuration is feasible if its points are pairwise distinct and lie on the unit sphere `S²`. -/
def Feasible {n : ℕ} (x : Config n) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

/-- Ordered Coulomb energy `∑_{i,j} |x_i - x_j|⁻¹` (diagonal terms vanish since `0⁻¹ = 0`). -/
def energy {n : ℕ} (x : Config n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (dist (x i) (x j))⁻¹

/-- Global Coulomb minimizer among feasible configurations of size `n`. -/
def Minimizes {n : ℕ} (x : Config n) : Prop :=
  Feasible x ∧ ∀ y : Config n, Feasible y → energy x ≤ energy y

/-- Subtype of global Coulomb minimizers of size `n`. -/
abbrev Ground (n : ℕ) := { x : Config n // Minimizes x }

/-- Characteristic length scale `h = N^{-1/2}`. -/
def h (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

/-- Triangular-lattice spacing `a = (8π / √3)^{1/2} h`. -/
def spacing (n : ℕ) : ℝ := Real.sqrt (8 * Real.pi / Real.sqrt 3) * h n

/-- Oxford's radial six-neighbor test at relative tolerance `η` around site `i`. -/
def Radial {n : ℕ} (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → (1 - η) * spacing n ≤ dist (x i) (x j)) ∧
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧
    ∀ j, y j ≠ i ∧ dist (x i) (x (y j)) ≤ (1 + η) * spacing n

/-- Intrinsic radial error threshold at site `i`, truncated at `10⁻⁵` (Oxford `Cumulative.error`). -/
def radialError {n : ℕ} (x : Config n) (i : Fin n) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (Radial x t i ∨ (1 : ℝ) / 100000 ≤ t)}

/-- Cap `1 / 200000` used in Oxford's squared radial strain sum. -/
def cap : ℝ := 1 / 200000

/-- Sum of squared radial errors capped at `1 / 200000` (Oxford `Trade.cost`). -/
def strainCost (n : ℕ) (x : Ground n) : ℝ :=
  ∑ i : Fin n, (min (radialError x.val i) cap) ^ 2

/-- Ordered Coulomb energy remainder `U(x) - N² + T N^{3/2}` with constant `T`. -/
def remainder (T : ℝ) (n : ℕ) (x : Ground n) : ℝ :=
  energy x.val - (n : ℝ) ^ 2 + T * (n : ℝ) * Real.sqrt (n : ℝ)

/--
Cited inputs from Oxford (`nicholasoxford/thomson-defect-rates`, commit `a1373260`):
- `penalty`: `Thomson.Email.Imported.penalty` (`AtomicImportedProof.lean` lines 140–143).
- `minimum_energy`: `Thomson.Email.Verified.minimum_energy` (`ThomsonConclusion.lean` lines 19–22).
Both share the same triangular-lattice constant `T` (`Triangle.constant`).
-/
structure OxfordInputs (T : ℝ) : Prop where
  penalty : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ x : Ground n,
    strainCost n x ≤ D * (1 + h n * remainder T n x)
  minimum_energy : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ x : Ground n,
    c * (n : ℝ) ≤ remainder T n x ∧ remainder T n x ≤ C * (n : ℝ)

/-! ### 2. Convex Hull Faces, Arbitrary Diagonal Triangulations, and Defect Counts -/

/-- A 2-dimensional face of the convex hull of `x ⊂ S²` supported by a plane at positive distance
`c > 0` from the origin with outward unit normal `u`. -/
def IsHullFace {n : ℕ} (x : Config n) (F : Finset (Fin n)) : Prop :=
  3 ≤ F.card ∧ ∃ (u : Point) (c : ℝ),
    ‖u‖ = 1 ∧ 0 < c ∧
    (∀ i ∈ F, inner ℝ (x i) u = c) ∧
    (∀ i, i ∉ F → inner ℝ (x i) u < c)

/-- A 1-dimensional face (boundary edge) of the convex hull of `x ⊂ S²` supported by a plane
at positive distance `c > 0` from the origin touching only `x i` and `x j`. -/
def IsHullEdge {n : ℕ} (x : Config n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ (u : Point) (c : ℝ),
    ‖u‖ = 1 ∧ 0 < c ∧
    inner ℝ (x i) u = c ∧ inner ℝ (x j) u = c ∧
    ∀ k, k ≠ i → k ≠ j → inner ℝ (x k) u < c

/--
A triangulation of each face of the convex hull of `x` by arbitrary diagonals:
- `triangles` is a finite collection of 3-vertex triangles, each lying inside some hull face `F`;
- every convex-hull edge `{i, j}` appears as an edge of at least one triangle;
- within each hull face `F`, the triangles contained in `F` cover `conv(x(F))`;
- any two distinct triangles meet only along their shared vertex subset `T₁ ∩ T₂`
  (non-crossing diagonals).
-/
structure HullTriangulation {n : ℕ} (x : Config n) where
  triangles : Finset (Finset (Fin n))
  card_three : ∀ T ∈ triangles, T.card = 3
  subset_face : ∀ T ∈ triangles, ∃ F : Finset (Fin n), IsHullFace x F ∧ T ⊆ F
  hull_edge_mem : ∀ i j : Fin n, IsHullEdge x i j → ∃ T ∈ triangles, i ∈ T ∧ j ∈ T
  face_cover : ∀ F : Finset (Fin n), IsHullFace x F →
    convexHull ℝ (x '' (F : Set (Fin n))) ⊆
      ⋃ T ∈ triangles.filter (fun T => T ⊆ F), convexHull ℝ (x '' (T : Set (Fin n)))
  disjoint_interiors : ∀ T₁ ∈ triangles, ∀ T₂ ∈ triangles, T₁ ≠ T₂ →
    ∀ p ∈ convexHull ℝ (x '' (T₁ : Set (Fin n))),
      p ∈ convexHull ℝ (x '' (T₂ : Set (Fin n))) →
      p ∈ convexHull ℝ (x '' ((T₁ ∩ T₂ : Finset (Fin n)) : Set (Fin n)))

/-- Two distinct vertices `i` and `j` are adjacent in `τ` iff they share a triangle of `τ`. -/
def HullTriangulation.HasEdge {n : ℕ} {x : Config n} (τ : HullTriangulation x)
    (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ T ∈ τ.triangles, i ∈ T ∧ j ∈ T

/-- Combinatorial degree of vertex `i` in the hull-face triangulation `τ`. -/
def HullTriangulation.degree {n : ℕ} {x : Config n} (τ : HullTriangulation x)
    (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => τ.HasEdge i j).card

/-- Vertices of `x` in the patch `U` having degree strictly below 6 in `τ` (counted without
multiplicity). -/
def defectBelow6 {n : ℕ} (U : Set Point) (x : Config n) (τ : HullTriangulation x) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => x i ∈ U ∧ τ.degree i < 6

/-- Vertices of `x` in the patch `U` having degree strictly above 6 in `τ` (counted without
multiplicity). -/
def defectAbove6 {n : ℕ} (U : Set Point) (x : Config n) (τ : HullTriangulation x) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => x i ∈ U ∧ 6 < τ.degree i

/-! ### 3. Spherical Probability Measure, Stereographic Chart, Equilateral Metric, and Beltrami -/

/-- Normalized spherical surface probability measure `σ` on the unit two-sphere `S²`. -/
def sphereProb : Measure (Metric.sphere (0 : Point) 1) :=
  ((volume : Measure Point).toSphere Set.univ)⁻¹ • (volume : Measure Point).toSphere

/-- Orthonormal frame `(e₁, e₂, p₀)` on `ℝ³` with `p₀ ∈ S²`. -/
structure OrthoFrame where
  e₁ : Point
  e₂ : Point
  p₀ : Point
  norm_e₁ : ‖e₁‖ = 1
  norm_e₂ : ‖e₂‖ = 1
  norm_p₀ : ‖p₀‖ = 1
  orth_₁₂ : inner ℝ e₁ e₂ = 0
  orth_₁₀ : inner ℝ e₁ p₀ = 0
  orth_₂₀ : inner ℝ e₂ p₀ = 0

/-- Inverse stereographic projection `ℂ → S²` centered at `fr.p₀`, sending `0 ↦ fr.p₀`. -/
def stereoMap (fr : OrthoFrame) (z : ℂ) : Point :=
  let d := 1 + Complex.normSq z
  ((2 * z.re / d) • fr.e₁) + ((2 * z.im / d) • fr.e₂) + (((1 - Complex.normSq z) / d) • fr.p₀)

/-- Forward stereographic projection `S² \ {-fr.p₀} → ℂ`. -/
def stereoInv (fr : OrthoFrame) (p : Point) : ℂ :=
  let denom := 1 + inner ℝ p fr.p₀
  ⟨inner ℝ p fr.e₁ / denom, inner ℝ p fr.e₂ / denom⟩

/-- Conformal factor `q(z) = 2 / (1 + |z|²)` of the round metric `g = q² |dz|²` in
stereographic coordinates. -/
def stereoQ (z : ℂ) : ℝ := 2 / (1 + Complex.normSq z)

/-- Standard 3D cross product in `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (a b : Point) : Point :=
  WithLp.toLp 2 ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- Standard 3D scalar triple product `det(a, b, c) = ⟨a, b × c⟩`. -/
def det3 (a b c : Point) : ℝ := inner ℝ a (cross3 b c)

/-- Affine-projective map from stereographic coordinates `z ∈ ℂ` to the flat equilateral
triangle of side `a` associated with three hull vertices `v₀, v₁, v₂`. -/
def equilateralChartMap (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z : ℂ) :
    EuclideanSpace ℝ (Fin 2) :=
  let p := stereoMap fr z
  let c₀ := det3 p v₁ v₂
  let c₁ := det3 v₀ p v₂
  let c₂ := det3 v₀ v₁ p
  let s := c₀ + c₁ + c₂
  let l₁ := c₁ / s
  let l₂ := c₂ / s
  WithLp.toLp 2 ![a * (l₁ + l₂ / 2), a * (Real.sqrt 3 / 2) * l₂]

/-- 2×2 Jacobian matrix of a map `F : ℂ → ℝ²` at `z` in the `(1, I)` basis of `ℂ`. -/
def jacobian2 (F : ℂ → EuclideanSpace ℝ (Fin 2)) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let dF := fderiv ℝ F z
  let col0 := dF (1 : ℂ)
  let col1 := dF Complex.I
  Matrix.of fun i j => if j = 0 then col0 i else col1 i

/-- Pullback metric `H = Jᵀ J` of the flat equilateral triangle of side `a` on `(v₀, v₁, v₂)`. -/
def equilateralMetricOn (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let J := jacobian2 (equilateralChartMap fr a v₀ v₁ v₂) z
  J.transpose * J

/-- Ordered triple of vertices of a 3-element finset `T : Finset (Fin n)`. -/
def orderedTriple {n : ℕ} (T : Finset (Fin n)) (hT : T.card = 3) : Fin n × Fin n × Fin n :=
  let L := T.sort (· ≤ ·)
  have hlen : L.length = 3 := (Finset.length_sort (· ≤ ·)).trans hT
  (L.get ⟨0, hlen.symm ▸ Nat.zero_lt_succ 2⟩,
   L.get ⟨1, hlen.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
   L.get ⟨2, hlen.symm ▸ Nat.lt_succ_self 2⟩)

/-- Predicate that the positive ray through `stereoMap fr z` intersects the triangle `T`. -/
def inProjectedTriangle {n : ℕ} (x : Config n) (fr : OrthoFrame) (T : Finset (Fin n)) (z : ℂ) :
    Prop :=
  ∃ t : ℝ, 0 < t ∧ t • stereoMap fr z ∈ convexHull ℝ (x '' (T : Set (Fin n)))

/-- Global piecewise pullback equilateral metric `H(z)` on `ℂ` for triangulation `τ` in
stereographic chart `fr` (defaults to the round metric `q(z)² I₂` where no triangle covers `z`). -/
def equilateralMetric {n : ℕ} (x : Config n) (τ : HullTriangulation x) (fr : OrthoFrame)
    (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if hcov : ∃ T ∈ τ.triangles, inProjectedTriangle x fr T z then
    let T := Classical.choose hcov
    let hT := Classical.choose_spec hcov
    let triple := orderedTriple T (τ.card_three T hT.1)
    equilateralMetricOn fr (spacing n) (x triple.1) (x triple.2.1) (x triple.2.2) z
  else
    (stereoQ z ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Beltrami coefficient `μ(M) = (M₀₀ - M₁₁ + 2i M₀₁) / (M₀₀ + M₁₁ + 2√(det M))` of a 2×2
symmetric positive-definite metric matrix `M`. -/
def beltramiOfMetric (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  let tr := M 0 0 + M 1 1
  let det := M 0 0 * M 1 1 - M 0 1 * M 1 0
  let denom := tr + 2 * Real.sqrt (max 0 det)
  ⟨(M 0 0 - M 1 1) / denom, (2 * M 0 1) / denom⟩

/-- Beltrami coefficient of the equilateral pullback metric extended by zero outside `B(0, R)`. -/
def meshBeltrami {n : ℕ} (x : Config n) (τ : HullTriangulation x) (fr : OrthoFrame)
    (R : ℝ) (z : ℂ) : ℂ :=
  if z ∈ Metric.ball (0 : ℂ) R then
    beltramiOfMetric (equilateralMetric x τ fr z)
  else 0

/-- Concrete 2D Laplacian `Δψ(w) = ∂²ψ/∂x² + ∂²ψ/∂y²` on `ℂ ≃ ℝ²`. -/
def laplacian2D (ψ : ℂ → ℝ) (w : ℂ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0 +
  iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0

/-- Standard 2D Fourier transform `𝓕 f(ξ) = ∫_ℂ f(z) e^{-2π i ⟨z, ξ⟩} dz` on `ℂ ≃ ℝ²`. -/
def fourier2D (f : ℂ → ℝ) (ξ : ℂ) : ℂ :=
  ∫ z : ℂ, (f z : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))

/-! ### 4. Typed Classical & Cited Analytic Input Structures (Zero Custom Axioms) -/

/--
Classical 3D spherical measure and Poisson integral formula on the unit ball `B³`
(Axler–Bourdon–Ramey, *Harmonic Function Theory*, Ch. 1; Evans, *PDE*, §2.2).
No object of this paper appears here.
-/
structure PoissonBallInput : Prop where
  cap_measure : ∀ (p : Point), ‖p‖ = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
    sphereProb.real {z : Metric.sphere (0 : Point) 1 | dist (z : Point) p < r} = r ^ 2 / 4
  inv_dist_integrable : ∀ (p : Point), ‖p‖ = 1 →
    Integrable (fun z : Metric.sphere (0 : Point) 1 => (dist (z : Point) p)⁻¹) sphereProb
  inv_dist_integral : ∀ (p : Point), ‖p‖ = 1 →
    ∫ z : Metric.sphere (0 : Point) 1, (dist (z : Point) p)⁻¹ ∂sphereProb = 1
  poisson_kernel_integral : ∀ (x : Point), ‖x‖ < 1 →
    ∫ z : Metric.sphere (0 : Point) 1,
      (1 - ‖x‖ ^ 2) / (dist x (z : Point)) ^ 3 ∂sphereProb = 1
  poisson_prod_integrable : ∀ (p : Point), ‖p‖ = 1 → ∀ (x : Point), ‖x‖ < 1 →
    Integrable (fun z : Metric.sphere (0 : Point) 1 =>
      ((1 - ‖x‖ ^ 2) / (dist x (z : Point)) ^ 3) * (dist (z : Point) p)⁻¹) sphereProb
  poisson_single_pole : ∀ (p : Point), ‖p‖ = 1 → ∀ (x : Point), ‖x‖ < 1 →
    (dist x p)⁻¹ =
      ∫ z : Metric.sphere (0 : Point) 1,
        ((1 - ‖x‖ ^ 2) / (dist x (z : Point)) ^ 3) * (dist (z : Point) p)⁻¹ ∂sphereProb

/--
Data of a principal Beltrami solution `Φ = id + v` for a compactly supported measurable
Beltrami coefficient `μ` on `B(0, R)` with `‖μ‖_∞ ≤ k < 1`, exponent `p > 2`, and Beurling
`L^p` bound `C_B > 0`. The distributional Wirtinger identities `dbar_weak` and `dz_weak`
identify `t = ∂̄(Φ - id)` and `s = ∂(Φ - id)` in `L² ∩ L^p`, so `beltrami_ae` is the weak
Beltrami equation `∂̄Φ = μ · ∂Φ` a.e.
-/
structure PrincipalBeltramiData (μ : ℂ → ℂ) (R p C_B : ℝ) where
  hR : 0 < R
  hp : 2 < p
  hCB : 0 < C_B
  Φ : ℂ ≃ₜ ℂ
  t : ℂ → ℂ
  s : ℂ → ℂ
  dbar_weak : ∀ (ψ : ℂ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z : ℂ, (Φ z - z) *
      ((deriv (fun x : ℝ => ψ (z + (x : ℂ))) 0 +
        Complex.I * deriv (fun y : ℝ => ψ (z + (y : ℂ) * Complex.I)) 0) / 2) =
      - ∫ z : ℂ, t z * ψ z
  dz_weak : ∀ (ψ : ℂ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z : ℂ, (Φ z - z) *
      ((deriv (fun x : ℝ => ψ (z + (x : ℂ))) 0 -
        Complex.I * deriv (fun y : ℝ => ψ (z + (y : ℂ) * Complex.I)) 0) / 2) =
      - ∫ z : ℂ, s z * ψ z
  beltrami_ae : ∀ᵐ z, t z = μ z + μ z * s z
  t_memL2 : MemLp t 2 volume
  s_memL2 : MemLp s 2 volume
  t_memLp : MemLp t (ENNReal.ofReal p) volume
  s_memLp : MemLp s (ENNReal.ofReal p) volume
  t_supp : ∀ z, z ∉ Metric.ball (0 : ℂ) R → t z = 0
  beurling_L2 : eLpNorm s 2 volume = eLpNorm t 2 volume
  beurling_Lp :
    (eLpNorm s (ENNReal.ofReal p) volume).toReal ≤
      C_B * (eLpNorm t (ENNReal.ofReal p) volume).toReal
  cauchy_repr : ∀ z : ℂ,
    Φ z - z = -(1 / (Real.pi : ℂ)) * ∫ ζ in Metric.ball (0 : ℂ) R, t ζ / (ζ - z)
  jac_pos_ae : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) R → 0 < ‖1 + s z‖ ^ 2 - ‖t z‖ ^ 2
  change_of_vars : ∀ (E : Set ℂ), MeasurableSet E → E ⊆ Metric.ball (0 : ℂ) R →
    ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∫⁻ w in Φ '' E, f w =
        ∫⁻ z in E, f (Φ z) * ENNReal.ofReal (‖1 + s z‖ ^ 2 - ‖t z‖ ^ 2)

/--
Classical Ahlfors–Bers–Beurling principal Beltrami theorem (Astala–Iwaniec–Martin, Ch. 4–5)
together with Zhang's local equilateral curvature identity (`2612.00494v1`, §6.1, p. 16).
-/
structure BeltramiConformalInput : Prop where
  principal_exists : ∀ (k R : ℝ), 0 < k → k < 1 → 0 < R →
    ∃ (p C_B : ℝ), 2 < p ∧ 0 < C_B ∧ k * C_B < 1 ∧
      ∀ (μ : ℂ → ℂ), Measurable μ →
        (∀ z, z ∉ Metric.ball (0 : ℂ) R → μ z = 0) →
        (∀ z, ‖μ z‖ ≤ k) →
        Nonempty (PrincipalBeltramiData μ R p C_B)
  zhang_equilateral_curvature :
    ∀ {n : ℕ} (x : Config n) (_hx : Feasible x) (τ : HullTriangulation x)
      (_h0 : (0 : Point) ∈ interior (convexHull ℝ (Set.range x)))
      (fr : OrthoFrame) (R p C_B : ℝ) (_hR : 0 < R) (_hR1 : R < 1)
      (_hcov : ∀ z ∈ Metric.ball (0 : ℂ) R, ∃ T ∈ τ.triangles, inProjectedTriangle x fr T z)
      (_hH_pos : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < Matrix.det (equilateralMetric x τ fr z))
      (sol : PrincipalBeltramiData (meshBeltrami x τ fr R) R p C_B),
      let H := equilateralMetric x τ fr
      let J := fun z : ℂ => ‖1 + sol.s z‖ ^ 2 - ‖sol.t z‖ ^ 2
      let u := fun w : ℂ =>
        (Real.log (Real.sqrt (Matrix.det (H (sol.Φ.symm w)))) -
          Real.log (J (sol.Φ.symm w))) / 2
      ∀ (ψ : ℂ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ sol.Φ '' Metric.ball (0 : ℂ) R →
        ∫ w : ℂ, u w * (-laplacian2D ψ w) =
          (Real.pi / 3) * ∑ i : Fin n,
            if x i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R then
              ((6 : ℝ) - (τ.degree i : ℝ)) * ψ (sol.Φ (stereoInv fr (x i)))
            else 0

/--
Classical 2D Fourier analysis inputs (Stein–Weiss, *Introduction to Fourier Analysis on
Euclidean Spaces*, Ch. IV §3): Bessel `J₁` decay `O((1 + |ξ|)^{-3/2})` of the planar unit-disk
Fourier transform, convolution-to-multiplication, and Plancherel's `L²` multiplier bound for
`-Δ ψ`.
-/
structure DiskFourierInput : Prop where
  unit_disk_fourier_decay : ∃ C_J : ℝ, 0 < C_J ∧ ∀ ξ : ℂ,
    ‖fourier2D ((Metric.ball (0 : ℂ) 1).indicator (fun _ => (1 : ℝ))) ξ‖ ≤
      C_J * (1 + ‖ξ‖) ^ (-(3 : ℝ) / 2)
  fourier_conv_eq_mul : ∀ (g φ : ℂ → ℝ),
    Integrable g volume → Integrable φ volume →
    ∀ ξ : ℂ,
      fourier2D (fun w => ∫ y : ℂ, g (w - y) * φ y) ξ =
        fourier2D g ξ * fourier2D φ ξ
  plancherel_laplacian_conv : ∀ (f ψ : ℂ → ℝ) (M : ℝ),
    0 ≤ M → MemLp f 2 volume → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ ξ : ℂ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D ψ ξ‖ ≤ M) →
    ∫ w : ℂ, (∫ z : ℂ, f z * (-laplacian2D ψ (w - z))) ^ 2 ≤
      M ^ 2 * ∫ z : ℂ, (f z) ^ 2

/-- Combined classical/cited analytic foundations for this paper (no custom axioms). -/
structure ClassicalAnalyticInputs : Prop where
  poisson : PoissonBallInput
  beltrami : BeltramiConformalInput
  fourier : DiskFourierInput

namespace Paper

open Filter Topology Real
open scoped Classical

/--
**Main Theorem of the Paper (Abstract and Theorem, version 1.20):**
For every global Coulomb minimizer of size `N` on `S²` and every triangulation of its convex-hull
faces by arbitrary diagonals, there is a global constant `C > 0` such that for every nonempty open
patch `U` of `S²`, there exist `c(U) > 0` and `N₀(U)` such that for all `N ≥ N₀(U)`, the number of
vertices in `U` of degree `< 6` and the number of degree `> 6` each lie in `[c(U) √N, C √N]`,
uniformly in the minimizer and triangulation.

All external inputs are explicit typed hypotheses (`OxfordInputs T` for Oxford `a1373260`
`Imported.penalty` and `Verified.minimum_energy`, and `ClassicalAnalyticInputs` for classical
3D Poisson representation, Ahlfors–Bers–Beurling principal Beltrami and Zhang §6.1 equilateral
curvature, and 2D planar disk Fourier decay / Plancherel). Zero custom axioms are used.
-/
theorem local_defect_counts {T : ℝ} (hOx : OxfordInputs T) (hCl : ClassicalAnalyticInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : Set Point), IsOpen U → (U ∩ Metric.sphere (0 : Point) 1).Nonempty →
        ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
          ∀ (N : ℕ), N₀ ≤ N →
            ∀ (x : Ground N) (τ : HullTriangulation x.val),
              c * Real.sqrt (N : ℝ) ≤ ((defectBelow6 U x.val τ).card : ℝ) ∧
              ((defectBelow6 U x.val τ).card : ℝ) ≤ C * Real.sqrt (N : ℝ) ∧
              c * Real.sqrt (N : ℝ) ≤ ((defectAbove6 U x.val τ).card : ℝ) ∧
              ((defectAbove6 U x.val τ).card : ℝ) ≤ C * Real.sqrt (N : ℝ) := by sorry

end Paper

end ThomsonDefects
