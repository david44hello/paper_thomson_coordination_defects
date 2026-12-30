-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Proofs.Sec1Mesh
public import ThomsonDefects.Proofs.Sec1Covering
public import ThomsonDefects.Proofs.Sec2Degree
public import ThomsonDefects.Proofs.Sec2Geom
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 2: From Radial Errors to Degree Bounds and the Equilateral Metric

Completes Section 2 of this paper:
1. Re-exports `oxford_strain_budget` and `upper_defect_counts` from `Sec2Degree`.
2. Proves `equilateral_metric_L2_bound`: on any stereographic disk `B(0, R)` (`R < 1/2`),
   - every ray is covered by a hull triangle `T ∈ τ.triangles`;
   - `equilateralMetric` is uniformly elliptic (`det H > 0`, `‖μ‖ ≤ k_ell < 1`,
     `|log √det H - 2 log q| ≤ M_det`);
   - `meshBeltrami` is Borel measurable (via finite strata of covering triangle subsets);
   - good triangles have pointwise error `O(h² + ∑_{v ∈ T} e_v)` while bad triangles have
     total area `O(h)`, yielding `∫ |μ|² ≤ C_met h` and
     `∫ (log √det H - 2 log q)² ≤ C_met h`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec2Metric

open Filter Topology MeasureTheory Real Sec1Mesh Sec1Covering Sec2Degree Sec2Geom
open scoped Classical ENNReal

/-- Oxford's `penalty` and `minimum_energy` yield `strainCost N x ≤ C₀ / h N`. -/
theorem oxford_strain_budget {T : ℝ} (hOx : OxfordInputs T) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ N in atTop, ∀ x : Ground N,
      strainCost N x ≤ C₀ / h N :=
  Sec2Degree.oxford_strain_budget hOx

/-- Uniform `O(√N)` upper bound on the total number of non-sixfold vertices in every
hull-face triangulation. -/
theorem upper_defect_counts {T : ℝ} (hOx : OxfordInputs T) (hP : PoissonBallInput) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ᶠ N in atTop, ∀ (x : Ground N) (τ : HullTriangulation x.val),
      ((Finset.univ.filter fun i => τ.degree i ≠ 6).card : ℝ) ≤ C_up * Real.sqrt (N : ℝ) :=
  Sec2Degree.upper_defect_counts hOx hP

/-! ### 1. BAC-CAB Identity and Explicit Measurable Formula for `equilateralMetricOn` -/

private lemma cross3_cross3 (a b u : Point) :
    cross3 (cross3 a b) u = inner ℝ a u • b - inner ℝ b u • a := by
  ext k
  unfold cross3
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;>
    simp only [Real.inner_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- If `a, b ⊥ u` with `‖u‖ = 1`, then `a × b = ⟨a × b, u⟩ • u` and `|⟨a × b, u⟩| = ‖a × b‖`. -/
private lemma cross3_parallel_normal {a b u : Point}
    (hu : ‖u‖ = 1) (ha : inner ℝ a u = 0) (hb : inner ℝ b u = 0) :
    cross3 a b = inner ℝ (cross3 a b) u • u ∧ |inner ℝ (cross3 a b) u| = ‖cross3 a b‖ := by
  have hzero : cross3 (cross3 a b) u = 0 := by
    rw [cross3_cross3, ha, hb, zero_smul, zero_smul, sub_zero]
  have hsq := norm_cross3_sq (cross3 a b) u
  rw [hzero, norm_zero, zero_pow (by norm_num), hu, one_pow, mul_one] at hsq
  have hnorm_eq : (inner ℝ (cross3 a b) u) ^ 2 = ‖cross3 a b‖ ^ 2 := by linarith
  have habs : |inner ℝ (cross3 a b) u| = ‖cross3 a b‖ := by
    have : |inner ℝ (cross3 a b) u| ^ 2 = ‖cross3 a b‖ ^ 2 := by rw [sq_abs]; exact hnorm_eq
    nlinarith only [this, abs_nonneg (inner ℝ (cross3 a b) u), norm_nonneg (cross3 a b)]
  have hpar : cross3 a b = inner ℝ (cross3 a b) u • u := by
    let r : Point := cross3 a b - inner ℝ (cross3 a b) u • u
    have hr : ‖r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hu, real_inner_comm (cross3 a b) u]
      nlinarith only [hnorm_eq]
    have : ‖r‖ = 0 := by nlinarith only [hr, norm_nonneg r]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  exact ⟨hpar, habs⟩

private def stereoDerivExplicit (fr : OrthoFrame) (z v : ℂ) : Point :=
  let d := 1 + Complex.normSq z
  ((2 * (1 - z.re ^ 2 + z.im ^ 2) / d ^ 2 * v.re + (-4 * z.re * z.im / d ^ 2) * v.im) • fr.e₁) +
  ((-4 * z.re * z.im / d ^ 2 * v.re + 2 * (1 + z.re ^ 2 - z.im ^ 2) / d ^ 2 * v.im) • fr.e₂) +
  ((-4 * z.re / d ^ 2 * v.re + (-4 * z.im / d ^ 2) * v.im) • fr.p₀)

private lemma stereoDerivCLM_eq_explicit (fr : OrthoFrame) (z v : ℂ) :
    stereoDerivCLM fr z v = stereoDerivExplicit fr z v := by
  unfold stereoDerivCLM stereoDerivExplicit
  simp

private def quadFormExplicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z v : ℂ) : ℝ :=
  let p := stereoMap fr z
  let n := cross3 (v₁ - v₀) (v₂ - v₀)
  let s := inner ℝ p n
  let dp := stereoDerivExplicit fr z v
  let α := (inner ℝ dp (cross3 v₂ v₀) * s - inner ℝ p (cross3 v₂ v₀) * inner ℝ dp n) / s ^ 2
  let β := (inner ℝ dp (cross3 v₀ v₁) * s - inner ℝ p (cross3 v₀ v₁) * inner ℝ dp n) / s ^ 2
  a ^ 2 * (α ^ 2 + α * β + β ^ 2)

private def metricExplicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let q00 := quadFormExplicit fr a v₀ v₁ v₂ z 1
  let q11 := quadFormExplicit fr a v₀ v₁ v₂ z Complex.I
  let q01 := (quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) - q00 - q11) / 2
  Matrix.of ![![q00, q01], ![q01, q11]]

private lemma continuous_stereoMap (fr : OrthoFrame) : Continuous (stereoMap fr) := by
  unfold stereoMap
  have hden : ∀ z : ℂ, 1 + Complex.normSq z ≠ 0 := fun z => by
    linarith [Complex.normSq_nonneg z]
  have hns : Continuous (fun z : ℂ => Complex.normSq z) := Complex.continuous_normSq
  have hc1 : Continuous (fun z : ℂ => (2 * z.re / (1 + Complex.normSq z)) • fr.e₁) :=
    ((continuous_const.mul Complex.continuous_re).div (continuous_const.add hns) hden).smul
      continuous_const
  have hc2 : Continuous (fun z : ℂ => (2 * z.im / (1 + Complex.normSq z)) • fr.e₂) :=
    ((continuous_const.mul Complex.continuous_im).div (continuous_const.add hns) hden).smul
      continuous_const
  have hc3 : Continuous (fun z : ℂ => ((1 - Complex.normSq z) / (1 + Complex.normSq z)) • fr.p₀) :=
    ((continuous_const.sub hns).div (continuous_const.add hns) hden).smul continuous_const
  exact (hc1.add hc2).add hc3

private lemma measurable_quadFormExplicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (v : ℂ) :
    Measurable (fun z => quadFormExplicit fr a v₀ v₁ v₂ z v) := by
  have hre : Measurable (fun z : ℂ => z.re) := Complex.measurable_re
  have him : Measurable (fun z : ℂ => z.im) := Complex.measurable_im
  have hns : Measurable (fun z : ℂ => Complex.normSq z) := Complex.continuous_normSq.measurable
  have hd : Measurable (fun z : ℂ => (1 + Complex.normSq z) ^ 2) :=
    (measurable_const.add hns).pow_const 2
  have hdp : Measurable (fun z => stereoDerivExplicit fr z v) := by
    unfold stereoDerivExplicit
    have hm1 : Measurable (fun z : ℂ =>
        2 * (1 - z.re ^ 2 + z.im ^ 2) / (1 + Complex.normSq z) ^ 2 * v.re +
        -4 * z.re * z.im / (1 + Complex.normSq z) ^ 2 * v.im) := by
      have h1 : Measurable (fun _ : ℂ => (1 : ℝ)) := measurable_const
      have ha := (((h1.sub (hre.pow_const 2)).add (him.pow_const 2)).const_mul 2).div hd
      have hb := (((hre.const_mul (-4)).mul him).div hd)
      exact (ha.mul_const v.re).add (hb.mul_const v.im)
    have hm2 : Measurable (fun z : ℂ =>
        -4 * z.re * z.im / (1 + Complex.normSq z) ^ 2 * v.re +
        2 * (1 + z.re ^ 2 - z.im ^ 2) / (1 + Complex.normSq z) ^ 2 * v.im) := by
      have h1 : Measurable (fun _ : ℂ => (1 : ℝ)) := measurable_const
      have ha := (((hre.const_mul (-4)).mul him).div hd)
      have hb := (((h1.add (hre.pow_const 2)).sub (him.pow_const 2)).const_mul 2).div hd
      exact (ha.mul_const v.re).add (hb.mul_const v.im)
    have hm0 : Measurable (fun z : ℂ =>
        -4 * z.re / (1 + Complex.normSq z) ^ 2 * v.re +
        -4 * z.im / (1 + Complex.normSq z) ^ 2 * v.im) := by
      have ha := (hre.const_mul (-4)).div hd
      have hb := (him.const_mul (-4)).div hd
      exact (ha.mul_const v.re).add (hb.mul_const v.im)
    exact ((hm1.smul measurable_const).add (hm2.smul measurable_const)).add
      (hm0.smul measurable_const)
  have hp : Measurable (stereoMap fr) := (continuous_stereoMap fr).measurable
  have hinner : ∀ (f : ℂ → Point) (w : Point), Measurable f →
      Measurable (fun z => inner ℝ (f z) w) := fun f w hf =>
    (continuous_id.inner continuous_const).measurable.comp hf
  unfold quadFormExplicit
  have hs := hinner _ (cross3 (v₁ - v₀) (v₂ - v₀)) hp
  have hs2 := hs.pow_const 2
  have hα : Measurable (fun z =>
      (inner ℝ (stereoDerivExplicit fr z v) (cross3 v₂ v₀) * inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) -
       inner ℝ (stereoMap fr z) (cross3 v₂ v₀) * inner ℝ (stereoDerivExplicit fr z v) (cross3 (v₁ - v₀) (v₂ - v₀))) /
      inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) ^ 2) :=
    (((hinner _ _ hdp).mul hs).sub ((hinner _ _ hp).mul (hinner _ _ hdp))).div hs2
  have hβ : Measurable (fun z =>
      (inner ℝ (stereoDerivExplicit fr z v) (cross3 v₀ v₁) * inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) -
       inner ℝ (stereoMap fr z) (cross3 v₀ v₁) * inner ℝ (stereoDerivExplicit fr z v) (cross3 (v₁ - v₀) (v₂ - v₀))) /
      inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) ^ 2) :=
    (((hinner _ _ hdp).mul hs).sub ((hinner _ _ hp).mul (hinner _ _ hdp))).div hs2
  exact (((hα.pow_const 2).add (hα.mul hβ)).add (hβ.pow_const 2)).const_mul (a ^ 2)

private lemma measurable_beltrami_explicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) :
    Measurable (fun z => beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)) := by
  have h00 := measurable_quadFormExplicit fr a v₀ v₁ v₂ 1
  have h11 := measurable_quadFormExplicit fr a v₀ v₁ v₂ Complex.I
  have h01 : Measurable (fun z =>
      (quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
        quadFormExplicit fr a v₀ v₁ v₂ z 1 -
        quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) :=
    (((measurable_quadFormExplicit fr a v₀ v₁ v₂ (1 + Complex.I)).sub h00).sub h11).div_const 2
  have hdet : Measurable (fun z =>
      quadFormExplicit fr a v₀ v₁ v₂ z 1 * quadFormExplicit fr a v₀ v₁ v₂ z Complex.I -
      ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
        quadFormExplicit fr a v₀ v₁ v₂ z 1 -
        quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) *
      ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
        quadFormExplicit fr a v₀ v₁ v₂ z 1 -
        quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2)) :=
    (h00.mul h11).sub (h01.mul h01)
  have hden : Measurable (fun z =>
      quadFormExplicit fr a v₀ v₁ v₂ z 1 + quadFormExplicit fr a v₀ v₁ v₂ z Complex.I +
      2 * Real.sqrt (max 0 (quadFormExplicit fr a v₀ v₁ v₂ z 1 * quadFormExplicit fr a v₀ v₁ v₂ z Complex.I -
        ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
          quadFormExplicit fr a v₀ v₁ v₂ z 1 -
          quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) *
        ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
          quadFormExplicit fr a v₀ v₁ v₂ z 1 -
          quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2)))) :=
    (h00.add h11).add (((measurable_const.max hdet).sqrt).const_mul 2)
  have hre : Measurable (fun z => (beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).re) := by
    have hfun : (fun z => (beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).re) =
        fun z => (quadFormExplicit fr a v₀ v₁ v₂ z 1 - quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) /
          (quadFormExplicit fr a v₀ v₁ v₂ z 1 + quadFormExplicit fr a v₀ v₁ v₂ z Complex.I +
            2 * Real.sqrt (max 0 (quadFormExplicit fr a v₀ v₁ v₂ z 1 * quadFormExplicit fr a v₀ v₁ v₂ z Complex.I -
              ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
                quadFormExplicit fr a v₀ v₁ v₂ z 1 -
                quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) *
              ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
                quadFormExplicit fr a v₀ v₁ v₂ z 1 -
                quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2)))) := by
      ext z; simp [beltramiOfMetric, metricExplicit]
    rw [hfun]; exact (h00.sub h11).div hden
  have him : Measurable (fun z => (beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).im) := by
    have hfun : (fun z => (beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).im) =
        fun z => (2 * ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
            quadFormExplicit fr a v₀ v₁ v₂ z 1 -
            quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2)) /
          (quadFormExplicit fr a v₀ v₁ v₂ z 1 + quadFormExplicit fr a v₀ v₁ v₂ z Complex.I +
            2 * Real.sqrt (max 0 (quadFormExplicit fr a v₀ v₁ v₂ z 1 * quadFormExplicit fr a v₀ v₁ v₂ z Complex.I -
              ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
                quadFormExplicit fr a v₀ v₁ v₂ z 1 -
                quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) *
              ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
                quadFormExplicit fr a v₀ v₁ v₂ z 1 -
                quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2)))) := by
      ext z; simp [beltramiOfMetric, metricExplicit]
    rw [hfun]; exact (h01.const_mul 2).div hden
  have hdecomp : (fun z => beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)) =
      fun z => ((beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).re : ℂ) +
        ((beltramiOfMetric (metricExplicit fr a v₀ v₁ v₂ z)).im : ℂ) * Complex.I := by
    ext z; exact (Complex.re_add_im _).symm
  rw [hdecomp]
  exact (Complex.continuous_ofReal.measurable.comp hre).add
    ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)

private lemma measurable_det_explicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) :
    Measurable (fun z => Matrix.det (metricExplicit fr a v₀ v₁ v₂ z)) := by
  have h00 := measurable_quadFormExplicit fr a v₀ v₁ v₂ 1
  have h11 := measurable_quadFormExplicit fr a v₀ v₁ v₂ Complex.I
  have h01 : Measurable (fun z =>
      (quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
        quadFormExplicit fr a v₀ v₁ v₂ z 1 -
        quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) :=
    (((measurable_quadFormExplicit fr a v₀ v₁ v₂ (1 + Complex.I)).sub h00).sub h11).div_const 2
  have hfun : (fun z => Matrix.det (metricExplicit fr a v₀ v₁ v₂ z)) =
      fun z => quadFormExplicit fr a v₀ v₁ v₂ z 1 * quadFormExplicit fr a v₀ v₁ v₂ z Complex.I -
        ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
          quadFormExplicit fr a v₀ v₁ v₂ z 1 -
          quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) *
        ((quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
          quadFormExplicit fr a v₀ v₁ v₂ z 1 -
          quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2) := by
    ext z; simp [metricExplicit, Matrix.det_fin_two]
  rw [hfun]; exact (h00.mul h11).sub (h01.mul h01)

private lemma equilateralMetricOn_eq_explicit (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z : ℂ)
    (hD : det3 v₀ v₁ v₂ ≠ 0)
    (hs : inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) ≠ 0) :
    equilateralMetricOn fr a v₀ v₁ v₂ z = metricExplicit fr a v₀ v₁ v₂ z := by
  obtain ⟨hsym, _, _, hquad⟩ := equilateralMetricOn_quad_form fr a v₀ v₁ v₂ z hD hs
  have hq_eval : ∀ v : ℂ,
      v.re ^ 2 * equilateralMetricOn fr a v₀ v₁ v₂ z 0 0 +
      2 * v.re * v.im * equilateralMetricOn fr a v₀ v₁ v₂ z 0 1 +
      v.im ^ 2 * equilateralMetricOn fr a v₀ v₁ v₂ z 1 1 =
      quadFormExplicit fr a v₀ v₁ v₂ z v := by
    intro v
    have hv := (hquad v).2
    rw [hv]
    unfold quadFormExplicit
    dsimp only
    rw [← stereoDerivCLM_eq_explicit fr z v]
    set p := stereoMap fr z
    set n := cross3 (v₁ - v₀) (v₂ - v₀)
    set D := det3 v₀ v₁ v₂
    set s := inner ℝ p n
    set dp := stereoDerivCLM fr z v
    have hα : inner ℝ ((D / s) • (dp - (inner ℝ dp n / s) • p)) (cross3 v₂ v₀) / D =
        (inner ℝ dp (cross3 v₂ v₀) * s - inner ℝ p (cross3 v₂ v₀) * inner ℝ dp n) / s ^ 2 := by
      simp only [inner_smul_left, inner_sub_left, conj_trivial]; field_simp [hD, hs]
    have hβ : inner ℝ ((D / s) • (dp - (inner ℝ dp n / s) • p)) (cross3 v₀ v₁) / D =
        (inner ℝ dp (cross3 v₀ v₁) * s - inner ℝ p (cross3 v₀ v₁) * inner ℝ dp n) / s ^ 2 := by
      simp only [inner_smul_left, inner_sub_left, conj_trivial]; field_simp [hD, hs]
    rw [hα, hβ]
  have h00 : equilateralMetricOn fr a v₀ v₁ v₂ z 0 0 = quadFormExplicit fr a v₀ v₁ v₂ z 1 := by
    have := hq_eval 1; simpa using this
  have h11 : equilateralMetricOn fr a v₀ v₁ v₂ z 1 1 = quadFormExplicit fr a v₀ v₁ v₂ z Complex.I := by
    have := hq_eval Complex.I; simpa using this
  have h01 : equilateralMetricOn fr a v₀ v₁ v₂ z 0 1 =
      (quadFormExplicit fr a v₀ v₁ v₂ z (1 + Complex.I) -
        quadFormExplicit fr a v₀ v₁ v₂ z 1 -
        quadFormExplicit fr a v₀ v₁ v₂ z Complex.I) / 2 := by
    have := hq_eval (1 + Complex.I)
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.one_im, Complex.I_im, zero_add] at this
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricExplicit, h00, h11, h01, ← hsym]

/-! ### 2. Per-Triangle Geometry, Uniform Ellipticity, and Good-Triangle Error Bounds -/

set_option maxHeartbeats 400000 in
private lemma triangle_pointwise_bounds {N : ℕ} (hN : 0 < N) {x : Config N} (hx : Feasible x)
    {τ : HullTriangulation x} {T : Finset (Fin N)} (hT : T ∈ τ.triangles)
    {c_sep C_cov : ℝ} (hc_sep : 0 < c_sep) (hC_cov : 0 < C_cov)
    (hsep : ∀ i j : Fin N, i ≠ j → c_sep * h N ≤ dist (x i) (x j))
    (hcov : ∀ y : Point, ‖y‖ = 1 → ∃ i : Fin N, dist (x i) y ≤ C_cov * h N)
    (hface : ∀ F : Finset (Fin N), IsHullFace x F →
      ∀ i ∈ F, ∀ j ∈ F, dist (x i) (x j) ≤ 2 * C_cov * h N)
    (hcov_small : C_cov * h N ≤ (1 : ℝ) / 100)
    (fr : OrthoFrame) :
    let tr := orderedTriple T (τ.card_three T hT)
    let v₀ := x tr.1
    let v₁ := x tr.2.1
    let v₂ := x tr.2.2
    let n := cross3 (v₁ - v₀) (v₂ - v₀)
    let c_ell : ℝ := (379 / 100) ^ 2 / (32 * C_cov ^ 2)
    let C_ell : ℝ := max (24 * (383 / 100) ^ 2 * C_cov ^ 2 / (c_sep ^ 3 / (2 * C_cov)) ^ 2) (2 * c_ell)
    det3 v₀ v₁ v₂ ≠ 0 ∧
    (∀ z : ℂ, inProjectedTriangle x fr T z →
      inner ℝ (stereoMap fr z) n ≠ 0 ∧
      dist (stereoMap fr z) v₀ ≤ 2 * C_cov * h N ∧
      let H := equilateralMetricOn fr (spacing N) v₀ v₁ v₂ z
      c_ell ^ 2 * stereoQ z ^ 4 ≤ Matrix.det H ∧
      Matrix.det H ≤ C_ell ^ 2 * stereoQ z ^ 4 ∧
      ‖beltramiOfMetric H‖ ≤ Real.sqrt (1 - c_ell / C_ell) ∧
      (∀ (E : ℝ), 0 ≤ E → E ≤ (1 : ℝ) / 100000 →
        (|dist v₁ v₀ - spacing N| ≤ E * spacing N) →
        (|dist v₂ v₀ - spacing N| ≤ E * spacing N) →
        (|dist v₂ v₁ - spacing N| ≤ E * spacing N) →
        ‖beltramiOfMetric H‖ ≤ 2 * (20 * E + 5 * C_cov ^ 2 * h N ^ 2) ∧
        |Real.log (Real.sqrt (Matrix.det H)) - 2 * Real.log (stereoQ z)| ≤
          3 * (20 * E + 5 * C_cov ^ 2 * h N ^ 2))) := by
  have hh_pos : 0 < h N := h_pos hN
  have ha_pos : 0 < spacing N := spacing_pos hN
  obtain ⟨ha_lo, ha_hi⟩ := spacing_bounds hN
  set tr := orderedTriple T (τ.card_three T hT)
  obtain ⟨h0T, h1T, h2T, h01, h02, h12, hTset⟩ := orderedTriple_mem_iff T (τ.card_three T hT)
  set v₀ := x tr.1
  set v₁ := x tr.2.1
  set v₂ := x tr.2.2
  set n := cross3 (v₁ - v₀) (v₂ - v₀)
  set D := det3 v₀ v₁ v₂
  let c_ell : ℝ := (379 / 100) ^ 2 / (32 * C_cov ^ 2)
  let C_ell : ℝ := max (24 * (383 / 100) ^ 2 * C_cov ^ 2 / (c_sep ^ 3 / (2 * C_cov)) ^ 2) (2 * c_ell)
  have hc_ell_pos : 0 < c_ell := by positivity
  have hc_le_C : c_ell ≤ C_ell := le_trans (by linarith) (le_max_right _ _)
  -- Hull face `F ⊇ T` with normal `u` and plane distance `c`.
  obtain ⟨F, hF, hTF⟩ := τ.subset_face T hT
  have hF_face : IsHullFace x F := hF
  obtain ⟨_, u, c, hu_norm, hc_pos, hFeq, hFlt⟩ := hF
  have hv0u : inner ℝ v₀ u = c := hFeq tr.1 (hTF h0T)
  have hv1u : inner ℝ v₁ u = c := hFeq tr.2.1 (hTF h1T)
  have hv2u : inner ℝ v₂ u = c := hFeq tr.2.2 (hTF h2T)
  -- Covering bound: `dist v₀ u ≤ C_cov * h N`, hence `1 - C_cov² h² / 2 ≤ c ≤ 1`.
  have hdv0u : dist v₀ u ≤ C_cov * h N := by
    obtain ⟨m, hm⟩ := hcov u hu_norm
    have hcm : inner ℝ (x m) u ≤ c := by
      by_cases hmF : m ∈ F
      · exact (hFeq m hmF).le
      · exact (hFlt m hmF).le
    have hsq0 : dist v₀ u ^ 2 = 2 - 2 * c := by rw [unit_dist_sq (hx.2 tr.1) hu_norm, hv0u]
    have hsqm : dist (x m) u ^ 2 = 2 - 2 * inner ℝ (x m) u := unit_dist_sq (hx.2 m) hu_norm
    have : dist v₀ u ≤ dist (x m) u := by
      nlinarith only [hsq0, hsqm, hcm, dist_nonneg (x := v₀) (y := u), dist_nonneg (x := x m) (y := u)]
    exact this.trans hm
  have hc_le1 : c ≤ 1 := by
    have h1 := real_inner_le_norm v₀ u
    rw [hx.2 tr.1, hu_norm, mul_one, hv0u] at h1
    exact h1
  have hc_ge : 1 - C_cov ^ 2 * h N ^ 2 / 2 ≤ c := by
    have hsq0 : dist v₀ u ^ 2 = 2 - 2 * c := by rw [unit_dist_sq (hx.2 tr.1) hu_norm, hv0u]
    nlinarith only [hsq0, hdv0u, dist_nonneg (x := v₀) (y := u)]
  have hc_half : (1 / 2 : ℝ) ≤ c := by
    nlinarith only [hc_ge, hcov_small, mul_nonneg hC_cov.le hh_pos.le]
  have h1mc2 : 1 - c ^ 2 ≤ C_cov ^ 2 * h N ^ 2 := by
    nlinarith only [hc_ge, hc_le1, hc_half]
  -- Lower bound on `‖n‖` via `circumcircle_area_sq`.
  have hd10 : c_sep * h N ≤ dist v₁ v₀ := hsep tr.2.1 tr.1 h01.symm
  have hd21 : c_sep * h N ≤ dist v₂ v₁ := hsep tr.2.2 tr.2.1 h12.symm
  have hd02 : c_sep * h N ≤ dist v₀ v₂ := hsep tr.1 tr.2.2 h02
  have hcirc := circumcircle_area_sq (hx.2 tr.1) (hx.2 tr.2.1) (hx.2 tr.2.2) hu_norm hv0u hv1u hv2u
  have hn_sq_ge : ((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 ≤ ‖n‖ ^ 2 := by
    have hprod_lo : (c_sep * h N) ^ 2 * (c_sep * h N) ^ 2 * (c_sep * h N) ^ 2 ≤
        dist v₁ v₀ ^ 2 * dist v₂ v₁ ^ 2 * dist v₀ v₂ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hd10 2
      have h2 := pow_le_pow_left₀ (by positivity) hd21 2
      have h3 := pow_le_pow_left₀ (by positivity) hd02 2
      exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
        (by positivity) (by positivity)
    have hupper : 4 * (1 - c ^ 2) * ‖n‖ ^ 2 ≤ 4 * (C_cov ^ 2 * h N ^ 2) * ‖n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mc2 (by norm_num)) (sq_nonneg _)
    have hden_pos : 0 < 4 * C_cov ^ 2 * h N ^ 2 := by positivity
    have h1 : (c_sep * h N) ^ 6 ≤ 4 * C_cov ^ 2 * h N ^ 2 * ‖n‖ ^ 2 := by
      have hpow : (c_sep * h N) ^ 2 * (c_sep * h N) ^ 2 * (c_sep * h N) ^ 2 = (c_sep * h N) ^ 6 := by
        ring
      linarith only [hcirc, hprod_lo, hupper, hpow]
    have h2 : (c_sep * h N) ^ 6 / (4 * C_cov ^ 2 * h N ^ 2) =
        ((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 := by
      field_simp [hC_cov.ne', hh_pos.ne']; ring
    rw [← h2, div_le_iff₀ hden_pos]
    linarith only [h1]
  have hn_pos : 0 < ‖n‖ := by
    have : 0 < ((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 := by positivity
    nlinarith only [hn_sq_ge, this, norm_nonneg n]
  -- `n = ⟨n, u⟩ • u` and `D = c * ⟨n, u⟩ ≠ 0`.
  have h10_orth : inner ℝ (v₁ - v₀) u = 0 := by rw [inner_sub_left, hv1u, hv0u, sub_self]
  have h20_orth : inner ℝ (v₂ - v₀) u = 0 := by rw [inner_sub_left, hv2u, hv0u, sub_self]
  obtain ⟨hn_par, hn_abs⟩ := cross3_parallel_normal hu_norm h10_orth h20_orth
  have hnu_ne : inner ℝ n u ≠ 0 := fun h => by
    rw [h, abs_zero] at hn_abs; linarith
  have hD_eq : D = c * inner ℝ n u := by
    change det3 v₀ v₁ v₂ = c * inner ℝ n u
    rw [det3_eq_inner_v0_normal]
    conv_lhs => rw [hn_par]
    rw [inner_smul_right, hv0u]; ring
  have hD_ne : D ≠ 0 := by rw [hD_eq]; exact mul_ne_zero hc_pos.ne' hnu_ne
  -- Upper bounds on edge lengths of `T`.
  have he1_le : ‖v₁ - v₀‖ ≤ 2 * C_cov * h N := by
    rw [← dist_eq_norm]; exact hface F hF_face _ (hTF h1T) _ (hTF h0T)
  have he2_le : ‖v₂ - v₀‖ ≤ 2 * C_cov * h N := by
    rw [← dist_eq_norm]; exact hface F hF_face _ (hTF h2T) _ (hTF h0T)
  refine ⟨hD_ne, fun z hin => ?_⟩
  set p := stereoMap fr z
  have hp_norm : ‖p‖ = 1 := Witnesses.stereoMap_norm fr z
  have hq_pos : 0 < stereoQ z := Witnesses.stereoQ_pos z
  obtain ⟨t, ht_pos, ht_mem⟩ := hin
  -- `inner ℝ (t • p) u = c` since `t • p ∈ conv(v₀, v₁, v₂)` and all `v_k` have `⟨v_k, u⟩ = c`.
  have htp_u : t * inner ℝ p u = c := by
    have hTimg : x '' (T : Set (Fin N)) = {v₀, v₁, v₂} := by
      rw [hTset]; ext q; simp [v₀, v₁, v₂, tr]
    rw [hTimg] at ht_mem
    obtain ⟨ι, _, w, y, hw0, hw1, hy_mem, hsum⟩ := mem_convexHull_iff_exists_fintype.mp ht_mem
    have h1 : inner ℝ (t • p) u = ∑ a : ι, w a * inner ℝ (y a) u := by
      rw [← hsum, sum_inner]
      refine Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, conj_trivial]
    rw [inner_smul_left, conj_trivial] at h1
    have h2 : ∑ a : ι, w a * inner ℝ (y a) u = c := by
      calc ∑ a : ι, w a * inner ℝ (y a) u = ∑ a : ι, w a * c := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have ha := hy_mem a
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
            rcases ha with h | h | h <;> rw [h] <;> simp [hv0u, hv1u, hv2u]
        _ = (∑ a : ι, w a) * c := (Finset.sum_mul _ _ _).symm
        _ = c := by rw [hw1, one_mul]
    linarith
  have ht_le1 : t ≤ 1 := by
    have hsub : convexHull ℝ (x '' (T : Set (Fin N))) ⊆ Metric.closedBall (0 : Point) 1 := by
      apply convexHull_min _ (convex_closedBall (0 : Point) 1)
      rintro _ ⟨i, _, rfl⟩
      simp [Metric.mem_closedBall, hx.2 i]
    have hn : ‖t • p‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hsub ht_mem
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hp_norm, mul_one] at hn
  have hpu_le1 : inner ℝ p u ≤ 1 := by
    have := real_inner_le_norm p u; rw [hp_norm, hu_norm, mul_one] at this; exact this
  have ht_ge_c : c ≤ t := by nlinarith only [htp_u, hpu_le1, ht_pos]
  have hpu_ge_c : c ≤ inner ℝ p u := by nlinarith only [htp_u, ht_le1, hc_pos, ht_pos]
  have hpu_pos : 0 < inner ℝ p u := hc_pos.trans_le hpu_ge_c
  have hpn_eq : inner ℝ p n = inner ℝ n u * inner ℝ p u := by
    change inner ℝ p (cross3 (v₁ - v₀) (v₂ - v₀)) = inner ℝ n u * inner ℝ p u
    conv_lhs => rw [hn_par]
    rw [inner_smul_right]
  have hpn_ne : inner ℝ p n ≠ 0 := by rw [hpn_eq]; exact mul_ne_zero hnu_ne hpu_pos.ne'
  have hdist_pu : dist p u ≤ C_cov * h N := by
    have hsq := unit_dist_sq hp_norm hu_norm
    have hsq_eq : (C_cov * h N) ^ 2 = C_cov ^ 2 * h N ^ 2 := by ring
    have hsq_le : dist p u ^ 2 ≤ (C_cov * h N) ^ 2 := by nlinarith only [hsq, hpu_ge_c, hc_ge, hsq_eq]
    nlinarith only [hsq_le, dist_nonneg (x := p) (y := u), mul_nonneg hC_cov.le hh_pos.le]
  have hdist_pv0 : dist p v₀ ≤ 2 * C_cov * h N := by
    have htri := dist_triangle p u v₀
    rw [dist_comm u v₀] at htri
    linarith
  -- Apply `equilateralMetricOn_quad_form` and compare `ξ` with `dp = stereoDerivCLM fr z v`.
  obtain ⟨hsym, hL_norm, hL_orth, hquad⟩ :=
    equilateralMetricOn_quad_form fr (spacing N) v₀ v₁ v₂ z hD_ne hpn_ne
  set H := equilateralMetricOn fr (spacing N) v₀ v₁ v₂ z
  let M : Matrix (Fin 2) (Fin 2) ℝ := ((stereoQ z ^ 2)⁻¹) • H
  have hMsym : M 0 1 = M 1 0 := by simp [M, hsym]
  -- Key norm comparison for `ξ(v)` vs `dp(v)`.
  have hξ_bounds : ∀ v : ℂ,
      let dp := stereoDerivCLM fr z v
      let ξ := (D / inner ℝ p n) • (dp - (inner ℝ dp n / inner ℝ p n) • p)
      let α := inner ℝ ξ (cross3 v₂ v₀) / D
      let β := inner ℝ ξ (cross3 v₀ v₁) / D
      ξ = α • (v₁ - v₀) + β • (v₂ - v₀) ∧
      (1 - C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (v.re ^ 2 + v.im ^ 2)) ≤ ‖ξ‖ ^ 2 ∧
      ‖ξ‖ ^ 2 ≤ (1 + 4 * C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (v.re ^ 2 + v.im ^ 2)) ∧
      v.re ^ 2 * H 0 0 + 2 * v.re * v.im * H 0 1 + v.im ^ 2 * H 1 1 =
        spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2) := by
    intro v
    obtain ⟨hξ_eq, hq_eq⟩ := hquad v
    set dp := stereoDerivCLM fr z v
    set ξ := (D / inner ℝ p n) • (dp - (inner ℝ dp n / inner ℝ p n) • p)
    have hDs : D / inner ℝ p n = t := by
      rw [hD_eq, hpn_eq, ← htp_u]; field_simp [hnu_ne, hpu_pos.ne']
    have hdps : inner ℝ dp n / inner ℝ p n = inner ℝ dp u / inner ℝ p u := by
      have hdpn : inner ℝ dp n = inner ℝ n u * inner ℝ dp u := by
        change inner ℝ dp (cross3 (v₁ - v₀) (v₂ - v₀)) = inner ℝ n u * inner ℝ dp u
        conv_lhs => rw [hn_par]
        rw [inner_smul_right]
      rw [hdpn, hpn_eq]; field_simp [hnu_ne, hpu_pos.ne']
    have hξ_norm : ‖ξ‖ ^ 2 = t ^ 2 * (‖dp‖ ^ 2 + (inner ℝ dp u / inner ℝ p u) ^ 2) := by
      have hξ' : ξ = t • (dp - (inner ℝ dp u / inner ℝ p u) • p) := by
        simp only [ξ, hDs, hdps]
      have hdp_orth : inner ℝ dp p = 0 := hL_orth v
      rw [hξ', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hp_norm, real_inner_comm dp p, hdp_orth]
      ring
    have hdp_norm : ‖dp‖ ^ 2 = stereoQ z ^ 2 * (v.re ^ 2 + v.im ^ 2) := by
      rw [hL_norm v, ← Complex.normSq_eq_norm_sq v, Complex.normSq_apply]; ring
    have hdpu_le : |inner ℝ dp u| ≤ C_cov * h N * ‖dp‖ := by
      have hsub : inner ℝ dp u = inner ℝ dp (u - p) := by
        rw [inner_sub_right, hL_orth v, sub_zero]
      rw [hsub]
      have hcs := abs_real_inner_le_norm dp (u - p)
      have hup : ‖u - p‖ ≤ C_cov * h N := by rw [← dist_eq_norm, dist_comm]; exact hdist_pu
      calc |inner ℝ dp (u - p)| ≤ ‖dp‖ * ‖u - p‖ := hcs
        _ ≤ ‖dp‖ * (C_cov * h N) := mul_le_mul_of_nonneg_left hup (norm_nonneg _)
        _ = C_cov * h N * ‖dp‖ := by ring
    have hquot_sq : (inner ℝ dp u / inner ℝ p u) ^ 2 ≤ 4 * C_cov ^ 2 * h N ^ 2 * ‖dp‖ ^ 2 := by
      have hnum : (inner ℝ dp u) ^ 2 ≤ C_cov ^ 2 * h N ^ 2 * ‖dp‖ ^ 2 := by
        have h1 : |inner ℝ dp u| ^ 2 ≤ (C_cov * h N * ‖dp‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdpu_le 2
        rw [sq_abs] at h1; linarith only [h1, show (C_cov * h N * ‖dp‖) ^ 2 = C_cov ^ 2 * h N ^ 2 * ‖dp‖ ^ 2 by ring]
      have hden : (1 / 4 : ℝ) ≤ (inner ℝ p u) ^ 2 := by
        have : (1 / 2 : ℝ) ≤ inner ℝ p u := hc_half.trans hpu_ge_c
        nlinarith only [this]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hpu_pos)]
      nlinarith only [hnum, hden, sq_nonneg (C_cov * h N * ‖dp‖)]
    have ht2_lo : 1 - C_cov ^ 2 * h N ^ 2 ≤ t ^ 2 := by
      have ht1 : 1 - C_cov ^ 2 * h N ^ 2 / 2 ≤ t := hc_ge.trans ht_ge_c
      have hnn : 0 ≤ 1 - C_cov ^ 2 * h N ^ 2 / 2 := by
        nlinarith only [hcov_small, mul_nonneg hC_cov.le hh_pos.le]
      nlinarith only [ht1, hnn, sq_nonneg (C_cov ^ 2 * h N ^ 2 / 2)]
    have ht2_hi : t ^ 2 ≤ 1 := by nlinarith only [ht_pos, ht_le1]
    have hlo : (1 - C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (v.re ^ 2 + v.im ^ 2)) ≤ ‖ξ‖ ^ 2 := by
      rw [hξ_norm, ← hdp_norm]
      have h1 : t ^ 2 * ‖dp‖ ^ 2 ≤ t ^ 2 * (‖dp‖ ^ 2 + (inner ℝ dp u / inner ℝ p u) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (inner ℝ dp u / inner ℝ p u)]) (sq_nonneg t)
      nlinarith only [h1, ht2_lo, sq_nonneg ‖dp‖]
    have hhi : ‖ξ‖ ^ 2 ≤ (1 + 4 * C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (v.re ^ 2 + v.im ^ 2)) := by
      rw [hξ_norm, ← hdp_norm]
      have h1 : ‖dp‖ ^ 2 + (inner ℝ dp u / inner ℝ p u) ^ 2 ≤
          (1 + 4 * C_cov ^ 2 * h N ^ 2) * ‖dp‖ ^ 2 := by linarith only [hquot_sq]
      nlinarith only [h1, ht2_hi, sq_nonneg t, sq_nonneg ‖dp‖, sq_nonneg (C_cov * h N)]
    exact ⟨hξ_eq, hlo, hhi, hq_eq⟩
  -- Uniform ellipticity of `M = (stereoQ z²)⁻¹ • H`.
  have hM_ell : ∀ x0 y0 : ℝ,
      c_ell * (x0 ^ 2 + y0 ^ 2) ≤ x0 ^ 2 * M 0 0 + 2 * x0 * y0 * M 0 1 + y0 ^ 2 * M 1 1 ∧
      x0 ^ 2 * M 0 0 + 2 * x0 * y0 * M 0 1 + y0 ^ 2 * M 1 1 ≤ C_ell * (x0 ^ 2 + y0 ^ 2) := by
    intro x0 y0
    let v : ℂ := ⟨x0, y0⟩
    obtain ⟨hξ_eq, hξ_lo, hξ_hi, hH_eq⟩ := hξ_bounds v
    set dp := stereoDerivCLM fr z v
    set ξ := (D / inner ℝ p n) • (dp - (inner ℝ dp n / inner ℝ p n) • p)
    set α := inner ℝ ξ (cross3 v₂ v₀) / D
    set β := inner ℝ ξ (cross3 v₀ v₁) / D
    have hξ_quad : ‖ξ‖ ^ 2 = α ^ 2 * ‖v₁ - v₀‖ ^ 2 +
        2 * α * β * inner ℝ (v₁ - v₀) (v₂ - v₀) + β ^ 2 * ‖v₂ - v₀‖ ^ 2 := by
      rw [hξ_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm (v₂ - v₀) (v₁ - v₀)]
      ring
    -- Upper bound `‖ξ‖² ≤ 8 C_cov² h² (α² + β²)`.
    have hξ_up_ab : ‖ξ‖ ^ 2 ≤ 8 * C_cov ^ 2 * h N ^ 2 * (α ^ 2 + β ^ 2) := by
      have hcs : |inner ℝ (v₁ - v₀) (v₂ - v₀)| ≤ ‖v₁ - v₀‖ * ‖v₂ - v₀‖ :=
        abs_real_inner_le_norm _ _
      have hab : 2 * α * β * inner ℝ (v₁ - v₀) (v₂ - v₀) ≤
          α ^ 2 * ‖v₁ - v₀‖ ^ 2 + β ^ 2 * ‖v₂ - v₀‖ ^ 2 := by
        have h1 : |2 * α * β * inner ℝ (v₁ - v₀) (v₂ - v₀)| ≤
            2 * |α| * |β| * (‖v₁ - v₀‖ * ‖v₂ - v₀‖) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
        have h2 : 2 * |α| * |β| * (‖v₁ - v₀‖ * ‖v₂ - v₀‖) ≤
            α ^ 2 * ‖v₁ - v₀‖ ^ 2 + β ^ 2 * ‖v₂ - v₀‖ ^ 2 := by
          have := sq_nonneg (|α| * ‖v₁ - v₀‖ - |β| * ‖v₂ - v₀‖)
          rw [← sq_abs α, ← sq_abs β]; nlinarith only [this]
        exact (le_abs_self _).trans (h1.trans h2)
      have hA : ‖v₁ - v₀‖ ^ 2 ≤ 4 * C_cov ^ 2 * h N ^ 2 := by
        nlinarith only [he1_le, norm_nonneg (v₁ - v₀), hC_cov, hh_pos]
      have hC : ‖v₂ - v₀‖ ^ 2 ≤ 4 * C_cov ^ 2 * h N ^ 2 := by
        nlinarith only [he2_le, norm_nonneg (v₂ - v₀), hC_cov, hh_pos]
      nlinarith only [hξ_quad, hab, hA, hC, sq_nonneg α, sq_nonneg β]
    -- Lower bound `(8 C_cov² h²) * ‖ξ‖² ≥ ‖n‖² (α² + β²)`.
    have hξ_lo_ab : ((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 * (α ^ 2 + β ^ 2) ≤
        (8 * C_cov ^ 2 * h N ^ 2) * ‖ξ‖ ^ 2 := by
      set A := ‖v₁ - v₀‖ ^ 2
      set B := inner ℝ (v₁ - v₀) (v₂ - v₀)
      set C := ‖v₂ - v₀‖ ^ 2
      have hdet_n : A * C - B ^ 2 = ‖n‖ ^ 2 := (norm_cross3_sq (v₁ - v₀) (v₂ - v₀)).symm
      have hident : (A + C) * ‖ξ‖ ^ 2 - (A * C - B ^ 2) * (α ^ 2 + β ^ 2) =
          (A * α + B * β) ^ 2 + (B * α + C * β) ^ 2 := by
        rw [hξ_quad]; ring
      have hAC_le : A + C ≤ 8 * C_cov ^ 2 * h N ^ 2 := by
        have hA : A ≤ 4 * C_cov ^ 2 * h N ^ 2 := by
          nlinarith only [he1_le, norm_nonneg (v₁ - v₀), hC_cov, hh_pos]
        have hC : C ≤ 4 * C_cov ^ 2 * h N ^ 2 := by
          nlinarith only [he2_le, norm_nonneg (v₂ - v₀), hC_cov, hh_pos]
        linarith
      have h1 : ‖n‖ ^ 2 * (α ^ 2 + β ^ 2) ≤ (A + C) * ‖ξ‖ ^ 2 := by
        nlinarith only [hdet_n, hident, sq_nonneg (A * α + B * β), sq_nonneg (B * α + C * β)]
      have h2 : (A + C) * ‖ξ‖ ^ 2 ≤ (8 * C_cov ^ 2 * h N ^ 2) * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hAC_le (sq_nonneg _)
      have h3 : ((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 * (α ^ 2 + β ^ 2) ≤
          ‖n‖ ^ 2 * (α ^ 2 + β ^ 2) :=
        mul_le_mul_of_nonneg_right hn_sq_ge (by positivity)
      linarith only [h1, h2, h3]
    -- Compare `spacing N² (α² + α β + β²)` with `‖ξ‖²` and `stereoQ z² (x0² + y0²)`.
    have hab_lo : (1 / 2 : ℝ) * (α ^ 2 + β ^ 2) ≤ α ^ 2 + α * β + β ^ 2 := by
      nlinarith only [sq_nonneg (α + β)]
    have hab_hi : α ^ 2 + α * β + β ^ 2 ≤ (3 / 2 : ℝ) * (α ^ 2 + β ^ 2) := by
      nlinarith only [sq_nonneg (α - β)]
    have hq_quad : x0 ^ 2 * M 0 0 + 2 * x0 * y0 * M 0 1 + y0 ^ 2 * M 1 1 =
        (stereoQ z ^ 2)⁻¹ * (spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2)) := by
      have hv_re : v.re = x0 := rfl
      have hv_im : v.im = y0 := rfl
      rw [hv_re, hv_im] at hH_eq
      simp only [M, Matrix.smul_apply, smul_eq_mul]
      linear_combination (stereoQ z ^ 2)⁻¹ * hH_eq
    have hξ_half : (1 / 2 : ℝ) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) ≤ ‖ξ‖ ^ 2 := by
      have hfac : (1 / 2 : ℝ) ≤ 1 - C_cov ^ 2 * h N ^ 2 := by
        nlinarith only [hcov_small, mul_nonneg hC_cov.le hh_pos.le]
      have : (1 / 2 : ℝ) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) ≤
          (1 - C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      exact this.trans hξ_lo
    have hξ_two : ‖ξ‖ ^ 2 ≤ 2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
      have hfac : 1 + 4 * C_cov ^ 2 * h N ^ 2 ≤ 2 := by
        nlinarith only [hcov_small, mul_nonneg hC_cov.le hh_pos.le]
      have : (1 + 4 * C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) ≤
          2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      exact hξ_hi.trans this
    rw [hq_quad]
    constructor
    · -- Lower bound `c_ell * (x0² + y0²)`.
      have h1 : (1 / 2 : ℝ) * ((379 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) ≤
          spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2) := by
        have ha2 : ((379 / 100) * h N) ^ 2 ≤ spacing N ^ 2 :=
          pow_le_pow_left₀ (by positivity) ha_lo 2
        calc (1 / 2 : ℝ) * ((379 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2)
            = ((379 / 100) * h N) ^ 2 * ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2)) := by ring
          _ ≤ spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2) :=
              mul_le_mul ha2 hab_lo (by positivity) (sq_nonneg _)
      have h2 : c_ell * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) ≤
          (1 / 2 : ℝ) * ((379 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) := by
        have hstep := mul_le_mul_of_nonneg_left (hξ_half.trans hξ_up_ab)
          (show (0 : ℝ) ≤ (379 / 100) ^ 2 / (16 * C_cov ^ 2) by positivity)
        have hLHS : (379 / 100) ^ 2 / (16 * C_cov ^ 2) *
            ((1 / 2 : ℝ) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))) =
            c_ell * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by simp only [c_ell]; ring
        have hRHS : (379 / 100) ^ 2 / (16 * C_cov ^ 2) *
            (8 * C_cov ^ 2 * h N ^ 2 * (α ^ 2 + β ^ 2)) =
            (1 / 2 : ℝ) * ((379 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) := by
          field_simp [hC_cov.ne']; ring
        linarith only [hstep, hLHS, hRHS]
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr (sq_nonneg (stereoQ z)))
      have hcancel : (stereoQ z ^ 2)⁻¹ * (c_ell * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))) =
          c_ell * (x0 ^ 2 + y0 ^ 2) := by field_simp [hq_pos.ne']
      linarith only [h3, hcancel]
    · -- Upper bound `C_ell * (x0² + y0²)`.
      have h1 : spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2) ≤
          (3 / 2 : ℝ) * ((383 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) := by
        have ha2 : spacing N ^ 2 ≤ ((383 / 100) * h N) ^ 2 :=
          pow_le_pow_left₀ ha_pos.le ha_hi 2
        calc spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2)
            ≤ ((383 / 100) * h N) ^ 2 * ((3 / 2 : ℝ) * (α ^ 2 + β ^ 2)) :=
              mul_le_mul ha2 hab_hi (by nlinarith only [hab_lo, sq_nonneg α, sq_nonneg β]) (by positivity)
          _ = (3 / 2 : ℝ) * ((383 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) := by ring
      let K_up : ℝ := 24 * (383 / 100) ^ 2 * C_cov ^ 2 / (c_sep ^ 3 / (2 * C_cov)) ^ 2
      have h2 : (3 / 2 : ℝ) * ((383 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) ≤
          K_up * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
        have hstep := mul_le_mul_of_nonneg_left
          (hξ_lo_ab.trans (mul_le_mul_of_nonneg_left hξ_two (by positivity)))
          (show (0 : ℝ) ≤ (3 / 2 : ℝ) * (383 / 100) ^ 2 / ((c_sep ^ 3 / (2 * C_cov)) ^ 2 * h N ^ 2) by positivity)
        have hLHS : (3 / 2 : ℝ) * (383 / 100) ^ 2 / ((c_sep ^ 3 / (2 * C_cov)) ^ 2 * h N ^ 2) *
            (((c_sep ^ 3 / (2 * C_cov)) * h N ^ 2) ^ 2 * (α ^ 2 + β ^ 2)) =
            (3 / 2 : ℝ) * ((383 / 100) * h N) ^ 2 * (α ^ 2 + β ^ 2) := by
          field_simp [hc_sep.ne', hC_cov.ne', hh_pos.ne']
        have hRHS : (3 / 2 : ℝ) * (383 / 100) ^ 2 / ((c_sep ^ 3 / (2 * C_cov)) ^ 2 * h N ^ 2) *
            (8 * C_cov ^ 2 * h N ^ 2 * (2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)))) =
            K_up * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
          simp only [K_up]; field_simp [hc_sep.ne', hC_cov.ne', hh_pos.ne']; ring
        linarith only [hstep, hLHS, hRHS]
      have hK_le : K_up ≤ C_ell := le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_left
        ((h1.trans h2).trans (mul_le_mul_of_nonneg_right hK_le (by positivity)))
        (inv_nonneg.mpr (sq_nonneg (stereoQ z)))
      have hcancel : (stereoQ z ^ 2)⁻¹ * (C_ell * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))) =
          C_ell * (x0 ^ 2 + y0 ^ 2) := by field_simp [hq_pos.ne']
      linarith only [h3, hcancel]
  obtain ⟨hM_det_lo, hM_det_hi, hM_mu⟩ := metric_ellipticity_bounds hMsym hc_ell_pos hc_le_C hM_ell
  have hdet_scale : Matrix.det M = (stereoQ z ^ 2)⁻¹ ^ 2 * Matrix.det H := by
    simp only [M, Matrix.det_smul, Fintype.card_fin]
  have hdet_lo : c_ell ^ 2 * stereoQ z ^ 4 ≤ Matrix.det H := by
    have h1 := mul_le_mul_of_nonneg_right hM_det_lo (show (0 : ℝ) ≤ stereoQ z ^ 4 by positivity)
    rw [hdet_scale] at h1
    have h2 : (stereoQ z ^ 2)⁻¹ ^ 2 * Matrix.det H * stereoQ z ^ 4 = Matrix.det H := by
      field_simp [hq_pos.ne']
    linarith only [h1, h2]
  have hdet_hi : Matrix.det H ≤ C_ell ^ 2 * stereoQ z ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_right hM_det_hi (show (0 : ℝ) ≤ stereoQ z ^ 4 by positivity)
    rw [hdet_scale] at h1
    have h2 : (stereoQ z ^ 2)⁻¹ ^ 2 * Matrix.det H * stereoQ z ^ 4 = Matrix.det H := by
      field_simp [hq_pos.ne']
    linarith only [h1, h2]
  have hmu_eq : beltramiOfMetric H = beltramiOfMetric M := by
    have hinv : H = (stereoQ z ^ 2) • M := by
      simp only [M, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hq_pos).ne', one_smul]
    rw [hinv, beltramiOfMetric_smul (sq_pos_of_pos hq_pos)]
  refine ⟨hpn_ne, hdist_pv0, hdet_lo, hdet_hi, hmu_eq.symm ▸ hM_mu, ?_⟩
  -- Good-triangle quantitative bound.
  intro E hE_nn hE_le hs10 hs20 hs21
  have hsq_err : ∀ d : ℝ, 0 ≤ d → |d - spacing N| ≤ E * spacing N →
      |d ^ 2 - spacing N ^ 2| ≤ 3 * E * spacing N ^ 2 := fun d hd h => by
    rw [abs_le] at h ⊢
    have hE2 : E ^ 2 ≤ E := by nlinarith only [hE_nn, hE_le]
    have hfac : d ^ 2 - spacing N ^ 2 = (d - spacing N) * (d + spacing N) := by ring
    have hd_hi : d + spacing N ≤ (2 + E) * spacing N := by linarith only [h.2]
    have hd_lo : 0 ≤ d + spacing N := by linarith only [hd, ha_pos]
    constructor
    · have : -(E * spacing N) * ((2 + E) * spacing N) ≤ (d - spacing N) * (d + spacing N) := by
        nlinarith only [h.1, h.2, hd_hi, hd_lo, ha_pos, hE_nn]
      nlinarith only [this, hfac, hE2, sq_nonneg (spacing N)]
    · have : (d - spacing N) * (d + spacing N) ≤ (E * spacing N) * ((2 + E) * spacing N) := by
        nlinarith only [h.1, h.2, hd_hi, hd_lo, ha_pos, hE_nn]
      nlinarith only [this, hfac, hE2, sq_nonneg (spacing N)]
  have hA_err : |‖v₁ - v₀‖ ^ 2 - spacing N ^ 2| ≤ 3 * E * spacing N ^ 2 := by
    rw [← dist_eq_norm]; exact hsq_err _ dist_nonneg hs10
  have hC_err : |‖v₂ - v₀‖ ^ 2 - spacing N ^ 2| ≤ 3 * E * spacing N ^ 2 := by
    rw [← dist_eq_norm]; exact hsq_err _ dist_nonneg hs20
  have hD_err : |‖v₂ - v₁‖ ^ 2 - spacing N ^ 2| ≤ 3 * E * spacing N ^ 2 := by
    rw [← dist_eq_norm]; exact hsq_err _ dist_nonneg hs21
  have h2B_err : |2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2| ≤ 9 * E * spacing N ^ 2 := by
    have hlaw_gen : ∀ a b : Point, 2 * inner ℝ a b = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖b - a‖ ^ 2 := by
      intro a b
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm a b]
      ring
    have hsub : (v₂ - v₀) - (v₁ - v₀) = v₂ - v₁ := by abel
    have hlaw : 2 * inner ℝ (v₁ - v₀) (v₂ - v₀) =
        ‖v₁ - v₀‖ ^ 2 + ‖v₂ - v₀‖ ^ 2 - ‖v₂ - v₁‖ ^ 2 := by
      rw [hlaw_gen (v₁ - v₀) (v₂ - v₀), hsub]
    rw [hlaw]
    rw [abs_le] at hA_err hC_err hD_err ⊢
    constructor <;> linarith
  let δ : ℝ := 20 * E + 5 * C_cov ^ 2 * h N ^ 2
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    simp only [δ]; nlinarith only [hE_nn, hE_le, hcov_small, mul_nonneg hC_cov.le hh_pos.le]
  have hM_near : ∀ x0 y0 : ℝ,
      |(x0 ^ 2 * M 0 0 + 2 * x0 * y0 * M 0 1 + y0 ^ 2 * M 1 1) - (x0 ^ 2 + y0 ^ 2)| ≤
        δ * (x0 ^ 2 + y0 ^ 2) := by
    intro x0 y0
    let v : ℂ := ⟨x0, y0⟩
    obtain ⟨hξ_eq, hξ_lo, hξ_hi, hH_eq⟩ := hξ_bounds v
    set dp := stereoDerivCLM fr z v
    set ξ := (D / inner ℝ p n) • (dp - (inner ℝ dp n / inner ℝ p n) • p)
    set α := inner ℝ ξ (cross3 v₂ v₀) / D
    set β := inner ℝ ξ (cross3 v₀ v₁) / D
    have hξ_quad : ‖ξ‖ ^ 2 = α ^ 2 * ‖v₁ - v₀‖ ^ 2 +
        2 * α * β * inner ℝ (v₁ - v₀) (v₂ - v₀) + β ^ 2 * ‖v₂ - v₀‖ ^ 2 := by
      rw [hξ_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm (v₂ - v₀) (v₁ - v₀)]
      ring
    set Q := spacing N ^ 2 * (α ^ 2 + α * β + β ^ 2)
    have hQ_nn : 0 ≤ Q := by
      have : 0 ≤ α ^ 2 + α * β + β ^ 2 := by nlinarith only [sq_nonneg (α + β / 2), sq_nonneg β]
      exact mul_nonneg (sq_nonneg _) this
    have hdiff_Qξ : |‖ξ‖ ^ 2 - Q| ≤ 15 * E * Q := by
      have h1 : ‖ξ‖ ^ 2 - Q = α ^ 2 * (‖v₁ - v₀‖ ^ 2 - spacing N ^ 2) +
          α * β * (2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2) +
          β ^ 2 * (‖v₂ - v₀‖ ^ 2 - spacing N ^ 2) := by rw [hξ_quad]; simp only [Q]; ring
      have hab_bound : |α * β| ≤ (α ^ 2 + β ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (α + β), sq_nonneg (α - β)]
      rw [abs_le] at hA_err hC_err h2B_err hab_bound
      have hmid_lo : -(9 * E * spacing N ^ 2) * ((α ^ 2 + β ^ 2) / 2) ≤
          α * β * (2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2) := by
        have h2 : |α * β * (2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2)| ≤
            ((α ^ 2 + β ^ 2) / 2) * (9 * E * spacing N ^ 2) := by
          rw [abs_mul]
          exact mul_le_mul (abs_le.mpr hab_bound) (abs_le.mpr h2B_err) (abs_nonneg _) (by positivity)
        linarith only [(abs_le.mp h2).1]
      have hmid_hi : α * β * (2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2) ≤
          (9 * E * spacing N ^ 2) * ((α ^ 2 + β ^ 2) / 2) := by
        have h2 : |α * β * (2 * inner ℝ (v₁ - v₀) (v₂ - v₀) - spacing N ^ 2)| ≤
            ((α ^ 2 + β ^ 2) / 2) * (9 * E * spacing N ^ 2) := by
          rw [abs_mul]
          exact mul_le_mul (abs_le.mpr hab_bound) (abs_le.mpr h2B_err) (abs_nonneg _) (by positivity)
        linarith only [(abs_le.mp h2).2]
      have hQ_ge : (1 / 2 : ℝ) * spacing N ^ 2 * (α ^ 2 + β ^ 2) ≤ Q := by
        simp only [Q]; nlinarith only [sq_nonneg (α + β), sq_nonneg (spacing N)]
      rw [h1, abs_le]
      constructor <;> nlinarith only [hA_err.1, hA_err.2, hC_err.1, hC_err.2, hmid_lo, hmid_hi,
        hQ_ge, sq_nonneg α, sq_nonneg β, hE_nn, sq_nonneg (spacing N)]
    have hQ_vs_ξ : |Q - ‖ξ‖ ^ 2| ≤ 16 * E * ‖ξ‖ ^ 2 := by
      rw [abs_sub_comm]
      rw [abs_le] at hdiff_Qξ ⊢
      constructor <;> nlinarith only [hdiff_Qξ.1, hdiff_Qξ.2, hE_nn, hE_le, hQ_nn]
    have hQ_vs_dp : |Q - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)| ≤
        δ * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
      have hξ_vs_dp : |‖ξ‖ ^ 2 - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)| ≤
          4 * C_cov ^ 2 * h N ^ 2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
        rw [abs_le]; constructor <;> nlinarith only [hξ_lo, hξ_hi, sq_nonneg (C_cov * h N),
          sq_nonneg (stereoQ z), sq_nonneg x0, sq_nonneg y0]
      have htri : |Q - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)| ≤
          |Q - ‖ξ‖ ^ 2| + |‖ξ‖ ^ 2 - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)| := by
        have := abs_add_le (Q - ‖ξ‖ ^ 2) (‖ξ‖ ^ 2 - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))
        simpa using this
      have hfac : 1 + 4 * C_cov ^ 2 * h N ^ 2 ≤ 5 / 4 := by
        nlinarith only [hcov_small, mul_nonneg hC_cov.le hh_pos.le]
      have hξ_54 : ‖ξ‖ ^ 2 ≤ (5 / 4 : ℝ) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
        have hv_re : v.re = x0 := rfl
        have hv_im : v.im = y0 := rfl
        rw [hv_re, hv_im] at hξ_hi
        exact hξ_hi.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
      have h16 : 16 * E * ‖ξ‖ ^ 2 ≤ 20 * E * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hξ_54 (show (0 : ℝ) ≤ 16 * E by positivity)
        linarith only [h1, show 16 * E * ((5 / 4 : ℝ) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))) =
          20 * E * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) by ring]
      simp only [δ]
      have h4_le_5 : 4 * C_cov ^ 2 * h N ^ 2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) ≤
          5 * C_cov ^ 2 * h N ^ 2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (C_cov * h N)]) (by positivity)
      linarith only [htri, hQ_vs_ξ, h16, hξ_vs_dp, h4_le_5,
        show (20 * E + 5 * C_cov ^ 2 * h N ^ 2) * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) =
          20 * E * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) +
          5 * C_cov ^ 2 * h N ^ 2 * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) by ring]
    have hM_eq : x0 ^ 2 * M 0 0 + 2 * x0 * y0 * M 0 1 + y0 ^ 2 * M 1 1 =
        (stereoQ z ^ 2)⁻¹ * Q := by
      have hv_re : v.re = x0 := rfl
      have hv_im : v.im = y0 := rfl
      rw [hv_re, hv_im] at hH_eq
      simp only [M, Matrix.smul_apply, smul_eq_mul, Q]
      linear_combination (stereoQ z ^ 2)⁻¹ * hH_eq
    rw [hM_eq]
    have hsub : (stereoQ z ^ 2)⁻¹ * Q - (x0 ^ 2 + y0 ^ 2) =
        (stereoQ z ^ 2)⁻¹ * (Q - stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2)) := by
      field_simp [hq_pos.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hq_pos))]
    have h1 := mul_le_mul_of_nonneg_left hQ_vs_dp (inv_nonneg.mpr (sq_nonneg (stereoQ z)))
    have h2 : (stereoQ z ^ 2)⁻¹ * (δ * (stereoQ z ^ 2 * (x0 ^ 2 + y0 ^ 2))) =
        δ * (x0 ^ 2 + y0 ^ 2) := by field_simp [hq_pos.ne']
    linarith only [h1, h2]
  have hM00 : |M 0 0 - 1| ≤ δ := by simpa using hM_near 1 0
  have hM11 : |M 1 1 - 1| ≤ δ := by simpa using hM_near 0 1
  have hM01 : |M 0 1| ≤ δ := by
    have hp := hM_near 1 1
    have hm := hM_near 1 (-1)
    rw [abs_le] at hp hm ⊢
    constructor <;> linarith
  obtain ⟨hmu_near, hlog_near⟩ := metric_near_id_bounds hMsym hδ_nn hδ_le hM00 hM11 hM01
  have hlog_eq : Real.log (Real.sqrt (Matrix.det M)) =
      Real.log (Real.sqrt (Matrix.det H)) - 2 * Real.log (stereoQ z) := by
    have hdetH_pos : 0 < Matrix.det H := lt_of_lt_of_le (by positivity) hdet_lo
    rw [hdet_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg _)),
      Real.log_mul (inv_ne_zero (sq_pos_of_pos hq_pos).ne') (Real.sqrt_pos.mpr hdetH_pos).ne',
      Real.log_inv, Real.log_pow]
    ring
  rw [hlog_eq] at hlog_near
  exact ⟨hmu_eq.symm ▸ hmu_near, hlog_near⟩

/-! ### 3. Main Section 2 Theorem: Measurability, Uniform Ellipticity, and `L²` Bounds -/

/-- Chosen covering triangle at `z : ℂ` matching the `Classical.choose` in `equilateralMetric`. -/
private def chosenTri {N : ℕ} (x : Config N) (τ : HullTriangulation x) (fr : OrthoFrame)
    (z : ℂ) : Finset (Fin N) :=
  if hcov : ∃ T ∈ τ.triangles, inProjectedTriangle x fr T z then
    Classical.choose hcov
  else ∅

/-- Uniform ellipticity and `O(h)` squared-metric-error bounds for the pullback equilateral
metric `H` and its Beltrami coefficient `μ` on any stereographic disk `B(0, R)` (`R < 1/2`). -/
theorem equilateral_metric_L2_bound {T : ℝ} (hOx : OxfordInputs T) (hP : PoissonBallInput)
    (fr : OrthoFrame) (R : ℝ) (hR : 0 < R) (hR1 : R < 1 / 2) :
    ∃ (k_ell C_met M_det : ℝ), 0 < k_ell ∧ k_ell < 1 ∧ 0 < C_met ∧ 0 < M_det ∧
      ∀ᶠ N in atTop, ∀ (x : Ground N) (τ : HullTriangulation x.val),
        (0 : Point) ∈ interior (convexHull ℝ (Set.range x.val)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) R, ∃ T ∈ τ.triangles, inProjectedTriangle x.val fr T z) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) R, 0 < Matrix.det (equilateralMetric x.val τ fr z)) ∧
        (∀ z : ℂ, ‖meshBeltrami x.val τ fr R z‖ ≤ k_ell) ∧
        Measurable (meshBeltrami x.val τ fr R) ∧
        (∫ z in Metric.ball (0 : ℂ) R, ‖meshBeltrami x.val τ fr R z‖ ^ 2 ≤ C_met * h N) ∧
        (∫ z in Metric.ball (0 : ℂ) R,
          (Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
            2 * Real.log (stereoQ z)) ^ 2 ≤ C_met * h N) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) R,
          |Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
            2 * Real.log (stereoQ z)| ≤ M_det) ∧
        Measurable (fun z : ℂ =>
          if z ∈ Metric.ball (0 : ℂ) R then
            Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
              2 * Real.log (stereoQ z)
          else 0) := by
  obtain ⟨c_sep, C_cov, D_max, hc_sep, hC_cov, hgeom⟩ := hull_geometry_bounds hP
  obtain ⟨C₀, hC₀, hbud⟩ := oxford_strain_budget hOx
  let B : ℝ := 2 * C_cov + 20
  have hB1 : 1 ≤ B := by simp only [B]; linarith
  have heps_pos : 0 < epsGood := by unfold epsGood; norm_num
  have heps_cap : epsGood ≤ cap := by unfold epsGood cap; norm_num
  obtain ⟨C_bad, hC_bad, hbad⟩ := bad_vertex_count hOx hP B epsGood hB1 heps_pos heps_cap
  -- Universal ellipticity and log-determinant constants.
  let c_ell : ℝ := (379 / 100) ^ 2 / (32 * C_cov ^ 2)
  let C_ell : ℝ := max (24 * (383 / 100) ^ 2 * C_cov ^ 2 / (c_sep ^ 3 / (2 * C_cov)) ^ 2) (2 * c_ell)
  have hc_ell_pos : 0 < c_ell := by positivity
  have hc_lt_C : c_ell < C_ell := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC_ell_pos : 0 < C_ell := hc_ell_pos.trans hc_lt_C
  let k_ell : ℝ := Real.sqrt (1 - c_ell / C_ell)
  have hk_pos : 0 < k_ell := Real.sqrt_pos.mpr (by
    rw [sub_pos, div_lt_one hC_ell_pos]; exact hc_lt_C)
  have hk_lt1 : k_ell < 1 := by
    have h1 : 1 - c_ell / C_ell < 1 := by
      have : 0 < c_ell / C_ell := div_pos hc_ell_pos hC_ell_pos
      linarith
    have h2 : Real.sqrt (1 - c_ell / C_ell) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by rw [sub_nonneg, div_le_one hC_ell_pos]; exact hc_lt_C.le) h1
    simpa using h2
  let M_det : ℝ := max (max |Real.log c_ell| |Real.log C_ell|) 1
  have hM_det_pos : 0 < M_det := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Universal `L²` constant `C_met`.
  let K_tri : ℝ := (2 : ℝ) ^ (D_max + 1)
  let C_vol : ℝ := Real.pi * (4 * C_cov) ^ 2
  let C_bad_area : ℝ := K_tri * C_bad * C_vol
  let C_good_strain : ℝ := 21600 * C_vol * K_tri * C₀
  let C_good_h4 : ℝ := 900 * C_cov ^ 4 * (Real.pi * R ^ 2)
  let C_met : ℝ := C_good_h4 + C_good_strain + M_det ^ 2 * C_bad_area + 1
  have hC_met_pos : 0 < C_met := by positivity
  refine ⟨k_ell, C_met, M_det, hk_pos, hk_lt1, hC_met_pos, hM_det_pos, ?_⟩
  filter_upwards [hgeom, hbud, hbad, eventually_gt_atTop 0,
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4000 by norm_num)),
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (100 * C_cov) by positivity)),
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with N hgeomN hbudN hbadN hN_pos hh_a hh_cov hh_lt1
  intro x τ
  have hh_pos : 0 < h N := h_pos hN_pos
  have ha_small : spacing N ≤ (1 : ℝ) / 1000 := by
    have := (spacing_bounds hN_pos).2; linarith
  have hcov_small : C_cov * h N ≤ (1 : ℝ) / 100 := by
    have h1 := mul_lt_mul_of_pos_left hh_cov hC_cov
    have h2 : C_cov * (1 / (100 * C_cov)) = (1 : ℝ) / 100 := by field_simp [hC_cov.ne']
    linarith
  obtain ⟨h0_int, hsep, hcov, hface, hdeg⟩ := hgeomN x
  -- 1. Radial projection covering on `B(0, R)` (in fact on all of `ℂ`).
  have hball_cov : ∀ z : ℂ, ∃ T ∈ τ.triangles, inProjectedTriangle x.val fr T z := fun z =>
    exists_projected_triangle x.property.1 h0_int τ (Witnesses.stereoMap_norm fr z)
  -- Per-triangle bounds for every `T ∈ τ.triangles`.
  have hT_info := fun T (hT : T ∈ τ.triangles) =>
    triangle_pointwise_bounds hN_pos x.property.1 hT hc_sep hC_cov hsep hcov hface hcov_small fr
  -- 2. Measurability of each `{z | inProjectedTriangle x.val fr T z}` and strata partition `S_T`.
  have hproj_meas : ∀ T ∈ τ.triangles, MeasurableSet {z : ℂ | inProjectedTriangle x.val fr T z} := by
    intro T hT
    have hD_ne := (hT_info T hT).1
    set tr := orderedTriple T (τ.card_three T hT)
    set v₀ := x.val tr.1
    set v₁ := x.val tr.2.1
    set v₂ := x.val tr.2.2
    set D := det3 v₀ v₁ v₂
    have hiff : {z : ℂ | inProjectedTriangle x.val fr T z} =
        {z : ℂ | 0 < D * inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀))} ∩
        {z : ℂ | 0 ≤ D * det3 (stereoMap fr z) v₁ v₂} ∩
        {z : ℂ | 0 ≤ D * det3 v₀ (stereoMap fr z) v₂} ∩
        {z : ℂ | 0 ≤ D * det3 v₀ v₁ (stereoMap fr z)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hdet_iff := inProjectedTriangle_iff_det3 (fr := fr) (τ.card_three T hT) hD_ne z
      dsimp only at hdet_iff
      change inProjectedTriangle x.val fr T z ↔ _ at hdet_iff ⊢
      rw [hdet_iff]
      tauto
    rw [hiff]
    have hcont_in : ∀ w : Point, Continuous (fun z : ℂ => inner ℝ (stereoMap fr z) w) := fun w =>
      (continuous_stereoMap fr).inner continuous_const
    have hm1 : MeasurableSet {z : ℂ | 0 < D * inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀))} :=
      (isOpen_lt continuous_const (continuous_const.mul (hcont_in _))).measurableSet
    have hm2 : MeasurableSet {z : ℂ | 0 ≤ D * det3 (stereoMap fr z) v₁ v₂} :=
      (isClosed_le continuous_const (continuous_const.mul (hcont_in (cross3 v₁ v₂)))).measurableSet
    have hm3 : MeasurableSet {z : ℂ | 0 ≤ D * det3 v₀ (stereoMap fr z) v₂} := by
      have hfun : (fun z : ℂ => det3 v₀ (stereoMap fr z) v₂) =
          fun z => inner ℝ (stereoMap fr z) (cross3 v₂ v₀) := by
        ext z; exact det3_cyclic1 _ _ _
      exact (isClosed_le continuous_const (continuous_const.mul
        (by rw [hfun]; exact hcont_in _))).measurableSet
    have hm4 : MeasurableSet {z : ℂ | 0 ≤ D * det3 v₀ v₁ (stereoMap fr z)} := by
      have hfun : (fun z : ℂ => det3 v₀ v₁ (stereoMap fr z)) =
          fun z => inner ℝ (stereoMap fr z) (cross3 v₀ v₁) := by
        ext z; exact det3_cyclic2 _ _ _
      exact (isClosed_le continuous_const (continuous_const.mul
        (by rw [hfun]; exact hcont_in _))).measurableSet
    exact ((hm1.inter hm2).inter hm3).inter hm4
  -- Partition `B(0, R)` into measurable strata `S_T = {z ∈ B(0, R) | chosenTri z = T}`.
  let Stratum (A : Finset (Finset (Fin N))) : Set ℂ :=
    (⋂ T ∈ A, {z : ℂ | inProjectedTriangle x.val fr T z}) ∩
    (⋂ T ∈ τ.triangles \ A, {z : ℂ | ¬ inProjectedTriangle x.val fr T z})
  have hStratum_meas : ∀ A ∈ τ.triangles.powerset, MeasurableSet (Stratum A) := by
    intro A hA
    have hAsub : A ⊆ τ.triangles := Finset.mem_powerset.mp hA
    exact (MeasurableSet.biInter A.countable_toSet fun T hT => hproj_meas T (hAsub hT)).inter
      (MeasurableSet.biInter (τ.triangles \ A).countable_toSet fun T hT =>
        (hproj_meas T (Finset.mem_sdiff.mp hT).1).compl)
  have hchosen_const_on_stratum : ∀ (A : Finset (Finset (Fin N))), A ⊆ τ.triangles →
      ∀ z₁ ∈ Stratum A, ∀ z₂ ∈ Stratum A, chosenTri x.val τ fr z₁ = chosenTri x.val τ fr z₂ := by
    intro A hAsub z₁ hz₁ z₂ hz₂
    have hpred_eq : (fun T => T ∈ τ.triangles ∧ inProjectedTriangle x.val fr T z₁) =
        (fun T => T ∈ τ.triangles ∧ inProjectedTriangle x.val fr T z₂) := by
      funext T
      apply propext
      constructor
      · rintro ⟨hT, hin⟩
        refine ⟨hT, ?_⟩
        by_cases hTA : T ∈ A
        · exact Set.mem_iInter₂.mp hz₂.1 T hTA
        · exact absurd hin (Set.mem_iInter₂.mp hz₂.2 T (Finset.mem_sdiff.mpr ⟨hT, hTA⟩) |>
            fun _ => Set.mem_iInter₂.mp hz₁.2 T (Finset.mem_sdiff.mpr ⟨hT, hTA⟩))
      · rintro ⟨hT, hin⟩
        refine ⟨hT, ?_⟩
        by_cases hTA : T ∈ A
        · exact Set.mem_iInter₂.mp hz₁.1 T hTA
        · exact absurd hin (Set.mem_iInter₂.mp hz₂.2 T (Finset.mem_sdiff.mpr ⟨hT, hTA⟩))
    unfold chosenTri
    rw [dite_eq_left (hball_cov z₁), dite_eq_left (hball_cov z₂)]
    have h1 := hball_cov z₁
    have h2 := hball_cov z₂
    congr 1
  let S (T : Finset (Fin N)) : Set ℂ :=
    Metric.ball (0 : ℂ) R ∩ {z : ℂ | chosenTri x.val τ fr z = T}
  have hS_meas : ∀ T ∈ τ.triangles, MeasurableSet (S T) := by
    intro T hT
    let goodA : Finset (Finset (Finset (Fin N))) :=
      τ.triangles.powerset.filter fun A => ∃ z ∈ Stratum A, chosenTri x.val τ fr z = T
    have hSeq : S T = Metric.ball (0 : ℂ) R ∩ ⋃ A ∈ goodA, Stratum A := by
      ext z
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hzB, hch⟩
        refine ⟨hzB, τ.triangles.filter fun T' => inProjectedTriangle x.val fr T' z, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            z, ?_, hch⟩
          refine ⟨Set.mem_iInter₂.mpr fun T' hT' => (Finset.mem_filter.mp hT').2,
            Set.mem_iInter₂.mpr fun T' hT' => ?_⟩
          have hs := Finset.mem_sdiff.mp hT'
          intro hin
          exact hs.2 (Finset.mem_filter.mpr ⟨hs.1, hin⟩)
        · refine ⟨Set.mem_iInter₂.mpr fun T' hT' => (Finset.mem_filter.mp hT').2,
            Set.mem_iInter₂.mpr fun T' hT' => ?_⟩
          have hs := Finset.mem_sdiff.mp hT'
          intro hin
          exact hs.2 (Finset.mem_filter.mpr ⟨hs.1, hin⟩)
      · rintro ⟨hzB, A, hA, hzA⟩
        obtain ⟨hApow, z₀, hz₀A, hch₀⟩ := Finset.mem_filter.mp hA
        exact ⟨hzB, (hchosen_const_on_stratum A (Finset.mem_powerset.mp hApow) z hzA z₀ hz₀A).trans hch₀⟩
    rw [hSeq]
    exact Metric.isOpen_ball.measurableSet.inter
      (MeasurableSet.biUnion goodA.countable_toSet fun A hA =>
        hStratum_meas A (Finset.mem_filter.mp hA).1)
  have hS_union : (⋃ T ∈ τ.triangles, S T) = Metric.ball (0 : ℂ) R := by
    ext z
    simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hzB, _⟩; exact hzB
    · intro hzB
      have hcovz := hball_cov z
      refine ⟨chosenTri x.val τ fr z, ?_, hzB, rfl⟩
      unfold chosenTri
      rw [dite_eq_left hcovz]
      exact (Classical.choose_spec hcovz).1
  have hS_disj : Set.PairwiseDisjoint (τ.triangles : Set (Finset (Fin N))) S := by
    intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  -- Key relation: on `S T`, `equilateralMetric x.val τ fr z = equilateralMetricOn ... = metricExplicit ...`.
  have hmetric_on_S : ∀ T (hT : T ∈ τ.triangles), ∀ z ∈ S T,
      inProjectedTriangle x.val fr T z ∧
      equilateralMetric x.val τ fr z =
        equilateralMetricOn fr (spacing N)
          (x.val (orderedTriple T (τ.card_three T hT)).1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.2) z ∧
      equilateralMetric x.val τ fr z =
        metricExplicit fr (spacing N)
          (x.val (orderedTriple T (τ.card_three T hT)).1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.2) z := by
    intro T hT z hz
    have hcovz := hball_cov z
    have hch : Classical.choose hcovz = T := by
      have h1 := hz.2
      change chosenTri x.val τ fr z = T at h1
      unfold chosenTri at h1
      rwa [dite_eq_left hcovz] at h1
    have hinT : inProjectedTriangle x.val fr T z := hch ▸ (Classical.choose_spec hcovz).2
    have heq_on : equilateralMetric x.val τ fr z =
        equilateralMetricOn fr (spacing N)
          (x.val (orderedTriple T (τ.card_three T hT)).1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.2) z := by
      unfold equilateralMetric
      rw [dite_eq_left hcovz]
      subst hch
      rfl
    have hD_ne := (hT_info T hT).1
    have hpn_ne := ((hT_info T hT).2 z hinT).1
    exact ⟨hinT, heq_on, heq_on.trans (equilateralMetricOn_eq_explicit fr (spacing N) _ _ _ z hD_ne hpn_ne)⟩
  -- 3. Pointwise bounds on `B(0, R)`.
  have hdet_pos_ball : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < Matrix.det (equilateralMetric x.val τ fr z) := by
    intro z hz
    have hz' : z ∈ ⋃ T ∈ τ.triangles, S T := hS_union.symm ▸ hz
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨T, hT, hzS⟩ := hz'
    obtain ⟨hinT, heq, _⟩ := hmetric_on_S T hT z hzS
    have hlo := ((hT_info T hT).2 z hinT).2.2.1
    rw [heq]
    exact lt_of_lt_of_le (by have := Witnesses.stereoQ_pos z; positivity) hlo
  have hmu_le_k : ∀ z : ℂ, ‖meshBeltrami x.val τ fr R z‖ ≤ k_ell := by
    intro z
    unfold meshBeltrami
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · rw [ite_eq_left hz]
      have hz' : z ∈ ⋃ T ∈ τ.triangles, S T := hS_union.symm ▸ hz
      simp only [Set.mem_iUnion] at hz'
      obtain ⟨T, hT, hzS⟩ := hz'
      obtain ⟨hinT, heq, _⟩ := hmetric_on_S T hT z hzS
      rw [heq]
      exact ((hT_info T hT).2 z hinT).2.2.2.2.1
    · rw [ite_eq_right hz, norm_zero]; exact hk_pos.le
  have hlog_le_M : ∀ z ∈ Metric.ball (0 : ℂ) R,
      |Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
        2 * Real.log (stereoQ z)| ≤ M_det := by
    intro z hz
    have hz' : z ∈ ⋃ T ∈ τ.triangles, S T := hS_union.symm ▸ hz
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨T, hT, hzS⟩ := hz'
    obtain ⟨hinT, heq, _⟩ := hmetric_on_S T hT z hzS
    have hq_pos := Witnesses.stereoQ_pos z
    set tr := orderedTriple T (τ.card_three T hT)
    set H_T := equilateralMetricOn fr (spacing N) (x.val tr.1) (x.val tr.2.1) (x.val tr.2.2) z
    have hlo : c_ell ^ 2 * stereoQ z ^ 4 ≤ Matrix.det H_T := ((hT_info T hT).2 z hinT).2.2.1
    have hhi : Matrix.det H_T ≤ C_ell ^ 2 * stereoQ z ^ 4 := ((hT_info T hT).2 z hinT).2.2.2.1
    rw [heq]
    change |Real.log (Real.sqrt (Matrix.det H_T)) - 2 * Real.log (stereoQ z)| ≤ M_det
    have hdet_pos : 0 < Matrix.det H_T := lt_of_lt_of_le (by positivity) hlo
    have hsq_lo : c_ell * stereoQ z ^ 2 ≤ Real.sqrt (Matrix.det H_T) := by
      rw [Real.le_sqrt (by positivity) hdet_pos.le]
      have : (c_ell * stereoQ z ^ 2) ^ 2 = c_ell ^ 2 * stereoQ z ^ 4 := by ring
      linarith
    have hsq_hi : Real.sqrt (Matrix.det H_T) ≤ C_ell * stereoQ z ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (C_ell * stereoQ z ^ 2) ^ 2 = C_ell ^ 2 * stereoQ z ^ 4 := by ring
      linarith
    have hlog_lo : Real.log c_ell ≤ Real.log (Real.sqrt (Matrix.det H_T)) - 2 * Real.log (stereoQ z) := by
      have h1 := Real.log_le_log (by positivity) hsq_lo
      rw [Real.log_mul hc_ell_pos.ne' (sq_pos_of_pos hq_pos).ne', Real.log_pow] at h1
      push_cast at h1; linarith
    have hlog_hi : Real.log (Real.sqrt (Matrix.det H_T)) - 2 * Real.log (stereoQ z) ≤ Real.log C_ell := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hdet_pos) hsq_hi
      rw [Real.log_mul hC_ell_pos.ne' (sq_pos_of_pos hq_pos).ne', Real.log_pow] at h1
      push_cast at h1; linarith
    rw [abs_le]
    constructor
    · have : -M_det ≤ -|Real.log c_ell| := neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))
      linarith [neg_abs_le (Real.log c_ell)]
    · have : |Real.log C_ell| ≤ M_det := (le_max_right _ _).trans (le_max_left _ _)
      linarith [le_abs_self (Real.log C_ell)]
  -- 4. Measurability of `meshBeltrami` and the log-det integrand.
  have hpiecewise_meas : ∀ {α : Type} [MeasurableSpace α] [Zero α]
      (f : ℂ → α) (g : Finset (Fin N) → ℂ → α),
      (∀ z, z ∉ Metric.ball (0 : ℂ) R → f z = 0) →
      (∀ T ∈ τ.triangles, Measurable (g T)) →
      (∀ T ∈ τ.triangles, ∀ z ∈ S T, f z = g T z) →
      Measurable f := by
    intro α _ _ f g hf_out hg_meas hfg
    -- Express `f` as a finite piecewise sum/choice over `τ.triangles` using `Finset.induction`.
    have hrec : ∀ (U : Finset (Finset (Fin N))), U ⊆ τ.triangles →
        Measurable (fun z => if ∃ T ∈ U, z ∈ S T then f z else 0) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hsub
        have haT : a ∈ τ.triangles := hsub (Finset.mem_insert_self a s)
        have hsT : s ⊆ τ.triangles := fun T hT => hsub (Finset.mem_insert_of_mem hT)
        have hEq : (fun z => if ∃ T ∈ insert a s, z ∈ S T then f z else 0) =
            fun z => if z ∈ S a then g a z else (if ∃ T ∈ s, z ∈ S T then f z else 0) := by
          ext z
          by_cases hza : z ∈ S a
          · rw [ite_eq_left_iff.mpr fun h => (h ⟨a, Finset.mem_insert_self a s, hza⟩).elim,
              ite_eq_left_iff.mpr fun h => (h hza).elim, hfg a haT z hza]
          · rw [ite_eq_right_iff.mpr fun h => (hza h).elim]
            by_cases hzs : ∃ T ∈ s, z ∈ S T
            · obtain ⟨T, hTs, hzT⟩ := hzs
              rw [ite_eq_left_iff.mpr fun h => (h ⟨T, Finset.mem_insert_of_mem hTs, hzT⟩).elim,
                ite_eq_left_iff.mpr fun h => (h ⟨T, hTs, hzT⟩).elim]
            · rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr fun h => (hzs h).elim]
              rintro ⟨T, hTins, hzT⟩
              rcases Finset.mem_insert.mp hTins with rfl | hTs
              · exact (hza hzT).elim
              · exact (hzs ⟨T, hTs, hzT⟩).elim
        rw [hEq]
        exact Measurable.ite (hS_meas a haT) (hg_meas a haT) (ih hsT)
    have hall := hrec τ.triangles Finset.Subset.rfl
    have heq_f : (fun z => if ∃ T ∈ τ.triangles, z ∈ S T then f z else 0) = f := by
      ext z
      by_cases hz : z ∈ Metric.ball (0 : ℂ) R
      · have hz' : z ∈ ⋃ T ∈ τ.triangles, S T := hS_union.symm ▸ hz
        simp only [Set.mem_iUnion] at hz'
        obtain ⟨T, hT, hzT⟩ := hz'
        exact ite_eq_left_iff.mpr fun h => (h ⟨T, hT, hzT⟩).elim
      · rw [ite_eq_right_iff.mpr, hf_out z hz]
        rintro ⟨T, _, hzB, _⟩; exact (hz hzB).elim
    rwa [heq_f] at hall
  have hmu_meas : Measurable (meshBeltrami x.val τ fr R) := by
    refine hpiecewise_meas (meshBeltrami x.val τ fr R)
      (fun T z => if hT : T ∈ τ.triangles then
        beltramiOfMetric (metricExplicit fr (spacing N)
          (x.val (orderedTriple T (τ.card_three T hT)).1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.2) z) else 0)
      (fun z hz => by unfold meshBeltrami; exact ite_eq_right_iff.mpr fun h => (hz h).elim)
      (fun T hT => by
        simp only [dite_eq_left_of_eq_true (eq_true hT)]
        exact measurable_beltrami_explicit fr (spacing N) _ _ _)
      (fun T hT z hz => by
        simp only [dite_eq_left_of_eq_true (eq_true hT)]
        unfold meshBeltrami
        rw [ite_eq_left_iff.mpr fun h => (h hz.1).elim, (hmetric_on_S T hT z hz).2.2])
  let logErr (z : ℂ) : ℝ :=
    if z ∈ Metric.ball (0 : ℂ) R then
      Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) - 2 * Real.log (stereoQ z)
    else 0
  have hlog_meas : Measurable logErr := by
    have hq_meas : Measurable stereoQ := by
      unfold stereoQ
      exact measurable_const.div (measurable_const.add Complex.continuous_normSq.measurable)
    refine hpiecewise_meas logErr
      (fun T z => if hT : T ∈ τ.triangles then
        Real.log (Real.sqrt (Matrix.det (metricExplicit fr (spacing N)
          (x.val (orderedTriple T (τ.card_three T hT)).1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.1)
          (x.val (orderedTriple T (τ.card_three T hT)).2.2) z))) - 2 * Real.log (stereoQ z) else 0)
      (fun z hz => by simp only [logErr]; exact ite_eq_right_iff.mpr fun h => (hz h).elim)
      (fun T hT => by
        simp only [dite_eq_left_of_eq_true (eq_true hT)]
        exact ((measurable_det_explicit fr (spacing N) _ _ _).sqrt.log).sub
          (hq_meas.log.const_mul 2))
      (fun T hT z hz => by
        simp only [dite_eq_left_of_eq_true (eq_true hT), logErr,
          ite_eq_left_iff.mpr fun h => (h hz.1).elim, (hmetric_on_S T hT z hz).2.2])
  -- 5. Area bound on each `S T`: `volume.real (S T) ≤ C_vol * h N ^ 2`.
  have hS_vol : ∀ T ∈ τ.triangles, volume.real (S T) ≤ C_vol * h N ^ 2 := by
    intro T hT
    by_cases hemp : (S T).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hemp
      have hsub_ball : S T ⊆ Metric.closedBall z₀ (4 * C_cov * h N) := by
        intro z hz
        have hz_norm : ‖z‖ ≤ 1 := by
          have : ‖z‖ < R := by simpa [Metric.mem_ball] using hz.1
          linarith
        have hz0_norm : ‖z₀‖ ≤ 1 := by
          have : ‖z₀‖ < R := by simpa [Metric.mem_ball] using hz₀.1
          linarith
        have h1 := ((hT_info T hT).2 z (hmetric_on_S T hT z hz).1).2.1
        have h2 := ((hT_info T hT).2 z₀ (hmetric_on_S T hT z₀ hz₀).1).2.1
        have htri := dist_triangle (stereoMap fr z)
          (x.val (orderedTriple T (τ.card_three T hT)).1) (stereoMap fr z₀)
        rw [dist_comm (x.val (orderedTriple T (τ.card_three T hT)).1) (stereoMap fr z₀)] at htri
        have hlip := norm_sub_le_dist_stereoMap fr hz_norm hz0_norm
        simpa [Metric.mem_closedBall, dist_eq_norm] using hlip.trans (htri.trans (by linarith))
      have hvol_ball : volume.real (Metric.closedBall z₀ (4 * C_cov * h N)) = C_vol * h N ^ 2 := by
        rw [Measure.real, Complex.volume_closedBall]
        have hr_nn : 0 ≤ 4 * C_cov * h N := by positivity
        have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nn,
          ENNReal.coe_toReal, hpi, C_vol]
        ring
      rw [← hvol_ball]
      exact measureReal_mono hsub_ball (measure_closedBall_lt_top.ne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty]
      positivity
  -- 6. Double-counting bound: each vertex `i` belongs to at most `K_tri = 2^(D_max + 1)` triangles.
  have htri_deg : ∀ i : Fin N, ((τ.triangles.filter fun T => i ∈ T).card : ℝ) ≤ K_tri := by
    intro i
    let nbrs : Finset (Fin N) := insert i (Finset.univ.filter fun j => τ.HasEdge i j)
    have hsub : (τ.triangles.filter fun T => i ∈ T) ⊆ nbrs.powerset := by
      intro T hT
      obtain ⟨hT_mem, hiT⟩ := Finset.mem_filter.mp hT
      rw [Finset.mem_powerset]
      intro j hjT
      by_cases hji : j = i
      · rw [hji]; exact Finset.mem_insert_self i _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, Ne.symm hji, T, hT_mem, hiT, hjT⟩)
    have hcard_nbrs : nbrs.card ≤ D_max + 1 := by
      have h1 : nbrs.card ≤ (Finset.univ.filter fun j => τ.HasEdge i j).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (Finset.univ.filter fun j => τ.HasEdge i j).card ≤ D_max := hdeg τ i
      omega
    have hcard_le : (τ.triangles.filter fun T => i ∈ T).card ≤ 2 ^ (D_max + 1) := by
      calc (τ.triangles.filter fun T => i ∈ T).card
          ≤ nbrs.powerset.card := Finset.card_le_card hsub
        _ = 2 ^ nbrs.card := Finset.card_powerset nbrs
        _ ≤ 2 ^ (D_max + 1) := Nat.pow_le_pow_right (by norm_num) hcard_nbrs
    simp only [K_tri]; exact_mod_cast hcard_le
  -- 7. Unified `L²` bound for any measurable `g : ℂ → ℝ` satisfying `0 ≤ g z ≤ M_det²` on `B(0, R)`
  --    and `g z ≤ (3 * (20 * E + 5 * C_cov² h²))²` on good triangles.
  have hL2_unified : ∀ (g : ℂ → ℝ), Measurable g →
      (∀ z ∈ Metric.ball (0 : ℂ) R, 0 ≤ g z ∧ g z ≤ M_det ^ 2) →
      (∀ T (hT : T ∈ τ.triangles),
        (∀ v ∈ T, ¬ isBadVert x.val B epsGood v) →
        ∀ z ∈ S T,
          let tr := orderedTriple T (τ.card_three T hT)
          let E := radialError x.val tr.1 + radialError x.val tr.2.1 + radialError x.val tr.2.2
          g z ≤ (3 * (20 * E + 5 * C_cov ^ 2 * h N ^ 2)) ^ 2) →
      ∫ z in Metric.ball (0 : ℂ) R, g z ≤ C_met * h N := by
    intro g hg_meas hg_bdd hg_good
    have hg_int_ball : IntegrableOn g (Metric.ball (0 : ℂ) R) volume := by
      refine IntegrableOn.of_bound (measure_ball_lt_top) hg_meas.aestronglyMeasurable (M_det ^ 2) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd z hz).1]
      exact (hg_bdd z hz).2
    have hsplit : ∫ z in Metric.ball (0 : ℂ) R, g z =
        ∑ T ∈ τ.triangles, ∫ z in S T, g z := by
      rw [← hS_union]
      exact integral_biUnion_finset τ.triangles (fun T hT => hS_meas T hT) hS_disj
        (fun T hT => hg_int_ball.mono_set Set.inter_subset_left)
    rw [hsplit]
    let goodTris := τ.triangles.filter fun T => ∀ v ∈ T, ¬ isBadVert x.val B epsGood v
    let badTris := τ.triangles.filter fun T => ¬ (∀ v ∈ T, ¬ isBadVert x.val B epsGood v)
    have hpart : ∑ T ∈ τ.triangles, ∫ z in S T, g z =
        (∑ T ∈ goodTris, ∫ z in S T, g z) + (∑ T ∈ badTris, ∫ z in S T, g z) := by
      rw [← Finset.sum_filter_add_sum_filter_not τ.triangles
        (fun T => ∀ v ∈ T, ¬ isBadVert x.val B epsGood v)]
    rw [hpart]
    -- Good triangles sum.
    have hgood_sum : ∑ T ∈ goodTris, ∫ z in S T, g z ≤
        C_good_h4 * h N ^ 4 + C_good_strain * h N := by
      have hterm : ∀ T ∈ goodTris, ∫ z in S T, g z ≤
          900 * C_cov ^ 4 * h N ^ 4 * volume.real (S T) +
          21600 * C_vol * h N ^ 2 *
            ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 := by
        intro T hTg
        obtain ⟨hT, hall_good⟩ := Finset.mem_filter.mp hTg
        set tr := orderedTriple T (τ.card_three T hT)
        obtain ⟨h0T, h1T, h2T, h01, h02, h12, hTset⟩ := orderedTriple_mem_iff T (τ.card_three T hT)
        set e0 := radialError x.val tr.1
        set e1 := radialError x.val tr.2.1
        set e2 := radialError x.val tr.2.2
        have he0_lt : e0 < epsGood :=
          (good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
            (hall_good tr.1 h0T)).1
        have he1_lt : e1 < epsGood :=
          (good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
            (hall_good tr.2.1 h1T)).1
        have he2_lt : e2 < epsGood :=
          (good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
            (hall_good tr.2.2 h2T)).1
        have hmin0 : min e0 cap = e0 := min_eq_left (he0_lt.le.trans heps_cap)
        have hmin1 : min e1 cap = e1 := min_eq_left (he1_lt.le.trans heps_cap)
        have hmin2 : min e2 cap = e2 := min_eq_left (he2_lt.le.trans heps_cap)
        have hsum_T : ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 = e0 ^ 2 + e1 ^ 2 + e2 ^ 2 := by
          have hTeq : T = {tr.1, tr.2.1, tr.2.2} := by
            ext v; rw [← Finset.mem_coe, hTset]; simp [tr]
          have h12' : tr.2.1 ∉ ({tr.2.2} : Finset (Fin N)) := by simp [tr, h12]
          have h012' : tr.1 ∉ ({tr.2.1, tr.2.2} : Finset (Fin N)) := by simp [tr, h01, h02]
          rw [hTeq, Finset.sum_insert h012', Finset.sum_insert h12', Finset.sum_singleton]
          change (min e0 cap) ^ 2 + ((min e1 cap) ^ 2 + (min e2 cap) ^ 2) = e0 ^ 2 + e1 ^ 2 + e2 ^ 2
          rw [hmin0, hmin1, hmin2]; ring
        have hpt : ∀ z ∈ S T, g z ≤ 900 * C_cov ^ 4 * h N ^ 4 +
            21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
          intro z hz
          have h1 := hg_good T hT hall_good z hz
          have hsq : (3 * (20 * (e0 + e1 + e2) + 5 * C_cov ^ 2 * h N ^ 2)) ^ 2 ≤
              900 * C_cov ^ 4 * h N ^ 4 + 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
            nlinarith only [sq_nonneg (e0 - e1), sq_nonneg (e1 - e2), sq_nonneg (e2 - e0),
              sq_nonneg (20 * (e0 + e1 + e2) - 5 * C_cov ^ 2 * h N ^ 2)]
          exact h1.trans hsq
        have hint : ∫ z in S T, g z ≤
            (900 * C_cov ^ 4 * h N ^ 4 + 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2)) * volume.real (S T) := by
          have hS_fin : volume (S T) ≠ ⊤ :=
            ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)
          have hconst_int : IntegrableOn (fun _ : ℂ =>
              900 * C_cov ^ 4 * h N ^ 4 + 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2)) (S T) volume :=
            integrableOn_const hS_fin
          calc ∫ z in S T, g z
              ≤ ∫ _ in S T, (900 * C_cov ^ 4 * h N ^ 4 + 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2)) := by
                refine setIntegral_mono_on (hg_int_ball.mono_set Set.inter_subset_left) hconst_int
                  (hS_meas T hT) hpt
            _ = (900 * C_cov ^ 4 * h N ^ 4 + 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2)) * volume.real (S T) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hsum_T]
        have hvol_T := hS_vol T hT
        have h2 : 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) * volume.real (S T) ≤
            21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) * (C_vol * h N ^ 2) :=
          mul_le_mul_of_nonneg_left hvol_T (by positivity)
        linarith only [hint, h2, show 21600 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) * (C_vol * h N ^ 2) =
          21600 * C_vol * h N ^ 2 * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) by ring]
      have h1 : ∑ T ∈ goodTris, ∫ z in S T, g z ≤
          900 * C_cov ^ 4 * h N ^ 4 * (∑ T ∈ goodTris, volume.real (S T)) +
          21600 * C_vol * h N ^ 2 *
            ∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 := by
        calc ∑ T ∈ goodTris, ∫ z in S T, g z
            ≤ ∑ T ∈ goodTris, (900 * C_cov ^ 4 * h N ^ 4 * volume.real (S T) +
                21600 * C_vol * h N ^ 2 * ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Sum of `volume.real (S T)` over `goodTris` is at most `volume.real (B(0, R)) = π R²`.
      have hvol_sum : ∑ T ∈ goodTris, volume.real (S T) ≤ Real.pi * R ^ 2 := by
        have hsub : (⋃ T ∈ goodTris, S T) ⊆ Metric.ball (0 : ℂ) R := by
          intro z hz; simp only [Set.mem_iUnion] at hz; obtain ⟨_, _, hzB, _⟩ := hz; exact hzB
        have hmeas_sum : ∑ T ∈ goodTris, volume.real (S T) =
            volume.real (⋃ T ∈ goodTris, S T) := by
          rw [Measure.real, measure_biUnion_finset
            (hS_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
            (fun T hT => hS_meas T (Finset.mem_filter.mp hT).1),
            ENNReal.toReal_sum (fun T _ => ne_top_of_le_ne_top measure_ball_lt_top.ne
              (measure_mono Set.inter_subset_left))]
          rfl
        rw [hmeas_sum]
        have hball_vol : volume.real (Metric.ball (0 : ℂ) R) = Real.pi * R ^ 2 := by
          rw [Measure.real, Complex.volume_ball]
          have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
          simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
            ENNReal.coe_toReal, hpi]
          ring
        rw [← hball_vol]
        exact measureReal_mono hsub measure_ball_lt_top.ne
      -- Double sum of squared radial errors over `goodTris` is at most `K_tri * strainCost N x`.
      have hstrain_sum : ∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 ≤
          K_tri * (C₀ / h N) := by
        have hswap : ∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 ≤
            ∑ v : Fin N, ((τ.triangles.filter fun T => v ∈ T).card : ℝ) *
              (min (radialError x.val v) cap) ^ 2 := by
          calc ∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2
              ≤ ∑ T ∈ τ.triangles, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = ∑ T ∈ τ.triangles, ∑ v : Fin N,
                  if v ∈ T then (min (radialError x.val v) cap) ^ 2 else 0 :=
                Finset.sum_congr rfl fun T _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ v : Fin N, ∑ T ∈ τ.triangles,
                  if v ∈ T then (min (radialError x.val v) cap) ^ 2 else 0 :=
                Finset.sum_comm
            _ = ∑ v : Fin N, ((τ.triangles.filter fun T => v ∈ T).card : ℝ) *
                  (min (radialError x.val v) cap) ^ 2 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        calc ∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2
            ≤ ∑ v : Fin N, K_tri * (min (radialError x.val v) cap) ^ 2 :=
              hswap.trans (Finset.sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_right (htri_deg v) (sq_nonneg _))
          _ = K_tri * strainCost N x := by rw [← Finset.mul_sum]; rfl
          _ ≤ K_tri * (C₀ / h N) := mul_le_mul_of_nonneg_left (hbudN x) (by positivity)
      have hterm1 : 900 * C_cov ^ 4 * h N ^ 4 * (∑ T ∈ goodTris, volume.real (S T)) ≤
          C_good_h4 * h N ^ 4 := by
        have := mul_le_mul_of_nonneg_left hvol_sum (show (0 : ℝ) ≤ 900 * C_cov ^ 4 * h N ^ 4 by positivity)
        simp only [C_good_h4]; linarith
      have hterm2 : 21600 * C_vol * h N ^ 2 *
          (∑ T ∈ goodTris, ∑ v ∈ T, (min (radialError x.val v) cap) ^ 2) ≤
          C_good_strain * h N := by
        have h2 := mul_le_mul_of_nonneg_left hstrain_sum
          (show (0 : ℝ) ≤ 21600 * C_vol * h N ^ 2 by positivity)
        have heq : 21600 * C_vol * h N ^ 2 * (K_tri * (C₀ / h N)) = C_good_strain * h N := by
          simp only [C_good_strain]; field_simp [hh_pos.ne']
        linarith
      linarith
    -- Bad triangles sum.
    have hbad_sum : ∑ T ∈ badTris, ∫ z in S T, g z ≤ M_det ^ 2 * C_bad_area * h N := by
      have hterm : ∀ T ∈ badTris, ∫ z in S T, g z ≤ M_det ^ 2 * (C_vol * h N ^ 2) := by
        intro T hTb
        have hT := (Finset.mem_filter.mp hTb).1
        have hS_fin : volume (S T) ≠ ⊤ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)
        calc ∫ z in S T, g z
            ≤ ∫ _ in S T, M_det ^ 2 :=
              setIntegral_mono_on (hg_int_ball.mono_set Set.inter_subset_left)
                (integrableOn_const hS_fin) (hS_meas T hT)
                (fun z hz => (hg_bdd z hz.1).2)
          _ = M_det ^ 2 * volume.real (S T) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ M_det ^ 2 * (C_vol * h N ^ 2) := mul_le_mul_of_nonneg_left (hS_vol T hT) (sq_nonneg _)
      have hbad_card : (badTris.card : ℝ) ≤ K_tri * (C_bad / h N) := by
        let badV := Finset.univ.filter (isBadVert x.val B epsGood)
        have hsub : badTris ⊆ badV.biUnion fun v => τ.triangles.filter fun T => v ∈ T := by
          intro T hTb
          obtain ⟨hT, hnot⟩ := Finset.mem_filter.mp hTb
          push Not at hnot
          obtain ⟨v, hvT, hvbad⟩ := hnot
          exact Finset.mem_biUnion.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvbad⟩,
                Finset.mem_filter.mpr ⟨hT, hvT⟩⟩
        calc (badTris.card : ℝ)
            ≤ ((badV.biUnion fun v => τ.triangles.filter fun T => v ∈ T).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ v ∈ badV, ((τ.triangles.filter fun T => v ∈ T).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ badV, K_tri := Finset.sum_le_sum fun v _ => htri_deg v
          _ = (badV.card : ℝ) * K_tri := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_bad / h N) * K_tri := mul_le_mul_of_nonneg_right (hbadN x) (by positivity)
          _ = K_tri * (C_bad / h N) := by ring
      calc ∑ T ∈ badTris, ∫ z in S T, g z
          ≤ ∑ _T ∈ badTris, (M_det ^ 2 * (C_vol * h N ^ 2)) := Finset.sum_le_sum hterm
        _ = (badTris.card : ℝ) * (M_det ^ 2 * (C_vol * h N ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_tri * (C_bad / h N)) * (M_det ^ 2 * (C_vol * h N ^ 2)) :=
            mul_le_mul_of_nonneg_right hbad_card (by positivity)
        _ = M_det ^ 2 * C_bad_area * h N := by
            simp only [C_bad_area]; field_simp [hh_pos.ne']
    have hh4_le : h N ^ 4 ≤ h N := by
      have h1 : h N ^ 2 ≤ h N := by nlinarith only [hh_pos, hh_lt1]
      have h2 : h N ^ 4 ≤ h N ^ 2 := by nlinarith only [h1, sq_nonneg (h N), hh_pos, hh_lt1]
      linarith
    have h4term : C_good_h4 * h N ^ 4 ≤ C_good_h4 * h N :=
      mul_le_mul_of_nonneg_left hh4_le (by positivity)
    simp only [C_met]
    linarith
  -- Good-triangle edge-error helper shared by both `‖μ‖²` and `logErr²`.
  have hgood_edge_bounds : ∀ T (hT : T ∈ τ.triangles),
      (∀ v ∈ T, ¬ isBadVert x.val B epsGood v) →
      let tr := orderedTriple T (τ.card_three T hT)
      let E := radialError x.val tr.1 + radialError x.val tr.2.1 + radialError x.val tr.2.2
      0 ≤ E ∧ E ≤ (1 : ℝ) / 100000 ∧
      |dist (x.val tr.2.1) (x.val tr.1) - spacing N| ≤ E * spacing N ∧
      |dist (x.val tr.2.2) (x.val tr.1) - spacing N| ≤ E * spacing N ∧
      |dist (x.val tr.2.2) (x.val tr.2.1) - spacing N| ≤ E * spacing N := by
    intro T hT hall_good
    set tr := orderedTriple T (τ.card_three T hT)
    obtain ⟨h0T, h1T, h2T, h01, h02, h12, _⟩ := orderedTriple_mem_iff T (τ.card_three T hT)
    obtain ⟨F, hF, hTF⟩ := τ.subset_face T hT
    have hg0 := good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
      (hall_good tr.1 h0T)
    have hg1 := good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
      (hall_good tr.2.1 h1T)
    have hg2 := good_vertex_geometry hN_pos x.property.1 hC_cov hcov le_rfl ha_small hcov_small
      (hall_good tr.2.2 h2T)
    have he0_nn := radialError_nonneg x.val tr.1
    have he1_nn := radialError_nonneg x.val tr.2.1
    have he2_nn := radialError_nonneg x.val tr.2.2
    have hE_le : radialError x.val tr.1 + radialError x.val tr.2.1 + radialError x.val tr.2.2 ≤
        (1 : ℝ) / 100000 := by
      have h0 := hg0.1; have h1 := hg1.1; have h2 := hg2.1
      unfold epsGood at h0 h1 h2; linarith
    have ha_pos := spacing_pos hN_pos
    have hd10_rad := hg0.2.2.1 F hF (hTF h0T) tr.2.1 (hTF h1T)
    have hd20_rad := hg0.2.2.1 F hF (hTF h0T) tr.2.2 (hTF h2T)
    have hd21_rad := hg1.2.2.1 F hF (hTF h1T) tr.2.2 (hTF h2T)
    have h10 := hg0.2.1 tr.2.1 h01.symm (by linarith)
    have h20 := hg0.2.1 tr.2.2 h02.symm (by linarith)
    have h21 := hg1.2.1 tr.2.2 h12.symm (by linarith)
    refine ⟨by linarith, hE_le, ?_, ?_, ?_⟩
    · rw [dist_comm, abs_le]; constructor <;> nlinarith only [h10.1, h10.2, he1_nn, he2_nn, ha_pos]
    · rw [dist_comm, abs_le]; constructor <;> nlinarith only [h20.1, h20.2, he1_nn, he2_nn, ha_pos]
    · rw [dist_comm, abs_le]; constructor <;> nlinarith only [h21.1, h21.2, he0_nn, he2_nn, ha_pos]
  -- 8. Apply `hL2_unified` to `‖meshBeltrami‖²` and `logErr²`.
  have hmu_L2 : ∫ z in Metric.ball (0 : ℂ) R, ‖meshBeltrami x.val τ fr R z‖ ^ 2 ≤ C_met * h N := by
    refine hL2_unified (fun z => ‖meshBeltrami x.val τ fr R z‖ ^ 2)
      ((hmu_meas.norm).pow_const 2)
      (fun z _ => ⟨sq_nonneg _, by
        have hk := hmu_le_k z
        have hM1 : (1 : ℝ) ≤ M_det := le_max_right _ _
        nlinarith only [hk, hk_lt1, hM1, norm_nonneg (meshBeltrami x.val τ fr R z)]⟩)
      (fun T hT hall_good z hz => ?_)
    obtain ⟨hinT, heq, _⟩ := hmetric_on_S T hT z hz
    obtain ⟨hEnn, hEle, hs10, hs20, hs21⟩ := hgood_edge_bounds T hT hall_good
    set tr := orderedTriple T (τ.card_three T hT)
    set H_T := equilateralMetricOn fr (spacing N) (x.val tr.1) (x.val tr.2.1) (x.val tr.2.2) z
    have hpt : ‖beltramiOfMetric H_T‖ ≤
        2 * (20 * (radialError x.val tr.1 + radialError x.val tr.2.1 + radialError x.val tr.2.2) +
          5 * C_cov ^ 2 * h N ^ 2) :=
      (((hT_info T hT).2 z hinT).2.2.2.2.2 _ hEnn hEle hs10 hs20 hs21).1
    have hmu_eq : meshBeltrami x.val τ fr R z = beltramiOfMetric H_T := by
      unfold meshBeltrami; rw [ite_eq_left_iff.mpr fun h => (h hz.1).elim, heq]
    rw [hmu_eq]
    have hnn : 0 ≤ 20 * (radialError x.val tr.1 + radialError x.val tr.2.1 + radialError x.val tr.2.2) +
        5 * C_cov ^ 2 * h N ^ 2 := by
      positivity
    nlinarith only [hpt, hnn, norm_nonneg (beltramiOfMetric H_T)]
  have hlog_L2 : ∫ z in Metric.ball (0 : ℂ) R,
      (Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
        2 * Real.log (stereoQ z)) ^ 2 ≤ C_met * h N := by
    have hcongr : ∫ z in Metric.ball (0 : ℂ) R,
        (Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z))) -
          2 * Real.log (stereoQ z)) ^ 2 =
        ∫ z in Metric.ball (0 : ℂ) R, (logErr z) ^ 2 := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
      simp only [logErr, ite_eq_left hz]
    rw [hcongr]
    refine hL2_unified (fun z => (logErr z) ^ 2)
      (hlog_meas.pow_const 2)
      (fun z hz => ⟨sq_nonneg _, by
        have h1 := hlog_le_M z hz
        simp only [logErr, ite_eq_left hz]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2⟩)
      (fun T hT hall_good z hz => ?_)
    obtain ⟨hinT, heq, _⟩ := hmetric_on_S T hT z hz
    obtain ⟨hEnn, hEle, hs10, hs20, hs21⟩ := hgood_edge_bounds T hT hall_good
    have hpt := (((hT_info T hT).2 z hinT).2.2.2.2.2 _ hEnn hEle hs10 hs20 hs21).2
    simp only [logErr, ite_eq_left hz.1, heq]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
  exact ⟨h0_int, fun z _ => hball_cov z, hdet_pos_ball, hmu_le_k, hmu_meas, hmu_L2, hlog_L2, hlog_le_M, hlog_meas⟩

end ThomsonDefects.Sec2Metric
