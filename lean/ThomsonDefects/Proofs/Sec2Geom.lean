-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Proofs.Sec1Mesh
public import ThomsonDefects.Proofs.Sec1Covering
public import ThomsonDefects.Proofs.Sec2Degree
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 2 (Part 2): 3D Geometry, Radial Projection Covering, and Pointwise Metric Bounds

Provides the geometric and differential core of Section 2:
1. Exact 3D vector identities (`det3`, `cross3`, Cramer's rule `cramer3D`, and the circumcircle
   area identity `circumcircle_area_sq`).
2. Radial projection covering (`exists_projected_triangle`): whenever `0 ∈ interior (conv x)`,
   every unit vector ray hits some triangle `T ∈ τ.triangles`.
3. Characterization `inProjectedTriangle_iff_det3` showing projected triangles are Borel sets.
4. Stereographic chordal distance formula and exact Fréchet derivatives of `stereoMap` and
   `equilateralChartMap`.
5. Pointwise uniform ellipticity (all hull triangles) and `O(h² + ∑_{v ∈ T} e_v)` metric
   accuracy (good triangles) for `equilateralMetricOn`, `beltramiOfMetric`, and `log √det H`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec2Geom

open Filter Topology MeasureTheory Real Sec1Mesh Sec1Covering Sec2Degree
open scoped Classical

/-! ### 1. Exact 3D Cross-Product, Determinant, Cramer, and Circumcircle Identities -/

lemma det3_cyclic1 (a b c : Point) : det3 a b c = inner ℝ b (cross3 c a) := by
  unfold det3 cross3
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma det3_cyclic2 (a b c : Point) : det3 a b c = inner ℝ c (cross3 a b) := by
  unfold det3 cross3
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma cross3_add_eq_sub (v₀ v₁ v₂ : Point) :
    cross3 v₁ v₂ + cross3 v₂ v₀ + cross3 v₀ v₁ = cross3 (v₁ - v₀) (v₂ - v₀) := by
  ext k
  fin_cases k <;>
    simp only [cross3, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_toLp, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    ring

lemma det3_sum_eq_inner_normal (p v₀ v₁ v₂ : Point) :
    det3 p v₁ v₂ + det3 v₀ p v₂ + det3 v₀ v₁ p =
      inner ℝ p (cross3 (v₁ - v₀) (v₂ - v₀)) := by
  rw [det3_cyclic1 v₀ p v₂, det3_cyclic2 v₀ v₁ p]
  unfold det3
  rw [← inner_add_right, ← inner_add_right, cross3_add_eq_sub]

lemma det3_eq_inner_v0_normal (v₀ v₁ v₂ : Point) :
    det3 v₀ v₁ v₂ = inner ℝ v₀ (cross3 (v₁ - v₀) (v₂ - v₀)) := by
  unfold det3 cross3
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.inner_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma inner_cross3_self_left (a b : Point) : inner ℝ a (cross3 a b) = 0 := by
  unfold cross3
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma inner_cross3_self_right (a b : Point) : inner ℝ b (cross3 a b) = 0 := by
  unfold cross3
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact 3D Cramer identity: for all `v₀, v₁, v₂, ξ ∈ ℝ³`,
`det3(v₀,v₁,v₂) • ξ = ⟨ξ, v₂ × v₀⟩ (v₁ - v₀) + ⟨ξ, v₀ × v₁⟩ (v₂ - v₀) + ⟨ξ, (v₁-v₀)×(v₂-v₀)⟩ v₀`. -/
lemma cramer3D (v₀ v₁ v₂ ξ : Point) :
    det3 v₀ v₁ v₂ • ξ =
      inner ℝ ξ (cross3 v₂ v₀) • (v₁ - v₀) +
      inner ℝ ξ (cross3 v₀ v₁) • (v₂ - v₀) +
      inner ℝ ξ (cross3 (v₁ - v₀) (v₂ - v₀)) • v₀ := by
  ext k
  unfold det3 cross3
  rw [PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.sub_apply]
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;>
    simp only [Real.inner_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    ring

/-- Lagrange's identity `‖a × b‖² = ‖a‖² ‖b‖² - ⟨a, b⟩²` in `ℝ³`. -/
lemma norm_cross3_sq (a b : Point) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  unfold cross3
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Exact circumcircle area identity for three unit vectors lying on a plane `⟨v, u⟩ = c`:
`4 (1 - c²) ‖(v₁ - v₀) × (v₂ - v₀)‖² = |v₁ - v₀|² |v₂ - v₁|² |v₀ - v₂|²`. -/
lemma circumcircle_area_sq {v₀ v₁ v₂ u : Point} {c : ℝ}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hu : ‖u‖ = 1)
    (h0 : inner ℝ v₀ u = c) (h1 : inner ℝ v₁ u = c) (h2 : inner ℝ v₂ u = c) :
    4 * (1 - c ^ 2) * ‖cross3 (v₁ - v₀) (v₂ - v₀)‖ ^ 2 =
      dist v₁ v₀ ^ 2 * dist v₂ v₁ ^ 2 * dist v₀ v₂ ^ 2 := by
  obtain ⟨fr, hfr⟩ := exists_orthoFrame u hu
  rw [← hfr] at h0 h1 h2
  let z₀ : ℂ := tanProj fr v₀
  let z₁ : ℂ := tanProj fr v₁
  let z₂ : ℂ := tanProj fr v₂
  let Rsq : ℝ := 1 - c ^ 2
  have hns : ∀ (v : Point), ‖v‖ = 1 → inner ℝ v fr.p₀ = c → Complex.normSq (tanProj fr v) = Rsq := by
    intro v hv hc
    have hpar := orthoFrame_parseval fr v
    rw [hv, one_pow, real_inner_comm v fr.e₁, real_inner_comm v fr.e₂,
      real_inner_comm v fr.p₀, hc] at hpar
    rw [Complex.normSq_apply]
    simp only [tanProj, Rsq]
    nlinarith only [hpar]
  have hz₀ : Complex.normSq z₀ = Rsq := hns v₀ hv₀ h0
  have hz₁ : Complex.normSq z₁ = Rsq := hns v₁ hv₁ h1
  have hz₂ : Complex.normSq z₂ = Rsq := hns v₂ hv₂ h2
  have hdist : ∀ (a b : Point), ‖a‖ = 1 → ‖b‖ = 1 → inner ℝ a fr.p₀ = c → inner ℝ b fr.p₀ = c →
      dist a b ^ 2 = Complex.normSq (tanProj fr a - tanProj fr b) := by
    intro a b ha hb hca hcb
    have hsq := unit_dist_sq ha hb
    have hin := inner_eq_tanProj_add fr a b
    rw [hca, hcb] at hin
    have hna := hns a ha hca
    have hnb := hns b hb hcb
    rw [Complex.normSq_apply] at hna hnb ⊢
    rw [Complex.inner] at hin
    simp only [tanProj, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at hna hnb hin ⊢
    nlinarith only [hsq, hin, hna, hnb]
  have hd10 : dist v₁ v₀ ^ 2 = Complex.normSq (z₁ - z₀) := hdist v₁ v₀ hv₁ hv₀ h1 h0
  have hd21 : dist v₂ v₁ ^ 2 = Complex.normSq (z₂ - z₁) := hdist v₂ v₁ hv₂ hv₁ h2 h1
  have hd02 : dist v₀ v₂ ^ 2 = Complex.normSq (z₀ - z₂) := hdist v₀ v₂ hv₀ hv₂ h0 h2
  have hcross : ‖cross3 (v₁ - v₀) (v₂ - v₀)‖ ^ 2 =
      ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) ^ 2 := by
    rw [norm_cross3_sq]
    have h10_sq : ‖v₁ - v₀‖ ^ 2 = Complex.normSq (z₁ - z₀) := by rw [← dist_eq_norm]; exact hd10
    have h20_sq : ‖v₂ - v₀‖ ^ 2 = Complex.normSq (z₂ - z₀) := by
      rw [← dist_eq_norm]; exact hdist v₂ v₀ hv₂ hv₀ h2 h0
    have hdot : inner ℝ (v₁ - v₀) (v₂ - v₀) = inner ℝ (z₁ - z₀) (z₂ - z₀) := by
      have hi1 := inner_eq_tanProj_add fr (v₁ - v₀) (v₂ - v₀)
      have hp1 : inner ℝ (v₁ - v₀) fr.p₀ = 0 := by rw [inner_sub_left, h1, h0, sub_self]
      have ht1 : tanProj fr (v₁ - v₀) = z₁ - z₀ := by
        apply Complex.ext <;> simp [tanProj, z₁, z₀, inner_sub_left]
      have ht2 : tanProj fr (v₂ - v₀) = z₂ - z₀ := by
        apply Complex.ext <;> simp [tanProj, z₂, z₀, inner_sub_left]
      rw [hp1, zero_mul, add_zero, ht1, ht2] at hi1
      exact hi1
    rw [h10_sq, h20_sq, hdot, Complex.normSq_apply, Complex.normSq_apply, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hd10, hd21, hd02, hcross]
  by_cases hR : Rsq = 0
  · have h0' : z₀ = 0 := Complex.normSq_eq_zero.mp (hz₀.trans hR)
    have h1' : z₁ = 0 := Complex.normSq_eq_zero.mp (hz₁.trans hR)
    have h2' : z₂ = 0 := Complex.normSq_eq_zero.mp (hz₂.trans hR)
    simp [h0', h1', h2']
  · have hmul_conj : ∀ z : ℂ, Complex.normSq z = Rsq → z * starRingEnd ℂ z = (Rsq : ℂ) := by
      intro z hz; rw [Complex.mul_conj, hz]
    have hmc0 := hmul_conj z₀ hz₀
    have hmc1 := hmul_conj z₁ hz₁
    have hmc2 := hmul_conj z₂ hz₂
    let A : ℂ := (z₁ - z₀) * starRingEnd ℂ (z₂ - z₀) - starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀)
    have hpoly : z₀ * z₁ * z₂ * A = -((Rsq : ℂ) * (z₁ - z₀) * (z₂ - z₁) * (z₀ - z₂)) := by
      simp only [A, map_sub]
      have hexp : z₀ * z₁ * z₂ *
          ((z₁ - z₀) * (starRingEnd ℂ z₂ - starRingEnd ℂ z₀) -
           (starRingEnd ℂ z₁ - starRingEnd ℂ z₀) * (z₂ - z₀)) =
          (z₀ * z₁ * (z₁ - z₀)) * (z₂ * starRingEnd ℂ z₂) -
          (z₁ * z₂ * (z₁ - z₀)) * (z₀ * starRingEnd ℂ z₀) -
          (z₀ * z₂ * (z₂ - z₀)) * (z₁ * starRingEnd ℂ z₁) +
          (z₁ * z₂ * (z₂ - z₀)) * (z₀ * starRingEnd ℂ z₀) := by ring
      rw [hexp, hmc0, hmc1, hmc2]
      ring
    have hns_eq := congrArg Complex.normSq hpoly
    rw [Complex.normSq_neg] at hns_eq
    simp only [map_mul, hz₀, hz₁, hz₂, Complex.normSq_ofReal] at hns_eq
    have hA_ns : Complex.normSq A =
        4 * ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) ^ 2 := by
      have hre : A.re = 0 := by
        simp only [A, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have him : A.im = -2 * ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) := by
        simp only [A, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      rw [Complex.normSq_apply, hre, him]; ring
    rw [hA_ns] at hns_eq
    have hR2 : Rsq ^ 2 ≠ 0 := pow_ne_zero 2 hR
    have hcancel : Rsq ^ 2 * (4 * Rsq *
        ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) ^ 2) =
        Rsq ^ 2 * (Complex.normSq (z₁ - z₀) * Complex.normSq (z₂ - z₁) * Complex.normSq (z₀ - z₂)) := by
      linarith only [hns_eq]
    exact mul_left_cancel₀ hR2 hcancel

/-! ### 2. Radial Projection Covering and Borel Measurability of Projected Triangles -/

/-- If `0 ∈ interior (conv x)`, every unit direction ray hits some triangle of every
hull-face triangulation `τ`. -/
lemma exists_projected_triangle {N : ℕ} {x : Config N} (hx : Feasible x)
    (h0_int : (0 : Point) ∈ interior (convexHull ℝ (Set.range x)))
    (τ : HullTriangulation x) {p : Point} (hp : ‖p‖ = 1) :
    ∃ T ∈ τ.triangles, ∃ t : ℝ, 0 < t ∧ t • p ∈ convexHull ℝ (x '' (T : Set (Fin N))) := by
  let K : Set Point := convexHull ℝ (Set.range x)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range x)
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range x)
  have hK_closed : IsClosed K := hK_comp.isClosed
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  -- `K ⊆ closedBall 0 1`.
  have hK_sub1 : K ⊆ Metric.closedBall (0 : Point) 1 := by
    apply convexHull_min _ (convex_closedBall (0 : Point) 1)
    rintro _ ⟨i, rfl⟩
    simp [Metric.mem_closedBall, hx.2 i]
  -- Ray parameter `t* = sup {t ≥ 0 | t • p ∈ K}`.
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • p ∈ K}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hK_closed.preimage (continuous_id.smul continuous_const))
  have hhalf_mem : r / 2 ∈ S := by
    refine ⟨by positivity, hr_ball ?_⟩
    simp [Metric.mem_ball, norm_smul, abs_of_pos hr_pos, hp]
    linarith
  have hS_bdd : BddAbove S := ⟨1, fun t ht => by
    have hn : ‖t • p‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hK_sub1 ht.2
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hp, mul_one] at hn⟩
  let tstar : ℝ := sSup S
  have htstar_ge : r / 2 ≤ tstar := le_csSup hS_bdd hhalf_mem
  have htstar_pos : 0 < tstar := lt_of_lt_of_le (by positivity) htstar_ge
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨r / 2, hhalf_mem⟩ hS_bdd
  let q : Point := tstar • p
  have hqK : q ∈ K := htstar_mem.2
  -- Find a supporting unit normal `u ∈ S²` at `q` by Hahn-Banach along `(t* + 1/(k+1)) • p`.
  have hsep_seq : ∀ k : ℕ, ∃ u : Point, ‖u‖ = 1 ∧
      ∀ y ∈ K, inner ℝ y u < inner ℝ ((tstar + 1 / ((k : ℝ) + 1)) • p) u := by
    intro k
    let qk : Point := (tstar + 1 / ((k : ℝ) + 1)) • p
    have hqk_not : qk ∉ K := by
      intro hmem
      have hle : tstar + 1 / ((k : ℝ) + 1) ≤ tstar :=
        le_csSup hS_bdd ⟨by positivity, hmem⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨f, s, hfK, hfqk⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hqk_not
    let v : Point := (InnerProductSpace.toDual ℝ Point).symm f
    have hv_app : ∀ y : Point, f y = inner ℝ y v := fun y => by
      rw [real_inner_comm]
      change f y = (InnerProductSpace.toDual ℝ Point) v y
      simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 := hfK q hqK
      rw [hv_app, hv0, inner_zero_right] at h0 hfqk
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne'],
      fun y hy => ?_⟩
    rw [inner_smul_right, inner_smul_right]
    have hy_lt : inner ℝ y v < inner ℝ qk v := by
      have := hfK y hy; rw [hv_app] at this hfqk; linarith
    exact mul_lt_mul_of_pos_left hy_lt (inv_pos.mpr hv_pos)
  choose useq huseq_norm huseq_lt using hsep_seq
  obtain ⟨u, hu_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : Point) 1).tendsto_subseq (fun k => by
      simpa [Metric.mem_sphere] using huseq_norm k)
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
  have hq_tend : Tendsto (fun k : ℕ => (tstar + 1 / ((φ k : ℝ) + 1)) • p) atTop (𝓝 q) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have h2 : Tendsto (fun k : ℕ => tstar + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 tstar) := by
      simpa using tendsto_const_nhds.add h1
    exact h2.smul tendsto_const_nhds
  have hsup : ∀ y ∈ K, inner ℝ y u ≤ inner ℝ q u := by
    intro y hy
    have hle : ∀ k, inner ℝ y (useq (φ k)) ≤ inner ℝ ((tstar + 1 / ((φ k : ℝ) + 1)) • p) (useq (φ k)) :=
      fun k => (huseq_lt (φ k) y hy).le
    have hl : Tendsto (fun k => inner ℝ y (useq (φ k))) atTop (𝓝 (inner ℝ y u)) :=
      (continuous_const.inner continuous_id).tendsto u |>.comp hφ_tend
    have hr : Tendsto (fun k => inner ℝ ((tstar + 1 / ((φ k : ℝ) + 1)) • p) (useq (φ k))) atTop
        (𝓝 (inner ℝ q u)) :=
      (continuous_inner.tendsto (q, u)).comp (hq_tend.prodMk_nhds hφ_tend)
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hle)
  -- Helper: from any supporting unit normal `u'` with `c' > 0` and contact set `F'` of card ≥ 2
  -- containing `q ∈ conv(x '' F')`, produce `T ∈ τ.triangles` with `q ∈ conv(x '' T)`.
  have hfrom_face : ∀ (u' : Point) (c' : ℝ), ‖u'‖ = 1 → 0 < c' →
      (∀ i : Fin N, inner ℝ (x i) u' ≤ c') →
      let F' := Finset.univ.filter fun i : Fin N => inner ℝ (x i) u' = c'
      2 ≤ F'.card → q ∈ convexHull ℝ (x '' (F' : Set (Fin N))) →
      ∃ T ∈ τ.triangles, q ∈ convexHull ℝ (x '' (T : Set (Fin N))) := by
    intro u' c' hu' hc' hle' F' hcard2 hqF'
    by_cases hcard3 : 3 ≤ F'.card
    · have hF' : IsHullFace x F' :=
        ⟨hcard3, u', c', hu', hc',
          fun i hi => (Finset.mem_filter.mp hi).2,
          fun i hi => lt_of_le_of_ne (hle' i) fun heq =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)⟩
      have hcov := τ.face_cover F' hF' hqF'
      simp only [Set.mem_iUnion, Finset.mem_filter] at hcov
      obtain ⟨T, ⟨hT_mem, _⟩, hqT⟩ := hcov
      exact ⟨T, hT_mem, hqT⟩
    · have hcard_eq2 : F'.card = 2 := by omega
      obtain ⟨i, j, hij, hF'eq⟩ := Finset.card_eq_two.mp hcard_eq2
      have hiF' : i ∈ F' := by rw [hF'eq]; simp
      have hjF' : j ∈ F' := by rw [hF'eq]; simp
      have hedge : IsHullEdge x i j :=
        ⟨hij, u', c', hu', hc',
          (Finset.mem_filter.mp hiF').2,
          (Finset.mem_filter.mp hjF').2,
          fun k hki hkj => lt_of_le_of_ne (hle' k) fun heq => by
            have hkF : k ∈ F' := Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩
            rw [hF'eq, Finset.mem_insert, Finset.mem_singleton] at hkF
            rcases hkF with rfl | rfl <;> contradiction⟩
      obtain ⟨T, hT_mem, hiT, hjT⟩ := τ.hull_edge_mem i j hedge
      have hsub : F' ⊆ T := by
        intro k hk
        rw [hF'eq, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      exact ⟨T, hT_mem, convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hqF'⟩
  let c : ℝ := inner ℝ q u
  have hc_pos : 0 < c := by
    have hru : (r / 2) • u ∈ K := by
      apply hr_ball
      simp [Metric.mem_ball, norm_smul, abs_of_pos hr_pos, hu_norm]
      linarith
    have h1 := hsup _ hru
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hu_norm] at h1
    linarith
  have hle_x : ∀ i : Fin N, inner ℝ (x i) u ≤ c := fun i =>
    hsup (x i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  let F₀ : Finset (Fin N) := Finset.univ.filter fun i => inner ℝ (x i) u = c
  -- Show `q ∈ convexHull ℝ (x '' F₀)` by writing `q` as a convex combination of `x i`.
  have hqF₀ : q ∈ convexHull ℝ (x '' (F₀ : Set (Fin N))) := by
    obtain ⟨ι, hfin, w, z, hw0, hw1, hz_mem, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hqK
    have hpos_in_F₀ : ∀ a : ι, 0 < w a → z a ∈ x '' (F₀ : Set (Fin N)) := by
      intro a hwa
      obtain ⟨i, hi⟩ := hz_mem a
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi⟩
      by_contra hne
      have hlt : inner ℝ (x i) u < c := lt_of_le_of_ne (hle_x i) hne
      have hsum_in : inner ℝ q u = ∑ b : ι, w b * inner ℝ (z b) u := by
        rw [← hsum, sum_inner]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_smul_left, conj_trivial]
      have hsum_lt : ∑ b : ι, w b * inner ℝ (z b) u < ∑ b : ι, w b * c := by
        apply Finset.sum_lt_sum
        · intro b _
          obtain ⟨j, hj⟩ := hz_mem b
          rw [← hj]
          exact mul_le_mul_of_nonneg_left (hle_x j) (hw0 b)
        · exact ⟨a, Finset.mem_univ a, by rw [← hi]; exact mul_lt_mul_of_pos_left hlt hwa⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
      linarith
    let Spos : Finset ι := Finset.univ.filter fun a => 0 < w a
    have hSpos_sum : ∑ a ∈ Spos, w a = 1 := by
      rw [← hw1]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      linarith [hw0 a]
    have hSpos_eq : ∑ a ∈ Spos, w a • z a = q := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      have : w a = 0 := by linarith [hw0 a]
      simp [this]
    exact mem_convexHull_iff_exists_fintype.mpr
      ⟨Spos, inferInstance, fun a => w a.1, fun a => z a.1,
        fun a => hw0 a.1,
        by change ∑ a ∈ Spos.attach, w a.1 = 1; exact (Finset.sum_attach Spos w).trans hSpos_sum,
        fun a => hpos_in_F₀ a.1 (Finset.mem_filter.mp a.2).2,
        by change ∑ a ∈ Spos.attach, w a.1 • z a.1 = q
           exact (Finset.sum_attach Spos (fun a => w a • z a)).trans hSpos_eq⟩
  have hF₀_ne : F₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hqF₀
  by_cases hcard2 : 2 ≤ F₀.card
  · obtain ⟨T, hT_mem, hqT⟩ := hfrom_face u c hu_norm hc_pos hle_x hcard2 hqF₀
    exact ⟨T, hT_mem, tstar, htstar_pos, hqT⟩
  · -- `F₀.card = 1`: `q = x i`, tilt `u` along a unit vector `w ⊥ x i` to hit a second vertex `j₀`.
    have hcard1 : F₀.card = 1 := by have := hF₀_ne.card_pos; omega
    obtain ⟨i, hF₀eq⟩ := Finset.card_eq_one.mp hcard1
    have hqi : q = x i := by
      rw [hF₀eq, Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hqF₀
      exact hqF₀
    have hxi_u : inner ℝ (x i) u = c := by
      have hiF : i ∈ F₀ := by rw [hF₀eq]; simp
      exact (Finset.mem_filter.mp hiF).2
    have hstrict : ∀ j : Fin N, j ≠ i → inner ℝ (x j) u < c := fun j hji =>
      lt_of_le_of_ne (hle_x j) fun heq => by
        have hjF : j ∈ F₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
        rw [hF₀eq, Finset.mem_singleton] at hjF
        exact hji hjF
    obtain ⟨fr_i, hfr_i⟩ := exists_orthoFrame (x i) (hx.2 i)
    let w : Point := fr_i.e₁
    have hw_norm : ‖w‖ = 1 := fr_i.norm_e₁
    have hxi_w : inner ℝ (x i) w = 0 := by rw [← hfr_i, real_inner_comm]; exact fr_i.orth_₁₀
    let Spos : Finset (Fin N) := Finset.univ.filter fun j => 0 < inner ℝ (x j) w
    have hSpos_ne : Spos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ j : Fin N, inner ℝ (x j) w ≤ 0 := fun j => by
        by_contra! hgt
        have : j ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      have hK_le0 : ∀ y ∈ K, inner ℝ y w ≤ 0 := by
        intro y hy
        have hsub : K ⊆ {z : Point | inner ℝ z w ≤ 0} := by
          apply convexHull_min
          · rintro _ ⟨j, rfl⟩; exact hle0 j
          · intro a ha b hb s t hs ht _
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
            nlinarith only [ha, hb, hs, ht]
        exact hsub hy
      have hrw : (r / 2) • w ∈ K := by
        apply hr_ball
        simp [Metric.mem_ball, norm_smul, abs_of_pos hr_pos, hw_norm]
        linarith
      have := hK_le0 _ hrw
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hw_norm] at this
      linarith
    let ratio (j : Fin N) : ℝ := (c - inner ℝ (x j) u) / inner ℝ (x j) w
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image Spos ratio hSpos_ne
    have hj₀_pos : 0 < inner ℝ (x j₀) w := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_ne : j₀ ≠ i := fun h => by rw [h, hxi_w] at hj₀_pos; linarith
    have ht_pos : 0 < ratio j₀ := div_pos (by linarith [hstrict j₀ hj₀_ne]) hj₀_pos
    let v : Point := u + ratio j₀ • w
    have hxi_v : inner ℝ (x i) v = c := by
      simp only [v, inner_add_right, inner_smul_right, hxi_u, hxi_w, mul_zero, add_zero]
    have hxj₀_v : inner ℝ (x j₀) v = c := by
      simp only [v, ratio, inner_add_right, inner_smul_right]
      rw [div_mul_cancel₀ _ hj₀_pos.ne']
      ring
    have hle_v : ∀ j : Fin N, inner ℝ (x j) v ≤ c := by
      intro j
      simp only [v, inner_add_right, inner_smul_right]
      by_cases hj : 0 < inner ℝ (x j) w
      · have hmin := hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have h1 : ratio j₀ * inner ℝ (x j) w ≤ ratio j * inner ℝ (x j) w :=
          mul_le_mul_of_nonneg_right hmin hj.le
        simp only [ratio] at h1
        rw [div_mul_cancel₀ _ hj.ne'] at h1
        linarith
      · push Not at hj
        have : ratio j₀ * inner ℝ (x j) w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hj
        linarith [hle_x j]
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0, inner_zero_right] at hxi_v; linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u' : Point := ‖v‖⁻¹ • v
    let c' : ℝ := ‖v‖⁻¹ * c
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hc'_pos : 0 < c' := mul_pos (inv_pos.mpr hv_pos) hc_pos
    have hle'_x : ∀ j : Fin N, inner ℝ (x j) u' ≤ c' := fun j => by
      simp only [u', c', inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hle_v j) (inv_nonneg.mpr hv_pos.le)
    let F₁ : Finset (Fin N) := Finset.univ.filter fun j => inner ℝ (x j) u' = c'
    have hiF₁ : i ∈ F₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      simp only [u', c', inner_smul_right, hxi_v]⟩
    have hj₀F₁ : j₀ ∈ F₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
      simp only [u', c', inner_smul_right, hxj₀_v]⟩
    have hcardF₁ : 2 ≤ F₁.card := by
      have hsub : ({i, j₀} : Finset (Fin N)) ⊆ F₁ := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have h2 : ({i, j₀} : Finset (Fin N)).card = 2 := Finset.card_pair hj₀_ne.symm
      linarith [Finset.card_le_card hsub]
    have hqF₁ : q ∈ convexHull ℝ (x '' (F₁ : Set (Fin N))) := by
      rw [hqi]; exact subset_convexHull ℝ _ ⟨i, hiF₁, rfl⟩
    obtain ⟨T, hT_mem, hqT⟩ := hfrom_face u' c' hu'_norm hc'_pos hle'_x hcardF₁ hqF₁
    exact ⟨T, hT_mem, tstar, htstar_pos, hqT⟩

/-- Helper: `orderedTriple T hT` lists the exact 3 distinct elements of `T`. -/
lemma orderedTriple_mem_iff {N : ℕ} (T : Finset (Fin N)) (hT : T.card = 3) :
    let tr := orderedTriple T hT
    tr.1 ∈ T ∧ tr.2.1 ∈ T ∧ tr.2.2 ∈ T ∧
    tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 ∧
    (T : Set (Fin N)) = {tr.1, tr.2.1, tr.2.2} := by
  dsimp only [orderedTriple]
  set L := T.sort (· ≤ ·)
  have hlen : L.length = 3 := (Finset.length_sort (· ≤ ·)).trans hT
  have hnd : L.Nodup := Finset.sort_nodup T (· ≤ ·)
  have hmem : ∀ a : Fin N, a ∈ L ↔ a ∈ T := fun a => Finset.mem_sort (· ≤ ·)
  let e0 : Fin N := L.get ⟨0, hlen.symm ▸ Nat.zero_lt_succ 2⟩
  let e1 : Fin N := L.get ⟨1, hlen.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let e2 : Fin N := L.get ⟨2, hlen.symm ▸ Nat.lt_succ_self 2⟩
  have h0 : e0 ∈ T := (hmem _).mp (List.get_mem _ _)
  have h1 : e1 ∈ T := (hmem _).mp (List.get_mem _ _)
  have h2 : e2 ∈ T := (hmem _).mp (List.get_mem _ _)
  have h01 : e0 ≠ e1 := fun h => by
    have := (List.nodup_iff_injective_get.mp hnd) h; simp [Fin.ext_iff] at this
  have h02 : e0 ≠ e2 := fun h => by
    have := (List.nodup_iff_injective_get.mp hnd) h; simp [Fin.ext_iff] at this
  have h12 : e1 ≠ e2 := fun h => by
    have := (List.nodup_iff_injective_get.mp hnd) h; simp [Fin.ext_iff] at this
  refine ⟨h0, h1, h2, h01, h02, h12, ?_⟩
  ext a
  simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ((hmem a).mpr ha)
    have hidx : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases hidx with hi0 | hi1 | hi2
    · left; congr 1; exact Fin.ext hi0
    · right; left; congr 1; exact Fin.ext hi1
    · right; right; congr 1; exact Fin.ext hi2
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Characterization of `inProjectedTriangle` via signed triple products (when `det3 v₀ v₁ v₂ ≠ 0`),
showing that `{z | inProjectedTriangle x fr T z}` is Borel measurable. -/
lemma inProjectedTriangle_iff_det3 {N : ℕ} {x : Config N} {fr : OrthoFrame}
    {T : Finset (Fin N)} (hT : T.card = 3)
    (hD : det3 (x (orderedTriple T hT).1) (x (orderedTriple T hT).2.1)
      (x (orderedTriple T hT).2.2) ≠ 0) (z : ℂ) :
    let v₀ := x (orderedTriple T hT).1
    let v₁ := x (orderedTriple T hT).2.1
    let v₂ := x (orderedTriple T hT).2.2
    let p := stereoMap fr z
    let D := det3 v₀ v₁ v₂
    inProjectedTriangle x fr T z ↔
      0 < D * inner ℝ p (cross3 (v₁ - v₀) (v₂ - v₀)) ∧
      0 ≤ D * det3 p v₁ v₂ ∧ 0 ≤ D * det3 v₀ p v₂ ∧ 0 ≤ D * det3 v₀ v₁ p := by
  set v₀ := x (orderedTriple T hT).1
  set v₁ := x (orderedTriple T hT).2.1
  set v₂ := x (orderedTriple T hT).2.2
  set p := stereoMap fr z
  set D := det3 v₀ v₁ v₂
  set n := cross3 (v₁ - v₀) (v₂ - v₀)
  have hTset : x '' (T : Set (Fin N)) = {v₀, v₁, v₂} := by
    rw [(orderedTriple_mem_iff T hT).2.2.2.2.2.2]
    ext q; simp [v₀, v₁, v₂]
  have hs_eq : det3 p v₁ v₂ + det3 v₀ p v₂ + det3 v₀ v₁ p = inner ℝ p n :=
    det3_sum_eq_inner_normal p v₀ v₁ v₂
  constructor
  · rintro ⟨t, ht_pos, ht_mem⟩
    rw [hTset] at ht_mem
    obtain ⟨ι, _, w, y, hw0, hw1, hy_mem, hsum⟩ := mem_convexHull_iff_exists_fintype.mp ht_mem
    have hdet_lin : ∀ a : ι,
        0 ≤ D * det3 (y a) v₁ v₂ ∧ 0 ≤ D * det3 v₀ (y a) v₂ ∧ 0 ≤ D * det3 v₀ v₁ (y a) ∧
        inner ℝ (y a) n = D := by
      intro a
      have ha := hy_mem a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      have hd_v0 : inner ℝ v₀ n = D := (det3_eq_inner_v0_normal v₀ v₁ v₂).symm
      have hd_v1 : inner ℝ v₁ n = D := by
        have hsub : inner ℝ (v₁ - v₀) n = 0 := inner_cross3_self_left _ _
        rw [inner_sub_left] at hsub; linarith
      have hd_v2 : inner ℝ v₂ n = D := by
        have hsub : inner ℝ (v₂ - v₀) n = 0 := inner_cross3_self_right _ _
        rw [inner_sub_left] at hsub; linarith
      have hz0 : det3 v₁ v₁ v₂ = 0 := by
        unfold det3; exact inner_cross3_self_left _ _
      have hz1 : det3 v₂ v₁ v₂ = 0 := by
        unfold det3; exact inner_cross3_self_right _ _
      have hz2 : det3 v₀ v₀ v₂ = 0 := by
        rw [det3_cyclic1]; exact inner_cross3_self_right _ _
      have hz3 : det3 v₀ v₂ v₂ = 0 := by
        rw [det3_cyclic1]; exact inner_cross3_self_left _ _
      have hz4 : det3 v₀ v₁ v₀ = 0 := by
        rw [det3_cyclic2]; exact inner_cross3_self_left _ _
      have hz5 : det3 v₀ v₁ v₁ = 0 := by
        rw [det3_cyclic2]; exact inner_cross3_self_right _ _
      rcases ha with h | h | h <;> rw [h]
      · exact ⟨by nlinarith, by rw [hz2, mul_zero], by rw [hz4, mul_zero], hd_v0⟩
      · exact ⟨by rw [hz0, mul_zero], by nlinarith, by rw [hz5, mul_zero], hd_v1⟩
      · exact ⟨by rw [hz1, mul_zero], by rw [hz3, mul_zero], by nlinarith, hd_v2⟩
    have htp_n : t * inner ℝ p n = D := by
      have h1 : inner ℝ (t • p) n = ∑ a : ι, w a * inner ℝ (y a) n := by
        rw [← hsum, sum_inner]
        refine Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, conj_trivial]
      rw [inner_smul_left, conj_trivial] at h1
      have h2 : ∑ a : ι, w a * inner ℝ (y a) n = D := by
        calc ∑ a : ι, w a * inner ℝ (y a) n = ∑ a : ι, w a * D :=
              Finset.sum_congr rfl fun a _ => by rw [(hdet_lin a).2.2.2]
          _ = (∑ a : ι, w a) * D := (Finset.sum_mul _ _ _).symm
          _ = D := by rw [hw1, one_mul]
      linarith
    have hmul_pos : 0 < D * inner ℝ p n := by
      have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
      have h1 : t * (D * inner ℝ p n) = D ^ 2 := by linear_combination D * htp_n
      nlinarith only [ht_pos, hD2, h1]
    have hnonneg_lin : ∀ (f : Point → ℝ), (∃ wv : Point, ∀ q, f q = inner ℝ q wv) →
        (∀ a : ι, 0 ≤ D * f (y a)) → 0 ≤ D * f p := by
      rintro f ⟨wv, hfw⟩ hfa
      have h1 : t * (D * f p) = ∑ a : ι, w a * (D * f (y a)) := by
        have h2 : inner ℝ (t • p) wv = ∑ a : ι, w a * inner ℝ (y a) wv := by
          rw [← hsum, sum_inner]
          refine Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, conj_trivial]
        rw [inner_smul_left, conj_trivial] at h2
        have h3 : t * f p = ∑ a : ι, w a * f (y a) := by
          simpa only [hfw] using h2
        calc t * (D * f p) = D * (t * f p) := by ring
          _ = D * ∑ a : ι, w a * f (y a) := by rw [h3]
          _ = ∑ a : ι, w a * (D * f (y a)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hsum_nn : 0 ≤ ∑ a : ι, w a * (D * f (y a)) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hfa a)
      nlinarith only [ht_pos, h1, hsum_nn]
    exact ⟨hmul_pos,
      hnonneg_lin (fun q => det3 q v₁ v₂) ⟨cross3 v₁ v₂, fun _ => rfl⟩ (fun a => (hdet_lin a).1),
      hnonneg_lin (fun q => det3 v₀ q v₂) ⟨cross3 v₂ v₀, fun q => det3_cyclic1 _ _ _⟩
        (fun a => (hdet_lin a).2.1),
      hnonneg_lin (fun q => det3 v₀ v₁ q) ⟨cross3 v₀ v₁, fun q => det3_cyclic2 _ _ _⟩
        (fun a => (hdet_lin a).2.2.1)⟩
  · rintro ⟨hpn_pos, hc0_nn, hc1_nn, hc2_nn⟩
    have hs_ne : inner ℝ p n ≠ 0 := fun h => by rw [h, mul_zero] at hpn_pos; linarith
    let s : ℝ := inner ℝ p n
    let t : ℝ := D / s
    have ht_pos : 0 < t := by
      have : 0 < (D * s) / s ^ 2 := div_pos hpn_pos (sq_pos_of_ne_zero hs_ne)
      have heq : (D * s) / s ^ 2 = D / s := by field_simp [hs_ne]
      linarith
    let l0 : ℝ := det3 p v₁ v₂ / s
    let l1 : ℝ := det3 v₀ p v₂ / s
    let l2 : ℝ := det3 v₀ v₁ p / s
    have hl_nn : ∀ c : ℝ, 0 ≤ D * c → 0 ≤ c / s := fun c hDc => by
      have h1 : 0 ≤ (D * c) * (D * s) := mul_nonneg hDc hpn_pos.le
      have h2 : (D * c) * (D * s) = D ^ 2 * (c * s) := by ring
      have hcs : 0 ≤ c * s := by nlinarith only [h1, h2, sq_pos_of_ne_zero hD]
      have h3 : 0 ≤ (c * s) / s ^ 2 := div_nonneg hcs (sq_nonneg s)
      have heq : (c * s) / s ^ 2 = c / s := by field_simp [hs_ne]
      linarith
    have hl0 : 0 ≤ l0 := hl_nn _ hc0_nn
    have hl1 : 0 ≤ l1 := hl_nn _ hc1_nn
    have hl2 : 0 ≤ l2 := hl_nn _ hc2_nn
    have hlsum : l0 + l1 + l2 = 1 := by
      simp only [l0, l1, l2]
      rw [← add_div, ← add_div, hs_eq]
      exact div_self hs_ne
    have hcomb : t • p = l0 • v₀ + l1 • v₁ + l2 • v₂ := by
      have hcr := cramer3D v₀ v₁ v₂ p
      rw [← det3_cyclic1 v₀ p v₂, ← det3_cyclic2 v₀ v₁ p] at hcr
      have hcr_div : (D / s) • p =
          (det3 v₀ p v₂ / s) • (v₁ - v₀) + (det3 v₀ v₁ p / s) • (v₂ - v₀) + (s / s) • v₀ := by
        have h1 := congrArg (fun v : Point => s⁻¹ • v) hcr
        simp only [smul_add, smul_smul] at h1
        change (s⁻¹ * D) • p =
            (s⁻¹ * det3 v₀ p v₂) • (v₁ - v₀) + (s⁻¹ * det3 v₀ v₁ p) • (v₂ - v₀) +
            (s⁻¹ * s) • v₀ at h1
        have hs1 : s⁻¹ * D = D / s := by ring
        have hs2 : s⁻¹ * det3 v₀ p v₂ = det3 v₀ p v₂ / s := by ring
        have hs3 : s⁻¹ * det3 v₀ v₁ p = det3 v₀ v₁ p / s := by ring
        have hs4 : s⁻¹ * s = s / s := by ring
        rw [hs1, hs2, hs3, hs4] at h1
        exact h1
      rw [div_self hs_ne, one_smul] at hcr_div
      have hl0_eq : l0 = 1 - l1 - l2 := by linarith
      rw [hl0_eq]
      change (D / s) • p = (1 - l1 - l2) • v₀ + l1 • v₁ + l2 • v₂
      rw [hcr_div]
      simp only [l1, l2, smul_sub, sub_smul, one_smul]
      abel
    refine ⟨t, ht_pos, ?_⟩
    rw [hTset]
    refine mem_convexHull_iff_exists_fintype.mpr
      ⟨Fin 3, inferInstance, ![l0, l1, l2], ![v₀, v₁, v₂], ?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> assumption
    · rw [Fin.sum_univ_three]; exact hlsum
    · intro k; fin_cases k <;> simp
    · rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; exact hcomb.symm

/-! ### 3. Stereographic Chordal Distance and Exact Fréchet Derivatives -/

/-- Exact stereographic chordal distance formula:
`dist (stereoMap fr z₁) (stereoMap fr z₂)² = 4 ‖z₁ - z₂‖² / ((1 + ‖z₁‖²)(1 + ‖z₂‖²))`. -/
lemma stereoMap_dist_sq (fr : OrthoFrame) (z₁ z₂ : ℂ) :
    dist (stereoMap fr z₁) (stereoMap fr z₂) ^ 2 =
      4 * ‖z₁ - z₂‖ ^ 2 / ((1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2)) := by
  have hn1 : ‖stereoMap fr z₁‖ = 1 := Witnesses.stereoMap_norm fr z₁
  have hn2 : ‖stereoMap fr z₂‖ = 1 := Witnesses.stereoMap_norm fr z₂
  rw [unit_dist_sq hn1 hn2]
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  have hin : inner ℝ (stereoMap fr z₁) (stereoMap fr z₂) =
      (4 * (z₁.re * z₂.re + z₁.im * z₂.im) +
        (1 - Complex.normSq z₁) * (1 - Complex.normSq z₂)) /
      ((1 + Complex.normSq z₁) * (1 + Complex.normSq z₂)) := by
    unfold stereoMap
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, fr.norm_e₁, fr.norm_e₂, fr.norm_p₀,
      fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02]
    have hd1 : (1 : ℝ) + Complex.normSq z₁ ≠ 0 := by linarith [Complex.normSq_nonneg z₁]
    have hd2 : (1 : ℝ) + Complex.normSq z₂ ≠ 0 := by linarith [Complex.normSq_nonneg z₂]
    field_simp [hd1, hd2]
    ring
  rw [hin, ← Complex.normSq_eq_norm_sq z₁, ← Complex.normSq_eq_norm_sq z₂,
    ← Complex.normSq_eq_norm_sq (z₁ - z₂)]
  have hd1 : (1 : ℝ) + Complex.normSq z₁ ≠ 0 := by linarith [Complex.normSq_nonneg z₁]
  have hd2 : (1 : ℝ) + Complex.normSq z₂ ≠ 0 := by linarith [Complex.normSq_nonneg z₂]
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  field_simp [hd1, hd2]
  ring

/-- On the unit disk `‖z₁‖, ‖z₂‖ ≤ 1`, inverse stereographic projection expands distances by at least 1:
`‖z₁ - z₂‖ ≤ dist (stereoMap fr z₁) (stereoMap fr z₂)`. -/
lemma norm_sub_le_dist_stereoMap (fr : OrthoFrame) {z₁ z₂ : ℂ}
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    ‖z₁ - z₂‖ ≤ dist (stereoMap fr z₁) (stereoMap fr z₂) := by
  have hsq := stereoMap_dist_sq fr z₁ z₂
  have hden : (1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2) ≤ 4 := by
    have h1 : 1 + ‖z₁‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z₁]
    have h2 : 1 + ‖z₂‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z₂]
    nlinarith [sq_nonneg ‖z₁‖, sq_nonneg ‖z₂‖]
  have hden_pos : 0 < (1 + ‖z₁‖ ^ 2) * (1 + ‖z₂‖ ^ 2) := by positivity
  have hle : ‖z₁ - z₂‖ ^ 2 ≤ dist (stereoMap fr z₁) (stereoMap fr z₂) ^ 2 := by
    rw [hsq, le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg ‖z₁ - z₂‖]
  nlinarith [norm_nonneg (z₁ - z₂), dist_nonneg (x := stereoMap fr z₁) (y := stereoMap fr z₂)]

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' + (-(f x / (g x) ^ 2)) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul := hf.mul hinv
  have hfun : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := by ext y; rw [div_eq_mul_inv]
  rw [hfun]
  convert hmul using 1
  ext v
  simp [smul_eq_mul]
  field_simp [hg0]
  ring

/-- Explicit Fréchet derivative linear map of `stereoMap fr` at `z : ℂ`. -/
def stereoDerivCLM (fr : OrthoFrame) (z : ℂ) : ℂ →L[ℝ] Point :=
  let d : ℝ := 1 + Complex.normSq z
  let L1 : ℂ →L[ℝ] ℝ :=
    ((2 * (1 - z.re ^ 2 + z.im ^ 2) / d ^ 2) • Complex.reCLM) +
    ((-4 * z.re * z.im / d ^ 2) • Complex.imCLM)
  let L2 : ℂ →L[ℝ] ℝ :=
    ((-4 * z.re * z.im / d ^ 2) • Complex.reCLM) +
    ((2 * (1 + z.re ^ 2 - z.im ^ 2) / d ^ 2) • Complex.imCLM)
  let L0 : ℂ →L[ℝ] ℝ :=
    ((-4 * z.re / d ^ 2) • Complex.reCLM) +
    ((-4 * z.im / d ^ 2) • Complex.imCLM)
  L1.smulRight fr.e₁ + L2.smulRight fr.e₂ + L0.smulRight fr.p₀

/-- Explicit Fréchet derivative of `stereoMap fr` at `z : ℂ`: a conformal linear isometry up to
scale `stereoQ z` mapping `ℂ` onto `(stereoMap fr z)ᗮ`. -/
lemma hasFDerivAt_stereoMap (fr : OrthoFrame) (z : ℂ) :
    HasFDerivAt (stereoMap fr) (stereoDerivCLM fr z) z ∧
    (∀ v : ℂ, ‖stereoDerivCLM fr z v‖ ^ 2 = stereoQ z ^ 2 * ‖v‖ ^ 2) ∧
    (∀ v : ℂ, inner ℝ (stereoDerivCLM fr z v) (stereoMap fr z) = 0) := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hns_eq : (fun w : ℂ => Complex.normSq w) = fun w : ℂ => w.re * w.re + w.im * w.im := by
    ext w; exact Complex.normSq_apply w
  have hns : HasFDerivAt (fun w : ℂ => Complex.normSq w)
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
       (z.im • Complex.imCLM + z.im • Complex.imCLM)) z := by
    rw [hns_eq]
    exact (hre.mul hre).add (him.mul him)
  have hd_ne : (1 : ℝ) + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  have hden : HasFDerivAt (fun w : ℂ => (1 : ℝ) + Complex.normSq w)
      ((0 : ℂ →L[ℝ] ℝ) + ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
       (z.im • Complex.imCLM + z.im • Complex.imCLM))) z :=
    (hasFDerivAt_const (1 : ℝ) z).add hns
  have hc1 := (hasFDerivAt_div_real (hre.const_mul 2) hden hd_ne).smul_const fr.e₁
  have hc2 := (hasFDerivAt_div_real (him.const_mul 2) hden hd_ne).smul_const fr.e₂
  have hc3 := (hasFDerivAt_div_real ((hasFDerivAt_const (1 : ℝ) z).sub hns) hden hd_ne).smul_const fr.p₀
  have htot := ((hc1.add hc2).add hc3).congr_of_eventuallyEq (f₁ := stereoMap fr)
    (Eventually.of_forall fun ζ => by simp [stereoMap, Pi.add_apply])
  let d : ℝ := 1 + Complex.normSq z
  have hd_ne' : d ≠ 0 := hd_ne
  let L1 : ℂ →L[ℝ] ℝ :=
    ((2 * (1 - z.re ^ 2 + z.im ^ 2) / d ^ 2) • Complex.reCLM) +
    ((-4 * z.re * z.im / d ^ 2) • Complex.imCLM)
  let L2 : ℂ →L[ℝ] ℝ :=
    ((-4 * z.re * z.im / d ^ 2) • Complex.reCLM) +
    ((2 * (1 + z.re ^ 2 - z.im ^ 2) / d ^ 2) • Complex.imCLM)
  let L0 : ℂ →L[ℝ] ℝ :=
    ((-4 * z.re / d ^ 2) • Complex.reCLM) +
    ((-4 * z.im / d ^ 2) • Complex.imCLM)
  let L : ℂ →L[ℝ] Point := L1.smulRight fr.e₁ + L2.smulRight fr.e₂ + L0.smulRight fr.p₀
  have hL_def : stereoDerivCLM fr z = L := rfl
  have htot_L : HasFDerivAt (stereoMap fr) L z := by
    convert htot using 1
    ext v
    have hL1 : L1 v = (1 + Complex.normSq z)⁻¹ * (2 * v.re) +
        -(2 * z.re / (1 + Complex.normSq z) ^ 2) *
          (z.re * v.re + z.re * v.re + (z.im * v.im + z.im * v.im)) := by
      simp only [L1, d, Complex.normSq_apply]; simp; field_simp [hd_ne']; ring
    have hL2 : L2 v = (1 + Complex.normSq z)⁻¹ * (2 * v.im) +
        -(2 * z.im / (1 + Complex.normSq z) ^ 2) *
          (z.re * v.re + z.re * v.re + (z.im * v.im + z.im * v.im)) := by
      simp only [L2, d, Complex.normSq_apply]; simp; field_simp [hd_ne']; ring
    have hL0 : L0 v = (1 + Complex.normSq z)⁻¹ *
        -(z.re * v.re + z.re * v.re + (z.im * v.im + z.im * v.im)) +
        -((1 - Complex.normSq z) / (1 + Complex.normSq z) ^ 2) *
          (z.re * v.re + z.re * v.re + (z.im * v.im + z.im * v.im)) := by
      simp only [L0, d, Complex.normSq_apply]; simp; field_simp [hd_ne']; ring
    simp [L, hL1, hL2, hL0]
    ring
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  have hcomb : ∀ c₁ c₂ c₀ : ℝ, ‖c₁ • fr.e₁ + c₂ • fr.e₂ + c₀ • fr.p₀‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 + c₀ ^ 2 := by
    intro c₁ c₂ c₀
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, fr.norm_e₁, fr.norm_e₂, fr.norm_p₀,
      fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02]
    ring
  have hcomb_in : ∀ c₁ c₂ c₀ d₁ d₂ d₀ : ℝ,
      inner ℝ (c₁ • fr.e₁ + c₂ • fr.e₂ + c₀ • fr.p₀) (d₁ • fr.e₁ + d₂ • fr.e₂ + d₀ • fr.p₀) =
        c₁ * d₁ + c₂ * d₂ + c₀ * d₀ := by
    intro c₁ c₂ c₀ d₁ d₂ d₀
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, fr.norm_e₁, fr.norm_e₂, fr.norm_p₀,
      fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02]
    ring
  rw [hL_def]
  refine ⟨htot_L, ?_, ?_⟩
  · intro v
    have hLv : L v = L1 v • fr.e₁ + L2 v • fr.e₂ + L0 v • fr.p₀ := by simp [L]
    rw [hLv, hcomb, ← Complex.normSq_eq_norm_sq v]
    simp only [L1, L2, L0, stereoQ, d, Complex.normSq_apply]
    simp
    have hd_ne'' : (1 : ℝ) + (z.re * z.re + z.im * z.im) ≠ 0 := by
      simpa [Complex.normSq_apply] using hd_ne
    field_simp [hd_ne'']
    ring
  · intro v
    have hLv : L v = L1 v • fr.e₁ + L2 v • fr.e₂ + L0 v • fr.p₀ := by simp [L]
    rw [hLv]
    unfold stereoMap
    rw [hcomb_in]
    simp only [L1, L2, L0, d, Complex.normSq_apply]
    simp
    have hd_ne'' : (1 : ℝ) + (z.re * z.re + z.im * z.im) ≠ 0 := by
      simpa [Complex.normSq_apply] using hd_ne
    field_simp [hd_ne'']
    ring

/-- Explicit quadratic-form identity for `equilateralMetricOn fr a v₀ v₁ v₂ z`:
when `D = det3 v₀ v₁ v₂ ≠ 0` and `s = ⟨stereoMap fr z, (v₁ - v₀) × (v₂ - v₀)⟩ ≠ 0`,
for every `v = ⟨c₀, c₁⟩ : ℂ`, letting `dp = d(stereoMap fr)_z v` and
`ξ = (D / s) • (dp - (⟨dp, n⟩ / s) • p) = α • (v₁ - v₀) + β • (v₂ - v₀)`,
we have `c₀² H₀₀ + 2 c₀ c₁ H₀₁ + c₁² H₁₁ = a² (α² + α β + β²)` and `H₀₁ = H₁₀`. -/
lemma equilateralMetricOn_quad_form (fr : OrthoFrame) (a : ℝ) (v₀ v₁ v₂ : Point) (z : ℂ)
    (hD : det3 v₀ v₁ v₂ ≠ 0)
    (hs : inner ℝ (stereoMap fr z) (cross3 (v₁ - v₀) (v₂ - v₀)) ≠ 0) :
    let H := equilateralMetricOn fr a v₀ v₁ v₂ z
    let p := stereoMap fr z
    let n := cross3 (v₁ - v₀) (v₂ - v₀)
    let D := det3 v₀ v₁ v₂
    let s := inner ℝ p n
    H 0 1 = H 1 0 ∧
    (∀ v : ℂ, ‖stereoDerivCLM fr z v‖ ^ 2 = stereoQ z ^ 2 * ‖v‖ ^ 2) ∧
    (∀ v : ℂ, inner ℝ (stereoDerivCLM fr z v) p = 0) ∧
    ∀ v : ℂ,
      let dp := stereoDerivCLM fr z v
      let ξ := (D / s) • (dp - (inner ℝ dp n / s) • p)
      let α := inner ℝ ξ (cross3 v₂ v₀) / D
      let β := inner ℝ ξ (cross3 v₀ v₁) / D
      ξ = α • (v₁ - v₀) + β • (v₂ - v₀) ∧
      v.re ^ 2 * H 0 0 + 2 * v.re * v.im * H 0 1 + v.im ^ 2 * H 1 1 =
        a ^ 2 * (α ^ 2 + α * β + β ^ 2) := by
  set p := stereoMap fr z
  set n := cross3 (v₁ - v₀) (v₂ - v₀)
  set D := det3 v₀ v₁ v₂
  set s := inner ℝ p n
  set w₁ := cross3 v₂ v₀
  set w₂ := cross3 v₀ v₁
  set L_st := stereoDerivCLM fr z
  obtain ⟨hL_st, hL_norm, hL_orth⟩ := hasFDerivAt_stereoMap fr z
  -- Differentiate `l₁(z) = ⟨stereoMap fr z, w₁⟩ / ⟨stereoMap fr z, n⟩` and `l₂(z)`.
  have hinner_fderiv : ∀ w : Point,
      HasFDerivAt (fun ζ => inner ℝ (stereoMap fr ζ) w)
        ((innerSL ℝ w).comp L_st) z := by
    intro w
    have hlin : HasFDerivAt (fun q : Point => inner ℝ q w) (innerSL ℝ w) p := by
      have : (fun q : Point => inner ℝ q w) = fun q => innerSL ℝ w q := by
        ext q; simp [real_inner_comm]
      rw [this]; exact (innerSL ℝ w).hasFDerivAt
    exact hlin.comp z hL_st
  have hc1_fd := hinner_fderiv w₁
  have hc2_fd := hinner_fderiv w₂
  have hs_fd := hinner_fderiv n
  have hl1_fd := hasFDerivAt_div_real hc1_fd hs_fd hs
  have hl2_fd := hasFDerivAt_div_real hc2_fd hs_fd hs
  -- Express `equilateralChartMap` as linear combination of `l₁, l₂`.
  let b0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hF_eq : equilateralChartMap fr a v₀ v₁ v₂ = fun ζ =>
      (a * (inner ℝ (stereoMap fr ζ) w₁ / inner ℝ (stereoMap fr ζ) n +
            (1 / 2 : ℝ) * (inner ℝ (stereoMap fr ζ) w₂ / inner ℝ (stereoMap fr ζ) n))) • b0 +
      (a * (Real.sqrt 3 / 2) *
            (inner ℝ (stereoMap fr ζ) w₂ / inner ℝ (stereoMap fr ζ) n)) • b1 := by
    ext ζ k
    unfold equilateralChartMap
    dsimp only
    rw [det3_sum_eq_inner_normal, det3_cyclic1 v₀ (stereoMap fr ζ) v₂,
      det3_cyclic2 v₀ v₁ (stereoMap fr ζ)]
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1,
        Matrix.cons_val_zero, mul_one, mul_zero, add_zero, w₁, w₂, n]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add,
        w₁, w₂, n]
  have hF_fd0 :=
    (((hl1_fd.add (hl2_fd.const_mul (1 / 2 : ℝ))).const_mul a).smul_const b0).add
    ((hl2_fd.const_mul (a * (Real.sqrt 3 / 2))).smul_const b1)
  have hF_fd := hF_fd0.congr_of_eventuallyEq (f₁ := equilateralChartMap fr a v₀ v₁ v₂)
    (Eventually.of_forall fun ζ => by rw [hF_eq]; simp [Pi.add_apply])
  have hfderiv_eq := hF_fd.fderiv
  -- Symmetry of `H = Jᵀ J`.
  have hsym : equilateralMetricOn fr a v₀ v₁ v₂ z 0 1 =
      equilateralMetricOn fr a v₀ v₁ v₂ z 1 0 := by
    unfold equilateralMetricOn
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  refine ⟨hsym, hL_norm, hL_orth, fun v => ?_⟩
  set dp := L_st v
  set ξ := (D / s) • (dp - (inner ℝ dp n / s) • p)
  set α := inner ℝ ξ w₁ / D
  set β := inner ℝ ξ w₂ / D
  have hξ_orth : inner ℝ ξ n = 0 := by
    simp only [ξ, inner_smul_left, inner_sub_left, conj_trivial]
    have : inner ℝ dp n - inner ℝ dp n / s * s = 0 := by field_simp [hs]; ring
    rw [this, mul_zero]
  have hξ_eq : ξ = α • (v₁ - v₀) + β • (v₂ - v₀) := by
    have hcr := cramer3D v₀ v₁ v₂ ξ
    rw [hξ_orth, zero_smul, add_zero] at hcr
    have h1 := congrArg (fun q : Point => D⁻¹ • q) hcr
    simp only [smul_add, smul_smul] at h1
    rw [inv_mul_cancel₀ hD, one_smul] at h1
    simpa only [α, β, w₁, w₂, div_eq_inv_mul] using h1
  -- Evaluate `fderiv ℝ F z v` in terms of `α, β`.
  have hα_eq : ((inner ℝ dp w₁ * s - inner ℝ p w₁ * inner ℝ dp n) / s ^ 2) = α := by
    simp only [α, ξ, inner_smul_left, inner_sub_left, conj_trivial]
    field_simp [hD, hs]
  have hβ_eq : ((inner ℝ dp w₂ * s - inner ℝ p w₂ * inner ℝ dp n) / s ^ 2) = β := by
    simp only [β, ξ, inner_smul_left, inner_sub_left, conj_trivial]
    field_simp [hD, hs]
  have hdFv : fderiv ℝ (equilateralChartMap fr a v₀ v₁ v₂) z v =
      (a * (α + β / 2)) • b0 + (a * (Real.sqrt 3 / 2) * β) • b1 := by
    rw [hfderiv_eq]
    have h1 : s⁻¹ * inner ℝ w₁ dp + -(inner ℝ p w₁ / s ^ 2) * inner ℝ n dp = α := by
      rw [real_inner_comm dp w₁, real_inner_comm dp n, ← hα_eq]
      field_simp [hs]; ring
    have h2 : s⁻¹ * inner ℝ w₂ dp + -(inner ℝ p w₂ / s ^ 2) * inner ℝ n dp = β := by
      rw [real_inner_comm dp w₂, real_inner_comm dp n, ← hβ_eq]
      field_simp [hs]; ring
    ext k
    fin_cases k
    · simp only [b0, b1, Fin.zero_eta]
      simp [n, w₁, w₂]
      change a * (s⁻¹ * inner ℝ w₁ dp) + -(a * (inner ℝ p w₁ / s ^ 2 * inner ℝ n dp)) +
        (a * (2⁻¹ * (s⁻¹ * inner ℝ w₂ dp)) + -(a * (2⁻¹ * (inner ℝ p w₂ / s ^ 2 * inner ℝ n dp)))) =
        a * (α + β / 2)
      linear_combination a * h1 + (a / 2) * h2
    · simp only [b0, b1, Fin.mk_one]
      simp [n, w₁, w₂]
      change a * (Real.sqrt 3 / 2) * (s⁻¹ * inner ℝ w₂ dp) +
        -(a * (Real.sqrt 3 / 2) * (inner ℝ p w₂ / s ^ 2 * inner ℝ n dp)) =
        a * (Real.sqrt 3 / 2) * β
      linear_combination (a * (Real.sqrt 3 / 2)) * h2
  -- Connect `‖fderiv F z v‖²` to both `v.re² H₀₀ + 2 v.re v.im H₀₁ + v.im² H₁₁` and `a²(α²+αβ+β²)`.
  have hnorm_rhs : ‖fderiv ℝ (equilateralChartMap fr a v₀ v₁ v₂) z v‖ ^ 2 =
      a ^ 2 * (α ^ 2 + α * β + β ^ 2) := by
    rw [hdFv, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, b1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [h3]
  have hnorm_lhs : ‖fderiv ℝ (equilateralChartMap fr a v₀ v₁ v₂) z v‖ ^ 2 =
      v.re ^ 2 * equilateralMetricOn fr a v₀ v₁ v₂ z 0 0 +
      2 * v.re * v.im * equilateralMetricOn fr a v₀ v₁ v₂ z 0 1 +
      v.im ^ 2 * equilateralMetricOn fr a v₀ v₁ v₂ z 1 1 := by
    have hv_decomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, map_smul, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    unfold equilateralMetricOn jacobian2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.inner_apply,
      ↓reduceIte, one_ne_zero]
    ring
  exact ⟨hξ_eq, by linarith only [hnorm_lhs, hnorm_rhs]⟩

/-! ### 4. Pointwise Uniform Ellipticity and Good-Triangle Metric Comparison -/

/-- Pure 2×2 symmetric matrix bounds: if `c I ≤ M ≤ C I` (`0 < c ≤ C`), then
`c² ≤ det M ≤ C²`, `‖beltramiOfMetric M‖ ≤ √(1 - c / C) < 1`, and
`|log √(det M)| ≤ max |log c| |log C|`. -/
lemma metric_ellipticity_bounds {M : Matrix (Fin 2) (Fin 2) ℝ} {c C : ℝ}
    (hsym : M 0 1 = M 1 0) (hc : 0 < c) (hcC : c ≤ C)
    (hquad : ∀ x y : ℝ, c * (x ^ 2 + y ^ 2) ≤ x ^ 2 * M 0 0 + 2 * x * y * M 0 1 + y ^ 2 * M 1 1 ∧
      x ^ 2 * M 0 0 + 2 * x * y * M 0 1 + y ^ 2 * M 1 1 ≤ C * (x ^ 2 + y ^ 2)) :
    c ^ 2 ≤ Matrix.det M ∧ Matrix.det M ≤ C ^ 2 ∧
    ‖beltramiOfMetric M‖ ≤ Real.sqrt (1 - c / C) := by
  have hC : 0 < C := hc.trans_le hcC
  have h00 : c ≤ M 0 0 ∧ M 0 0 ≤ C := by
    have := hquad 1 0; simpa using this
  have h11 : c ≤ M 1 1 ∧ M 1 1 ≤ C := by
    have := hquad 0 1; simpa using this
  have hdet_eq : Matrix.det M = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  have hdet_lo : c ^ 2 ≤ Matrix.det M := by
    have hq := (hquad (M 1 1) (-M 0 1)).1
    have hval : (M 1 1) ^ 2 * M 0 0 + 2 * M 1 1 * (-M 0 1) * M 0 1 + (-M 0 1) ^ 2 * M 1 1 =
        M 1 1 * Matrix.det M := by rw [hdet_eq]; ring
    have h1 : c * (M 1 1) ^ 2 ≤ M 1 1 * Matrix.det M := by
      nlinarith only [hq, hval, hc, sq_nonneg (M 0 1)]
    have h2 : c * M 1 1 ≤ Matrix.det M := by
      nlinarith only [h1, h11.1, hc]
    nlinarith only [h2, h11.1, hc]
  have hdet_hi : Matrix.det M ≤ C ^ 2 := by
    rw [hdet_eq]
    nlinarith only [h00.1, h00.2, h11.1, h11.2, sq_nonneg (M 0 1), hc]
  refine ⟨hdet_lo, hdet_hi, ?_⟩
  -- Bound `‖beltramiOfMetric M‖² = (tr - 2√det) / (tr + 2√det) ≤ 1 - c / C`.
  have hdet_pos : 0 < Matrix.det M := lt_of_lt_of_le (sq_pos_of_pos hc) hdet_lo
  have hsq_det : c ≤ Real.sqrt (Matrix.det M) := by
    rw [Real.le_sqrt hc.le hdet_pos.le]; exact hdet_lo
  have hsq_det_hi : Real.sqrt (Matrix.det M) ≤ C :=
    (Real.sqrt_le_left hC.le).mpr hdet_hi
  have htr_hi : M 0 0 + M 1 1 ≤ 2 * C := by linarith [h00.2, h11.2]
  have htr_pos : 0 < M 0 0 + M 1 1 := by linarith [h00.1, h11.1]
  have hden_pos : 0 < (M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M) := by positivity
  have hnorm_sq : ‖beltramiOfMetric M‖ ^ 2 =
      ((M 0 0 + M 1 1) - 2 * Real.sqrt (Matrix.det M)) /
      ((M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    unfold beltramiOfMetric
    dsimp only
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = Matrix.det M := by rw [Matrix.det_fin_two]
    rw [hdet', max_eq_right hdet_pos.le]
    have hsq : Real.sqrt (Matrix.det M) ^ 2 = Matrix.det M := Real.sq_sqrt hdet_pos.le
    have hnum : (M 0 0 - M 1 1) ^ 2 + (2 * M 0 1) ^ 2 =
        ((M 0 0 + M 1 1) - 2 * Real.sqrt (Matrix.det M)) *
        ((M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M)) := by
      nlinarith only [hdet_eq, hsq]
    field_simp [hden_pos.ne']
    linarith only [hnum]
  have hle_sq : ‖beltramiOfMetric M‖ ^ 2 ≤ 1 - c / C := by
    rw [hnorm_sq, div_le_iff₀ hden_pos]
    have h4 : 4 * Real.sqrt (Matrix.det M) ≥ (c / C) * ((M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M)) := by
      have h1 : (M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M) ≤ 4 * C := by linarith
      have h2 : (c / C) * ((M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M)) ≤ (c / C) * (4 * C) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hc.le hC.le)
      have h3 : (c / C) * (4 * C) = 4 * c := by field_simp [hC.ne']
      linarith
    linarith
  have h1mc_nn : 0 ≤ 1 - c / C := by
    rw [sub_nonneg, div_le_one hC]; exact hcC
  exact (Real.le_sqrt (norm_nonneg _) h1mc_nn).mpr hle_sq

/-- Pure 2×2 almost-identity bounds: if `|M₀₀ - 1|, |M₁₁ - 1|, |M₀₁| ≤ δ` with `0 ≤ δ ≤ 1/8`,
then `‖beltramiOfMetric M‖ ≤ 2 δ` and `|log √(det M)| ≤ 3 δ`. -/
lemma metric_near_id_bounds {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hsym : M 0 1 = M 1 0) (hδ_nn : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (h00 : |M 0 0 - 1| ≤ δ) (h11 : |M 1 1 - 1| ≤ δ) (h01 : |M 0 1| ≤ δ) :
    ‖beltramiOfMetric M‖ ≤ 2 * δ ∧
    |Real.log (Real.sqrt (Matrix.det M))| ≤ 3 * δ := by
  rw [abs_le] at h00 h11 h01
  have hdet_eq : Matrix.det M = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  have hdet_lo : 1 - 3 * δ ≤ Matrix.det M := by
    nlinarith only [hdet_eq, h00.1, h00.2, h11.1, h11.2, h01.1, h01.2, hδ_nn, hδ]
  have hdet_hi : Matrix.det M ≤ 1 + 3 * δ := by
    nlinarith only [hdet_eq, h00.1, h00.2, h11.1, h11.2, h01.1, h01.2, hδ_nn, hδ]
  have hdet_pos : 0 < Matrix.det M := by linarith
  have hmu : ‖beltramiOfMetric M‖ ≤ 2 * δ := by
    have hden_ge : 2 ≤ (M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M) := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (Matrix.det M) := by
        rw [Real.le_sqrt (by norm_num) hdet_pos.le]; linarith
      linarith
    have hden_pos : 0 < (M 0 0 + M 1 1) + 2 * Real.sqrt (Matrix.det M) := by linarith
    have hnorm_sq : ‖beltramiOfMetric M‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold beltramiOfMetric
      dsimp only
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = Matrix.det M := by rw [Matrix.det_fin_two]
      rw [hdet', max_eq_right hdet_pos.le]
      have hnum : (M 0 0 - M 1 1) ^ 2 + (2 * M 0 1) ^ 2 ≤ 8 * δ ^ 2 := by
        nlinarith only [h00.1, h00.2, h11.1, h11.2, h01.1, h01.2]
      have h1 : ((M 0 0 - M 1 1) / (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M))) *
          ((M 0 0 - M 1 1) / (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M))) +
          (2 * M 0 1 / (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M))) *
          (2 * M 0 1 / (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M))) =
          ((M 0 0 - M 1 1) ^ 2 + (2 * M 0 1) ^ 2) /
          (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M)) ^ 2 := by
        field_simp [hden_pos.ne']
      rw [h1, div_le_iff₀ (sq_pos_of_pos hden_pos)]
      have hden2 : 4 ≤ (M 0 0 + M 1 1 + 2 * Real.sqrt (Matrix.det M)) ^ 2 := by
        nlinarith only [hden_ge]
      nlinarith only [hnum, hden2, sq_nonneg δ]
    nlinarith only [hnorm_sq, norm_nonneg (beltramiOfMetric M), hδ_nn]
  have hlog : |Real.log (Real.sqrt (Matrix.det M))| ≤ 3 * δ := by
    rw [Real.log_sqrt hdet_pos.le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_le]
    constructor
    · -- `-6 δ ≤ log (det M)`: use `log x ≥ 1 - 1/x` (`Real.one_sub_inv_le_log_of_pos`).
      have h1 := Real.one_sub_inv_le_log_of_pos hdet_pos
      have h2 : -(6 * δ) ≤ 1 - (Matrix.det M)⁻¹ := by
        have h3 : (Matrix.det M)⁻¹ ≤ 1 + 6 * δ := by
          rw [inv_le_comm₀ hdet_pos (by linarith)]
          have h4 : (1 + 6 * δ)⁻¹ ≤ 1 - 3 * δ := by
            have : 1 ≤ (1 - 3 * δ) * (1 + 6 * δ) := by nlinarith only [hδ_nn, hδ]
            rw [inv_le_iff_one_le_mul₀' (by linarith)]
            linarith
          linarith
        linarith
      linarith
    · -- `log (det M) ≤ 6 δ`: use `log x ≤ x - 1` (`Real.log_le_sub_one_of_pos`).
      have h1 := Real.log_le_sub_one_of_pos hdet_pos
      linarith
  exact ⟨hmu, hlog⟩

/-- Scale invariance of `beltramiOfMetric` under positive scalar multiples. -/
lemma beltramiOfMetric_smul {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c) :
    beltramiOfMetric (c • M) = beltramiOfMetric M := by
  unfold beltramiOfMetric
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdet : c * M 0 0 * (c * M 1 1) - c * M 0 1 * (c * M 1 0) =
      c ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
  have hmax : max 0 (c ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) =
      c ^ 2 * max 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg c), mul_zero]
  rw [hdet, hmax, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  apply Complex.ext <;> dsimp only
  · have h1 : c * M 0 0 - c * M 1 1 = c * (M 0 0 - M 1 1) := by ring
    have h2 : c * M 0 0 + c * M 1 1 + 2 * (c * Real.sqrt (max 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0))) =
        c * (M 0 0 + M 1 1 + 2 * Real.sqrt (max 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0))) := by ring
    rw [h1, h2, mul_div_mul_left _ _ hc.ne']
  · have h1 : 2 * (c * M 0 1) = c * (2 * M 0 1) := by ring
    have h2 : c * M 0 0 + c * M 1 1 + 2 * (c * Real.sqrt (max 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0))) =
        c * (M 0 0 + M 1 1 + 2 * Real.sqrt (max 0 (M 0 0 * M 1 1 - M 0 1 * M 1 0))) := by ring
    rw [h1, h2, mul_div_mul_left _ _ hc.ne']

end ThomsonDefects.Sec2Geom
