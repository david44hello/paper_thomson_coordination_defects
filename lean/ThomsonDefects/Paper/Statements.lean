-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Witnesses
import ThomsonDefects.Proofs.Sec2Metric
import ThomsonDefects.Proofs.Sec4TwoSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Formal Statement of the Paper

The paper (*Local square-root counts of both signs of coordination defect in Thomson
minimizers*, version 1.20) has one main theorem: for every nonempty open patch `U ⊂ S²`,
there exist `c(U) > 0`, a patch-independent `C > 0`, and `N₀(U)` such that for every `N ≥ N₀(U)`,
every global Coulomb minimizer `x : Ground N`, and every triangulation `τ` of its convex-hull
faces by arbitrary diagonals, the number of vertices in `U` of degree `< 6` and the number of
degree `> 6` each lie in `[c(U) √N, C √N]`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Paper

open Filter Topology Real
open scoped Classical

/-- Construct an orthonormal frame `OrthoFrame` centered at any unit vector `p₀ ∈ S²`. -/
private lemma exists_orthoFrame (p₀ : Point) (hp₀ : ‖p₀‖ = 1) :
    ∃ fr : OrthoFrame, fr.p₀ = p₀ := by
  let v : Point := if |p₀ 0| < 1 / 2 then Witnesses.stdVec 0 else Witnesses.stdVec 1
  have hv_norm : ‖v‖ = 1 := by
    by_cases h0 : |p₀ 0| < 1 / 2
    · rw [show v = Witnesses.stdVec 0 from ite_eq_left h0]; exact Witnesses.norm_stdVec 0
    · rw [show v = Witnesses.stdVec 1 from ite_eq_right h0]; exact Witnesses.norm_stdVec 1
  have hv_inner : |inner ℝ v p₀| < 1 := by
    have hsq : (p₀ 0) ^ 2 + (p₀ 1) ^ 2 + (p₀ 2) ^ 2 = 1 := by
      have h1 : ‖p₀‖ ^ 2 = 1 := by rw [hp₀]; norm_num
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [Real.inner_apply] at h1
      linarith
    by_cases h0 : |p₀ 0| < 1 / 2
    · rw [show v = Witnesses.stdVec 0 from ite_eq_left h0]
      simp only [Witnesses.stdVec, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      linarith
    · rw [show v = Witnesses.stdVec 1 from ite_eq_right h0]
      simp only [Witnesses.stdVec, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      push Not at h0
      have h0sq : (1 / 4 : ℝ) ≤ (p₀ 0) ^ 2 := by
        have := sq_abs (p₀ 0)
        nlinarith
      have h1sq : (p₀ 1) ^ 2 ≤ 3 / 4 := by nlinarith [sq_nonneg (p₀ 2)]
      rw [abs_lt]
      constructor <;> nlinarith
  let w : Point := v - (inner ℝ v p₀) • p₀
  have hw_orth : inner ℝ w p₀ = 0 := by
    simp [w, inner_sub_left, inner_smul_left, hp₀]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 - (inner ℝ v p₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, hv_norm, hp₀, real_inner_comm p₀ v]
    ring
  have hw_pos : 0 < ‖w‖ := by
    have h1 : 0 < 1 - (inner ℝ v p₀) ^ 2 := by
      have h2 := sq_abs (inner ℝ v p₀)
      nlinarith [abs_nonneg (inner ℝ v p₀)]
    nlinarith [norm_nonneg w]
  let e₁ : Point := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have he₁_orth : inner ℝ e₁ p₀ = 0 := by
    simp [e₁, inner_smul_left, hw_orth]
  let e₂ : Point := cross3 p₀ e₁
  have h1sq : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 + (e₁ 2) ^ 2 = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm]; norm_num
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [Real.inner_apply] at h1
    linarith
  have hp0sq : (p₀ 0) ^ 2 + (p₀ 1) ^ 2 + (p₀ 2) ^ 2 = 1 := by
    have h1 : ‖p₀‖ ^ 2 = 1 := by rw [hp₀]; norm_num
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [Real.inner_apply] at h1
    linarith
  have hdot : e₁ 0 * p₀ 0 + e₁ 1 * p₀ 1 + e₁ 2 * p₀ 2 = 0 := by
    have h1 := he₁_orth
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [Real.inner_apply] at h1
    linarith
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [e₂, cross3, Real.inner_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (e₁ 0 * p₀ 0 + e₁ 1 * p₀ 1 + e₁ 2 * p₀ 2)]
    nlinarith [norm_nonneg e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [e₂, cross3, Real.inner_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have he₂₀ : inner ℝ e₂ p₀ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [e₂, cross3, Real.inner_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨⟨e₁, e₂, p₀, he₁_norm, he₂_norm, hp₀, he₁₂, he₁_orth, he₂₀⟩, rfl⟩

/-- Continuity of the inverse stereographic projection `stereoMap fr`. -/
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

/--
**Main Theorem of the Paper (Abstract and Theorem, version 1.20):**
For every global Coulomb minimizer of size `N` on `S²` and every triangulation of its convex-hull
faces by arbitrary diagonals, there is a global constant `C > 0` such that for every nonempty open
patch `U` of `S²`, there exist `c(U) > 0` and `N₀(U)` such that for all `N ≥ N₀(U)`, the number of
vertices in `U` of degree `< 6` and the number of degree `> 6` each lie in `[c(U) √N, C √N]`,
uniformly in the minimizer and triangulation.

All external inputs are explicit typed hypotheses (`OxfordInputs T` for Oxford `a1373260`
`Imported.penalty` and `Verified.minimum_energy`, and `ClassicalAnalyticInputs` for classical
3D Poisson representation, Ahlfors–Bers–Beurling / Zhang §6.1 equilateral curvature, and 2D
planar disk Fourier decay / Plancherel). Zero custom axioms are used.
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
              ((defectAbove6 U x.val τ).card : ℝ) ≤ C * Real.sqrt (N : ℝ) := by
  obtain ⟨C, hC, hup_ev⟩ := Sec2Metric.upper_defect_counts hOx hCl.poisson
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hup_ev
  refine ⟨C, hC, fun U hU_open ⟨p₀, hp₀U, hp₀S⟩ => ?_⟩
  have hp₀_norm : ‖p₀‖ = 1 := by simpa [Metric.mem_sphere] using hp₀S
  obtain ⟨fr, hfr⟩ := exists_orthoFrame p₀ hp₀_norm
  have hzero : stereoMap fr 0 = p₀ := by
    simp [stereoMap, hfr]
  have hpre_open : IsOpen ((stereoMap fr) ⁻¹' U) := hU_open.preimage (continuous_stereoMap fr)
  have hzero_mem : (0 : ℂ) ∈ (stereoMap fr) ⁻¹' U := by
    change stereoMap fr 0 ∈ U
    rw [hzero]
    exact hp₀U
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 hzero_mem
  let R : ℝ := min r (1 / 4)
  have hR : 0 < R := lt_min hr_pos (by norm_num)
  have hR1 : R < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hchart : stereoMap fr '' Metric.ball (0 : ℂ) R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨c_lo, N₂, hc_lo, hlo⟩ :=
    Sec4TwoSign.lower_defect_counts_of_conformal hOx hCl.poisson hCl.beltrami hCl.fourier
      fr R hR hR1 U hchart
  refine ⟨c_lo, max N₁ N₂, hc_lo, fun N hN x τ => ?_⟩
  have hlow := hlo N (le_of_max_le_right hN) x τ
  have hup := hN₁ N (le_of_max_le_left hN) x τ
  have hsub_below : defectBelow6 U x.val τ ⊆ Finset.univ.filter fun i => τ.degree i ≠ 6 := by
    intro i hi
    simp only [defectBelow6, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.ne_of_lt hi.2
  have hsub_above : defectAbove6 U x.val τ ⊆ Finset.univ.filter fun i => τ.degree i ≠ 6 := by
    intro i hi
    simp only [defectAbove6, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (Nat.ne_of_lt hi.2).symm
  refine ⟨hlow.1, ?_, hlow.2, ?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_le_card hsub_below)).trans hup
  · exact (Nat.cast_le.mpr (Finset.card_le_card hsub_above)).trans hup

end ThomsonDefects.Paper
