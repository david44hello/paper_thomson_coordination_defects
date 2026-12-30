-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Proofs.Sec2Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 3: Quantitative Conformal Comparison

Formalizes Section 3 of this paper:
1. Smooth stereographic curvature identity `-Δ (log q) = q²` for `q(z) = 2 / (1 + |z|²)`.
2. Integration by parts for `laplacian2D` against smooth compactly supported test functions.
3. Dyadic radial-kernel estimates on `ℂ`.
4. Inverting `I - μ ℬ` on `L²` and `L^p` (`p > 2`) gives `∫ (|t|² + |s|² + |t|^p + |s|^p) ≤ C h`.
5. Cauchy transform bounds give `‖Φ z - z‖ ≤ R/8` and `∫_{B(0, R)} ‖Φ z - z‖² ≤ C h`.
6. Weighted change of variables with `J_Φ` and the `x log² x` estimate give
   `‖u - log q‖_{L²(B(0, R/2))}² ≤ C h`.
7. Combining with Zhang §6.1's curvature identity yields
   `-Δ (u - log q) = (π/3) ∑_i (6 - d_i) δ_{Φ(x_i)} - q²` on `B(0, R/2)`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec3Conformal

open Filter Topology MeasureTheory Real
open scoped ENNReal ContDiff Classical

private lemma ofReal_norm_eq_eNorm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma contDiff_deriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun x => fderiv ℝ f x 1 := by
    funext x; rw [fderiv_eq_smul_deriv]; simp
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-! ### 1. Stereographic Curvature Identity `-Δ(log q) = q²` -/

private lemma hasDerivAt_log_inv_quad (a b : ℝ) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (2 / (b + (a + s) ^ 2)))
      (-(2 * (a + t)) / (b + (a + t) ^ 2)) t := by
  have hden : 0 < b + (a + t) ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => b + (a + s) ^ 2) (2 * (a + t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => a + s) 1 t := (hasDerivAt_id t).const_add a
    have hsq : HasDerivAt (fun s : ℝ => (a + s) ^ 2) (2 * (a + t) ^ (2 - 1) * 1) t :=
      hlin.pow 2
    simpa [mul_one, pow_one] using hsq.const_add b
  have h2 : HasDerivAt (fun s : ℝ => Real.log (b + (a + s) ^ 2))
      (2 * (a + t) / (b + (a + t) ^ 2)) t := h1.log hden.ne'
  have heq : (fun s : ℝ => Real.log (2 / (b + (a + s) ^ 2))) =
      fun s => Real.log 2 - Real.log (b + (a + s) ^ 2) := by
    funext s
    have hs : 0 < b + (a + s) ^ 2 := by positivity
    exact Real.log_div (by norm_num) hs.ne'
  rw [heq]
  have h3 := (hasDerivAt_const t (Real.log 2)).sub h2
  convert h3 using 1
  ring

private lemma iteratedDeriv2_log_inv_quad (a b : ℝ) (hb : 0 < b) :
    iteratedDeriv 2 (fun s : ℝ => Real.log (2 / (b + (a + s) ^ 2))) 0 =
      (-2 * b + 2 * a ^ 2) / (b + a ^ 2) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun s : ℝ => Real.log (2 / (b + (a + s) ^ 2))) =
      fun s => -(2 * (a + s)) / (b + (a + s) ^ 2) := by
    funext s
    exact (hasDerivAt_log_inv_quad a b hb s).deriv
  rw [hderiv]
  have hden : 0 < b + (a + 0) ^ 2 := by positivity
  have hnum : HasDerivAt (fun s : ℝ => -(2 * (a + s))) (-2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => a + s) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add a
    simpa using (hlin.const_mul (-2))
  have hden_d : HasDerivAt (fun s : ℝ => b + (a + s) ^ 2) (2 * a) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => a + s) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add a
    simpa using (hlin.pow 2).const_add b
  have hdiv : HasDerivAt (fun s : ℝ => -(2 * (a + s)) / (b + (a + s) ^ 2))
      ((-2 * (b + (a + 0) ^ 2) - -(2 * (a + 0)) * (2 * a)) / (b + (a + 0) ^ 2) ^ 2) 0 :=
    hnum.div hden_d hden.ne'
  rw [hdiv.deriv]
  ring

/-- Concrete stereographic curvature identity: `-Δ (log q(z)) = q(z)²` for `q(z) = 2/(1+|z|²)`. -/
theorem stereo_log_laplacian (z : ℂ) :
    -laplacian2D (fun w => Real.log (stereoQ w)) z = (stereoQ z) ^ 2 := by
  unfold laplacian2D
  have hfx : (fun t : ℝ => Real.log (stereoQ (z + (t : ℂ)))) =
      fun t : ℝ => Real.log (2 / ((1 + z.im ^ 2) + (z.re + t) ^ 2)) := by
    funext t
    unfold stereoQ
    have hns : Complex.normSq (z + (t : ℂ)) = (z.re + t) ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns]; congr 2; ring
  have hfy : (fun t : ℝ => Real.log (stereoQ (z + (t : ℂ) * Complex.I))) =
      fun t : ℝ => Real.log (2 / ((1 + z.re ^ 2) + (z.im + t) ^ 2)) := by
    funext t
    unfold stereoQ
    have hns : Complex.normSq (z + (t : ℂ) * Complex.I) = z.re ^ 2 + (z.im + t) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns]; congr 2; ring
  rw [hfx, hfy,
    iteratedDeriv2_log_inv_quad z.re (1 + z.im ^ 2) (by positivity),
    iteratedDeriv2_log_inv_quad z.im (1 + z.re ^ 2) (by positivity)]
  unfold stereoQ
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply]; ring
  rw [hns]
  have h1 : 1 + z.im ^ 2 + z.re ^ 2 = 1 + (z.re ^ 2 + z.im ^ 2) := by ring
  have h2 : 1 + z.re ^ 2 + z.im ^ 2 = 1 + (z.re ^ 2 + z.im ^ 2) := by ring
  rw [h1, h2]
  field_simp [show 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 by positivity]
  ring

/-! ### 2. Integration by Parts for `laplacian2D` -/

private lemma hasDerivAt_shift_re {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (w + (s : ℂ))) (fderiv ℝ f (w + (t : ℂ)) (1 : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add w
  have h2 : HasFDerivAt f (fderiv ℝ f (w + (t : ℂ))) (w + (t : ℂ)) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  exact h2.comp_hasDerivAt t h1

private lemma hasDerivAt_shift_im {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (w + (s : ℂ) * Complex.I))
      (fderiv ℝ f (w + (t : ℂ) * Complex.I) Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa using (h0.mul_const Complex.I).const_add w
  have h2 : HasFDerivAt f (fderiv ℝ f (w + (t : ℂ) * Complex.I)) (w + (t : ℂ) * Complex.I) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  exact h2.comp_hasDerivAt t h1

private lemma contDiff_log_stereoQ : ContDiff ℝ ∞ (fun w : ℂ => Real.log (stereoQ w)) := by
  have hns : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have heq : (fun w : ℂ => Complex.normSq w) = fun w => w.re * w.re + w.im * w.im := by
      funext w; simp [Complex.normSq_apply]
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hq : ContDiff ℝ ∞ stereoQ :=
    contDiff_const.div (contDiff_const.add hns) fun w => by
      have := Complex.normSq_nonneg w; positivity
  exact hq.log fun w => (Witnesses.stereoQ_pos w).ne'

/-- 1D integration by parts twice on `ℝ` when `v` vanishes for `|x| ≥ M`. -/
private lemma integral_ibp2_real {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {M : ℝ} (hM : 0 < M) (hsupp : ∀ x : ℝ, M ≤ |x| → v x = 0) :
    ∫ x : ℝ, u x * iteratedDeriv 2 v x = ∫ x : ℝ, iteratedDeriv 2 u x * v x := by
  have hsupp_d1 : ∀ x : ℝ, M < |x| → deriv v x = 0 := by
    intro x hx
    have hnhds : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact hsupp y hy.le
    exact hnhds.deriv_eq.trans (by simp)
  have hsupp_d2 : ∀ x : ℝ, M < |x| → iteratedDeriv 2 v x = 0 := by
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hnhds : deriv v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact hsupp_d1 y hy
    exact hnhds.deriv_eq.trans (by simp)
  let M1 : ℝ := M + 1
  have hM1 : -M1 ≤ M1 := by simp only [M1]; linarith
  have hlhs_eq : ∫ x : ℝ, u x * iteratedDeriv 2 v x =
      ∫ x in (-M1)..M1, u x * iteratedDeriv 2 v x := by
    rw [intervalIntegral.integral_of_le hM1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hgt : M < |x| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by simp only [M1] at h1; linarith)]; simp only [M1] at h1; linarith
      · rw [abs_of_pos (by simp only [M1] at h2; linarith)]; simp only [M1] at h2; linarith
    simp [hsupp_d2 x hgt]
  have hrhs_eq : ∫ x : ℝ, iteratedDeriv 2 u x * v x =
      ∫ x in (-M1)..M1, iteratedDeriv 2 u x * v x := by
    rw [intervalIntegral.integral_of_le hM1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hge : M ≤ |x| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by simp only [M1] at h1; linarith)]; simp only [M1] at h1; linarith
      · rw [abs_of_pos (by simp only [M1] at h2; linarith)]; simp only [M1] at h2; linarith
    simp [hsupp x hge]
  rw [hlhs_eq, hrhs_eq]
  have hu' : ContDiff ℝ ∞ (deriv u) := contDiff_deriv_real hu
  have hv' : ContDiff ℝ ∞ (deriv v) := contDiff_deriv_real hv
  have hu'' : Continuous (deriv (deriv u)) := (contDiff_deriv_real hu').continuous
  have hv'' : Continuous (deriv (deriv v)) := (contDiff_deriv_real hv').continuous
  have hstep1 : ∫ x in (-M1)..M1, u x * deriv (deriv v) x =
      u M1 * deriv v M1 - u (-M1) * deriv v (-M1) - ∫ x in (-M1)..M1, deriv u x * deriv v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hu.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hv'.differentiable (by simp) x).hasDerivAt)
      (hu'.continuous.intervalIntegrable _ _)
      (hv''.intervalIntegrable _ _)
  have hstep2 : ∫ x in (-M1)..M1, deriv u x * deriv v x =
      deriv u M1 * v M1 - deriv u (-M1) * v (-M1) - ∫ x in (-M1)..M1, deriv (deriv u) x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hu'.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hv.differentiable (by simp) x).hasDerivAt)
      (hu''.intervalIntegrable _ _)
      (hv'.continuous.intervalIntegrable _ _)
  have hM1_gt : M < |M1| := by
    rw [abs_of_pos (by simp only [M1]; linarith)]; simp only [M1]; linarith
  have hnM1_gt : M < |-M1| := by rw [abs_neg]; exact hM1_gt
  have hbd1 : deriv v M1 = 0 := hsupp_d1 M1 hM1_gt
  have hbd2 : deriv v (-M1) = 0 := hsupp_d1 (-M1) hnM1_gt
  have hbd3 : v M1 = 0 := hsupp M1 hM1_gt.le
  have hbd4 : v (-M1) = 0 := hsupp (-M1) hnM1_gt.le
  have heq_v : (fun x => u x * iteratedDeriv 2 v x) = fun x => u x * deriv (deriv v) x := by
    funext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq_u : (fun x => iteratedDeriv 2 u x * v x) = fun x => deriv (deriv u) x * v x := by
    funext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq_v, heq_u, hstep1, hstep2, hbd1, hbd2, hbd3, hbd4]
  ring

private lemma continuous_iteratedDeriv2_re {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ))) 0) := by
  have hf1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ f z (1 : ℂ)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ))) 0) =
      fun w => fderiv ℝ (fun z => fderiv ℝ f z (1 : ℂ)) w (1 : ℂ) := by
    funext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ => f (w + (t : ℂ))) =
        fun t : ℝ => fderiv ℝ f (w + (t : ℂ)) (1 : ℂ) := by
      funext t; exact (hasDerivAt_shift_re hf w t).deriv
    rw [hd1]
    simpa using (hasDerivAt_shift_re hf1 w 0).deriv
  rw [heq]
  exact ((hf1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

private lemma continuous_iteratedDeriv2_im {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) 0) := by
  have hf1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ f z Complex.I) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) 0) =
      fun w => fderiv ℝ (fun z => fderiv ℝ f z Complex.I) w Complex.I := by
    funext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) =
        fun t : ℝ => fderiv ℝ f (w + (t : ℂ) * Complex.I) Complex.I := by
      funext t; exact (hasDerivAt_shift_im hf w t).deriv
    rw [hd1]
    simpa using (hasDerivAt_shift_im hf1 w 0).deriv
  rw [heq]
  exact ((hf1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

/-- 2D integration by parts for `laplacian2D` against `Real.log (stereoQ w)`. -/
private lemma laplacian2D_ibp_stereoQ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) :
    ∫ w : ℂ, Real.log (stereoQ w) * (-laplacian2D ψ w) =
      ∫ w : ℂ, (stereoQ w) ^ 2 * ψ w := by
  let F : ℂ → ℝ := fun w => Real.log (stereoQ w)
  have hF : ContDiff ℝ ∞ F := contDiff_log_stereoQ
  obtain ⟨M, hM_pos, hM_supp⟩ : ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, M ≤ ‖w‖ → ψ w = 0 := by
    obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R₀ 0 + 1, by positivity, fun w hw => ?_⟩
    by_contra hne
    have hmem : w ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ (subset_tsupport ψ hne)
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    have : R₀ ≤ max R₀ 0 := le_max_left _ _
    linarith
  have hsupp_dxx : HasCompactSupport (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    by_contra hnot
    apply hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ (w + (t : ℂ)) = 0 := by
      have hopen : IsOpen {z : ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hcont : Continuous (fun t : ℝ => w + (t : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      filter_upwards [(hopen.preimage hcont).mem_nhds (show M < ‖w + ((0 : ℝ) : ℂ)‖ by simpa using hnot)]
        with t ht
      exact hM_supp _ ht.le
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun s : ℝ => ψ (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hnhds.eventually_nhds] with t ht
      have hteq : (fun s : ℝ => ψ (w + (s : ℂ))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
      exact hteq.deriv_eq.trans (by simp)
    exact hd.deriv_eq.trans (by simp)
  have hsupp_dyy : HasCompactSupport (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    by_contra hnot
    apply hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ (w + (t : ℂ) * Complex.I) = 0 := by
      have hopen : IsOpen {z : ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hcont : Continuous (fun t : ℝ => w + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      filter_upwards [(hopen.preimage hcont).mem_nhds
        (show M < ‖w + ((0 : ℝ) : ℂ) * Complex.I‖ by simpa using hnot)] with t ht
      exact hM_supp _ ht.le
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun s : ℝ => ψ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hnhds.eventually_nhds] with t ht
      have hteq : (fun s : ℝ => ψ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
      exact hteq.deriv_eq.trans (by simp)
    exact hd.deriv_eq.trans (by simp)
  let e := Complex.measurableEquivRealProd
  have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have he_symm_eq : ∀ p : ℝ × ℝ, e.symm p = (⟨p.1, p.2⟩ : ℂ) := fun p => by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd]
  have hto_prod : ∀ g : ℂ → ℝ, ∫ w : ℂ, g w = ∫ p : ℝ × ℝ, g (⟨p.1, p.2⟩ : ℂ) ∂(volume.prod volume) := fun g => by
    have h1 := hmp_symm.integral_comp' g
    rw [← h1]
    simp_rw [he_symm_eq]
  have hint_to_prod : ∀ g : ℂ → ℝ, Integrable g volume →
      Integrable (fun p : ℝ × ℝ => g (⟨p.1, p.2⟩ : ℂ)) (volume.prod volume) := fun g hg => by
    have h := (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
    convert h using 1
    funext p; simp only [Function.comp_apply, he_symm_eq]
  have hint_lx : Integrable (fun w : ℂ => F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0) volume :=
    (hF.continuous.mul (continuous_iteratedDeriv2_re hψ)).integrable_of_hasCompactSupport
      (hsupp_dxx.mul_left)
  have hint_ly : Integrable (fun w : ℂ => F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0) volume :=
    (hF.continuous.mul (continuous_iteratedDeriv2_im hψ)).integrable_of_hasCompactSupport
      (hsupp_dyy.mul_left)
  have hint_rx : Integrable (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ))) 0 * ψ w) volume :=
    ((continuous_iteratedDeriv2_re hF).mul hψ.continuous).integrable_of_hasCompactSupport
      (hsupp.mul_left)
  have hint_ry : Integrable (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ) * Complex.I)) 0 * ψ w) volume :=
    ((continuous_iteratedDeriv2_im hF).mul hψ.continuous).integrable_of_hasCompactSupport
      (hsupp.mul_left)
  have hx_ibp :
      ∫ w : ℂ, F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0 =
      ∫ w : ℂ, iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ))) 0 * ψ w := by
    rw [hto_prod, hto_prod,
      integral_prod_symm _ (hint_to_prod _ hint_lx),
      integral_prod_symm _ (hint_to_prod _ hint_rx)]
    congr 1; funext y
    have hshift_ψ : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ => ψ (⟨x, y⟩ + (t : ℂ))) 0 =
        iteratedDeriv 2 (fun s : ℝ => ψ ⟨s, y⟩) x := fun x => by
      let g : ℝ → ℝ := fun s => ψ ⟨s, y⟩
      have heq : (fun t : ℝ => ψ (⟨x, y⟩ + (t : ℂ))) = fun t => g (x + t) := by
        funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
      rw [heq, iteratedDeriv_comp_const_add 2 g x]; simp [g]
    have hshift_F : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ => F (⟨x, y⟩ + (t : ℂ))) 0 =
        iteratedDeriv 2 (fun s : ℝ => F ⟨s, y⟩) x := fun x => by
      let g : ℝ → ℝ := fun s => F ⟨s, y⟩
      have heq : (fun t : ℝ => F (⟨x, y⟩ + (t : ℂ))) = fun t => g (x + t) := by
        funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
      rw [heq, iteratedDeriv_comp_const_add 2 g x]; simp [g]
    simp_rw [hshift_ψ, hshift_F]
    have hline : ContDiff ℝ ∞ (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
      have heq : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) := by
        funext x; exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact Complex.ofRealCLM.contDiff.add contDiff_const
    exact integral_ibp2_real (hF.comp hline) (hψ.comp hline) hM_pos fun x hx =>
      hM_supp ⟨x, y⟩ (hx.trans (by simpa [Complex.abs_re_le_norm] using Complex.abs_re_le_norm ⟨x, y⟩))
  have hy_ibp :
      ∫ w : ℂ, F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0 =
      ∫ w : ℂ, iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ) * Complex.I)) 0 * ψ w := by
    rw [hto_prod, hto_prod,
      integral_prod _ (hint_to_prod _ hint_ly),
      integral_prod _ (hint_to_prod _ hint_ry)]
    congr 1; funext x
    have hshift_ψ : ∀ y : ℝ, iteratedDeriv 2 (fun t : ℝ => ψ (⟨x, y⟩ + (t : ℂ) * Complex.I)) 0 =
        iteratedDeriv 2 (fun s : ℝ => ψ ⟨x, s⟩) y := fun y => by
      let g : ℝ → ℝ := fun s => ψ ⟨x, s⟩
      have heq : (fun t : ℝ => ψ (⟨x, y⟩ + (t : ℂ) * Complex.I)) = fun t => g (y + t) := by
        funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
      rw [heq, iteratedDeriv_comp_const_add 2 g y]; simp [g]
    have hshift_F : ∀ y : ℝ, iteratedDeriv 2 (fun t : ℝ => F (⟨x, y⟩ + (t : ℂ) * Complex.I)) 0 =
        iteratedDeriv 2 (fun s : ℝ => F ⟨x, s⟩) y := fun y => by
      let g : ℝ → ℝ := fun s => F ⟨x, s⟩
      have heq : (fun t : ℝ => F (⟨x, y⟩ + (t : ℂ) * Complex.I)) = fun t => g (y + t) := by
        funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
      rw [heq, iteratedDeriv_comp_const_add 2 g y]; simp [g]
    simp_rw [hshift_ψ, hshift_F]
    have hline : ContDiff ℝ ∞ (fun y : ℝ => (⟨x, y⟩ : ℂ)) := by
      have heq : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) := by
        funext y; exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact integral_ibp2_real (hF.comp hline) (hψ.comp hline) hM_pos fun y hy =>
      hM_supp ⟨x, y⟩ (hy.trans (by simpa [Complex.abs_im_le_norm] using Complex.abs_im_le_norm ⟨x, y⟩))
  have hlhs : ∫ w : ℂ, F w * (-laplacian2D ψ w) =
      -((∫ w : ℂ, F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0) +
        (∫ w : ℂ, F w * iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0)) := by
    rw [← integral_add hint_lx hint_ly, ← integral_neg]
    congr 1; funext w; unfold laplacian2D; ring
  have hrhs : ∫ w : ℂ, (stereoQ w) ^ 2 * ψ w =
      -((∫ w : ℂ, iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ))) 0 * ψ w) +
        (∫ w : ℂ, iteratedDeriv 2 (fun t : ℝ => F (w + (t : ℂ) * Complex.I)) 0 * ψ w)) := by
    rw [← integral_add hint_rx hint_ry, ← integral_neg]
    congr 1; funext w
    have hlap := stereo_log_laplacian w
    change -laplacian2D F w = (stereoQ w) ^ 2 at hlap
    rw [← hlap]; unfold laplacian2D; ring
  rw [hlhs, hrhs, hx_ibp, hy_ibp]

/-! ### 3. Dyadic Radial Kernel Integral Bound on `ℂ` -/

/-- Dyadic-annulus upper bound for `∫⁻_{B(0, ρ)} ‖w‖^{-α} dw` when `0 < α < 2`. -/
private lemma lintegral_norm_rpow_ball_le {α ρ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hρ : 0 < ρ) :
    ∫⁻ w in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal (‖w‖ ^ (-α)) ≤
      ENNReal.ofReal (Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) / (1 - (2 : ℝ) ^ α / 4)) := by
  let A : ℕ → Set ℂ := fun k =>
    {w : ℂ | ρ / (2 : ℝ) ^ (k + 1) ≤ ‖w‖ ∧ ‖w‖ < ρ / (2 : ℝ) ^ k}
  have hcov : Metric.ball (0 : ℂ) ρ \ {(0 : ℂ)} ⊆ ⋃ k : ℕ, A k := by
    intro w ⟨hwB, hw0⟩
    simp only [Metric.mem_ball, dist_zero_right] at hwB
    simp only [Set.mem_singleton_iff] at hw0
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hgt : 1 < ρ / ‖w‖ := (one_lt_div hpos).mpr hwB
    have hex : ∃ n : ℕ, ρ / ‖w‖ ≤ (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (ρ / ‖w‖)
      refine ⟨n, hn.le.trans ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    let m := Nat.find hex
    have hm_le : ρ / ‖w‖ ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm_le
      linarith
    have hm_gt : (2 : ℝ) ^ (m - 1) < ρ / ‖w‖ :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
    refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hm_pos, div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hpos).mp hm_le
      linarith
    · rw [lt_div_iff₀ (by positivity)]
      have h1 := (lt_div_iff₀ hpos).mp hm_gt
      linarith
  have hzero : ∫⁻ w in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal (‖w‖ ^ (-α)) =
      ∫⁻ w in Metric.ball (0 : ℂ) ρ \ {(0 : ℂ)}, ENNReal.ofReal (‖w‖ ^ (-α)) := by
    have hae : (Metric.ball (0 : ℂ) ρ \ {(0 : ℂ)} : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) ρ :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton (0 : ℂ)))
    rw [Measure.restrict_congr_set hae]
  rw [hzero]
  have hmono : ∫⁻ w in Metric.ball (0 : ℂ) ρ \ {(0 : ℂ)}, ENNReal.ofReal (‖w‖ ^ (-α)) ≤
      ∑' k : ℕ, ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-α)) :=
    (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
  let r : ℝ := (2 : ℝ) ^ α / 4
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := by
    simp only [r, div_lt_one (by norm_num : (0 : ℝ) < 4)]
    calc (2 : ℝ) ^ α < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα2
      _ = 4 := by norm_num
  have hterm : ∀ k : ℕ, ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-α)) ≤
      ENNReal.ofReal (Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) * r ^ k) := by
    intro k
    have hpt : ∀ w ∈ A k, ENNReal.ofReal (‖w‖ ^ (-α)) ≤
        ENNReal.ofReal ((ρ / (2 : ℝ) ^ (k + 1)) ^ (-α)) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      have hlo : 0 < ρ / (2 : ℝ) ^ (k + 1) := by positivity
      exact Real.rpow_le_rpow_of_nonpos hlo hw.1 (by linarith)
    have hsub : A k ⊆ Metric.ball (0 : ℂ) (ρ / (2 : ℝ) ^ k) := by
      intro w hw; simpa [Metric.mem_ball, dist_zero_right] using hw.2
    have h1 : ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-α)) ≤
        ENNReal.ofReal ((ρ / (2 : ℝ) ^ (k + 1)) ^ (-α)) * volume (A k) := by
      calc ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-α))
          ≤ ∫⁻ _ in A k, ENNReal.ofReal ((ρ / (2 : ℝ) ^ (k + 1)) ^ (-α)) :=
            setLIntegral_mono' (by
              have h1 : MeasurableSet {w : ℂ | ρ / (2 : ℝ) ^ (k + 1) ≤ ‖w‖} :=
                (isClosed_le continuous_const continuous_norm).measurableSet
              have h2 : MeasurableSet {w : ℂ | ‖w‖ < ρ / (2 : ℝ) ^ k} :=
                (isOpen_lt continuous_norm continuous_const).measurableSet
              exact h1.inter h2) hpt
        _ = ENNReal.ofReal ((ρ / (2 : ℝ) ^ (k + 1)) ^ (-α)) * volume (A k) := by
            rw [setLIntegral_const]
    have hvol : volume (A k) ≤ ENNReal.ofReal (Real.pi * (ρ / (2 : ℝ) ^ k) ^ 2) := by
      calc volume (A k)
          ≤ volume (Metric.ball (0 : ℂ) (ρ / (2 : ℝ) ^ k)) := measure_mono hsub
        _ = ENNReal.ofReal (ρ / (2 : ℝ) ^ k) ^ 2 * ↑NNReal.pi := Complex.volume_ball _ _
        _ = ENNReal.ofReal (Real.pi * (ρ / (2 : ℝ) ^ k) ^ 2) := by
            rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
              mul_comm, ← ENNReal.ofReal_coe_nnreal]; rfl
    have hmul : ENNReal.ofReal ((ρ / (2 : ℝ) ^ (k + 1)) ^ (-α)) *
        ENNReal.ofReal (Real.pi * (ρ / (2 : ℝ) ^ k) ^ 2) =
        ENNReal.ofReal (Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) * r ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow1 : (ρ / (2 : ℝ) ^ (k + 1)) ^ (-α) =
          ρ ^ (-α) * (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ k := by
        rw [Real.div_rpow hρ.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
          neg_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num)]
        have hnat : ((k + 1 : ℕ) : ℝ) * α = α + (k : ℝ) * α := by push_cast; ring
        rw [hnat, Real.rpow_add (by norm_num), mul_comm (k : ℝ) α, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        ring
      have hpow2 : (ρ / (2 : ℝ) ^ k) ^ 2 = ρ ^ (2 : ℝ) / (4 : ℝ) ^ k := by
        rw [div_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.rpow_two]
      have hrho : ρ ^ (-α) * ρ ^ (2 : ℝ) = ρ ^ (2 - α) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      rw [hpow1, hpow2]
      simp only [r, div_pow]
      calc ρ ^ (-α) * (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ k * (Real.pi * (ρ ^ (2 : ℝ) / (4 : ℝ) ^ k))
          = Real.pi * (2 : ℝ) ^ α * (ρ ^ (-α) * ρ ^ (2 : ℝ)) * (((2 : ℝ) ^ α) ^ k / (4 : ℝ) ^ k) := by ring
        _ = Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) * (((2 : ℝ) ^ α) ^ k / (4 : ℝ) ^ k) := by rw [hrho]
    exact h1.trans ((mul_le_mul_right hvol _).trans hmul.le)
  have hsum_real : Summable (fun k : ℕ => Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have htsum_eq : ∑' k : ℕ, ENNReal.ofReal (Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) * r ^ k) =
      ENNReal.ofReal (Real.pi * (2 : ℝ) ^ α * ρ ^ (2 - α) / (1 - r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real,
      tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, div_eq_mul_inv]
  exact hmono.trans ((tsum_le_tsum hterm).trans htsum_eq.le)

/-! ### 4. Elementary Analytic Bounds (`log stereoQ` Lipschitz and `x log² x`) -/

/-- `w ↦ Real.log (stereoQ w)` is globally 1-Lipschitz on `ℂ`. -/
private lemma abs_log_stereoQ_sub_le (z w : ℂ) :
    |Real.log (stereoQ z) - Real.log (stereoQ w)| ≤ ‖z - w‖ := by
  have hq : ∀ u : ℂ, Real.log (stereoQ u) = Real.log 2 - Real.log (1 + ‖u‖ ^ 2) := fun u => by
    unfold stereoQ
    rw [Complex.normSq_eq_norm_sq, Real.log_div (by norm_num) (by positivity)]
  rw [hq z, hq w]
  have hsub : Real.log 2 - Real.log (1 + ‖z‖ ^ 2) - (Real.log 2 - Real.log (1 + ‖w‖ ^ 2)) =
      Real.log (1 + ‖w‖ ^ 2) - Real.log (1 + ‖z‖ ^ 2) := by ring
  rw [hsub]
  let f : ℝ → ℝ := fun r => Real.log (1 + r ^ 2)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (2 * r / (1 + r ^ 2)) r := fun r => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add (1 : ℝ)
    exact h1.log (by positivity)
  have hf_norm : ∀ r : ℝ, ‖2 * r / (1 + r ^ 2)‖ ≤ (1 : ℝ) := fun r => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 1 + r ^ 2 by positivity),
      div_le_one (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  have hlip : ‖f ‖w‖ - f ‖z‖‖ ≤ 1 * ‖‖w‖ - ‖z‖‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hf_deriv r).hasDerivWithinAt) (fun r _ => hf_norm r) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  exact hlip.trans ((abs_norm_sub_norm_le w z).trans (by rw [norm_sub_rev]))

private lemma mul_log_sq_le_small {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    x * (Real.log x) ^ 2 ≤ 16 * (x - 1) ^ 2 := by
  by_cases h1 : x ≤ 1 / 2
  · have hlog : |Real.log x| ≤ 2 * Real.sqrt (x⁻¹) := by
      rw [abs_of_nonpos (Real.log_nonpos hx0.le (by linarith))]
      have hsq : 0 < Real.sqrt (x⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr hx0)
      have h2 : -Real.log x = 2 * Real.log (Real.sqrt (x⁻¹)) := by
        rw [← Real.log_inv, Real.log_sqrt (inv_nonneg.mpr hx0.le)]; ring
      rw [h2]
      have hle : Real.log (Real.sqrt (x⁻¹)) ≤ Real.sqrt (x⁻¹) :=
        (Real.log_le_sub_one_of_pos hsq).trans (by linarith)
      linarith
    have hsq_le : (Real.log x) ^ 2 ≤ 4 * x⁻¹ := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hx0.le)] at h
      linarith
    have hx_le : x * (Real.log x) ^ 2 ≤ 4 := by
      have := mul_le_mul_of_nonneg_left hsq_le hx0.le
      have hcancel : x * (4 * x⁻¹) = 4 := by field_simp [hx0.ne']
      linarith
    nlinarith
  · push Not at h1
    by_cases hle1 : x ≤ 1
    · have hlog : 0 ≤ -Real.log x ∧ -Real.log x ≤ 2 * (1 - x) := by
        refine ⟨neg_nonneg.mpr (Real.log_nonpos hx0.le hle1), ?_⟩
        rw [← Real.log_inv]
        have hstep := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
        have hfrac : x⁻¹ - 1 ≤ 2 * (1 - x) := by
          rw [inv_eq_one_div, sub_le_iff_le_add]
          rw [div_le_iff₀ hx0]
          nlinarith
        linarith
      have hsq : (Real.log x) ^ 2 ≤ 4 * (x - 1) ^ 2 := by
        nlinarith [sq_nonneg (-Real.log x)]
      nlinarith [sq_nonneg (Real.log x)]
    · push Not at hle1
      have hlog : 0 ≤ Real.log x ∧ Real.log x ≤ x - 1 :=
        ⟨Real.log_nonneg hle1.le, Real.log_le_sub_one_of_pos hx0⟩
      have hsq : (Real.log x) ^ 2 ≤ (x - 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log x)]

private lemma mul_log_sq_le_large {p x : ℝ} (hp : 2 < p) (hx2 : 2 < x) :
    x * (Real.log x) ^ 2 ≤
      ((2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2) * (x - 1) ^ (p / 2) := by
  have hx0 : 0 < x := by linarith
  let ε : ℝ := (p - 2) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  have hlog : 0 ≤ Real.log x ∧ Real.log x ≤ x ^ ε / ε := by
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have hrpow : Real.log (x ^ ε) = ε * Real.log x := Real.log_rpow hx0 ε
    have hle : Real.log (x ^ ε) ≤ x ^ ε :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)).trans (by linarith)
    rw [le_div_iff₀ hε]
    linarith
  have hsq : (Real.log x) ^ 2 ≤ (x ^ ε) ^ 2 / ε ^ 2 := by
    have h := pow_le_pow_left₀ hlog.1 hlog.2 2
    rwa [div_pow] at h
  have hpow : x * (x ^ ε) ^ 2 = x ^ (p / 2) := by
    rw [← Real.rpow_natCast (x ^ ε) 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_one_add' hx0.le (by positivity)]
    congr 1; simp only [ε]; push_cast; ring
  have hx_le : x ^ (p / 2) ≤ (2 : ℝ) ^ (p / 2) * (x - 1) ^ (p / 2) := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow hx0.le (by linarith) (by positivity)
  calc x * (Real.log x) ^ 2
      ≤ x * ((x ^ ε) ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left hsq hx0.le
    _ = x ^ (p / 2) / ε ^ 2 := by rw [← mul_div_assoc, hpow]
    _ ≤ ((2 : ℝ) ^ (p / 2) * (x - 1) ^ (p / 2)) / ε ^ 2 :=
        div_le_div_of_nonneg_right hx_le (by positivity)
    _ = ((2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2) * (x - 1) ^ (p / 2) := by
        simp only [ε]; ring

/-- Key pointwise Jacobian-log estimate: for `p > 2` and `s, t : ℂ` with `J = ‖1 + s‖² - ‖t‖² > 0`,
`J (log J)²` is controlled solely by `‖s‖²`, `‖t‖²`, and `‖s‖^p`. -/
private lemma jac_log_sq_bound {p : ℝ} (hp : 2 < p) (s t : ℂ)
    (hJ : 0 < ‖1 + s‖ ^ 2 - ‖t‖ ^ 2) :
    let J := ‖1 + s‖ ^ 2 - ‖t‖ ^ 2
    J * (Real.log J) ^ 2 ≤
      240 * ‖s‖ ^ 2 + 48 * ‖t‖ ^ 2 +
        ((2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2 * (7 : ℝ) ^ (p / 2)) * ‖s‖ ^ p := by
  intro J
  have h1s : ‖1 + s‖ ^ 2 = 1 + 2 * s.re + ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hJ_sub : J - 1 = 2 * s.re + ‖s‖ ^ 2 - ‖t‖ ^ 2 := by
    simp only [J]; linarith
  have hre_le : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hC_hi_nn : 0 ≤ (2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2 * (7 : ℝ) ^ (p / 2) := by positivity
  by_cases hJ2 : J ≤ 2
  · have hsmall := mul_log_sq_le_small hJ hJ2
    have hdiff_le1 : |J - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have habs_le : |J - 1| ≤ 2 * ‖s‖ + ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
      rw [hJ_sub]
      have h1 : |2 * s.re + ‖s‖ ^ 2 - ‖t‖ ^ 2| ≤ |2 * s.re| + |‖s‖ ^ 2| + |‖t‖ ^ 2| := by
        calc |2 * s.re + ‖s‖ ^ 2 - ‖t‖ ^ 2|
            ≤ |2 * s.re + ‖s‖ ^ 2| + |‖t‖ ^ 2| := abs_sub _ _
          _ ≤ |2 * s.re| + |‖s‖ ^ 2| + |‖t‖ ^ 2| := by linarith [abs_add_le (2 * s.re) (‖s‖ ^ 2)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖s‖),
        abs_of_nonneg (sq_nonneg ‖t‖)] at h1
      linarith
    have hmin_le : |J - 1| ≤ min (2 * ‖s‖) 1 + min (‖s‖ ^ 2) 1 + min (‖t‖ ^ 2) 1 := by
      have hmin_add : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
          min (a + b + c) 1 ≤ min a 1 + min b 1 + min c 1 := fun a b c ha hb hc => by
        by_cases h1 : a ≤ 1
        · by_cases h2 : b ≤ 1
          · by_cases h3 : c ≤ 1
            · rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]; exact min_le_left _ _
            · rw [min_eq_right (le_of_not_ge h3)]; exact (min_le_right _ _).trans (by
                have := le_min ha (show (0 : ℝ) ≤ 1 by norm_num)
                have := le_min hb (show (0 : ℝ) ≤ 1 by norm_num)
                linarith)
          · rw [min_eq_right (le_of_not_ge h2)]; exact (min_le_right _ _).trans (by
              have := le_min ha (show (0 : ℝ) ≤ 1 by norm_num)
              have := le_min hc (show (0 : ℝ) ≤ 1 by norm_num)
              linarith)
        · rw [min_eq_right (le_of_not_ge h1)]; exact (min_le_right _ _).trans (by
            have := le_min hb (show (0 : ℝ) ≤ 1 by norm_num)
            have := le_min hc (show (0 : ℝ) ≤ 1 by norm_num)
            linarith)
      calc |J - 1| = min |J - 1| 1 := (min_eq_left hdiff_le1).symm
        _ ≤ min (2 * ‖s‖ + ‖s‖ ^ 2 + ‖t‖ ^ 2) 1 := min_le_min_right 1 habs_le
        _ ≤ min (2 * ‖s‖) 1 + min (‖s‖ ^ 2) 1 + min (‖t‖ ^ 2) 1 :=
            hmin_add _ _ _ (by positivity) (sq_nonneg _) (sq_nonneg _)
    have hsq_le : (J - 1) ^ 2 ≤ 15 * ‖s‖ ^ 2 + 3 * ‖t‖ ^ 2 := by
      have h1 : (J - 1) ^ 2 ≤ (min (2 * ‖s‖) 1 + min (‖s‖ ^ 2) 1 + min (‖t‖ ^ 2) 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmin_le 2
      have h3 : (min (2 * ‖s‖) 1 + min (‖s‖ ^ 2) 1 + min (‖t‖ ^ 2) 1) ^ 2 ≤
          3 * ((min (2 * ‖s‖) 1) ^ 2 + (min (‖s‖ ^ 2) 1) ^ 2 + (min (‖t‖ ^ 2) 1) ^ 2) := by
        nlinarith [sq_nonneg (min (2 * ‖s‖) 1 - min (‖s‖ ^ 2) 1),
          sq_nonneg (min (2 * ‖s‖) 1 - min (‖t‖ ^ 2) 1),
          sq_nonneg (min (‖s‖ ^ 2) 1 - min (‖t‖ ^ 2) 1)]
      have hm1 : (min (2 * ‖s‖) 1) ^ 2 ≤ 4 * ‖s‖ ^ 2 := by
        have := pow_le_pow_left₀ (le_min (by positivity) (by norm_num)) (min_le_left (2 * ‖s‖) 1) 2
        linarith
      have hm2 : (min (‖s‖ ^ 2) 1) ^ 2 ≤ ‖s‖ ^ 2 := by
        have hnn : 0 ≤ min (‖s‖ ^ 2) 1 := le_min (sq_nonneg _) (by norm_num)
        nlinarith [min_le_left (‖s‖ ^ 2) 1, min_le_right (‖s‖ ^ 2) 1]
      have hm3 : (min (‖t‖ ^ 2) 1) ^ 2 ≤ ‖t‖ ^ 2 := by
        have hnn : 0 ≤ min (‖t‖ ^ 2) 1 := le_min (sq_nonneg _) (by norm_num)
        nlinarith [min_le_left (‖t‖ ^ 2) 1, min_le_right (‖t‖ ^ 2) 1]
      linarith
    have hrpow_nn : 0 ≤ ‖s‖ ^ p := Real.rpow_nonneg (norm_nonneg s) p
    nlinarith [mul_nonneg hC_hi_nn hrpow_nn]
  · push Not at hJ2
    have hlarge := mul_log_sq_le_large hp hJ2
    have hJ_le_s : J - 1 ≤ 2 * ‖s‖ + ‖s‖ ^ 2 := by
      have : s.re ≤ ‖s‖ := (le_abs_self s.re).trans hre_le
      nlinarith [sq_nonneg ‖t‖]
    have hs_gt : (1 : ℝ) / 3 < ‖s‖ := by
      by_contra hle; push Not at hle
      nlinarith [norm_nonneg s]
    have hJ_le_7 : J - 1 ≤ 7 * ‖s‖ ^ 2 := by nlinarith
    have hpow_le : (J - 1) ^ (p / 2) ≤ (7 : ℝ) ^ (p / 2) * ‖s‖ ^ p := by
      calc (J - 1) ^ (p / 2)
          ≤ (7 * ‖s‖ ^ 2) ^ (p / 2) := Real.rpow_le_rpow (by linarith) hJ_le_7 (by positivity)
        _ = (7 : ℝ) ^ (p / 2) * (‖s‖ ^ 2) ^ (p / 2) := Real.mul_rpow (by positivity) (sq_nonneg _)
        _ = (7 : ℝ) ^ (p / 2) * ‖s‖ ^ p := by
            rw [← Real.rpow_natCast ‖s‖ 2, ← Real.rpow_mul (norm_nonneg s)]
            congr 2; push_cast; ring
    have hstep : ((2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2) * (J - 1) ^ (p / 2) ≤
        ((2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2 * (7 : ℝ) ^ (p / 2)) * ‖s‖ ^ p := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    nlinarith [sq_nonneg ‖s‖, sq_nonneg ‖t‖]

/-! ### 5. Modular Analytic Helpers for `conformal_comparison` -/

/-- Inverting `t = μ + μ s` on `L²` and `L^p`. -/
private lemma beltrami_Lp_bounds {μ : ℂ → ℂ} {R p C_B k_ell B : ℝ}
    (hk_pos : 0 < k_ell) (hk_lt1 : k_ell < 1) (hp2 : 2 < p)
    (hCB_pos : 0 < C_B) (hkCB_lt1 : k_ell * C_B < 1) (hB_nn : 0 ≤ B)
    (hmu_meas : Measurable μ) (hmu_supp : ∀ z, z ∉ Metric.ball (0 : ℂ) R → μ z = 0)
    (hmu_le_k : ∀ z, ‖μ z‖ ≤ k_ell)
    (hmu_L2 : ∫ z in Metric.ball (0 : ℂ) R, ‖μ z‖ ^ 2 ≤ B)
    (sol : PrincipalBeltramiData μ R p C_B) :
    (∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B / (1 - k_ell) ^ 2)) ∧
    (∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B / (1 - k_ell) ^ 2)) ∧
    (∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ p ≤ ENNReal.ofReal (B / (1 - k_ell * C_B) ^ p)) ∧
    (∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ p ≤ ENNReal.ofReal (C_B ^ p * (B / (1 - k_ell * C_B) ^ p))) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hmu_L2_lin : ∫⁻ z : ℂ, ‖μ z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B := by
    have hsplit : ∫⁻ z : ℂ, ‖μ z‖ₑ ^ (2 : ℝ) =
        ∫⁻ z in Metric.ball (0 : ℂ) R, ‖μ z‖ₑ ^ (2 : ℝ) := by
      symm
      refine setLIntegral_eq_of_support_subset fun z hz => ?_
      simp only [Function.mem_support, ne_eq] at hz
      by_contra hnot
      exact hz (by simp [hmu_supp z hnot])
    rw [hsplit]
    have hreal : ∀ z : ℂ, ‖μ z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖μ z‖ ^ 2) := fun z => by
      rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    simp_rw [hreal]
    have hint : IntegrableOn (fun z => ‖μ z‖ ^ 2) (Metric.ball (0 : ℂ) R) volume := by
      refine IntegrableOn.of_bound measure_ball_lt_top (hmu_meas.norm.pow_const 2).aestronglyMeasurable
        (k_ell ^ 2) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmu_le_k z) 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmu_L2
  have hmu_Lp_lin : ∫⁻ z : ℂ, ‖μ z‖ₑ ^ p ≤ ENNReal.ofReal B := by
    have hpt : ∀ z : ℂ, ‖μ z‖ₑ ^ p ≤ ‖μ z‖ₑ ^ (2 : ℝ) := fun z => by
      rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) ((hmu_le_k z).trans hk_lt1.le)
        (by norm_num) hp2.le
    exact (lintegral_mono hpt).trans hmu_L2_lin
  have hmu_s_eLp : ∀ (r : ℝ≥0∞),
      eLpNorm (fun z => μ z * sol.s z) r volume ≤ ENNReal.ofReal k_ell * eLpNorm sol.s r volume := by
    intro r
    have hmono : eLpNorm (fun z => μ z * sol.s z) r volume ≤
        eLpNorm (fun z => (k_ell : ℝ) • sol.s z) r volume := by
      refine eLpNorm_mono_ae (F := ℂ) (G := ℂ)
        (hmu_meas.aestronglyMeasurable.mul sol.s_memL2.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
      exact mul_le_mul_of_nonneg_right (hmu_le_k z) (norm_nonneg _)
    calc eLpNorm (fun z => μ z * sol.s z) r volume
        ≤ eLpNorm (fun z => (k_ell : ℝ) • sol.s z) r volume := hmono
      _ = ‖k_ell‖ₑ * eLpNorm sol.s r volume := eLpNorm_const_smul k_ell sol.s r volume
      _ = ENNReal.ofReal k_ell * eLpNorm sol.s r volume := by
          rw [← ofReal_norm_eq_eNorm (x := k_ell), Real.norm_eq_abs, abs_of_pos hk_pos]
  -- `L²` bound on `sol.t` and `sol.s`.
  have hmu_eLp2 : eLpNorm μ 2 volume ≤ ENNReal.ofReal (Real.sqrt B) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmu_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ z : ℂ, ‖μ z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal B) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hmu_L2_lin (by norm_num)
      _ = ENNReal.ofReal (B ^ (1 / (2 : ℝ))) := ENNReal.ofReal_rpow_of_nonneg hB_nn (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt B) := by rw [Real.sqrt_eq_rpow]
  have ht_L2 : ∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B / (1 - k_ell) ^ 2) := by
    have htri : eLpNorm sol.t 2 volume ≤
        eLpNorm μ 2 volume + ENNReal.ofReal k_ell * eLpNorm sol.s 2 volume := by
      have h1 : eLpNorm sol.t 2 volume = eLpNorm (μ + fun z => μ z * sol.s z) 2 volume :=
        eLpNorm_congr_ae sol.beltrami_ae
      rw [h1]
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_right (hmu_s_eLp 2) _)
    rw [sol.beurling_L2] at htri
    have hmu_fin : eLpNorm μ 2 volume ≠ ⊤ := (hmu_eLp2.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmu_fin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top sol.t_memL2.eLpNorm_lt_top.ne⟩) htri
    rw [ENNReal.toReal_add hmu_fin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sol.t_memL2.eLpNorm_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_pos.le] at htoReal
    have hmu_r : (eLpNorm μ 2 volume).toReal ≤ Real.sqrt B :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu_eLp2).trans_eq
        (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
    have ht_r : (eLpNorm sol.t 2 volume).toReal ≤ Real.sqrt (B / (1 - k_ell) ^ 2) := by
      have h1 : (1 - k_ell) * (eLpNorm sol.t 2 volume).toReal ≤ Real.sqrt B := by linarith
      have h2 : (eLpNorm sol.t 2 volume).toReal ≤ Real.sqrt B / (1 - k_ell) :=
        (le_div_iff₀ (show (0 : ℝ) < 1 - k_ell by linarith)).mpr (by linarith)
      have hsq : Real.sqrt (B / (1 - k_ell) ^ 2) = Real.sqrt B / (1 - k_ell) := by
        rw [Real.sqrt_div hB_nn, Real.sqrt_sq (show (0 : ℝ) ≤ 1 - k_ell by linarith)]
      linarith
    have hle_enn : eLpNorm sol.t 2 volume ≤ ENNReal.ofReal (Real.sqrt (B / (1 - k_ell) ^ 2)) := by
      rw [← ENNReal.ofReal_toReal sol.t_memL2.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal ht_r
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) sol.t_memL2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at hle_enn
    simp only [ENNReal.toReal_ofNat] at hle_enn
    have hpow := ENNReal.rpow_le_rpow hle_enn (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      Real.rpow_two, Real.sq_sqrt (by positivity)] at hpow
    exact hpow
  have hs_L2 : ∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B / (1 - k_ell) ^ 2) := by
    have h1 : eLpNorm sol.s 2 volume = eLpNorm sol.t 2 volume := sol.beurling_L2
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) sol.s_memL2.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) sol.t_memL2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at h1
    simp only [ENNReal.toReal_ofNat] at h1
    have hpow := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) h1
    simp only [← ENNReal.rpow_mul, one_div_mul_cancel (show (2 : ℝ) ≠ 0 by norm_num),
      ENNReal.rpow_one] at hpow
    rw [hpow]; exact ht_L2
  -- `L^p` bound on `sol.t` and `sol.s`.
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hmu_eLpp : eLpNorm μ (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B ^ (1 / p)) := by
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hmu_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
    calc (∫⁻ z : ℂ, ‖μ z‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal B) ^ (1 / p) := ENNReal.rpow_le_rpow hmu_Lp_lin (by positivity)
      _ = ENNReal.ofReal (B ^ (1 / p)) := ENNReal.ofReal_rpow_of_nonneg hB_nn (by positivity)
  have ht_Lp_real : (eLpNorm sol.t (ENNReal.ofReal p) volume).toReal ≤
      (B / (1 - k_ell * C_B) ^ p) ^ (1 / p) := by
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    have htri : eLpNorm sol.t (ENNReal.ofReal p) volume ≤
        eLpNorm μ (ENNReal.ofReal p) volume +
        ENNReal.ofReal k_ell * eLpNorm sol.s (ENNReal.ofReal p) volume := by
      have h1 : eLpNorm sol.t (ENNReal.ofReal p) volume =
          eLpNorm (μ + fun z => μ z * sol.s z) (ENNReal.ofReal p) volume :=
        eLpNorm_congr_ae sol.beltrami_ae
      rw [h1]
      exact (eLpNorm_add_le h1p).trans (add_le_add_right (hmu_s_eLp _) _)
    have hmu_fin : eLpNorm μ (ENNReal.ofReal p) volume ≠ ⊤ :=
      (hmu_eLpp.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmu_fin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top sol.s_memLp.eLpNorm_lt_top.ne⟩) htri
    rw [ENNReal.toReal_add hmu_fin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sol.s_memLp.eLpNorm_lt_top.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_pos.le] at htoReal
    have hmu_r : (eLpNorm μ (ENNReal.ofReal p) volume).toReal ≤ B ^ (1 / p) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu_eLpp).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg hB_nn _))
    have hbeur := sol.beurling_Lp
    have h1 : (1 - k_ell * C_B) * (eLpNorm sol.t (ENNReal.ofReal p) volume).toReal ≤
        B ^ (1 / p) := by nlinarith [hk_pos]
    have h2 : (eLpNorm sol.t (ENNReal.ofReal p) volume).toReal ≤
        B ^ (1 / p) / (1 - k_ell * C_B) :=
      (le_div_iff₀ (show (0 : ℝ) < 1 - k_ell * C_B by linarith)).mpr (by linarith)
    have heq : (B / (1 - k_ell * C_B) ^ p) ^ (1 / p) = B ^ (1 / p) / (1 - k_ell * C_B) := by
      rw [Real.div_rpow hB_nn (Real.rpow_nonneg (show (0 : ℝ) ≤ 1 - k_ell * C_B by linarith) p),
        ← Real.rpow_mul (show (0 : ℝ) ≤ 1 - k_ell * C_B by linarith),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    linarith
  have heLp_p_to_lin : ∀ (f : ℂ → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) (A : ℝ), 0 ≤ A →
      (eLpNorm f (ENNReal.ofReal p) volume).toReal ≤ A ^ (1 / p) →
      ∫⁻ z : ℂ, ‖f z‖ₑ ^ p ≤ ENNReal.ofReal A := by
    intro f hf A hA hle
    have hle_enn : eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (A ^ (1 / p)) := by
      rw [← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hle
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le] at hle_enn
    have hpow := ENNReal.rpow_le_rpow hle_enn hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) hp_pos.le,
      ← Real.rpow_mul hA, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have ht_Lp : ∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ p ≤ ENNReal.ofReal (B / (1 - k_ell * C_B) ^ p) :=
    heLp_p_to_lin sol.t sol.t_memLp _ (by positivity) ht_Lp_real
  have hs_Lp : ∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ p ≤
      ENNReal.ofReal (C_B ^ p * (B / (1 - k_ell * C_B) ^ p)) := by
    have hs_r : (eLpNorm sol.s (ENNReal.ofReal p) volume).toReal ≤
        (C_B ^ p * (B / (1 - k_ell * C_B) ^ p)) ^ (1 / p) := by
      calc (eLpNorm sol.s (ENNReal.ofReal p) volume).toReal
          ≤ C_B * (eLpNorm sol.t (ENNReal.ofReal p) volume).toReal := sol.beurling_Lp
        _ ≤ C_B * (B / (1 - k_ell * C_B) ^ p) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left ht_Lp_real hCB_pos.le
        _ = (C_B ^ p * (B / (1 - k_ell * C_B) ^ p)) ^ (1 / p) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hCB_pos.le p) (by positivity),
              ← Real.rpow_mul hCB_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    exact heLp_p_to_lin sol.s sol.s_memLp _ (by positivity) hs_r
  exact ⟨ht_L2, hs_L2, ht_Lp, hs_Lp⟩

/-- Uniform `L^∞` and `L²(B(0, R))` displacement bounds from the Cauchy transform formula. -/
private lemma cauchy_unif_and_L2_bounds {μ : ℂ → ℂ} {R p C_B B2 Bp : ℝ}
    (hR : 0 < R) (hp2 : 2 < p) (_hB2 : 0 ≤ B2) (hBp : 0 ≤ Bp)
    (sol : PrincipalBeltramiData μ R p C_B)
    (ht_L2 : ∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B2)
    (ht_Lp : ∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ p ≤ ENNReal.ofReal Bp) :
    let q := p / (p - 1)
    let K_q := Real.pi * (2 : ℝ) ^ q * (3 * R) ^ (2 - q) / (1 - (2 : ℝ) ^ q / 4)
    let K_1 := Real.pi * (2 : ℝ) ^ (1 : ℝ) * (2 * R) ^ (2 - (1 : ℝ)) / (1 - (2 : ℝ) ^ (1 : ℝ) / 4)
    (∀ z : ℂ, ‖sol.Φ z - z‖ ≤ (1 / Real.pi) * Bp ^ (1 / p) * K_q ^ (1 / q)) ∧
    (∫⁻ z in Metric.ball (0 : ℂ) R, ‖sol.Φ z - z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((1 / Real.pi ^ 2) * K_1 ^ 2 * B2)) := by
  intro q K_q K_1
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hq_lt2 : q < 2 := by
    simp only [q, div_lt_iff₀ (show (0 : ℝ) < p - 1 by linarith)]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    simp only [q]; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ q / 4 := by
    have hlt : (2 : ℝ) ^ q < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq_lt2
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have h11_pos : 0 < 1 - (2 : ℝ) ^ (1 : ℝ) / 4 := by norm_num
  have hK_q_pos : 0 < K_q := by positivity
  have hK_1_pos : 0 < K_1 := by positivity
  have hKq_bound : ∀ z : ℂ,
      ∫⁻ ζ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖ζ - z‖ ^ (-q)) ≤ ENNReal.ofReal K_q := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * R
    · have hsub : (fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (3 * R) := by
        rintro _ ⟨ζ, hζ, rfl⟩
        simp only [Metric.mem_ball, dist_zero_right] at hζ ⊢
        calc ‖ζ - z‖ ≤ ‖ζ‖ + ‖z‖ := norm_sub_le ζ z
          _ < 3 * R := by linarith
      have htrans : ∫⁻ ζ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖ζ - z‖ ^ (-q)) =
          ∫⁻ w in (fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖w‖ ^ (-q)) := by
        have hmp := measurePreserving_sub_right (volume : Measure ℂ) z
        have h := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight z)
          (fun w => ENNReal.ofReal (‖w‖ ^ (-q))) ((fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R)
        have hpre : (fun ζ : ℂ => ζ - z) ⁻¹' ((fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R) =
            Metric.ball (0 : ℂ) R := Set.preimage_image_eq _ sub_left_injective
        rw [hpre] at h
        exact h
      rw [htrans]
      exact (lintegral_mono_set hsub).trans (lintegral_norm_rpow_ball_le hq_pos hq_lt2 (by positivity))
    · push Not at hz
      have hpt : ∀ ζ ∈ Metric.ball (0 : ℂ) R,
          ENNReal.ofReal (‖ζ - z‖ ^ (-q)) ≤ ENNReal.ofReal (R ^ (-q)) := by
        intro ζ hζ
        simp only [Metric.mem_ball, dist_zero_right] at hζ
        apply ENNReal.ofReal_le_ofReal
        have hge : R ≤ ‖ζ - z‖ := by
          have := norm_sub_norm_le z ζ
          rw [norm_sub_rev] at this
          linarith
        exact Real.rpow_le_rpow_of_nonpos hR hge (by linarith)
      have h1 : ∫⁻ ζ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖ζ - z‖ ^ (-q)) ≤
          ENNReal.ofReal (R ^ (-q)) * volume (Metric.ball (0 : ℂ) R) :=
        (setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt).trans_eq
          (setLIntegral_const (Metric.ball (0 : ℂ) R) _)
      have hvol : volume (Metric.ball (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
        rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR.le, ENNReal.ofReal_mul (by positivity),
          mul_comm, ← ENNReal.ofReal_coe_nnreal]; rfl
      rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hprod : R ^ (-q) * (Real.pi * R ^ 2) = Real.pi * R ^ (2 - q) := by
        rw [← Real.rpow_two R]
        calc R ^ (-q) * (Real.pi * R ^ (2 : ℝ))
            = Real.pi * (R ^ (-q) * R ^ (2 : ℝ)) := by ring
          _ = Real.pi * R ^ (2 - q) := by rw [← Real.rpow_add hR]; congr 2; ring
      rw [hprod]
      simp only [K_q]
      have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := Real.one_le_rpow (by norm_num) hq_pos.le
      have h3r : R ^ (2 - q) ≤ (3 * R) ^ (2 - q) :=
        Real.rpow_le_rpow hR.le (by linarith) (by linarith)
      have hden : 1 - (2 : ℝ) ^ q / 4 ≤ 1 := by
        have : 0 ≤ (2 : ℝ) ^ q / 4 := by positivity
        linarith
      rw [le_div_iff₀ h1q_pos]
      have hstep1 : Real.pi * R ^ (2 - q) * (1 - (2 : ℝ) ^ q / 4) ≤ Real.pi * R ^ (2 - q) :=
        mul_le_of_le_one_right (by positivity) hden
      have hstep2 : Real.pi * R ^ (2 - q) ≤ Real.pi * (2 : ℝ) ^ q * (3 * R) ^ (2 - q) := by
        calc Real.pi * R ^ (2 - q)
            = Real.pi * 1 * R ^ (2 - q) := by ring
          _ ≤ Real.pi * (2 : ℝ) ^ q * (3 * R) ^ (2 - q) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2q Real.pi_pos.le) h3r (by positivity) (by positivity)
      exact hstep1.trans hstep2
  have hK1_bound : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ∫⁻ ζ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) ≤ ENNReal.ofReal K_1 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    have hsub : (fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (2 * R) := by
      rintro _ ⟨ζ, hζ, rfl⟩
      simp only [Metric.mem_ball, dist_zero_right] at hζ ⊢
      calc ‖ζ - z‖ ≤ ‖ζ‖ + ‖z‖ := norm_sub_le ζ z
        _ < 2 * R := by linarith
    have htrans : ∫⁻ ζ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) =
        ∫⁻ w in (fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖w‖ ^ (-(1 : ℝ))) := by
      have hmp := measurePreserving_sub_right (volume : Measure ℂ) z
      have h := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight z)
        (fun w => ENNReal.ofReal (‖w‖ ^ (-(1 : ℝ)))) ((fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R)
      have hpre : (fun ζ : ℂ => ζ - z) ⁻¹' ((fun ζ : ℂ => ζ - z) '' Metric.ball (0 : ℂ) R) =
          Metric.ball (0 : ℂ) R := Set.preimage_image_eq _ sub_left_injective
      rw [hpre] at h
      exact h
    rw [htrans]
    exact (lintegral_mono_set hsub).trans (lintegral_norm_rpow_ball_le zero_lt_one one_lt_two (by positivity))
  constructor
  · intro z
    rw [sol.cauchy_repr z, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hholder : ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ / (ζ - z)‖ₑ ≤
        ENNReal.ofReal (Bp ^ (1 / p) * K_q ^ (1 / q)) := by
      have hrew : ∀ ζ : ℂ, ‖sol.t ζ / (ζ - z)‖ₑ =
          ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := fun ζ => by
        rw [← ofReal_norm_eq_eNorm, norm_div, div_eq_mul_inv, ← Real.rpow_neg_one,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_eNorm]
      simp_rw [hrew]
      have hg_meas : AEMeasurable (fun ζ : ℂ => ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))))
          (volume.restrict (Metric.ball (0 : ℂ) R)) :=
        (((continuous_id.sub continuous_const).norm.measurable.pow_const (-1 : ℝ)).ennreal_ofReal).aemeasurable
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball (0 : ℂ) R)) hpq
        sol.t_memLp.aestronglyMeasurable.eNorm.restrict hg_meas
      have h1 : ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ p ≤ ENNReal.ofReal Bp :=
        (lintegral_mono_set (Set.subset_univ _)).trans (by simpa using ht_Lp)
      have h2 : ∫⁻ ζ in Metric.ball (0 : ℂ) R, (ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ q ≤
          ENNReal.ofReal K_q := by
        have hpow : ∀ ζ : ℂ, (ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ q =
            ENNReal.ofReal (‖ζ - z‖ ^ (-q)) := fun ζ => by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
            ← Real.rpow_mul (norm_nonneg _), neg_one_mul]
        simp_rw [hpow]
        exact hKq_bound z
      calc ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))
          ≤ (∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ ζ in Metric.ball (0 : ℂ) R, (ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ q) ^ (1 / q) := hh
        _ ≤ (ENNReal.ofReal Bp) ^ (1 / p) * (ENNReal.ofReal K_q) ^ (1 / q) :=
            mul_le_mul' (ENNReal.rpow_le_rpow h1 (by positivity))
              (ENNReal.rpow_le_rpow h2 (by positivity))
        _ = ENNReal.ofReal (Bp ^ (1 / p) * K_q ^ (1 / q)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hBp (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hK_q_pos.le (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    have hnorm_int : ‖∫ ζ in Metric.ball (0 : ℂ) R, sol.t ζ / (ζ - z)‖ ≤
        Bp ^ (1 / p) * K_q ^ (1 / q) := by
      have h1 : ENNReal.ofReal ‖∫ ζ in Metric.ball (0 : ℂ) R, sol.t ζ / (ζ - z)‖ ≤
          ENNReal.ofReal (Bp ^ (1 / p) * K_q ^ (1 / q)) := by
        rw [ofReal_norm_eq_eNorm]
        exact (eNorm_integral_le_lintegral_eNorm _).trans hholder
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)] at h2
    calc 1 / Real.pi * ‖∫ ζ in Metric.ball (0 : ℂ) R, sol.t ζ / (ζ - z)‖
        ≤ 1 / Real.pi * (Bp ^ (1 / p) * K_q ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 1 / Real.pi * Bp ^ (1 / p) * K_q ^ (1 / q) := by ring
  · have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖sol.Φ z - z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
          ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := by
      intro z hz
      have hnorm_le : ‖sol.Φ z - z‖ₑ ≤ ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := by
        rw [sol.cauchy_repr z, ← ofReal_norm_eq_eNorm, norm_mul, norm_neg, norm_div, norm_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_right
        have h1 : ENNReal.ofReal ‖∫ ζ in Metric.ball (0 : ℂ) R, sol.t ζ / (ζ - z)‖ ≤
            ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ / (ζ - z)‖ₑ := by
          rw [ofReal_norm_eq_eNorm]
          exact eNorm_integral_le_lintegral_eNorm _
        refine h1.trans (le_of_eq ?_)
        congr 1; funext ζ
        rw [← ofReal_norm_eq_eNorm, norm_div, div_eq_mul_inv, ← Real.rpow_neg_one,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_eNorm]
      have hcs : (∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ (2 : ℝ) ≤
          (∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) *
          ENNReal.ofReal K_1 := by
        have hsplit_fun : ∀ ζ : ℂ, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) =
            (‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ)))) *
            ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ))) := fun ζ => by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_add' (norm_nonneg _) (by norm_num)]
          congr 3; norm_num
        simp_rw [hsplit_fun]
        have hf1 : AEMeasurable (fun ζ : ℂ => ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ))))
            (volume.restrict (Metric.ball (0 : ℂ) R)) :=
          sol.t_memL2.aestronglyMeasurable.eNorm.restrict.mul
            ((((continuous_id.sub continuous_const).norm.measurable.pow_const (-(1 / 2 : ℝ))).ennreal_ofReal).aemeasurable)
        have hf2 : AEMeasurable (fun ζ : ℂ => ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ))))
            (volume.restrict (Metric.ball (0 : ℂ) R)) :=
          (((continuous_id.sub continuous_const).norm.measurable.pow_const (-(1 / 2 : ℝ))).ennreal_ofReal).aemeasurable
        have hbase := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball (0 : ℂ) R)) h22 hf1 hf2
        have hsq := ENNReal.rpow_le_rpow hbase (show (0 : ℝ) ≤ 2 by norm_num)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one] at hsq
        have hpow1 : ∀ ζ : ℂ, (‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ)))) ^ (2 : ℝ) =
            ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := fun ζ => by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
            ← Real.rpow_mul (norm_nonneg _)]
          congr 3; norm_num
        have hpow2 : ∀ ζ : ℂ, (ENNReal.ofReal (‖ζ - z‖ ^ (-(1 / 2 : ℝ)))) ^ (2 : ℝ) =
            ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := fun ζ => by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
            ← Real.rpow_mul (norm_nonneg _)]
          congr 2; norm_num
        simp_rw [hpow1, hpow2] at hsq
        exact hsq.trans (mul_le_mul_right (hK1_bound z hz) _)
      calc ‖sol.Φ z - z‖ₑ ^ (2 : ℝ)
          ≤ (ENNReal.ofReal (1 / Real.pi) *
              ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hnorm_le (by norm_num)
        _ = ENNReal.ofReal (1 / Real.pi ^ 2) *
              (∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
              div_pow, one_pow]
        _ ≤ ENNReal.ofReal (1 / Real.pi ^ 2) *
              ((∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ)))) *
                ENNReal.ofReal K_1) := mul_le_mul_right hcs _
        _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
              ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    have hprod_meas : AEMeasurable
        (Function.uncurry fun (z ζ : ℂ) => ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))))
        ((volume.restrict (Metric.ball (0 : ℂ) R)).prod (volume.restrict (Metric.ball (0 : ℂ) R))) := by
      have h1 : AEMeasurable (fun p : ℂ × ℂ => ‖sol.t p.2‖ₑ ^ (2 : ℝ))
          ((volume.restrict (Metric.ball (0 : ℂ) R)).prod (volume.restrict (Metric.ball (0 : ℂ) R))) :=
        (sol.t_memL2.aestronglyMeasurable.eNorm.restrict.pow_const (2 : ℝ)).comp_snd
      have h2 : AEMeasurable (fun p : ℂ × ℂ => ENNReal.ofReal (‖p.2 - p.1‖ ^ (-(1 : ℝ))))
          ((volume.restrict (Metric.ball (0 : ℂ) R)).prod (volume.restrict (Metric.ball (0 : ℂ) R))) :=
        ((((continuous_snd.sub continuous_fst).norm.measurable.pow_const (-(1 : ℝ))).ennreal_ofReal)).aemeasurable
      exact h1.mul h2
    calc ∫⁻ z in Metric.ball (0 : ℂ) R, ‖sol.Φ z - z‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ z in Metric.ball (0 : ℂ) R,
            ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
              ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
      _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
            ∫⁻ z in Metric.ball (0 : ℂ) R,
              ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
            ∫⁻ ζ in Metric.ball (0 : ℂ) R,
              ∫⁻ z in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖ζ - z‖ ^ (-(1 : ℝ))) := by
          rw [lintegral_lintegral_swap hprod_meas]
      _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
            ∫⁻ ζ in Metric.ball (0 : ℂ) R,
              ‖sol.t ζ‖ₑ ^ (2 : ℝ) *
                ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖z - ζ‖ ^ (-(1 : ℝ))) := by
          congr 1; refine lintegral_congr fun ζ => ?_
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1; refine lintegral_congr fun z => ?_
          rw [norm_sub_rev]
      _ ≤ ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
            ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) * ENNReal.ofReal K_1 := by
          apply mul_le_mul_right
          exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun ζ hζ =>
            mul_le_mul_right (hK1_bound ζ hζ) _
      _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1 ^ 2) *
            ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          have hmul : ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) * ENNReal.ofReal K_1 =
              ENNReal.ofReal (1 / Real.pi ^ 2 * K_1 ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          calc ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) *
                ((∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal K_1)
              = (ENNReal.ofReal (1 / Real.pi ^ 2 * K_1) * ENNReal.ofReal K_1) *
                ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) := by ring
            _ = ENNReal.ofReal (1 / Real.pi ^ 2 * K_1 ^ 2) *
                ∫⁻ ζ in Metric.ball (0 : ℂ) R, ‖sol.t ζ‖ₑ ^ (2 : ℝ) := by rw [hmul]
      _ ≤ ENNReal.ofReal (1 / Real.pi ^ 2 * K_1 ^ 2) * ENNReal.ofReal B2 :=
          mul_le_mul_right ((lintegral_mono_set (Set.subset_univ _)).trans (by simpa using ht_L2)) _
      _ = ENNReal.ofReal ((1 / Real.pi ^ 2) * K_1 ^ 2 * B2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]

/-- Weighted change-of-variables `L²(B(0, R/2))` conformal-factor error bound. -/
private lemma conformal_factor_L2_bound {μ : ℂ → ℂ} {R p C_B M_det B_log B_s2 B_t2 B_sp B_v : ℝ}
    (hR : 0 < R) (hp2 : 2 < p) (hM_det : 0 < M_det)
    (hB_log : 0 ≤ B_log) (hB_s2 : 0 ≤ B_s2) (hB_t2 : 0 ≤ B_t2) (hB_sp : 0 ≤ B_sp) (hB_v : 0 ≤ B_v)
    (sol : PrincipalBeltramiData μ R p C_B)
    (logDet : ℂ → ℝ)
    (hlog_meas : Measurable (fun z : ℂ => if z ∈ Metric.ball (0 : ℂ) R then logDet z - 2 * Real.log (stereoQ z) else 0))
    (hlog_L2 : ∫ z in Metric.ball (0 : ℂ) R, (logDet z - 2 * Real.log (stereoQ z)) ^ 2 ≤ B_log)
    (hlog_le_M : ∀ z ∈ Metric.ball (0 : ℂ) R, |logDet z - 2 * Real.log (stereoQ z)| ≤ M_det)
    (hs_L2 : ∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B_s2)
    (ht_L2 : ∫⁻ z : ℂ, ‖sol.t z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B_t2)
    (hs_Lp : ∫⁻ z : ℂ, ‖sol.s z‖ₑ ^ p ≤ ENNReal.ofReal B_sp)
    (hPhi_unif : ∀ z : ℂ, ‖sol.Φ z - z‖ ≤ R / 8)
    (hPhi_L2 : ∫⁻ z in Metric.ball (0 : ℂ) R, ‖sol.Φ z - z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B_v) :
    let J : ℂ → ℝ := fun z => ‖1 + sol.s z‖ ^ 2 - ‖sol.t z‖ ^ 2
    let u : ℂ → ℝ := fun w => (logDet (sol.Φ.symm w) - Real.log (J (sol.Φ.symm w))) / 2
    let C_hi : ℝ := (2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2 * (7 : ℝ) ^ (p / 2)
    let B_tot : ℝ :=
      2 * B_log + (2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * B_s2 + 48 * B_t2 + C_hi * B_sp + 6 * B_v
    (Metric.ball (0 : ℂ) (R / 2) ⊆ sol.Φ '' Metric.ball (0 : ℂ) R) ∧
    MemLp ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w))) 2 volume ∧
    (∫ w in Metric.ball (0 : ℂ) (R / 2), (u w - Real.log (stereoQ w)) ^ 2 ≤ B_tot) := by
  intro J u C_hi B_tot
  have hp_pos : 0 < p := by linarith
  have hC_hi_pos : 0 < C_hi := by positivity
  have hB_tot_nn : 0 ≤ B_tot := by positivity
  have himage_sub : Metric.ball (0 : ℂ) (R / 2) ⊆ sol.Φ '' Metric.ball (0 : ℂ) R := by
    intro w hw
    refine ⟨sol.Φ.symm w, ?_, sol.Φ.apply_symm_apply w⟩
    simp only [Metric.mem_ball, dist_zero_right] at hw ⊢
    have hdisp := hPhi_unif (sol.Φ.symm w)
    rw [sol.Φ.apply_symm_apply] at hdisp
    have htri : ‖sol.Φ.symm w‖ ≤ ‖w‖ + ‖w - sol.Φ.symm w‖ := by
      have := norm_sub_le w (w - sol.Φ.symm w)
      simpa using this
    linarith
  let s' : ℂ → ℂ := sol.s_memL2.aestronglyMeasurable.mk sol.s
  let t' : ℂ → ℂ := sol.t_memL2.aestronglyMeasurable.mk sol.t
  have hs'_meas : Measurable s' := sol.s_memL2.aestronglyMeasurable.measurable_mk
  have ht'_meas : Measurable t' := sol.t_memL2.aestronglyMeasurable.measurable_mk
  have hs'_ae : sol.s =ᵐ[volume] s' := sol.s_memL2.aestronglyMeasurable.ae_eq_mk
  have ht'_ae : sol.t =ᵐ[volume] t' := sol.t_memL2.aestronglyMeasurable.ae_eq_mk
  let logDetErr : ℂ → ℝ := fun z =>
    if z ∈ Metric.ball (0 : ℂ) R then logDet z - 2 * Real.log (stereoQ z) else 0
  let J' : ℂ → ℝ := fun z => ‖1 + s' z‖ ^ 2 - ‖t' z‖ ^ 2
  have hJ'_meas : Measurable J' :=
    ((measurable_const.add hs'_meas).norm.pow_const 2).sub (ht'_meas.norm.pow_const 2)
  have hq_meas : Measurable stereoQ := by
    unfold stereoQ
    exact measurable_const.div (measurable_const.add Complex.continuous_normSq.measurable)
  let u' : ℂ → ℝ := fun w =>
    (logDetErr (sol.Φ.symm w) + 2 * Real.log (stereoQ (sol.Φ.symm w)) -
      Real.log (J' (sol.Φ.symm w))) / 2
  have hu'_meas : Measurable u' :=
    (((hlog_meas.comp sol.Φ.symm.continuous.measurable).add
      (((hq_meas.comp sol.Φ.symm.continuous.measurable).log).const_mul 2)).sub
      ((hJ'_meas.comp sol.Φ.symm.continuous.measurable).log)).div_const 2
  have hbad_ae : ∀ᵐ z : ℂ, z ∈ Metric.ball (0 : ℂ) R →
      sol.s z = s' z ∧ sol.t z = t' z ∧ 0 < J z := by
    filter_upwards [hs'_ae, ht'_ae, sol.jac_pos_ae] with z hs ht hJ hz
    exact ⟨hs, ht, hJ hz⟩
  have hbad_null : volume {z : ℂ | z ∈ Metric.ball (0 : ℂ) R ∧
      ¬ (sol.s z = s' z ∧ sol.t z = t' z ∧ 0 < J z)} = 0 := by
    rw [ae_iff] at hbad_ae
    convert hbad_ae using 2
    ext z; simp only [Set.mem_ofPred_eq, not_imp]
  obtain ⟨N_bad0, hN_sub0, hN_meas0, hN_vol0⟩ := exists_measurable_superset_of_null hbad_null
  let N_bad : Set ℂ := N_bad0 ∩ Metric.ball (0 : ℂ) R
  have hN_meas : MeasurableSet N_bad := hN_meas0.inter Metric.isOpen_ball.measurableSet
  have hN_vol : volume N_bad = 0 := measure_mono_null Set.inter_subset_left hN_vol0
  have hPhiN_vol : volume (sol.Φ '' N_bad) = 0 := by
    have hcov := sol.change_of_vars N_bad hN_meas Set.inter_subset_right (fun _ => 1) measurable_const
    simp only [setLIntegral_one] at hcov
    rw [hcov, Measure.restrict_eq_zero.mpr hN_vol, lintegral_zero_measure]
  have hu_ae_eq : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : ℂ) (R / 2))), u w = u' w := by
    have hmem : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : ℂ) (R / 2))),
        w ∈ Metric.ball (0 : ℂ) (R / 2) ∧ w ∉ sol.Φ '' N_bad := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hPhiN_vol)] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    filter_upwards [hmem] with w ⟨hwB, hwnot⟩
    obtain ⟨z, hzB, hzΦ⟩ := himage_sub hwB
    have hz_eq : sol.Φ.symm w = z := by rw [← hzΦ, sol.Φ.symm_apply_apply]
    have hz_not_bad : z ∉ N_bad := fun h => hwnot ⟨z, h, hzΦ⟩
    have hgood : sol.s z = s' z ∧ sol.t z = t' z ∧ 0 < J z := by
      by_contra hneg
      exact hz_not_bad ⟨hN_sub0 ⟨hzB, hneg⟩, hzB⟩
    simp only [u, u', logDetErr, J, J', hz_eq, ite_eq_left_iff.mpr fun h => (h hzB).elim,
      hgood.1, hgood.2.1]
    ring
  let E : Set ℂ := sol.Φ.symm '' Metric.ball (0 : ℂ) (R / 2)
  have hE_meas : MeasurableSet E := (sol.Φ.symm.isOpenMap _ Metric.isOpen_ball).measurableSet
  have hE_sub : E ⊆ Metric.ball (0 : ℂ) R := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨z', hz', hz'w⟩ := himage_sub hw
    rwa [← hz'w, sol.Φ.symm_apply_apply]
  have hPhiE : sol.Φ '' E = Metric.ball (0 : ℂ) (R / 2) := by
    ext w
    simp only [E, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩; simpa using hw'
    · intro hw; exact ⟨sol.Φ.symm w, ⟨w, hw, rfl⟩, sol.Φ.apply_symm_apply w⟩
  let f_err : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((u' w - Real.log (stereoQ w)) ^ 2)
  have hf_err_meas : Measurable f_err :=
    ((hu'_meas.sub hq_meas.log).pow_const 2).ennreal_ofReal
  have hL2_lin : ∫⁻ w in Metric.ball (0 : ℂ) (R / 2),
      ENNReal.ofReal ((u w - Real.log (stereoQ w)) ^ 2) ≤ ENNReal.ofReal B_tot := by
    have hcongr1 : ∫⁻ w in Metric.ball (0 : ℂ) (R / 2),
        ENNReal.ofReal ((u w - Real.log (stereoQ w)) ^ 2) =
        ∫⁻ w in sol.Φ '' E, f_err w := by
      rw [hPhiE]
      refine lintegral_congr_ae ?_
      filter_upwards [hu_ae_eq] with w hw
      simp only [f_err, hw]
    rw [hcongr1, sol.change_of_vars E hE_meas hE_sub f_err hf_err_meas]
    have hpt_ae : ∀ᵐ z ∂(volume.restrict E),
        f_err (sol.Φ z) * ENNReal.ofReal (J z) ≤
          ENNReal.ofReal (2 * (logDetErr z) ^ 2) +
          ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2) +
          ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2) +
          ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p) +
          ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2) := by
      have hmem : ∀ᵐ z ∂(volume.restrict E), z ∈ Metric.ball (0 : ℂ) R ∧
          sol.s z = s' z ∧ sol.t z = t' z ∧ 0 < J z := by
        filter_upwards [ae_restrict_mem hE_meas, ae_restrict_of_ae hbad_ae] with z hzE hbad
        exact ⟨hE_sub hzE, hbad (hE_sub hzE)⟩
      filter_upwards [hmem] with z ⟨hzB, hs_eq, ht_eq, hJ_pos⟩
      have hu'_val : u' (sol.Φ z) - Real.log (stereoQ (sol.Φ z)) =
          logDetErr z / 2 - Real.log (J z) / 2 +
            (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) := by
        simp only [u', sol.Φ.symm_apply_apply, J, J', hs_eq, ht_eq]; ring
      have hJ_upper : J z ≤ 2 + 2 * ‖sol.s z‖ ^ 2 := by
        have h1 : ‖1 + sol.s z‖ ≤ 1 + ‖sol.s z‖ := by simpa using norm_add_le (1 : ℂ) (sol.s z)
        have h2 : ‖1 + sol.s z‖ ^ 2 ≤ (1 + ‖sol.s z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (1 + ‖sol.s z‖) ^ 2 ≤ 2 + 2 * ‖sol.s z‖ ^ 2 := by
          nlinarith [sq_nonneg (1 - ‖sol.s z‖)]
        simp only [J]; nlinarith [sq_nonneg ‖sol.t z‖]
      have h3sq : (u' (sol.Φ z) - Real.log (stereoQ (sol.Φ z))) ^ 2 ≤
          3 * ((logDetErr z / 2) ^ 2 + (Real.log (J z) / 2) ^ 2 +
            (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) ^ 2) := by
        rw [hu'_val]
        set a := logDetErr z / 2
        set b := -Real.log (J z) / 2
        set c := Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))
        have h : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have hrew : a - Real.log (J z) / 2 + c = a + b + c := by simp only [b]; ring
        have hb2 : b ^ 2 = (Real.log (J z) / 2) ^ 2 := by simp only [b]; ring
        rw [hrew]; linarith
      have ht1 : (3 / 4 : ℝ) * (logDetErr z) ^ 2 * J z ≤
          2 * (logDetErr z) ^ 2 + 2 * M_det ^ 2 * ‖sol.s z‖ ^ 2 := by
        have hM : (logDetErr z) ^ 2 ≤ M_det ^ 2 := by
          simp only [logDetErr, ite_eq_left_iff.mpr fun h => (h hzB).elim]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hlog_le_M z hzB) 2
        nlinarith [sq_nonneg (logDetErr z), sq_nonneg ‖sol.s z‖, hJ_upper, hJ_pos]
      have ht2 : (3 / 4 : ℝ) * (Real.log (J z)) ^ 2 * J z ≤
          240 * ‖sol.s z‖ ^ 2 + 48 * ‖sol.t z‖ ^ 2 + C_hi * ‖sol.s z‖ ^ p := by
        have hjb := jac_log_sq_bound hp2 (sol.s z) (sol.t z) hJ_pos
        change J z * (Real.log (J z)) ^ 2 ≤
          240 * ‖sol.s z‖ ^ 2 + 48 * ‖sol.t z‖ ^ 2 + C_hi * ‖sol.s z‖ ^ p at hjb
        nlinarith [mul_nonneg hJ_pos.le (sq_nonneg (Real.log (J z)))]
      have ht3 : 3 * (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) ^ 2 * J z ≤
          6 * ‖sol.Φ z - z‖ ^ 2 + 6 * (R / 8) ^ 2 * ‖sol.s z‖ ^ 2 := by
        have hlip : (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) ^ 2 ≤ ‖sol.Φ z - z‖ ^ 2 := by
          rw [← sq_abs, norm_sub_rev]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_log_stereoQ_sub_le z (sol.Φ z)) 2
        have hR8 : ‖sol.Φ z - z‖ ^ 2 ≤ (R / 8) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hPhi_unif z) 2
        nlinarith [sq_nonneg ‖sol.Φ z - z‖, sq_nonneg ‖sol.s z‖, hJ_upper, hJ_pos]
      have hcomb : (u' (sol.Φ z) - Real.log (stereoQ (sol.Φ z))) ^ 2 * J z ≤
          2 * (logDetErr z) ^ 2 +
          (2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2 +
          48 * ‖sol.t z‖ ^ 2 + C_hi * ‖sol.s z‖ ^ p + 6 * ‖sol.Φ z - z‖ ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_right h3sq hJ_pos.le
        have halg : 3 * ((logDetErr z / 2) ^ 2 + (Real.log (J z) / 2) ^ 2 +
            (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) ^ 2) * J z =
            (3 / 4 : ℝ) * (logDetErr z) ^ 2 * J z +
            (3 / 4 : ℝ) * (Real.log (J z)) ^ 2 * J z +
            3 * (Real.log (stereoQ z) - Real.log (stereoQ (sol.Φ z))) ^ 2 * J z := by ring
        linarith
      simp only [f_err]
      rw [← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hcomb
    have hI1 : ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (2 * (logDetErr z) ^ 2) ≤
        ENNReal.ofReal (2 * B_log) := by
      have hint : IntegrableOn (fun z => (logDetErr z) ^ 2) (Metric.ball (0 : ℂ) R) volume := by
        refine IntegrableOn.of_bound measure_ball_lt_top (hlog_meas.pow_const 2).aestronglyMeasurable
          (M_det ^ 2) ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [logDetErr, ite_eq_left_iff.mpr fun h => (h hz).elim]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlog_le_M z hz) 2
      have hcongr : ∫ z in Metric.ball (0 : ℂ) R, (logDetErr z) ^ 2 =
          ∫ z in Metric.ball (0 : ℂ) R, (logDet z - 2 * Real.log (stereoQ z)) ^ 2 := by
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
        simp only [logDetErr, ite_eq_left_iff.mpr fun h => (h hz).elim]
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _),
        hcongr]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hlog_L2) _
    have hI2 : ∫⁻ z in Metric.ball (0 : ℂ) R,
        ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2) ≤
        ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * B_s2) := by
      have hc2 : 0 ≤ 2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2 := by positivity
      simp_rw [ENNReal.ofReal_mul hc2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hrew : ∀ z : ℂ, ENNReal.ofReal (‖sol.s z‖ ^ 2) = ‖sol.s z‖ₑ ^ (2 : ℝ) := fun z => by
        rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      simp_rw [hrew]
      exact mul_le_mul_right ((lintegral_mono_set (Set.subset_univ _)).trans (by simpa using hs_L2)) _
    have hI3 : ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2) ≤
        ENNReal.ofReal (48 * B_t2) := by
      have hc3 : (0 : ℝ) ≤ 48 := by norm_num
      simp_rw [ENNReal.ofReal_mul hc3]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hrew : ∀ z : ℂ, ENNReal.ofReal (‖sol.t z‖ ^ 2) = ‖sol.t z‖ₑ ^ (2 : ℝ) := fun z => by
        rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      simp_rw [hrew]
      exact mul_le_mul_right ((lintegral_mono_set (Set.subset_univ _)).trans (by simpa using ht_L2)) _
    have hI4 : ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p) ≤
        ENNReal.ofReal (C_hi * B_sp) := by
      simp_rw [ENNReal.ofReal_mul hC_hi_pos.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hrew : ∀ z : ℂ, ENNReal.ofReal (‖sol.s z‖ ^ p) = ‖sol.s z‖ₑ ^ p := fun z => by
        rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      simp_rw [hrew]
      exact mul_le_mul_right ((lintegral_mono_set (Set.subset_univ _)).trans (by simpa using hs_Lp)) _
    have hI5 : ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2) ≤
        ENNReal.ofReal (6 * B_v) := by
      have hc5 : (0 : ℝ) ≤ 6 := by norm_num
      simp_rw [ENNReal.ofReal_mul hc5]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hrew : ∀ z : ℂ, ENNReal.ofReal (‖sol.Φ z - z‖ ^ 2) = ‖sol.Φ z - z‖ₑ ^ (2 : ℝ) := fun z => by
        rw [← ofReal_norm_eq_eNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      simp_rw [hrew]
      exact mul_le_mul_right hPhi_L2 _
    have hm2 : AEMeasurable (fun z => ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2))
        (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      (((sol.s_memL2.aestronglyMeasurable.norm.aemeasurable.pow_const 2).const_mul _).ennreal_ofReal).restrict
    have hm3 : AEMeasurable (fun z => ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2))
        (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      (((sol.t_memL2.aestronglyMeasurable.norm.aemeasurable.pow_const 2).const_mul 48).ennreal_ofReal).restrict
    have hm4 : AEMeasurable (fun z => ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p))
        (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      (((sol.s_memLp.aestronglyMeasurable.norm.aemeasurable.pow_const p).const_mul C_hi).ennreal_ofReal).restrict
    have hm5 : AEMeasurable (fun z => ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2))
        (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      ((((sol.Φ.continuous.sub continuous_id).norm.pow 2).const_mul 6).measurable.ennreal_ofReal).aemeasurable
    calc ∫⁻ z in E, f_err (sol.Φ z) * ENNReal.ofReal (J z)
        ≤ ∫⁻ z in E, (ENNReal.ofReal (2 * (logDetErr z) ^ 2) +
            ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2) +
            ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2) +
            ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p) +
            ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2)) := lintegral_mono_ae hpt_ae
      _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) R, (ENNReal.ofReal (2 * (logDetErr z) ^ 2) +
            ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2) +
            ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2) +
            ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p) +
            ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2)) := lintegral_mono_set hE_sub
      _ = (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (2 * (logDetErr z) ^ 2)) +
          (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * ‖sol.s z‖ ^ 2)) +
          (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (48 * ‖sol.t z‖ ^ 2)) +
          (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (C_hi * ‖sol.s z‖ ^ p)) +
          (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (6 * ‖sol.Φ z - z‖ ^ 2)) := by
          rw [lintegral_add_right' _ hm5, lintegral_add_right' _ hm4,
            lintegral_add_right' _ hm3, lintegral_add_right' _ hm2]
      _ ≤ ENNReal.ofReal (2 * B_log) +
          ENNReal.ofReal ((2 * M_det ^ 2 + 240 + 6 * (R / 8) ^ 2) * B_s2) +
          ENNReal.ofReal (48 * B_t2) +
          ENNReal.ofReal (C_hi * B_sp) +
          ENNReal.ofReal (6 * B_v) :=
          add_le_add (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4) hI5
      _ = ENNReal.ofReal B_tot := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hind_aesm : AEStronglyMeasurable
      ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w))) volume := by
    have hmeas : Measurable
        ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u' w - Real.log (stereoQ w))) :=
      (hu'_meas.sub hq_meas.log).indicator Metric.isOpen_ball.measurableSet
    refine hmeas.aestronglyMeasurable.congr ?_
    have h1 := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hu_ae_eq
    filter_upwards [h1] with w hw
    by_cases hwB : w ∈ Metric.ball (0 : ℂ) (R / 2)
    · simp only [Set.indicator_of_mem hwB, hw hwB]
    · simp only [Set.indicator_of_notMem hwB]
  have hind_memL2 : MemLp
      ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w))) 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hind_aesm]
    simp only [ENNReal.toReal_ofNat]
    have hlin_eq : ∫⁻ w : ℂ, ‖(Metric.ball (0 : ℂ) (R / 2)).indicator
        (fun w => u w - Real.log (stereoQ w)) w‖ₑ ^ (2 : ℝ) =
        ∫⁻ w in Metric.ball (0 : ℂ) (R / 2), ENNReal.ofReal ((u w - Real.log (stereoQ w)) ^ 2) := by
      have h1 : ∀ w : ℂ, ‖(Metric.ball (0 : ℂ) (R / 2)).indicator
          (fun w => u w - Real.log (stereoQ w)) w‖ₑ ^ (2 : ℝ) =
          (Metric.ball (0 : ℂ) (R / 2)).indicator
            (fun w => ENNReal.ofReal ((u w - Real.log (stereoQ w)) ^ 2)) w := fun w => by
        by_cases hwB : w ∈ Metric.ball (0 : ℂ) (R / 2)
        · rw [Set.indicator_of_mem hwB, Set.indicator_of_mem hwB, ← ofReal_norm_eq_eNorm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two, Real.norm_eq_abs, sq_abs]
        · rw [Set.indicator_of_notMem hwB, Set.indicator_of_notMem hwB, eNorm_zero,
            ENNReal.zero_rpow_of_pos (by norm_num)]
      simp_rw [h1]
      exact lintegral_indicator Metric.isOpen_ball.measurableSet _
    rw [hlin_eq]
    exact hL2_lin.trans_lt ENNReal.ofReal_lt_top
  have hL2_bochner : ∫ w in Metric.ball (0 : ℂ) (R / 2), (u w - Real.log (stereoQ w)) ^ 2 ≤ B_tot := by
    have haesm_sq : AEStronglyMeasurable (fun w => (u w - Real.log (stereoQ w)) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) := by
      have h1 : AEStronglyMeasurable (fun w => (u' w - Real.log (stereoQ w)) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) :=
        ((hu'_meas.sub hq_meas.log).pow_const 2).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [hu_ae_eq] with w hw; simp [hw]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) haesm_sq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2_lin).trans_eq (ENNReal.toReal_ofReal hB_tot_nn)
  exact ⟨himage_sub, hind_memL2, hL2_bochner⟩

/-- Splitting `∫ (u - log q) * (-Δψ) = ∫ u * (-Δψ) - ∫ (log q) * (-Δψ)` for compactly supported
smooth `ψ` with `tsupport ψ ⊆ B(0, R/2)`. -/
private lemma integral_sub_laplacian2D {R : ℝ} {u : ℂ → ℝ}
    (hind_memL2 : MemLp ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w)))
      2 volume)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (htsupp : tsupport ψ ⊆ Metric.ball (0 : ℂ) (R / 2)) :
    ∫ w : ℂ, (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w) =
      (∫ w : ℂ, u w * (-laplacian2D ψ w)) -
      ∫ w : ℂ, Real.log (stereoQ w) * (-laplacian2D ψ w) := by
  have hlap_cont : Continuous (fun w => -laplacian2D ψ w) :=
    ((continuous_iteratedDeriv2_re hψ).add (continuous_iteratedDeriv2_im hψ)).neg
  have hlap_zero_out : ∀ w, w ∉ Metric.ball (0 : ℂ) (R / 2) → -laplacian2D ψ w = 0 := by
    intro w hw
    have hw_not_tsupp : w ∉ tsupport ψ := fun h => hw (htsupp h)
    have hnhds : ∀ᶠ z in 𝓝 w, ψ z = 0 := notMem_tsupport_iff_eventuallyEq.mp hw_not_tsupp
    have hx0 : iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ))) 0 = 0 := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ (w + (t : ℂ)) = 0 := by
        have hcont : Continuous (fun t : ℝ => w + (t : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        exact (hcont.tendsto 0).eventually (by simpa using hnhds)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ => ψ (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [h0.eventually_nhds] with t ht
        have hteq : (fun s : ℝ => ψ (w + (s : ℂ))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
        exact hteq.deriv_eq.trans (by simp)
      exact hd.deriv_eq.trans (by simp)
    have hy0 : iteratedDeriv 2 (fun t : ℝ => ψ (w + (t : ℂ) * Complex.I)) 0 = 0 := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ψ (w + (t : ℂ) * Complex.I) = 0 := by
        have hcont : Continuous (fun t : ℝ => w + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (hcont.tendsto 0).eventually (by simpa using hnhds)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ => ψ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [h0.eventually_nhds] with t ht
        have hteq : (fun s : ℝ => ψ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
        exact hteq.deriv_eq.trans (by simp)
      exact hd.deriv_eq.trans (by simp)
    unfold laplacian2D; simp [hx0, hy0]
  have hlap_supp : HasCompactSupport (fun w => -laplacian2D ψ w) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R / 2)) fun w hw => by
      by_contra hnot
      exact hw (hlap_zero_out w fun h => hnot (Metric.ball_subset_closedBall h))
  have hint_log : Integrable (fun w : ℂ => Real.log (stereoQ w) * (-laplacian2D ψ w)) volume :=
    (contDiff_log_stereoQ.continuous.mul hlap_cont).integrable_of_hasCompactSupport
      (hlap_supp.mul_left)
  have hint_diff : Integrable (fun w : ℂ => (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w)) volume := by
    obtain ⟨C_lap, hC_lap⟩ := hlap_supp.exists_bound_of_continuous hlap_cont
    have hmul_eq : (fun w : ℂ => (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w)) =
        fun w => (Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w)) w *
          (-laplacian2D ψ w) := by
      funext w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) (R / 2)
      · simp [Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem hw, hlap_zero_out w hw]
    rw [hmul_eq]
    have hind_L1 : Integrable
        ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w))) volume := by
      rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      have hmem2_rest : MemLp (fun w => u w - Real.log (stereoQ w)) 2
          (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) := by
        refine (hind_memL2.restrict (Metric.ball (0 : ℂ) (R / 2))).ae_eq ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
        simp [Set.indicator_of_mem hw]
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact hmem2_rest.integrable (by norm_num)
    refine (hind_L1.norm.const_mul (max C_lap 0)).mono'
      (hind_memL2.aestronglyMeasurable.mul hlap_cont.aestronglyMeasurable) ?_
    filter_upwards with w
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC_lap w).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_u : Integrable (fun w : ℂ => u w * (-laplacian2D ψ w)) volume := by
    have heq : (fun w : ℂ => u w * (-laplacian2D ψ w)) =
        fun w => (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w) +
          Real.log (stereoQ w) * (-laplacian2D ψ w) := by
      funext w; ring
    rw [heq]
    exact hint_diff.add hint_log
  rw [← integral_sub hint_u hint_log]
  congr 1; funext w; ring

/-! ### 6. Main Section 3 Theorem: Quantitative Conformal Comparison -/

/-- Quantitative conformal comparison on the smaller disk `B(0, R/2)`: displacement bound,
`L²` conformal-factor error `O(h)`, and the distributional curvature identity. -/
theorem conformal_comparison {T : ℝ} (hOx : OxfordInputs T)
    (hP : PoissonBallInput) (hB : BeltramiConformalInput)
    (fr : OrthoFrame) (R : ℝ) (hR : 0 < R) (hR1 : R < 1 / 2) :
    ∃ C_conf : ℝ, 0 < C_conf ∧
      ∀ᶠ N in atTop, ∀ (x : Ground N) (τ : HullTriangulation x.val),
        ∃ (Φ : ℂ ≃ₜ ℂ) (u : ℂ → ℝ),
          (∀ z : ℂ, ‖Φ z - z‖ ≤ R / 8) ∧
          MemLp ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun w => u w - Real.log (stereoQ w)))
            2 volume ∧
          (∫ w in Metric.ball (0 : ℂ) (R / 2), (u w - Real.log (stereoQ w)) ^ 2 ≤ C_conf * h N) ∧
          (∀ (ψ : ℂ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Metric.ball (0 : ℂ) (R / 2) →
            ∫ w : ℂ, (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w) =
              (Real.pi / 3) * (∑ i : Fin N,
                if x.val i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R then
                  ((6 : ℝ) - (τ.degree i : ℝ)) * ψ (Φ (stereoInv fr (x.val i)))
                else 0) -
              ∫ w : ℂ, (stereoQ w) ^ 2 * ψ w) := by
  obtain ⟨k_ell, C_met, M_det, hk_pos, hk_lt1, hC_met, hM_det, hmet⟩ :=
    Sec2Metric.equilateral_metric_L2_bound hOx hP fr R hR hR1
  obtain ⟨p, C_B, hp2, hCB_pos, hkCB_lt1, hprin⟩ :=
    hB.principal_exists k_ell R hk_pos hk_lt1 hR
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hq_lt2 : q < 2 := by
    simp only [q, div_lt_iff₀ (show (0 : ℝ) < p - 1 by linarith)]; linarith
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ q / 4 := by
    have hlt : (2 : ℝ) ^ q < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hq_lt2
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have h11_pos : 0 < 1 - (2 : ℝ) ^ (1 : ℝ) / 4 := by norm_num
  let C_2 : ℝ := C_met / (1 - k_ell) ^ 2
  let C_p_t : ℝ := C_met / (1 - k_ell * C_B) ^ p
  let C_p_s : ℝ := C_B ^ p * C_p_t
  let K_q : ℝ := Real.pi * (2 : ℝ) ^ q * (3 * R) ^ (2 - q) / (1 - (2 : ℝ) ^ q / 4)
  let K_1 : ℝ := Real.pi * (2 : ℝ) ^ (1 : ℝ) * (2 * R) ^ (2 - (1 : ℝ)) / (1 - (2 : ℝ) ^ (1 : ℝ) / 4)
  have hC_2_pos : 0 < C_2 := div_pos hC_met (sq_pos_of_pos (by linarith))
  have hC_pt_pos : 0 < C_p_t := div_pos hC_met (Real.rpow_pos_of_pos (by linarith) p)
  have hK_q_pos : 0 < K_q := by positivity
  let C_inf : ℝ := (1 / Real.pi) * C_p_t ^ (1 / p) * K_q ^ (1 / q)
  have hC_inf_pos : 0 < C_inf := by positivity
  let C_v : ℝ := (1 / Real.pi ^ 2) * K_1 ^ 2 * C_2
  let C_hi : ℝ := (2 : ℝ) ^ (p / 2) / ((p - 2) / 4) ^ 2 * (7 : ℝ) ^ (p / 2)
  let C_conf : ℝ :=
    2 * C_met + (2 * M_det ^ 2 + 240 + 48 + 6 * (R / 8) ^ 2) * C_2 + C_hi * C_p_s + 6 * C_v + 1
  have hC_conf_pos : 0 < C_conf := by positivity
  refine ⟨C_conf, hC_conf_pos, ?_⟩
  filter_upwards [hmet, eventually_gt_atTop 0,
    Sec1Mesh.h_tendsto_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < (R / (8 * C_inf)) ^ p by positivity))]
    with N hmetN hN_pos hh_small
  intro x τ
  have hh_pos : 0 < h N := Sec1Mesh.h_pos hN_pos
  obtain ⟨h0_int, hball_cov, hdet_pos, hmu_le_k, hmu_meas, hmu_L2, hlog_L2, hlog_le_M, hlog_meas⟩ :=
    hmetN x τ
  let μ : ℂ → ℂ := meshBeltrami x.val τ fr R
  have hmu_supp : ∀ z, z ∉ Metric.ball (0 : ℂ) R → μ z = 0 := fun z hz => by
    unfold μ meshBeltrami; exact ite_eq_right_iff.mpr fun h => (hz h).elim
  obtain ⟨sol⟩ := hprin μ hmu_meas hmu_supp hmu_le_k
  obtain ⟨ht_L2, hs_L2, ht_Lp, hs_Lp⟩ := beltrami_Lp_bounds hk_pos hk_lt1 hp2 hCB_pos hkCB_lt1
    (by positivity) hmu_meas hmu_supp hmu_le_k hmu_L2 sol
  have hB2_eq : C_met * h N / (1 - k_ell) ^ 2 = C_2 * h N := by simp only [C_2]; ring
  have hBp_eq : C_met * h N / (1 - k_ell * C_B) ^ p = C_p_t * h N := by simp only [C_p_t]; ring
  have hBps_eq : C_B ^ p * (C_met * h N / (1 - k_ell * C_B) ^ p) = C_p_s * h N := by
    simp only [C_p_s, C_p_t]; ring
  rw [hB2_eq] at ht_L2 hs_L2
  rw [hBp_eq] at ht_Lp
  rw [hBps_eq] at hs_Lp
  obtain ⟨hPhi_unif0, hPhi_L2⟩ := cauchy_unif_and_L2_bounds hR hp2 (by positivity) (by positivity)
    sol ht_L2 ht_Lp
  have hPhi_unif : ∀ z : ℂ, ‖sol.Φ z - z‖ ≤ R / 8 := fun z => by
    have h1 : ‖sol.Φ z - z‖ ≤ 1 / Real.pi * (C_p_t * h N) ^ (1 / p) * K_q ^ (1 / q) := hPhi_unif0 z
    have hpow_h : (h N) ^ (1 / p) ≤ R / (8 * C_inf) := by
      calc (h N) ^ (1 / p)
          ≤ ((R / (8 * C_inf)) ^ p) ^ (1 / p) := Real.rpow_le_rpow hh_pos.le hh_small.le (by positivity)
        _ = R / (8 * C_inf) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hprod : 1 / Real.pi * (C_p_t * h N) ^ (1 / p) * K_q ^ (1 / q) =
        C_inf * (h N) ^ (1 / p) := by
      simp only [C_inf, Real.mul_rpow hC_pt_pos.le hh_pos.le]; ring
    have hfinal : C_inf * (h N) ^ (1 / p) ≤ R / 8 := by
      have h2 := mul_le_mul_of_nonneg_left hpow_h hC_inf_pos.le
      have h3 : C_inf * (R / (8 * C_inf)) = R / 8 := by field_simp [hC_inf_pos.ne']
      linarith
    linarith
  have hPhi_L2' : ∫⁻ z in Metric.ball (0 : ℂ) R, ‖sol.Φ z - z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C_v * h N) := by
    convert hPhi_L2 using 2; simp only [C_v]; ring
  let logDet : ℂ → ℝ := fun z => Real.log (Real.sqrt (Matrix.det (equilateralMetric x.val τ fr z)))
  obtain ⟨himage_sub, hind_memL2, hL2_bochner0⟩ := conformal_factor_L2_bound hR hp2 hM_det
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    sol logDet hlog_meas hlog_L2 hlog_le_M hs_L2 ht_L2 hs_Lp hPhi_unif hPhi_L2'
  let J : ℂ → ℝ := fun z => ‖1 + sol.s z‖ ^ 2 - ‖sol.t z‖ ^ 2
  let u : ℂ → ℝ := fun w => (logDet (sol.Φ.symm w) - Real.log (J (sol.Φ.symm w))) / 2
  have hL2_bochner : ∫ w in Metric.ball (0 : ℂ) (R / 2), (u w - Real.log (stereoQ w)) ^ 2 ≤
      C_conf * h N := by
    refine hL2_bochner0.trans ?_
    simp only [C_conf, C_hi]
    nlinarith [hh_pos]
  refine ⟨sol.Φ, u, hPhi_unif, hind_memL2, hL2_bochner, ?_⟩
  intro ψ hψ hsupp htsupp
  have hzhang := hB.zhang_equilateral_curvature x.val x.property.1 τ h0_int fr R p C_B
    hR (by linarith) hball_cov hdet_pos sol ψ hψ hsupp (htsupp.trans himage_sub)
  have hibp := laplacian2D_ibp_stereoQ ψ hψ hsupp
  rw [integral_sub_laplacian2D hind_memL2 ψ hψ htsupp, hzhang, hibp]

end ThomsonDefects.Sec3Conformal
