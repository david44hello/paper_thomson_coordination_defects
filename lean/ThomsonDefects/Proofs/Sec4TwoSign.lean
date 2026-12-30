-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Proofs.Sec3Conformal
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 4: Detecting Both Signs of Coordination Defect

Formalizes Section 4 of this paper:
1. Smooth unit-mass radial mollifier `φ_δ` supported in `B(0, δ/2)` (`δ = K h`) and smoothed disk
   indicators `ψ_{r, δ} = 1_{B(0, r)} * φ_δ`.
2. From unit-disk Fourier decay `O((1 + |ξ|)^{-3/2})`, two-derivative decay of `φ₁`, and
   Plancherel, the `L²` error over centers in `B(0, r₀)` between smoothed charge sum and smoothed
   area is `≤ C h / δ = C / K`.
3. Markov's inequality at `r₁` and `r₁ + 3δ` gives a set `G ⊆ B(0, r₀)` of good centers of area
   `≥ ½ π r₀²` where both smoothed counts lie strictly in `(0, 1)` in charge units.
4. Integer rounding of the intermediate integer sum `S_mid` rules out sign-free annuli
   `(r₁ - δ, r₁ + 4δ)` at every good center.
5. Annulus double-counting yields `≥ c_lo √N` vertices of degree `< 6` and `≥ c_lo √N` vertices
   of degree `> 6` inside `U`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec4TwoSign

open Filter Topology MeasureTheory Real
open scoped ENNReal ContDiff Classical Pointwise

/-! ### 1. Complex Scaling Change-of-Variables & 2D Integration by Parts for Fourier Decay -/

/-- Change of variables `z ↦ a • z` on `ℂ` for `a > 0`: `∫ z, f (a • z) = a⁻¹ ^ 2 • ∫ z, f z`. -/
private lemma integral_comp_smul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (f : ℂ → E) :
    ∫ z : ℂ, f (a • z) = (a⁻¹ ^ 2) • ∫ z : ℂ, f z := by
  let e : ℂ ≃ᵐ ℂ := (Homeomorph.smulOfNeZero a ha.ne').toMeasurableEquiv
  have hmp : MeasurePreserving e volume (ENNReal.ofReal (a⁻¹ ^ 2) • volume) := by
    refine ⟨e.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = a⁻¹ • s := by
      ext z
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne'), inv_inv]
      rfl
    rw [hpre, Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg _)]
  have h := hmp.integral_comp' f
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

private lemma contDiff_deriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun x => fderiv ℝ f x 1 := by
    funext x; rw [fderiv_eq_smul_deriv]; simp
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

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
  have hstep1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -M1) (b := M1)
      (fun x _ => (hu.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hv'.differentiable (by simp) x).hasDerivAt)
      (hu'.continuous.intervalIntegrable _ _)
      (hv''.intervalIntegrable _ _)
  have hstep2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -M1) (b := M1)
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

private lemma iteratedDeriv2_cos_aff (a b : ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.cos (a * t + b)) x = -(a ^ 2) * Real.cos (a * x + b) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => Real.cos (a * t + b)) = fun t => -a * Real.sin (a * t + b) := by
    funext t
    have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    rw [(hlin.cos).deriv]; ring
  rw [hd1]
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  rw [((hlin.sin).const_mul (-a)).deriv]; ring

private lemma iteratedDeriv2_sin_aff (a b : ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.sin (a * t + b)) x = -(a ^ 2) * Real.sin (a * x + b) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ => Real.sin (a * t + b)) = fun t => a * Real.cos (a * t + b) := by
    funext t
    have hlin : HasDerivAt (fun s : ℝ => a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    rw [(hlin.sin).deriv]; ring
  rw [hd1]
  have hlin : HasDerivAt (fun s : ℝ => a * s + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  rw [((hlin.cos).const_mul a).deriv]; ring

private lemma continuous_iteratedDeriv2_re' {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ))) 0) := by
  have hf1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ f z (1 : ℂ)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ))) 0) =
      fun w => fderiv ℝ (fun z => fderiv ℝ f z (1 : ℂ)) w (1 : ℂ) := by
    funext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ => f (w + (t : ℂ))) =
        fun t : ℝ => fderiv ℝ f (w + (t : ℂ)) (1 : ℂ) := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add w
      have h2 : HasDerivAt (fun s : ℝ => f (w + (s : ℂ))) (fderiv ℝ f (w + (t : ℂ)) (1 : ℂ)) t :=
        ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
      exact h2.deriv
    rw [hd1]
    have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) (0 : ℝ) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + (s : ℂ)) (1 : ℂ))
        (fderiv ℝ (fun z => fderiv ℝ f z (1 : ℂ)) (w + ((0 : ℝ) : ℂ)) (1 : ℂ)) (0 : ℝ) :=
      ((hf1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    simpa using h2.deriv
  rw [heq]
  exact ((hf1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

private lemma continuous_iteratedDeriv2_im' {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) 0) := by
  have hf1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ f z Complex.I) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) 0) =
      fun w => fderiv ℝ (fun z => fderiv ℝ f z Complex.I) w Complex.I := by
    funext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ => f (w + (t : ℂ) * Complex.I)) =
        fun t : ℝ => fderiv ℝ f (w + (t : ℂ) * Complex.I) Complex.I := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I t := by
        have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        simpa using (h0.mul_const Complex.I).const_add w
      have h2 : HasDerivAt (fun s : ℝ => f (w + (s : ℂ) * Complex.I))
          (fderiv ℝ f (w + (t : ℂ) * Complex.I) Complex.I) t :=
        ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
      exact h2.deriv
    rw [hd1]
    have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
      simpa using (h0.mul_const Complex.I).const_add w
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (w + (s : ℂ) * Complex.I) Complex.I)
        (fderiv ℝ (fun z => fderiv ℝ f z Complex.I) (w + ((0 : ℝ) : ℂ) * Complex.I) Complex.I) (0 : ℝ) :=
      ((hf1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    simpa using h2.deriv
  rw [heq]
  exact ((hf1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

/-- For any smooth compactly supported `φ : ℂ → ℝ`, `(2π ‖ξ‖)² ‖𝓕φ(ξ)‖ ≤ ∫ |Δφ|`. -/
private lemma fourier2D_laplacian_decay {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D φ ξ‖ ≤ C := by
  obtain ⟨M, hM_pos, hM_supp⟩ : ∃ M : ℝ, 0 < M ∧ ∀ w : ℂ, M ≤ ‖w‖ → φ w = 0 := by
    obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R₀ 0 + 1, by positivity, fun w hw => ?_⟩
    by_contra hne
    have hmem : w ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ (subset_tsupport φ hne)
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    have : R₀ ≤ max R₀ 0 := le_max_left _ _
    linarith
  have hsupp_dxx : HasCompactSupport (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ))) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    by_contra hnot
    apply hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), φ (w + (t : ℂ)) = 0 := by
      have hopen : IsOpen {z : ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hcont : Continuous (fun t : ℝ => w + (t : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      filter_upwards [(hopen.preimage hcont).mem_nhds
        (show M < ‖w + ((0 : ℝ) : ℂ)‖ by simpa using hnot)] with t ht
      exact hM_supp _ ht.le
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun s : ℝ => φ (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hnhds.eventually_nhds] with t ht
      have hteq : (fun s : ℝ => φ (w + (s : ℂ))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
      exact hteq.deriv_eq.trans (by simp)
    exact hd.deriv_eq.trans (by simp)
  have hsupp_dyy : HasCompactSupport (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ) * Complex.I)) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    by_contra hnot
    apply hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), φ (w + (t : ℂ) * Complex.I) = 0 := by
      have hopen : IsOpen {z : ℂ | M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hcont : Continuous (fun t : ℝ => w + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      filter_upwards [(hopen.preimage hcont).mem_nhds
        (show M < ‖w + ((0 : ℝ) : ℂ) * Complex.I‖ by simpa using hnot)] with t ht
      exact hM_supp _ ht.le
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun s : ℝ => φ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hnhds.eventually_nhds] with t ht
      have hteq : (fun s : ℝ => φ (w + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
      exact hteq.deriv_eq.trans (by simp)
    exact hd.deriv_eq.trans (by simp)
  have hlap_cont : Continuous (laplacian2D φ) :=
    (continuous_iteratedDeriv2_re' hφ).add (continuous_iteratedDeriv2_im' hφ)
  have hlap_supp : HasCompactSupport (laplacian2D φ) := hsupp_dxx.add hsupp_dyy
  refine ⟨(∫ z : ℂ, |laplacian2D φ z|) + 1,
    by linarith [integral_nonneg (μ := volume) (fun z : ℂ => abs_nonneg (laplacian2D φ z))], ?_⟩
  intro ξ
  -- Prove `fourier2D (fun z => -laplacian2D φ z) ξ = ((2π ‖ξ‖)^2 : ℂ) * fourier2D φ ξ`.
  let e := Complex.measurableEquivRealProd
  have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have he_symm_eq : ∀ p : ℝ × ℝ, e.symm p = (⟨p.1, p.2⟩ : ℂ) := fun p => by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd]
  have hto_prod : ∀ g : ℂ → ℝ, ∫ w : ℂ, g w = ∫ p : ℝ × ℝ, g (⟨p.1, p.2⟩ : ℂ) ∂(volume.prod volume) := fun g => by
    have h1 := hmp_symm.integral_comp' g
    rw [← h1]; simp_rw [he_symm_eq]
  have hint_to_prod : ∀ g : ℂ → ℝ, Integrable g volume →
      Integrable (fun p : ℝ × ℝ => g (⟨p.1, p.2⟩ : ℂ)) (volume.prod volume) := fun g hg => by
    have h := (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
    convert h using 1
    funext p; simp only [Function.comp_apply, he_symm_eq]
  -- Helper: real-valued 2D IBP against `u(z) = trig(2π ⟨z, ξ⟩)`.
  have hibp_trig : ∀ (u : ℂ → ℝ), Continuous u →
      (∀ x y : ℝ, ContDiff ℝ ∞ (fun s : ℝ => u ⟨s, y⟩)) →
      (∀ x y : ℝ, ContDiff ℝ ∞ (fun s : ℝ => u ⟨x, s⟩)) →
      (∀ x y : ℝ, iteratedDeriv 2 (fun s : ℝ => u ⟨s, y⟩) x = -((2 * Real.pi * ξ.re) ^ 2) * u ⟨x, y⟩) →
      (∀ x y : ℝ, iteratedDeriv 2 (fun s : ℝ => u ⟨x, s⟩) y = -((2 * Real.pi * ξ.im) ^ 2) * u ⟨x, y⟩) →
      ∫ z : ℂ, (-laplacian2D φ z) * u z = (2 * Real.pi * ‖ξ‖) ^ 2 * ∫ z : ℂ, φ z * u z := by
    intro u hu_cont hux huy hdxx hdyy
    have hint_lx : Integrable (fun w : ℂ => u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ))) 0) volume :=
      (hu_cont.mul (continuous_iteratedDeriv2_re' hφ)).integrable_of_hasCompactSupport (hsupp_dxx.mul_left)
    have hint_ly : Integrable (fun w : ℂ => u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ) * Complex.I)) 0) volume :=
      (hu_cont.mul (continuous_iteratedDeriv2_im' hφ)).integrable_of_hasCompactSupport (hsupp_dyy.mul_left)
    have hint_uφ : Integrable (fun w : ℂ => u w * φ w) volume :=
      (hu_cont.mul hφ.continuous).integrable_of_hasCompactSupport (hsupp.mul_left)
    have hx : ∫ w : ℂ, u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ))) 0 =
        -((2 * Real.pi * ξ.re) ^ 2) * ∫ w : ℂ, u w * φ w := by
      rw [hto_prod, hto_prod, integral_prod_symm _ (hint_to_prod _ hint_lx),
        integral_prod_symm _ (hint_to_prod _ hint_uφ), ← integral_const_mul]
      congr 1; funext y
      rw [← integral_const_mul]
      have hshift : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ => φ (⟨x, y⟩ + (t : ℂ))) 0 =
          iteratedDeriv 2 (fun s : ℝ => φ ⟨s, y⟩) x := fun x => by
        let g : ℝ → ℝ := fun s => φ ⟨s, y⟩
        have heq : (fun t : ℝ => φ (⟨x, y⟩ + (t : ℂ))) = fun t => g (x + t) := by
          funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
        rw [heq, iteratedDeriv_comp_const_add 2 g x]; simp [g]
      simp_rw [hshift]
      have hline : ContDiff ℝ ∞ (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
        have heq : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) := by
          funext x; exact Complex.ext (by simp) (by simp)
        rw [heq]; exact Complex.ofRealCLM.contDiff.add contDiff_const
      have hibp := integral_ibp2_real (hux 0 y) (hφ.comp hline) hM_pos fun x hx =>
        hM_supp ⟨x, y⟩ (hx.trans (by simpa [Complex.abs_re_le_norm] using Complex.abs_re_le_norm ⟨x, y⟩))
      change ∫ x : ℝ, u ⟨x, y⟩ * iteratedDeriv 2 (fun s : ℝ => φ ⟨s, y⟩) x =
        ∫ x : ℝ, iteratedDeriv 2 (fun s : ℝ => u ⟨s, y⟩) x * φ ⟨x, y⟩ at hibp
      rw [hibp]
      congr 1; funext x; rw [hdxx x y]; ring
    have hy : ∫ w : ℂ, u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ) * Complex.I)) 0 =
        -((2 * Real.pi * ξ.im) ^ 2) * ∫ w : ℂ, u w * φ w := by
      rw [hto_prod, hto_prod, integral_prod _ (hint_to_prod _ hint_ly),
        integral_prod _ (hint_to_prod _ hint_uφ), ← integral_const_mul]
      congr 1; funext x
      rw [← integral_const_mul]
      have hshift : ∀ y : ℝ, iteratedDeriv 2 (fun t : ℝ => φ (⟨x, y⟩ + (t : ℂ) * Complex.I)) 0 =
          iteratedDeriv 2 (fun s : ℝ => φ ⟨x, s⟩) y := fun y => by
        let g : ℝ → ℝ := fun s => φ ⟨x, s⟩
        have heq : (fun t : ℝ => φ (⟨x, y⟩ + (t : ℂ) * Complex.I)) = fun t => g (y + t) := by
          funext t; simp only [g]; congr 1; exact Complex.ext (by simp) (by simp)
        rw [heq, iteratedDeriv_comp_const_add 2 g y]; simp [g]
      simp_rw [hshift]
      have hline : ContDiff ℝ ∞ (fun y : ℝ => (⟨x, y⟩ : ℂ)) := by
        have heq : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) := by
          funext y; exact Complex.ext (by simp) (by simp)
        rw [heq]; exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
      have hibp := integral_ibp2_real (huy x 0) (hφ.comp hline) hM_pos fun y hy =>
        hM_supp ⟨x, y⟩ (hy.trans (by simpa [Complex.abs_im_le_norm] using Complex.abs_im_le_norm ⟨x, y⟩))
      change ∫ y : ℝ, u ⟨x, y⟩ * iteratedDeriv 2 (fun s : ℝ => φ ⟨x, s⟩) y =
        ∫ y : ℝ, iteratedDeriv 2 (fun s : ℝ => u ⟨x, s⟩) y * φ ⟨x, y⟩ at hibp
      rw [hibp]
      congr 1; funext y; rw [hdyy x y]; ring
    have hlhs : ∫ z : ℂ, (-laplacian2D φ z) * u z =
        -((∫ w : ℂ, u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ))) 0) +
          (∫ w : ℂ, u w * iteratedDeriv 2 (fun t : ℝ => φ (w + (t : ℂ) * Complex.I)) 0)) := by
      rw [← integral_add hint_lx hint_ly, ← integral_neg]
      congr 1; funext w; unfold laplacian2D; ring
    have hcomm : ∫ z : ℂ, φ z * u z = ∫ z : ℂ, u z * φ z := by congr 1; funext z; ring
    have hnorm : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hlhs, hx, hy, hcomm]
    have halg : -((-(2 * Real.pi * ξ.re) ^ 2 * ∫ w : ℂ, u w * φ w) +
        (-(2 * Real.pi * ξ.im) ^ 2 * ∫ w : ℂ, u w * φ w)) =
        (2 * Real.pi) ^ 2 * (ξ.re ^ 2 + ξ.im ^ 2) * ∫ w : ℂ, u w * φ w := by ring
    rw [halg, ← hnorm]; ring
  -- Apply `hibp_trig` to `cos(2π ⟨z, ξ⟩)` and `-sin(2π ⟨z, ξ⟩)`.
  have hinner_eq : ∀ x y : ℝ, inner ℝ (⟨x, y⟩ : ℂ) ξ = x * ξ.re + y * ξ.im := fun x y => by
    simp [Complex.inner, mul_comm]
  have hcos_ibp : ∫ z : ℂ, (-laplacian2D φ z) * Real.cos (2 * Real.pi * inner ℝ z ξ) =
      (2 * Real.pi * ‖ξ‖) ^ 2 * ∫ z : ℂ, φ z * Real.cos (2 * Real.pi * inner ℝ z ξ) := by
    refine hibp_trig (fun z => Real.cos (2 * Real.pi * inner ℝ z ξ))
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const)))
      (fun _ y => by
        have h : (fun s : ℝ => Real.cos (2 * Real.pi * inner ℝ (⟨s, y⟩ : ℂ) ξ)) =
            fun s => Real.cos ((2 * Real.pi * ξ.re) * s + 2 * Real.pi * (y * ξ.im)) := by
          funext s; rw [hinner_eq]; congr 1; ring
        rw [h]; exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
      (fun x _ => by
        have h : (fun s : ℝ => Real.cos (2 * Real.pi * inner ℝ (⟨x, s⟩ : ℂ) ξ)) =
            fun s => Real.cos ((2 * Real.pi * ξ.im) * s + 2 * Real.pi * (x * ξ.re)) := by
          funext s; rw [hinner_eq]; congr 1; ring
        rw [h]; exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
      (fun x y => by
        have h : (fun s : ℝ => Real.cos (2 * Real.pi * inner ℝ (⟨s, y⟩ : ℂ) ξ)) =
            fun s => Real.cos ((2 * Real.pi * ξ.re) * s + 2 * Real.pi * (y * ξ.im)) := by
          funext s; rw [hinner_eq]; congr 1; ring
        rw [h, iteratedDeriv2_cos_aff, hinner_eq]; congr 2; ring)
      (fun x y => by
        have h : (fun s : ℝ => Real.cos (2 * Real.pi * inner ℝ (⟨x, s⟩ : ℂ) ξ)) =
            fun s => Real.cos ((2 * Real.pi * ξ.im) * s + 2 * Real.pi * (x * ξ.re)) := by
          funext s; rw [hinner_eq]; congr 1; ring
        rw [h, iteratedDeriv2_cos_aff, hinner_eq]; congr 2; ring)
  have hsin_ibp : ∫ z : ℂ, (-laplacian2D φ z) * (-Real.sin (2 * Real.pi * inner ℝ z ξ)) =
      (2 * Real.pi * ‖ξ‖) ^ 2 * ∫ z : ℂ, φ z * (-Real.sin (2 * Real.pi * inner ℝ z ξ)) := by
    refine hibp_trig (fun z => -Real.sin (2 * Real.pi * inner ℝ z ξ))
      ((Real.continuous_sin.comp (continuous_const.mul (continuous_id.inner continuous_const))).neg)
      (fun _ y => by
        have h : (fun s : ℝ => -Real.sin (2 * Real.pi * inner ℝ (⟨s, y⟩ : ℂ) ξ)) =
            fun s => -Real.sin ((2 * Real.pi * ξ.re) * s + 2 * Real.pi * (y * ξ.im)) := by
          funext s; rw [hinner_eq]; congr 2; ring
        rw [h]; exact (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).neg)
      (fun x _ => by
        have h : (fun s : ℝ => -Real.sin (2 * Real.pi * inner ℝ (⟨x, s⟩ : ℂ) ξ)) =
            fun s => -Real.sin ((2 * Real.pi * ξ.im) * s + 2 * Real.pi * (x * ξ.re)) := by
          funext s; rw [hinner_eq]; congr 2; ring
        rw [h]; exact (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).neg)
      (fun x y => by
        let g : ℝ → ℝ := fun s => Real.sin ((2 * Real.pi * ξ.re) * s + 2 * Real.pi * (y * ξ.im))
        have h : (fun s : ℝ => -Real.sin (2 * Real.pi * inner ℝ (⟨s, y⟩ : ℂ) ξ)) = -g := by
          funext s; simp only [Pi.neg_apply, g, hinner_eq]; congr 2; ring
        rw [h, iteratedDeriv_neg, iteratedDeriv2_sin_aff, hinner_eq]; ring_nf)
      (fun x y => by
        let g : ℝ → ℝ := fun s => Real.sin ((2 * Real.pi * ξ.im) * s + 2 * Real.pi * (x * ξ.re))
        have h : (fun s : ℝ => -Real.sin (2 * Real.pi * inner ℝ (⟨x, s⟩ : ℂ) ξ)) = -g := by
          funext s; simp only [Pi.neg_apply, g, hinner_eq]; congr 2; ring
        rw [h, iteratedDeriv_neg, iteratedDeriv2_sin_aff, hinner_eq]; ring_nf)
  -- Recombine real and imaginary parts into `fourier2D (-laplacian2D φ) ξ = (2π ‖ξ‖)² • fourier2D φ ξ`.
  have hexp_re : ∀ z : ℂ, (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))).re =
      Real.cos (2 * Real.pi * inner ℝ z ξ) := fun z => by
    have h1 : -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ z ξ : ℂ) =
        ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hexp_im : ∀ z : ℂ, (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))).im =
      -Real.sin (2 * Real.pi * inner ℝ z ξ) := fun z => by
    have h1 : -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ z ξ : ℂ) =
        ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hexp_cont : Continuous (fun z : ℂ => Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hint_f1 : Integrable (fun z : ℂ => ((-laplacian2D φ z : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))) volume :=
    ((Complex.continuous_ofReal.comp hlap_cont.neg).mul hexp_cont).integrable_of_hasCompactSupport
      (hlap_supp.neg.comp_left Complex.ofReal_zero |>.mul_right)
  have hint_f2 : Integrable (fun z : ℂ => (φ z : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))) volume :=
    ((Complex.continuous_ofReal.comp hφ.continuous).mul hexp_cont).integrable_of_hasCompactSupport
      ((hsupp.comp_left Complex.ofReal_zero).mul_right)
  have hfourier_eq : fourier2D (fun z => -laplacian2D φ z) ξ =
      ((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) • fourier2D φ ξ := by
    unfold fourier2D
    apply Complex.ext
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_f1,
        ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_f2]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hexp_re]
      exact hcos_ibp
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_f1,
        ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_f2]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hexp_im]
      exact hsin_ibp
  have hnorm_eq : (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D φ ξ‖ =
      ‖fourier2D (fun z => -laplacian2D φ z) ξ‖ := by
    rw [hfourier_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm_eq]
  have hbound : ‖fourier2D (fun z => -laplacian2D φ z) ξ‖ ≤ ∫ z : ℂ, |laplacian2D φ z| := by
    unfold fourier2D
    calc ‖∫ z : ℂ, ((-laplacian2D φ z : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))‖
        ≤ ∫ z : ℂ, ‖((-laplacian2D φ z : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z : ℂ, |laplacian2D φ z| := by
          congr 1; funext z
          have h1 : -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ z ξ : ℂ) =
              ((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_neg]
  linarith

/-! ### 2. Smooth Radial Mollifier `φ_δ` and Smoothed Disk Indicator `ψ_{r, δ}` -/

private def baseBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def phi1 : ℂ → ℝ := baseBump.normed volume

private def phiDelta (δ : ℝ) (z : ℂ) : ℝ :=
  (δ⁻¹ ^ 2) * phi1 (δ⁻¹ • z)

private def diskInd (r : ℝ) : ℂ → ℝ :=
  (Metric.ball (0 : ℂ) r).indicator (fun _ => (1 : ℝ))

private def smoothDisk (r δ : ℝ) (w : ℂ) : ℝ :=
  ∫ y : ℂ, diskInd r (w - y) * phiDelta δ y

private lemma fourier2D_diskInd_scale {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    fourier2D (diskInd r) ξ = ((r ^ 2 : ℝ) : ℂ) * fourier2D (diskInd 1) (r • ξ) := by
  unfold fourier2D
  have h1 := integral_comp_smul_complex r hr (fun z : ℂ =>
    (diskInd r z : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ)))
  have hinv : ∫ z : ℂ, (diskInd r z : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ)) =
      (r ^ 2) • ∫ z : ℂ, (diskInd r (r • z) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (r • z) ξ : ℂ)) := by
    rw [h1, smul_smul]
    have hmul : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    rw [hmul, one_smul]
  rw [hinv, Complex.real_smul]
  congr 1
  congr 1; funext z
  have hdisk : diskInd r (r • z) = diskInd 1 z := by
    unfold diskInd
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · have hrz : r • z ∈ Metric.ball (0 : ℂ) r := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hz ⊢
        nlinarith
      rw [Set.indicator_of_mem hrz, Set.indicator_of_mem hz]
    · have hrz : r • z ∉ Metric.ball (0 : ℂ) r := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, not_lt] at hz ⊢
        nlinarith
      rw [Set.indicator_of_notMem hrz, Set.indicator_of_notMem hz]
  have hinner : inner ℝ (r • z) ξ = inner ℝ z (r • ξ) := by
    rw [inner_smul_left, inner_smul_right]; simp
  rw [hdisk, hinner]

private lemma fourier2D_phiDelta_scale {δ : ℝ} (hδ : 0 < δ) (ξ : ℂ) :
    fourier2D (phiDelta δ) ξ = fourier2D phi1 (δ • ξ) := by
  unfold fourier2D phiDelta
  have h1 := integral_comp_smul_complex δ hδ (fun z : ℂ =>
    ((δ⁻¹ ^ 2 * phi1 (δ⁻¹ • z) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ)))
  have hinv : ∫ z : ℂ, ((δ⁻¹ ^ 2 * phi1 (δ⁻¹ • z) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z ξ : ℂ)) =
      (δ ^ 2) • ∫ z : ℂ, ((δ⁻¹ ^ 2 * phi1 (δ⁻¹ • (δ • z)) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (δ • z) ξ : ℂ)) := by
    rw [h1, smul_smul]
    have hmul : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by field_simp [hδ.ne']
    rw [hmul, one_smul]
  rw [hinv, Complex.real_smul, ← integral_const_mul]
  congr 1; funext z
  have hsmul : δ⁻¹ • (δ • z) = z := by rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  have hinner : inner ℝ (δ • z) ξ = inner ℝ z (δ • ξ) := by
    rw [inner_smul_left, inner_smul_right]; simp
  rw [hsmul, hinner]
  push_cast
  have hcancel : (δ : ℂ) ^ 2 * (δ : ℂ)⁻¹ ^ 2 = 1 := by
    have hne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hne]
  calc (δ : ℂ) ^ 2 * ((δ : ℂ)⁻¹ ^ 2 * (phi1 z : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(inner ℝ z (δ • ξ))))
      = ((δ : ℂ) ^ 2 * (δ : ℂ)⁻¹ ^ 2) * ((phi1 z : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(inner ℝ z (δ • ξ)))) := by ring
    _ = (phi1 z : ℂ) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(inner ℝ z (δ • ξ))) := by
        rw [hcancel, one_mul]

/-- Complete properties of `smoothDisk r δ`: smoothness, compact support, plateau/cutoff,
and Fourier multiplier bound `(2π ‖ξ‖)² ‖𝓕ψ(ξ)‖ ≤ M_base √(r/δ)`. -/
private lemma smoothDisk_properties (hF : DiskFourierInput) :
    ∃ M_base : ℝ, 0 < M_base ∧
      ∀ {r δ : ℝ}, 0 < δ → δ ≤ r →
        ContDiff ℝ ∞ (smoothDisk r δ) ∧
        HasCompactSupport (smoothDisk r δ) ∧
        (∀ w : ℂ, 0 ≤ smoothDisk r δ w ∧ smoothDisk r δ w ≤ 1) ∧
        (∀ w : ℂ, ‖w‖ ≤ r - δ → smoothDisk r δ w = 1) ∧
        (∀ w : ℂ, r + δ / 2 ≤ ‖w‖ → smoothDisk r δ w = 0) ∧
        (∀ ξ : ℂ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D (smoothDisk r δ) ξ‖ ≤
          M_base * Real.sqrt (r / δ)) := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := hF.unit_disk_fourier_decay
  obtain ⟨C_φ2, hCφ2_pos, hCφ2⟩ :=
    fourier2D_laplacian_decay (baseBump.contDiff_normed (μ := volume))
      (baseBump.hasCompactSupport_normed (μ := volume))
  refine ⟨(4 * Real.pi ^ 2 + C_φ2) * C_J, by positivity, ?_⟩
  intro r δ hδ hδr
  have hr : 0 < r := lt_of_lt_of_le hδ hδr
  -- Basic properties of `phiDelta δ`.
  have hphi_cont : ContDiff ℝ ∞ (phiDelta δ) := by
    show ContDiff ℝ ∞ (fun z : ℂ => (δ⁻¹ ^ 2) * baseBump.normed volume (δ⁻¹ • z))
    have hsm : ContDiff ℝ ∞ (fun z : ℂ => δ⁻¹ • z) :=
      ((δ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).contDiff
    exact contDiff_const.mul ((baseBump.contDiff_normed (μ := volume)).comp hsm)
  have hphi_nn : ∀ y : ℂ, 0 ≤ phiDelta δ y := fun y =>
    mul_nonneg (sq_nonneg _) (baseBump.nonneg_normed _)
  have hphi_zero : ∀ y : ℂ, δ / 2 ≤ ‖y‖ → phiDelta δ y = 0 := fun y hy => by
    unfold phiDelta phi1
    have hnot : δ⁻¹ • y ∉ Metric.ball (0 : ℂ) baseBump.rOut := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hδ, baseBump, not_lt]
      rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    have hzero : baseBump.normed volume (δ⁻¹ • y) = 0 := by
      by_contra hne
      have hmem : δ⁻¹ • y ∈ Function.support (baseBump.normed volume) := hne
      rw [baseBump.support_normed_eq] at hmem
      exact hnot hmem
    rw [hzero, mul_zero]
  have hphi_supp : HasCompactSupport (phiDelta δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (δ / 2)) fun y hy => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hy (hphi_zero y hnot.le)
  have hphi_int : Integrable (phiDelta δ) volume :=
    hphi_cont.continuous.integrable_of_hasCompactSupport hphi_supp
  have hphi_mass : ∫ y : ℂ, phiDelta δ y = 1 := by
    unfold phiDelta
    rw [integral_const_mul, integral_comp_smul_complex δ⁻¹ (inv_pos.mpr hδ) phi1,
      inv_inv, smul_eq_mul, ← mul_assoc]
    have hmul : δ⁻¹ ^ 2 * δ ^ 2 = 1 := by field_simp [hδ.ne']
    rw [hmul, one_mul]
    exact baseBump.integral_normed (μ := volume)
  have hdisk_int : Integrable (diskInd r) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      Metric.isOpen_ball.measurableSet
  -- Identify `smoothDisk r δ` with `MeasureTheory.convolution (phiDelta δ) (diskInd r) (mul ℝ ℝ) volume`.
  have hconv_eq : smoothDisk r δ =
      MeasureTheory.convolution (phiDelta δ) (diskInd r) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext w
    unfold smoothDisk MeasureTheory.convolution
    congr 1; funext y; simp [mul_comm]
  have hsmooth : ContDiff ℝ ∞ (smoothDisk r δ) := by
    rw [hconv_eq]
    exact hphi_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      hphi_cont hdisk_int.locallyIntegrable
  have hzero_out : ∀ w : ℂ, r + δ / 2 ≤ ‖w‖ → smoothDisk r δ w = 0 := fun w hw => by
    unfold smoothDisk
    have h0 : ∀ y : ℂ, diskInd r (w - y) * phiDelta δ y = 0 := fun y => by
      by_cases hy : δ / 2 ≤ ‖y‖
      · rw [hphi_zero y hy, mul_zero]
      · push Not at hy
        have hnot : w - y ∉ Metric.ball (0 : ℂ) r := by
          simp only [Metric.mem_ball, dist_zero_right, not_lt]
          have := norm_sub_norm_le w y
          linarith
        simp [diskInd, Set.indicator_of_notMem hnot]
    simp [h0]
  have hsupp_sd : HasCompactSupport (smoothDisk r δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (r + δ / 2)) fun w hw => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hw (hzero_out w hnot.le)
  have hbounds : ∀ w : ℂ, 0 ≤ smoothDisk r δ w ∧ smoothDisk r δ w ≤ 1 := fun w => by
    unfold smoothDisk
    have hint_prod : Integrable (fun y : ℂ => diskInd r (w - y) * phiDelta δ y) volume := by
      refine hphi_int.mono' ?_ ?_
      · have hm : Measurable (fun y : ℂ => diskInd r (w - y)) :=
          (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
            (continuous_const.sub continuous_id).measurable
        exact hm.aestronglyMeasurable.mul hphi_cont.continuous.aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hphi_nn y)]
        have h1 : |diskInd r (w - y)| ≤ 1 := by
          unfold diskInd
          by_cases h : w - y ∈ Metric.ball (0 : ℂ) r
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]
        nlinarith [hphi_nn y]
    constructor
    · refine integral_nonneg fun y => mul_nonneg ?_ (hphi_nn y)
      unfold diskInd
      by_cases h : w - y ∈ Metric.ball (0 : ℂ) r
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · calc ∫ y : ℂ, diskInd r (w - y) * phiDelta δ y
          ≤ ∫ y : ℂ, phiDelta δ y := by
            refine integral_mono hint_prod hphi_int fun y => ?_
            unfold diskInd
            by_cases h : w - y ∈ Metric.ball (0 : ℂ) r
            · simp [Set.indicator_of_mem h]
            · simp [Set.indicator_of_notMem h, hphi_nn y]
        _ = 1 := hphi_mass
  have hplateau : ∀ w : ℂ, ‖w‖ ≤ r - δ → smoothDisk r δ w = 1 := fun w hw => by
    unfold smoothDisk
    have heq : ∀ y : ℂ, diskInd r (w - y) * phiDelta δ y = phiDelta δ y := fun y => by
      by_cases hy : δ / 2 ≤ ‖y‖
      · rw [hphi_zero y hy, mul_zero]
      · push Not at hy
        have hmem : w - y ∈ Metric.ball (0 : ℂ) r := by
          simp only [Metric.mem_ball, dist_zero_right]
          calc ‖w - y‖ ≤ ‖w‖ + ‖y‖ := norm_sub_le w y
            _ < r := by linarith
        simp [diskInd, Set.indicator_of_mem hmem]
    simp_rw [heq]
    exact hphi_mass
  -- Fourier multiplier bound via `hF.fourier_conv_eq_mul`, `hCJ`, and `hCφ2`.
  have hfourier_bound : ∀ ξ : ℂ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D (smoothDisk r δ) ξ‖ ≤
      (4 * Real.pi ^ 2 + C_φ2) * C_J * Real.sqrt (r / δ) := by
    intro ξ
    have hmul : fourier2D (smoothDisk r δ) ξ = fourier2D (diskInd r) ξ * fourier2D (phiDelta δ) ξ :=
      hF.fourier_conv_eq_mul (diskInd r) (phiDelta δ) hdisk_int hphi_int ξ
    rw [hmul, norm_mul, fourier2D_diskInd_scale hr, fourier2D_phiDelta_scale hδ,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    have hdisk_b : ‖fourier2D (diskInd 1) (r • ξ)‖ ≤ C_J * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2) := by
      have h := hCJ (r • ξ)
      simpa [diskInd, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using h
    have hphi1_le1 : ‖fourier2D phi1 (δ • ξ)‖ ≤ 1 := by
      unfold fourier2D
      calc ‖∫ z : ℂ, (phi1 z : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z (δ • ξ) : ℂ))‖
          ≤ ∫ z : ℂ, ‖(phi1 z : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z (δ • ξ) : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ z : ℂ, phi1 z := by
            congr 1; funext z
            have h1 : -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ z (δ • ξ) : ℂ) =
                ((-(2 * Real.pi * inner ℝ z (δ • ξ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have hnn : 0 ≤ phi1 z := baseBump.nonneg_normed z
            rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        _ = 1 := baseBump.integral_normed (μ := volume)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (r / δ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hδ]; exact hδr
    by_cases hlow : ‖ξ‖ ≤ 1 / δ
    · -- Low/intermediate frequencies `‖ξ‖ ≤ 1 / δ`: use `‖𝓕φ₁(δξ)‖ ≤ 1`.
      have h1 : (2 * Real.pi * ‖ξ‖) ^ 2 * (r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖ *
          ‖fourier2D phi1 (δ • ξ)‖) ≤
          4 * Real.pi ^ 2 * C_J * ((r * ‖ξ‖) ^ 2 * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2)) := by
        have hstep1 : r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖ * ‖fourier2D phi1 (δ • ξ)‖ ≤
            r ^ 2 * (C_J * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdisk_b (sq_nonneg r)) hphi1_le1 (norm_nonneg _) (by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 (sq_nonneg (2 * Real.pi * ‖ξ‖))
        linarith only [hstep2, show (2 * Real.pi * ‖ξ‖) ^ 2 *
          (r ^ 2 * (C_J * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2)) * 1) =
          4 * Real.pi ^ 2 * C_J * ((r * ‖ξ‖) ^ 2 * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2)) by ring]
      have hcore : (r * ‖ξ‖) ^ 2 * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2) ≤ Real.sqrt (r / δ) := by
        set t := r * ‖ξ‖
        have ht_nn : 0 ≤ t := by positivity
        have ht_le : t ≤ r / δ := by
          have := mul_le_mul_of_nonneg_left hlow hr.le
          simpa [t, div_eq_mul_inv] using this
        by_cases ht1 : t ≤ 1
        · have hpow_le1 : (1 + t) ^ (-(3 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
          have : t ^ 2 * (1 + t) ^ (-(3 : ℝ) / 2) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hpow_le1 (sq_nonneg t)).trans (by linarith)
          exact this.trans hsqrt_ge1
        · push Not at ht1
          have ht_pos : 0 < t := by linarith
          have hdec : (1 + t) ^ (-(3 : ℝ) / 2) ≤ t ^ (-(3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)
          calc t ^ 2 * (1 + t) ^ (-(3 : ℝ) / 2)
              ≤ t ^ 2 * t ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hdec (sq_nonneg t)
            _ = t ^ (1 / (2 : ℝ)) := by
                rw [← Real.rpow_two t, ← Real.rpow_add ht_pos]; congr 1; norm_num
            _ = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
            _ ≤ Real.sqrt (r / δ) := Real.sqrt_le_sqrt ht_le
      have h2 := mul_le_mul_of_nonneg_left hcore (show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * C_J by positivity)
      have h3 : 4 * Real.pi ^ 2 * C_J * Real.sqrt (r / δ) ≤
          (4 * Real.pi ^ 2 + C_φ2) * C_J * Real.sqrt (r / δ) := by
        have hnn : 0 ≤ C_φ2 * C_J * Real.sqrt (r / δ) := by positivity
        linarith
      exact h1.trans (h2.trans h3)
    · -- High frequencies `‖ξ‖ > 1 / δ`: use `(2π δ ‖ξ‖)² ‖𝓕φ₁(δξ)‖ ≤ C_φ2`.
      push Not at hlow
      have hξ_pos : 0 < ‖ξ‖ := lt_trans (by positivity) hlow
      have hφ_hi : (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D phi1 (δ • ξ)‖ ≤ C_φ2 / δ ^ 2 := by
        have h := hCφ2 (δ • ξ)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at h
        rw [le_div_iff₀ (sq_pos_of_pos hδ)]
        have heq : (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D phi1 (δ • ξ)‖ * δ ^ 2 =
            (2 * Real.pi * (δ * ‖ξ‖)) ^ 2 * ‖fourier2D phi1 (δ • ξ)‖ := by ring
        rw [heq]; exact h
      have hdisk_hi : r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖ ≤
          C_J * Real.sqrt r * δ ^ (3 / (2 : ℝ)) := by
        have hdec1 : (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2) ≤ (r * ‖ξ‖) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hr hξ_pos) (by linarith) (by norm_num)
        have hdec2 : (r * ‖ξ‖) ^ (-(3 : ℝ) / 2) ≤ (r * (1 / δ)) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_left hlow.le hr.le) (by norm_num)
        have hpow_simp : r ^ 2 * (r * (1 / δ)) ^ (-(3 : ℝ) / 2) =
            Real.sqrt r * δ ^ (3 / (2 : ℝ)) := by
          rw [Real.mul_rpow hr.le (by positivity), one_div, Real.inv_rpow hδ.le,
            ← Real.rpow_neg hδ.le, show -(-(3 : ℝ) / 2) = 3 / 2 by ring, ← mul_assoc,
            ← Real.rpow_two r, ← Real.rpow_add hr, show (2 : ℝ) + -(3 : ℝ) / 2 = 1 / 2 by ring,
            ← Real.sqrt_eq_rpow]
        calc r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖
            ≤ r ^ 2 * (C_J * (1 + r * ‖ξ‖) ^ (-(3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hdisk_b (sq_nonneg r)
          _ ≤ r ^ 2 * (C_J * (r * (1 / δ)) ^ (-(3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec1.trans hdec2) hCJ_pos.le) (sq_nonneg r)
          _ = C_J * (r ^ 2 * (r * (1 / δ)) ^ (-(3 : ℝ) / 2)) := by ring
          _ = C_J * Real.sqrt r * δ ^ (3 / (2 : ℝ)) := by rw [hpow_simp]; ring
      have hprod : (2 * Real.pi * ‖ξ‖) ^ 2 * (r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖ *
          ‖fourier2D phi1 (δ • ξ)‖) ≤
          (C_φ2 / δ ^ 2) * (C_J * Real.sqrt r * δ ^ (3 / (2 : ℝ))) := by
        have h1 : (2 * Real.pi * ‖ξ‖) ^ 2 * (r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖ *
            ‖fourier2D phi1 (δ • ξ)‖) =
            ((2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D phi1 (δ • ξ)‖) *
            (r ^ 2 * ‖fourier2D (diskInd 1) (r • ξ)‖) := by ring
        rw [h1]
        exact mul_le_mul hφ_hi hdisk_hi (by positivity) (by positivity)
      have hsimp : (C_φ2 / δ ^ 2) * (C_J * Real.sqrt r * δ ^ (3 / (2 : ℝ))) =
          C_φ2 * C_J * Real.sqrt (r / δ) := by
        rw [Real.sqrt_div hr.le, Real.sqrt_eq_rpow δ]
        have hδpow : δ ^ (3 / (2 : ℝ)) / δ ^ 2 = (δ ^ (1 / (2 : ℝ)))⁻¹ := by
          rw [← Real.rpow_two δ, ← Real.rpow_sub hδ, ← Real.rpow_neg hδ.le]
          congr 1; norm_num
        calc C_φ2 / δ ^ 2 * (C_J * Real.sqrt r * δ ^ (3 / (2 : ℝ)))
            = C_φ2 * C_J * Real.sqrt r * (δ ^ (3 / (2 : ℝ)) / δ ^ 2) := by ring
          _ = C_φ2 * C_J * Real.sqrt r * (δ ^ (1 / (2 : ℝ)))⁻¹ := by rw [hδpow]
          _ = C_φ2 * C_J * (Real.sqrt r / δ ^ (1 / (2 : ℝ))) := by ring
      have h3 : C_φ2 * C_J * Real.sqrt (r / δ) ≤
          (4 * Real.pi ^ 2 + C_φ2) * C_J * Real.sqrt (r / δ) := by
        have hnn : 0 ≤ 4 * Real.pi ^ 2 * C_J * Real.sqrt (r / δ) := by positivity
        linarith
      exact hprod.trans (hsimp.le.trans h3)
  exact ⟨hsmooth, hsupp_sd, hbounds, hplateau, hzero_out, hfourier_bound⟩

/-! ### 3. Laplacian Reflection & Smoothed Area Bounds -/

private lemma laplacian2D_sub_left (ψ : ℂ → ℝ) (w z : ℂ) :
    laplacian2D (fun u => ψ (w - u)) z = laplacian2D ψ (w - z) := by
  unfold laplacian2D
  have hx : iteratedDeriv 2 (fun t : ℝ => ψ (w - (z + (t : ℂ)))) 0 =
      iteratedDeriv 2 (fun t : ℝ => ψ ((w - z) + (t : ℂ))) 0 := by
    let g : ℝ → ℝ := fun s => ψ ((w - z) + (s : ℂ))
    have heq : (fun t : ℝ => ψ (w - (z + (t : ℂ)))) = fun t => g (-t) := by
      funext t; simp only [g]; congr 1; push_cast; ring
    rw [heq, iteratedDeriv_comp_neg]; simp [g]
  have hy : iteratedDeriv 2 (fun t : ℝ => ψ (w - (z + (t : ℂ) * Complex.I))) 0 =
      iteratedDeriv 2 (fun t : ℝ => ψ ((w - z) + (t : ℂ) * Complex.I)) 0 := by
    let g : ℝ → ℝ := fun s => ψ ((w - z) + (s : ℂ) * Complex.I)
    have heq : (fun t : ℝ => ψ (w - (z + (t : ℂ) * Complex.I))) = fun t => g (-t) := by
      funext t; simp only [g]; congr 1; push_cast; ring
    rw [heq, iteratedDeriv_comp_neg]; simp [g]
  rw [hx, hy]

/-- Upper and lower bounds on the smoothed stereographic area `∫ (stereoQ z)² ψ(w - z) dz`. -/
private lemma smoothed_area_bounds {R r δ : ℝ} (_hR : 0 < R) (hR1 : R < 1 / 2)
    (hδ : 0 < δ) (hδr : δ ≤ r / 4) (hr_hi : r + δ ≤ R / 4)
    {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bd : ∀ z : ℂ, 0 ≤ ψ z ∧ ψ z ≤ 1)
    (hψ_plat : ∀ z : ℂ, ‖z‖ ≤ r - δ → ψ z = 1)
    (hψ_zero : ∀ z : ℂ, r + δ / 2 ≤ ‖z‖ → ψ z = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (R / 8)) :
    Real.pi * (r - δ) ^ 2 ≤ ∫ z : ℂ, (stereoQ z) ^ 2 * ψ (w - z) ∧
    ∫ z : ℂ, (stereoQ z) ^ 2 * ψ (w - z) ≤ 4 * Real.pi * (r + δ) ^ 2 := by
  simp only [Metric.mem_ball, dist_zero_right] at hw
  have hq_cont : Continuous stereoQ := by
    unfold stereoQ
    exact continuous_const.div (continuous_const.add Complex.continuous_normSq) fun z => by
      have := Complex.normSq_nonneg z; positivity
  have hsupp_w : HasCompactSupport (fun z : ℂ => ψ (w - z)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w (r + δ / 2)) fun z hz => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
      rw [norm_sub_rev] at hnot
      exact hz (hψ_zero _ hnot.le)
  have hint_prod : Integrable (fun z : ℂ => (stereoQ z) ^ 2 * ψ (w - z)) volume :=
    ((hq_cont.pow 2).mul (hψ_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hsupp_w.mul_left)
  have hball_vol : ∀ (c : ℂ) (ρ : ℝ), 0 ≤ ρ → volume.real (Metric.ball c ρ) = Real.pi * ρ ^ 2 := by
    intro c ρ hρ
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal]
    change ρ ^ 2 * Real.pi = Real.pi * ρ ^ 2; ring
  constructor
  · have hsub_q : ∀ z ∈ Metric.ball w (r - δ), 1 ≤ (stereoQ z) ^ 2 * ψ (w - z) := by
      intro z hz
      simp only [Metric.mem_ball, dist_eq_norm] at hz
      have hwz : ‖w - z‖ ≤ r - δ := by rw [norm_sub_rev]; exact hz.le
      rw [hψ_plat _ hwz, mul_one]
      have hz_norm : ‖z‖ ≤ 1 := by
        have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
          have := norm_add_le w (z - w); simpa using this
        linarith
      have hq_ge1 : 1 ≤ stereoQ z := by
        unfold stereoQ
        rw [Complex.normSq_eq_norm_sq, one_le_div (by positivity)]
        nlinarith [norm_nonneg z]
      nlinarith
    have hint_ind : Integrable ((Metric.ball w (r - δ)).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    calc Real.pi * (r - δ) ^ 2
        = volume.real (Metric.ball w (r - δ)) := (hball_vol w (r - δ) (by linarith)).symm
      _ = ∫ z : ℂ, (Metric.ball w (r - δ)).indicator (fun _ => (1 : ℝ)) z := by
          rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet]; simp
      _ ≤ ∫ z : ℂ, (stereoQ z) ^ 2 * ψ (w - z) := by
          refine integral_mono hint_ind hint_prod fun z => ?_
          by_cases hz : z ∈ Metric.ball w (r - δ)
          · rw [Set.indicator_of_mem hz]; exact hsub_q z hz
          · rw [Set.indicator_of_notMem hz]; exact mul_nonneg (sq_nonneg _) (hψ_bd _).1
  · have hint_ind : Integrable ((Metric.ball w (r + δ)).indicator (fun _ => (4 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    calc ∫ z : ℂ, (stereoQ z) ^ 2 * ψ (w - z)
        ≤ ∫ z : ℂ, (Metric.ball w (r + δ)).indicator (fun _ => (4 : ℝ)) z := by
          refine integral_mono hint_prod hint_ind fun z => ?_
          by_cases hz : z ∈ Metric.ball w (r + δ)
          · rw [Set.indicator_of_mem hz]
            have hq_le2 : stereoQ z ≤ 2 := by
              unfold stereoQ
              rw [div_le_iff₀ (by have := Complex.normSq_nonneg z; positivity)]
              have := Complex.normSq_nonneg z; linarith
            have hq2 : (stereoQ z) ^ 2 ≤ 4 := by
              have := Witnesses.stereoQ_pos z; nlinarith
            nlinarith [hψ_bd (w - z), sq_nonneg (stereoQ z)]
          · rw [Set.indicator_of_notMem hz]
            simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hz
            rw [norm_sub_rev] at hz
            rw [hψ_zero _ (by linarith), mul_zero]
      _ = 4 * volume.real (Metric.ball w (r + δ)) := by
          rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_comm]
      _ = 4 * Real.pi * (r + δ) ^ 2 := by rw [hball_vol w (r + δ) (by linarith)]; ring

/-! ### 4. Integer Rounding Contradiction & Annulus Double Counting -/

/-- If both smoothed charge counts `Q_{r₁}` and `Q_{r₁ + 3δ}` lie strictly in `(0, 1)`, then
the annulus `(r₁ - δ, r₁ + 4δ)` contains BOTH a vertex with `deg < 6` and a vertex with `deg > 6`. -/
private lemma annulus_has_both_signs {N : ℕ} {d : Fin N → ℕ} {p : Fin N → ℂ}
    {I_R : Finset (Fin N)} {r₁ δ : ℝ} {ψ₁ ψ₂ : ℂ → ℝ} {w : ℂ}
    (hδ : 0 < δ)
    (hψ₁_bd : ∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ 1)
    (hψ₁_plat : ∀ z, ‖z‖ ≤ r₁ - δ → ψ₁ z = 1)
    (hψ₁_zero : ∀ z, r₁ + δ / 2 ≤ ‖z‖ → ψ₁ z = 0)
    (hψ₂_bd : ∀ z, 0 ≤ ψ₂ z ∧ ψ₂ z ≤ 1)
    (hψ₂_plat : ∀ z, ‖z‖ ≤ r₁ + 2 * δ → ψ₂ z = 1)
    (hψ₂_zero : ∀ z, r₁ + 3 * δ + δ / 2 ≤ ‖z‖ → ψ₂ z = 0)
    (hQ₁_pos : 0 < ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₁ (w - p i))
    (hQ₁_lt1 : ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₁ (w - p i) < 1)
    (hQ₂_pos : 0 < ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₂ (w - p i))
    (hQ₂_lt1 : ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₂ (w - p i) < 1) :
    (∃ i ∈ I_R, d i < 6 ∧ r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ) ∧
    (∃ i ∈ I_R, 6 < d i ∧ r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ) := by
  let S_mid : ℤ := ∑ i ∈ I_R, if ‖w - p i‖ ≤ r₁ + δ then (6 : ℤ) - (d i : ℤ) else 0
  have hS_cast : (S_mid : ℝ) = ∑ i ∈ I_R, if ‖w - p i‖ ≤ r₁ + δ then (6 : ℝ) - (d i : ℝ) else 0 := by
    simp only [S_mid, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  constructor
  · -- Existence of `d i < 6` (positive charge) in the annulus.
    by_contra hno
    push Not at hno
    have hle1 : (S_mid : ℝ) ≤ ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₁ (w - p i) := by
      rw [hS_cast]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h1 : ‖w - p i‖ ≤ r₁ - δ
      · have hle : ‖w - p i‖ ≤ r₁ + δ := by linarith
        rw [ite_eq_left_iff.mpr fun h => (h hle).elim, hψ₁_plat _ h1, mul_one]
      · push Not at h1
        by_cases h2 : ‖w - p i‖ ≤ r₁ + δ
        · rw [ite_eq_left_iff.mpr fun h => (h h2).elim]
          have hge6 : 6 ≤ d i := by
            by_contra hlt; push Not at hlt
            have := hno i hi hlt h1; linarith
          have hchg : (6 : ℝ) - (d i : ℝ) ≤ 0 := by
            have : (6 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hge6
            linarith
          nlinarith [hψ₁_bd (w - p i)]
        · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
          push Not at h2
          rw [hψ₁_zero _ (by linarith), mul_zero]
    have hS_le0 : S_mid ≤ 0 := by
      have hlt1 : (S_mid : ℝ) < 1 := hle1.trans_lt hQ₁_lt1
      have : S_mid < 1 := by exact_mod_cast hlt1
      omega
    have hle2 : ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₂ (w - p i) ≤ (S_mid : ℝ) := by
      rw [hS_cast]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h2 : ‖w - p i‖ ≤ r₁ + δ
      · rw [ite_eq_left_iff.mpr fun h => (h h2).elim, hψ₂_plat _ (by linarith), mul_one]
      · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
        push Not at h2
        by_cases h3 : ‖w - p i‖ < r₁ + 4 * δ
        · have hge6 : 6 ≤ d i := by
            by_contra hlt; push Not at hlt
            have := hno i hi hlt (by linarith); linarith
          have hchg : (6 : ℝ) - (d i : ℝ) ≤ 0 := by
            have : (6 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hge6
            linarith
          nlinarith [hψ₂_bd (w - p i)]
        · push Not at h3
          rw [hψ₂_zero _ (by linarith), mul_zero]
    have hS_real_le0 : (S_mid : ℝ) ≤ 0 := by exact_mod_cast hS_le0
    linarith
  · -- Existence of `6 < d i` (negative charge) in the annulus.
    by_contra hno
    push Not at hno
    have hle1 : ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₁ (w - p i) ≤ (S_mid : ℝ) := by
      rw [hS_cast]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h1 : ‖w - p i‖ ≤ r₁ - δ
      · have hle : ‖w - p i‖ ≤ r₁ + δ := by linarith
        rw [ite_eq_left_iff.mpr fun h => (h hle).elim, hψ₁_plat _ h1, mul_one]
      · push Not at h1
        by_cases h2 : ‖w - p i‖ ≤ r₁ + δ
        · rw [ite_eq_left_iff.mpr fun h => (h h2).elim]
          have hle6 : d i ≤ 6 := by
            by_contra hlt; push Not at hlt
            have := hno i hi hlt h1; linarith
          have hchg : 0 ≤ (6 : ℝ) - (d i : ℝ) := by
            have : (d i : ℝ) ≤ 6 := by exact_mod_cast hle6
            linarith
          nlinarith [hψ₁_bd (w - p i)]
        · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
          push Not at h2
          rw [hψ₁_zero _ (by linarith), mul_zero]
    have hS_ge1 : 1 ≤ S_mid := by
      have hpos : (0 : ℝ) < (S_mid : ℝ) := hQ₁_pos.trans_le hle1
      have : (0 : ℤ) < S_mid := by exact_mod_cast hpos
      omega
    have hle2 : (S_mid : ℝ) ≤ ∑ i ∈ I_R, ((6 : ℝ) - (d i : ℝ)) * ψ₂ (w - p i) := by
      rw [hS_cast]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h2 : ‖w - p i‖ ≤ r₁ + δ
      · rw [ite_eq_left_iff.mpr fun h => (h h2).elim, hψ₂_plat _ (by linarith), mul_one]
      · rw [ite_eq_right_iff.mpr fun h => (h2 h).elim]
        push Not at h2
        by_cases h3 : ‖w - p i‖ < r₁ + 4 * δ
        · have hle6 : d i ≤ 6 := by
            by_contra hlt; push Not at hlt
            have := hno i hi hlt (by linarith); linarith
          have hchg : 0 ≤ (6 : ℝ) - (d i : ℝ) := by
            have : (d i : ℝ) ≤ 6 := by exact_mod_cast hle6
            linarith
          nlinarith [hψ₂_bd (w - p i)]
        · push Not at h3
          rw [hψ₂_zero _ (by linarith), mul_zero]
    have hS_real_ge1 : (1 : ℝ) ≤ (S_mid : ℝ) := by exact_mod_cast hS_ge1
    linarith

/-- Annulus volume bound: `volume.real {w | r₁ - δ < ‖w - p‖ < r₁ + 4δ} ≤ 12 π r₁ δ` for `0 < δ ≤ r₁/16`. -/
private lemma annulus_volume_le {r₁ δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₁ / 16) (p : ℂ) :
    volume.real {w : ℂ | r₁ - δ < ‖w - p‖ ∧ ‖w - p‖ < r₁ + 4 * δ} ≤ 12 * Real.pi * r₁ * δ := by
  have hsub : {w : ℂ | r₁ - δ < ‖w - p‖ ∧ ‖w - p‖ < r₁ + 4 * δ} ⊆
      Metric.ball p (r₁ + 4 * δ) \ Metric.ball p (r₁ - δ) := by
    intro w ⟨hlo, hhi⟩
    refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hhi, ?_⟩
    simp only [Metric.mem_ball, dist_eq_norm, not_lt]
    exact hlo.le
  have hball_sub : Metric.ball p (r₁ - δ) ⊆ Metric.ball p (r₁ + 4 * δ) :=
    Metric.ball_subset_ball (by linarith)
  have hball_vol : ∀ ρ : ℝ, 0 ≤ ρ → volume.real (Metric.ball p ρ) = Real.pi * ρ ^ 2 := fun ρ hρ => by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal]
    change ρ ^ 2 * Real.pi = Real.pi * ρ ^ 2; ring
  have hdiff : volume.real (Metric.ball p (r₁ + 4 * δ) \ Metric.ball p (r₁ - δ)) =
      volume.real (Metric.ball p (r₁ + 4 * δ)) - volume.real (Metric.ball p (r₁ - δ)) :=
    measureReal_sdiff hball_sub Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
  calc volume.real {w : ℂ | r₁ - δ < ‖w - p‖ ∧ ‖w - p‖ < r₁ + 4 * δ}
      ≤ volume.real (Metric.ball p (r₁ + 4 * δ) \ Metric.ball p (r₁ - δ)) :=
        measureReal_mono hsub ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    _ = Real.pi * (r₁ + 4 * δ) ^ 2 - Real.pi * (r₁ - δ) ^ 2 := by
        rw [hdiff, hball_vol _ (by linarith), hball_vol _ (by linarith)]
    _ = Real.pi * (10 * r₁ * δ + 15 * δ ^ 2) := by ring
    _ ≤ 12 * Real.pi * r₁ * δ := by
        have h15 : 15 * δ ^ 2 ≤ 2 * r₁ * δ := by nlinarith
        nlinarith [Real.pi_pos]

/-- Continuity and Plancherel `L²(B(0, R/8))` error bound for smoothed charge minus smoothed area. -/
private lemma smoothed_charge_L2_bound {N : ℕ} (hF : DiskFourierInput)
    {fr : OrthoFrame} {R M_base C_conf r δ K : ℝ}
    (_hR : 0 < R) (hM_base : 0 < M_base) (hC_conf : 0 < C_conf) (hK : 0 < K)
    (hN_pos : 0 < N) (hδ_eq : δ = K * h N) (hδr : δ ≤ r) (hr_hi : r + δ ≤ R / 4) (hr_R8 : r ≤ R / 8)
    {x : Config N} {τ : HullTriangulation x} {Φ : ℂ ≃ₜ ℂ} {u : ℂ → ℝ}
    (hf_memL2 : MemLp ((Metric.ball (0 : ℂ) (R / 2)).indicator (fun z => u z - Real.log (stereoQ z))) 2 volume)
    (hf_L2 : ∫ z in Metric.ball (0 : ℂ) (R / 2), (u z - Real.log (stereoQ z)) ^ 2 ≤ C_conf * h N)
    (hcurv : ∀ (ψ : ℂ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : ℂ) (R / 2) →
      ∫ w : ℂ, (u w - Real.log (stereoQ w)) * (-laplacian2D ψ w) =
        (Real.pi / 3) * (∑ i : Fin N,
          if x i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R then
            ((6 : ℝ) - (τ.degree i : ℝ)) * ψ (Φ (stereoInv fr (x i)))
          else 0) -
        ∫ w : ℂ, (stereoQ w) ^ 2 * ψ w)
    (hψ_sm : ContDiff ℝ ∞ (smoothDisk r δ))
    (hψ_supp : HasCompactSupport (smoothDisk r δ))
    (hψ_zero : ∀ w : ℂ, r + δ / 2 ≤ ‖w‖ → smoothDisk r δ w = 0)
    (hψ_four : ∀ ξ : ℂ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖fourier2D (smoothDisk r δ) ξ‖ ≤
      M_base * Real.sqrt (r / δ)) :
    let I_R : Finset (Fin N) := Finset.univ.filter fun i => x i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R
    let E : ℂ → ℝ := fun w =>
      (Real.pi / 3) * (∑ i ∈ I_R, ((6 : ℝ) - (τ.degree i : ℝ)) *
        smoothDisk r δ (w - Φ (stereoInv fr (x i)))) -
      ∫ z : ℂ, (stereoQ z) ^ 2 * smoothDisk r δ (w - z)
    Continuous E ∧
    ∫ w in Metric.ball (0 : ℂ) (R / 8), (E w) ^ 2 ≤ M_base ^ 2 * (R / 8) * C_conf / K := by
  intro I_R E
  have hh_pos : 0 < h N := Sec1Mesh.h_pos hN_pos
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  let f : ℂ → ℝ := (Metric.ball (0 : ℂ) (R / 2)).indicator (fun z => u z - Real.log (stereoQ z))
  have hq_cont : Continuous (fun z : ℂ => (stereoQ z) ^ 2) := by
    unfold stereoQ
    exact (continuous_const.div (continuous_const.add Complex.continuous_normSq) fun z => by
      change (1 : ℝ) + Complex.normSq z ≠ 0
      linarith [Complex.normSq_nonneg z]).pow 2
  have hA_cont : Continuous (fun w : ℂ => ∫ z : ℂ, (stereoQ z) ^ 2 * smoothDisk r δ (w - z)) := by
    have hA_eq : (fun w : ℂ => ∫ z : ℂ, (stereoQ z) ^ 2 * smoothDisk r δ (w - z)) =
        MeasureTheory.convolution (fun z : ℂ => (stereoQ z) ^ 2) (smoothDisk r δ)
          (ContinuousLinearMap.mul ℝ ℝ) volume := by
      funext w; unfold MeasureTheory.convolution; simp
    rw [hA_eq]
    exact (hψ_supp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hq_cont.locallyIntegrable hψ_sm).continuous
  have hQ_cont : Continuous (fun w : ℂ => ∑ i ∈ I_R, ((6 : ℝ) - (τ.degree i : ℝ)) *
      smoothDisk r δ (w - Φ (stereoInv fr (x i)))) := by
    induction I_R using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (hψ_sm.continuous.comp (continuous_id.sub continuous_const))).add ih
  refine ⟨(continuous_const.mul hQ_cont).sub hA_cont, ?_⟩
  have hlap_sm : ContDiff ℝ ∞ (fun u : ℂ => -laplacian2D (smoothDisk r δ) u) := by
    have hre1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ (smoothDisk r δ) z (1 : ℂ)) :=
      (hψ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have him1 : ContDiff ℝ ∞ (fun z : ℂ => fderiv ℝ (smoothDisk r δ) z Complex.I) :=
      (hψ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hre_eq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (w + (t : ℂ))) 0) =
        fun w => fderiv ℝ (fun z => fderiv ℝ (smoothDisk r δ) z (1 : ℂ)) w (1 : ℂ) := by
      funext w
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ => smoothDisk r δ (w + (t : ℂ))) =
          fun t : ℝ => fderiv ℝ (smoothDisk r δ) (w + (t : ℂ)) (1 : ℂ) := by
        funext t
        have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add w
        have h2 : HasDerivAt (fun s : ℝ => smoothDisk r δ (w + (s : ℂ)))
            (fderiv ℝ (smoothDisk r δ) (w + (t : ℂ)) (1 : ℂ)) t :=
          ((hψ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
        exact h2.deriv
      rw [hd1]
      have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) (1 : ℂ) (0 : ℝ) := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
      have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ (smoothDisk r δ) (w + (s : ℂ)) (1 : ℂ))
          (fderiv ℝ (fun z => fderiv ℝ (smoothDisk r δ) z (1 : ℂ)) (w + ((0 : ℝ) : ℂ)) (1 : ℂ)) (0 : ℝ) :=
        ((hre1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
      simpa using h2.deriv
    have him_eq : (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (w + (t : ℂ) * Complex.I)) 0) =
        fun w => fderiv ℝ (fun z => fderiv ℝ (smoothDisk r δ) z Complex.I) w Complex.I := by
      funext w
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ => smoothDisk r δ (w + (t : ℂ) * Complex.I)) =
          fun t : ℝ => fderiv ℝ (smoothDisk r δ) (w + (t : ℂ) * Complex.I) Complex.I := by
        funext t
        have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I t := by
          have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
          simpa using (h0.mul_const Complex.I).const_add w
        have h2 : HasDerivAt (fun s : ℝ => smoothDisk r δ (w + (s : ℂ) * Complex.I))
            (fderiv ℝ (smoothDisk r δ) (w + (t : ℂ) * Complex.I) Complex.I) t :=
          ((hψ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
        exact h2.deriv
      rw [hd1]
      have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
        have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
        simpa using (h0.mul_const Complex.I).const_add w
      have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ (smoothDisk r δ) (w + (s : ℂ) * Complex.I) Complex.I)
          (fderiv ℝ (fun z => fderiv ℝ (smoothDisk r δ) z Complex.I)
            (w + ((0 : ℝ) : ℂ) * Complex.I) Complex.I) (0 : ℝ) :=
        ((him1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
      simpa using h2.deriv
    have hre2 : ContDiff ℝ ∞ (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (w + (t : ℂ))) 0) := by
      rw [hre_eq]; exact (hre1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have him2 : ContDiff ℝ ∞ (fun w : ℂ => iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (w + (t : ℂ) * Complex.I)) 0) := by
      rw [him_eq]; exact (him1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hre2.add him2).neg
  have hlap_zero_out : ∀ u : ℂ, r + δ ≤ ‖u‖ → -laplacian2D (smoothDisk r δ) u = 0 := by
    intro u hu
    have hnhds : ∀ᶠ z in 𝓝 u, smoothDisk r δ z = 0 := by
      have hopen : IsOpen {z : ℂ | r + δ / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show r + δ / 2 < ‖u‖ by linarith)] with z hz
      exact hψ_zero z hz.le
    have hx0 : iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (u + (t : ℂ))) 0 = 0 := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), smoothDisk r δ (u + (t : ℂ)) = 0 :=
        ((continuous_const.add Complex.continuous_ofReal).tendsto 0).eventually (by simpa using hnhds)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ => smoothDisk r δ (u + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [h0.eventually_nhds] with t ht
        have hteq : (fun s : ℝ => smoothDisk r δ (u + (s : ℂ))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
        exact hteq.deriv_eq.trans (by simp)
      exact hd.deriv_eq.trans (by simp)
    have hy0 : iteratedDeriv 2 (fun t : ℝ => smoothDisk r δ (u + (t : ℂ) * Complex.I)) 0 = 0 := by
      have h0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), smoothDisk r δ (u + (t : ℂ) * Complex.I) = 0 :=
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0).eventually
          (by simpa using hnhds)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ => smoothDisk r δ (u + (s : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [h0.eventually_nhds] with t ht
        have hteq : (fun s : ℝ => smoothDisk r δ (u + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
        exact hteq.deriv_eq.trans (by simp)
      exact hd.deriv_eq.trans (by simp)
    unfold laplacian2D; simp [hx0, hy0]
  have hlap_supp : HasCompactSupport (fun u : ℂ => -laplacian2D (smoothDisk r δ) u) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (r + δ)) fun u hu => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hu (hlap_zero_out u hnot.le)
  have hE_eq : ∀ w ∈ Metric.ball (0 : ℂ) (R / 8),
      E w = ∫ z : ℂ, f z * (-laplacian2D (smoothDisk r δ) (w - z)) := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw
    let ψ_w : ℂ → ℝ := fun z => smoothDisk r δ (w - z)
    have hψw_sm : ContDiff ℝ ∞ ψ_w := hψ_sm.comp (contDiff_const.sub contDiff_id)
    have hψw_tsupp : tsupport ψ_w ⊆ Metric.ball (0 : ℂ) (R / 2) := by
      have hsub_cl : tsupport ψ_w ⊆ Metric.closedBall w (r + δ / 2) :=
        closure_minimal (fun z hz => by
          by_contra hnot
          simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
          rw [norm_sub_rev] at hnot
          exact hz (hψ_zero _ hnot.le)) Metric.isClosed_closedBall
      intro z hz
      have h1 := hsub_cl hz
      simp only [Metric.mem_closedBall, dist_eq_norm] at h1
      simp only [Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
        have := norm_add_le w (z - w); simpa using this
      linarith
    have hψw_supp : HasCompactSupport ψ_w :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w (r + δ / 2)) fun z hz => by
        by_contra hnot
        simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
        rw [norm_sub_rev] at hnot
        exact hz (hψ_zero _ hnot.le)
    have hcurv_w := hcurv ψ_w hψw_sm hψw_supp hψw_tsupp
    have hsum_eq : (∑ i : Fin N,
        if x i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R then
          ((6 : ℝ) - (τ.degree i : ℝ)) * ψ_w (Φ (stereoInv fr (x i)))
        else 0) =
        ∑ i ∈ I_R, ((6 : ℝ) - (τ.degree i : ℝ)) * smoothDisk r δ (w - Φ (stereoInv fr (x i))) := by
      simp only [I_R, Finset.sum_filter, ψ_w]
    rw [hsum_eq] at hcurv_w
    change ∫ z : ℂ, (u z - Real.log (stereoQ z)) * (-laplacian2D ψ_w z) = E w at hcurv_w
    rw [← hcurv_w]
    congr 1; funext z
    rw [laplacian2D_sub_left]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) (R / 2)
    · simp [f, Set.indicator_of_mem hz]
    · simp only [f, Set.indicator_of_notMem hz, zero_mul]
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz
      have hdist : r + δ ≤ ‖w - z‖ := by
        have := norm_sub_norm_le z w; rw [norm_sub_rev] at this; linarith
      rw [hlap_zero_out _ hdist, mul_zero]
  let g_conv : ℂ → ℝ := fun w => ∫ z : ℂ, f z * (-laplacian2D (smoothDisk r δ) (w - z))
  have hf_L1 : Integrable f volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    have hmem2_rest : MemLp (fun w => u w - Real.log (stereoQ w)) 2
        (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) := by
      refine (hf_memL2.restrict (Metric.ball (0 : ℂ) (R / 2))).ae_eq ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
      simp [Set.indicator_of_mem hw]
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (R / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact hmem2_rest.integrable (by norm_num)
  have hg_cont : Continuous g_conv := by
    have heq : g_conv = MeasureTheory.convolution f (fun u => -laplacian2D (smoothDisk r δ) u)
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
      funext w; unfold g_conv MeasureTheory.convolution; simp
    rw [heq]
    exact (hlap_supp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hf_L1.locallyIntegrable hlap_sm).continuous
  have hg_supp : HasCompactSupport g_conv :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R / 2 + r + δ)) fun w hw => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      apply hw
      unfold g_conv
      have h0 : ∀ z : ℂ, f z * (-laplacian2D (smoothDisk r δ) (w - z)) = 0 := fun z => by
        by_cases hz : z ∈ Metric.ball (0 : ℂ) (R / 2)
        · simp only [Metric.mem_ball, dist_zero_right] at hz
          have hge : r + δ ≤ ‖w - z‖ := by have := norm_sub_norm_le w z; linarith
          rw [hlap_zero_out _ hge, mul_zero]
        · simp [f, Set.indicator_of_notMem hz]
      simp [h0]
  have hg2_int : Integrable (fun w : ℂ => (g_conv w) ^ 2) volume := by
    have hsq : (fun w : ℂ => (g_conv w) ^ 2) = fun w => g_conv w * g_conv w := by funext w; ring
    rw [hsq]
    exact (hg_cont.mul hg_cont).integrable_of_hasCompactSupport hg_supp.mul_left
  have hr_pos : 0 < r := lt_of_lt_of_le hδ_pos hδr
  let M : ℝ := M_base * Real.sqrt (r / δ)
  have hplan := hF.plancherel_laplacian_conv f (smoothDisk r δ) M (by positivity)
    hf_memL2 hψ_sm hψ_supp hψ_four
  have hf2_eq : ∫ z : ℂ, (f z) ^ 2 =
      ∫ z in Metric.ball (0 : ℂ) (R / 2), (u z - Real.log (stereoQ z)) ^ 2 := by
    have hrew : (fun z : ℂ => (f z) ^ 2) =
        (Metric.ball (0 : ℂ) (R / 2)).indicator (fun z => (u z - Real.log (stereoQ z)) ^ 2) := by
      funext z
      by_cases hz : z ∈ Metric.ball (0 : ℂ) (R / 2)
      · simp [f, Set.indicator_of_mem hz]
      · simp [f, Set.indicator_of_notMem hz]
    rw [hrew, integral_indicator Metric.isOpen_ball.measurableSet]
  have hcongr_E : ∫ w in Metric.ball (0 : ℂ) (R / 8), (E w) ^ 2 =
      ∫ w in Metric.ball (0 : ℂ) (R / 8), (g_conv w) ^ 2 :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => by rw [hE_eq w hw]
  have hset_le : ∫ w in Metric.ball (0 : ℂ) (R / 8), (g_conv w) ^ 2 ≤ ∫ w : ℂ, (g_conv w) ^ 2 :=
    setIntegral_le_integral hg2_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hM2 : M ^ 2 * (C_conf * h N) ≤ M_base ^ 2 * (R / 8) * C_conf / K := by
    have hMsq : M ^ 2 = M_base ^ 2 * (r / δ) := by
      simp only [M, mul_pow, Real.sq_sqrt (div_nonneg hr_pos.le hδ_pos.le)]
    rw [hMsq]
    have h1 : M_base ^ 2 * (r / δ) * (C_conf * h N) = M_base ^ 2 * r * C_conf / K := by
      rw [hδ_eq]; field_simp [hK.ne', hh_pos.ne']
    rw [h1]
    have hnum : M_base ^ 2 * r * C_conf ≤ M_base ^ 2 * (R / 8) * C_conf :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_R8 (sq_nonneg M_base)) hC_conf.le
    exact div_le_div_of_nonneg_right hnum hK.le
  calc ∫ w in Metric.ball (0 : ℂ) (R / 8), (E w) ^ 2
      = ∫ w in Metric.ball (0 : ℂ) (R / 8), (g_conv w) ^ 2 := hcongr_E
    _ ≤ ∫ w : ℂ, (g_conv w) ^ 2 := hset_le
    _ ≤ M ^ 2 * ∫ z : ℂ, (f z) ^ 2 := hplan
    _ ≤ M ^ 2 * (C_conf * h N) := by
        rw [hf2_eq]; exact mul_le_mul_of_nonneg_left hf_L2 (sq_nonneg M)
    _ ≤ M_base ^ 2 * (R / 8) * C_conf / K := hM2

/-! ### 5. Main Section 4 Theorem: Both Defect Signs at Scale `√N` -/

/-- Lower bounds `≥ c(U) √N` on both degree `< 6` and degree `> 6` vertices in any patch `U`
containing a stereographic disk `stereoMap fr '' B(0, R)`. -/
theorem lower_defect_counts_of_conformal {T : ℝ} (hOx : OxfordInputs T)
    (hP : PoissonBallInput) (hB : BeltramiConformalInput) (hF : DiskFourierInput)
    (fr : OrthoFrame) (R : ℝ) (hR : 0 < R) (hR1 : R < 1 / 2)
    (U : Set Point) (hchart : stereoMap fr '' Metric.ball (0 : ℂ) R ⊆ U) :
    ∃ (c_lo : ℝ) (N₀ : ℕ), 0 < c_lo ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (x : Ground N) (τ : HullTriangulation x.val),
          c_lo * Real.sqrt (N : ℝ) ≤ ((defectBelow6 U x.val τ).card : ℝ) ∧
          c_lo * Real.sqrt (N : ℝ) ≤ ((defectAbove6 U x.val τ).card : ℝ) := by
  obtain ⟨C_conf, hC_conf, hcomp⟩ :=
    Sec3Conformal.conformal_comparison hOx hP hB fr R hR hR1
  obtain ⟨M_base, hM_base, hsd⟩ := smoothDisk_properties hF
  -- Fixed geometric parameters `r₀, r₁, b, K`.
  let r₀ : ℝ := R / 8
  let r₁ : ℝ := min (R / 16) (1 / 8)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by norm_num)
  have hr₁_le_R16 : r₁ ≤ R / 16 := min_le_left _ _
  have hr₁_le_18 : r₁ ≤ 1 / 8 := min_le_right _ _
  let b : ℝ := min ((1 / 4 : ℝ) * Real.pi * r₁ ^ 2) (Real.pi / 12)
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  have hb_le1 : b ≤ (1 / 4 : ℝ) * Real.pi * r₁ ^ 2 := min_le_left _ _
  have hb_le2 : b ≤ Real.pi / 12 := min_le_right _ _
  let C_err : ℝ := M_base ^ 2 * (R / 8) * C_conf
  have hC_err_pos : 0 < C_err := by positivity
  let K : ℝ := max 1 (8 * C_err / (b ^ 2 * Real.pi * r₀ ^ 2))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : 8 * C_err / (b ^ 2 * Real.pi * r₀ ^ 2) ≤ K := le_max_right _ _
  let c_lo : ℝ := r₀ ^ 2 / (24 * r₁ * K)
  have hc_lo_pos : 0 < c_lo := by positivity
  -- Extract explicit threshold `N₀` from eventual conditions.
  have hev : ∀ᶠ N in atTop, ∀ (x : Ground N) (τ : HullTriangulation x.val),
      c_lo * Real.sqrt (N : ℝ) ≤ ((defectBelow6 U x.val τ).card : ℝ) ∧
      c_lo * Real.sqrt (N : ℝ) ≤ ((defectAbove6 U x.val τ).card : ℝ) := by
    filter_upwards [hcomp, eventually_gt_atTop 0,
      Sec1Mesh.h_tendsto_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < r₁ / (16 * K) by positivity))]
      with N hcompN hN_pos hh_small
    intro x τ
    have hh_pos : 0 < h N := Sec1Mesh.h_pos hN_pos
    let δ : ℝ := K * h N
    have hδ_pos : 0 < δ := mul_pos hK_pos hh_pos
    have hδ_small : δ ≤ r₁ / 16 := by
      have h1 := mul_lt_mul_of_pos_left hh_small hK_pos
      have h2 : K * (r₁ / (16 * K)) = r₁ / 16 := by field_simp [hK_pos.ne']
      linarith
    obtain ⟨Φ, u, _hPhi_unif, hf_memL2, hf_L2, hcurv⟩ := hcompN x τ
    let r₂ : ℝ := r₁ + 3 * δ
    have hr₂_le : r₂ ≤ R / 8 := by simp only [r₂]; linarith
    obtain ⟨hψ₁_sm, hψ₁_supp, hψ₁_bd, hψ₁_plat, hψ₁_zero, hψ₁_four⟩ :=
      hsd (r := r₁) hδ_pos (by linarith)
    obtain ⟨hψ₂_sm, hψ₂_supp, hψ₂_bd, hψ₂_plat, hψ₂_zero, hψ₂_four⟩ :=
      hsd (r := r₂) hδ_pos (by simp only [r₂]; linarith)
    let I_R : Finset (Fin N) := Finset.univ.filter fun i => x.val i ∈ stereoMap fr '' Metric.ball (0 : ℂ) R
    let p : Fin N → ℂ := fun i => Φ (stereoInv fr (x.val i))
    let Q (ψ : ℂ → ℝ) (w : ℂ) : ℝ := ∑ i ∈ I_R, ((6 : ℝ) - (τ.degree i : ℝ)) * ψ (w - p i)
    let A (ψ : ℂ → ℝ) (w : ℂ) : ℝ := ∫ z : ℂ, (stereoQ z) ^ 2 * ψ (w - z)
    let E (ψ : ℂ → ℝ) (w : ℂ) : ℝ := (Real.pi / 3) * Q ψ w - A ψ w
    obtain ⟨hE1_cont, hE1_L2⟩ := smoothed_charge_L2_bound hF hR hM_base hC_conf hK_pos hN_pos rfl
      (by linarith) (by linarith) (by linarith) hf_memL2 hf_L2 hcurv hψ₁_sm hψ₁_supp hψ₁_zero hψ₁_four
    obtain ⟨hE2_cont, hE2_L2⟩ := smoothed_charge_L2_bound hF hR hM_base hC_conf hK_pos hN_pos rfl
      (by simp only [r₂]; linarith) (by simp only [r₂]; linarith) hr₂_le hf_memL2 hf_L2 hcurv
      hψ₂_sm hψ₂_supp hψ₂_zero hψ₂_four
    -- Markov's inequality on `B(0, r₀)` for bad centers at `r₁` and `r₂`.
    let Bad1 : Set ℂ := Metric.ball (0 : ℂ) r₀ ∩ {w : ℂ | b < |E (smoothDisk r₁ δ) w|}
    let Bad2 : Set ℂ := Metric.ball (0 : ℂ) r₀ ∩ {w : ℂ | b < |E (smoothDisk r₂ δ) w|}
    have hmarkov : ∀ (g : ℂ → ℝ), Continuous g →
        (∫ w in Metric.ball (0 : ℂ) r₀, (g w) ^ 2 ≤ C_err / K) →
        volume.real (Metric.ball (0 : ℂ) r₀ ∩ {w : ℂ | b < |g w|}) ≤ (1 / 8 : ℝ) * Real.pi * r₀ ^ 2 := by
      intro g hg_cont hg_L2
      let S_bad : Set ℂ := Metric.ball (0 : ℂ) r₀ ∩ {w : ℂ | b < |g w|}
      have hS_meas : MeasurableSet S_bad :=
        Metric.isOpen_ball.measurableSet.inter
          (isOpen_lt continuous_const hg_cont.abs).measurableSet
      have hg2_int : IntegrableOn (fun w : ℂ => (g w) ^ 2) (Metric.ball (0 : ℂ) r₀) volume :=
        (hg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r₀) |>.mono_set
          Metric.ball_subset_closedBall
      have h1 : b ^ 2 * volume.real S_bad ≤ ∫ w in S_bad, (g w) ^ 2 := by
        have hconst : ∫ _ in S_bad, (b ^ 2 : ℝ) = b ^ 2 * volume.real S_bad := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const
            (hs := ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne))
          (hg2_int.mono_set Set.inter_subset_left) hS_meas fun w hw => ?_
        have hlt : b < |g w| := hw.2
        rw [← sq_abs (g w)]
        exact pow_le_pow_left₀ hb_pos.le hlt.le 2
      have h2 : ∫ w in S_bad, (g w) ^ 2 ≤ ∫ w in Metric.ball (0 : ℂ) r₀, (g w) ^ 2 :=
        setIntegral_mono_set hg2_int (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall Set.inter_subset_left)
      have h3 : C_err / K ≤ b ^ 2 * ((1 / 8 : ℝ) * Real.pi * r₀ ^ 2) := by
        have hK_mul : 8 * C_err ≤ K * (b ^ 2 * Real.pi * r₀ ^ 2) := by
          have := (div_le_iff₀ (by positivity : 0 < b ^ 2 * Real.pi * r₀ ^ 2)).mp hK_ge
          linarith
        rw [div_le_iff₀ hK_pos]
        linarith
      nlinarith [sq_pos_of_pos hb_pos]
    have hBad1_vol : volume.real Bad1 ≤ (1 / 8 : ℝ) * Real.pi * r₀ ^ 2 := hmarkov _ hE1_cont hE1_L2
    have hBad2_vol : volume.real Bad2 ≤ (1 / 8 : ℝ) * Real.pi * r₀ ^ 2 := hmarkov _ hE2_cont hE2_L2
    let G : Set ℂ := Metric.ball (0 : ℂ) r₀ \ (Bad1 ∪ Bad2)
    have hball_r0 : volume.real (Metric.ball (0 : ℂ) r₀) = Real.pi * r₀ ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr₀_pos.le, ENNReal.coe_toReal]
      change r₀ ^ 2 * Real.pi = Real.pi * r₀ ^ 2; ring
    have hG_vol : (1 / 2 : ℝ) * Real.pi * r₀ ^ 2 ≤ volume.real G := by
      have hBad_sub : Bad1 ∪ Bad2 ⊆ Metric.ball (0 : ℂ) r₀ :=
        Set.union_subset Set.inter_subset_left Set.inter_subset_left
      have hBad_meas : MeasurableSet (Bad1 ∪ Bad2) :=
        (Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hE1_cont.abs).measurableSet).union
          (Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hE2_cont.abs).measurableSet)
      have hdiff : volume.real G = volume.real (Metric.ball (0 : ℂ) r₀) - volume.real (Bad1 ∪ Bad2) :=
        measureReal_sdiff hBad_sub hBad_meas measure_ball_lt_top.ne
      have hunion : volume.real (Bad1 ∪ Bad2) ≤ volume.real Bad1 + volume.real Bad2 :=
        measureReal_union_le Bad1 Bad2
      nlinarith [Real.pi_pos, sq_nonneg r₀]
    -- Every `w ∈ G` has BOTH a `< 6` vertex and a `> 6` vertex in the annulus `(r₁ - δ, r₁ + 4δ)`.
    have hG_both : ∀ w ∈ G,
        (∃ i ∈ defectBelow6 U x.val τ, r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ) ∧
        (∃ i ∈ defectAbove6 U x.val τ, r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ) := by
      intro w hw
      have hwB : w ∈ Metric.ball (0 : ℂ) r₀ := hw.1
      have hE1_le : |E (smoothDisk r₁ δ) w| ≤ b := by
        by_contra hgt; push Not at hgt
        exact hw.2 (Or.inl ⟨hwB, hgt⟩)
      have hE2_le : |E (smoothDisk r₂ δ) w| ≤ b := by
        by_contra hgt; push Not at hgt
        exact hw.2 (Or.inr ⟨hwB, hgt⟩)
      obtain ⟨hA1_lo, hA1_hi⟩ := smoothed_area_bounds (r := r₁) hR hR1 hδ_pos (by linarith) (by linarith)
        hψ₁_sm.continuous hψ₁_bd hψ₁_plat hψ₁_zero hwB
      obtain ⟨hA2_lo, hA2_hi⟩ := smoothed_area_bounds (r := r₂) hR hR1 hδ_pos (by simp only [r₂]; linarith)
        (by simp only [r₂]; linarith) hψ₂_sm.continuous hψ₂_bd hψ₂_plat hψ₂_zero hwB
      set A1 : ℝ := A (smoothDisk r₁ δ) w
      set A2 : ℝ := A (smoothDisk r₂ δ) w
      set Q1 : ℝ := Q (smoothDisk r₁ δ) w
      set Q2 : ℝ := Q (smoothDisk r₂ δ) w
      set E1 : ℝ := E (smoothDisk r₁ δ) w
      set E2 : ℝ := E (smoothDisk r₂ δ) w
      change Real.pi * (r₁ - δ) ^ 2 ≤ A1 at hA1_lo
      change A1 ≤ 4 * Real.pi * (r₁ + δ) ^ 2 at hA1_hi
      change Real.pi * (r₂ - δ) ^ 2 ≤ A2 at hA2_lo
      change A2 ≤ 4 * Real.pi * (r₂ + δ) ^ 2 at hA2_hi
      have hA1_half : (1 / 2 : ℝ) * Real.pi * r₁ ^ 2 ≤ A1 := by
        have h1 : (3 / 4 : ℝ) * r₁ ≤ r₁ - δ := by linarith only [hδ_small, hr₁_pos]
        have h2 : (1 / 2 : ℝ) * r₁ ^ 2 ≤ (r₁ - δ) ^ 2 := by nlinarith only [h1, hr₁_pos]
        nlinarith only [hA1_lo, h2, Real.pi_pos]
      have hA2_half : (1 / 2 : ℝ) * Real.pi * r₁ ^ 2 ≤ A2 := by
        have h1 : r₁ ≤ r₂ - δ := by simp only [r₂]; linarith only [hδ_pos]
        have h2 : (1 / 2 : ℝ) * r₁ ^ 2 ≤ (r₂ - δ) ^ 2 := by nlinarith only [h1, hr₁_pos]
        nlinarith only [hA2_lo, h2, Real.pi_pos]
      have hA1_tenth : A1 ≤ (1 / 10 : ℝ) * Real.pi := by
        have h1 : r₁ + δ ≤ (5 / 32 : ℝ) := by linarith only [hr₁_le_18, hδ_small]
        have h2 : (r₁ + δ) ^ 2 ≤ (5 / 32 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hr₁_pos, hδ_pos]) h1 2
        nlinarith only [hA1_hi, h2, Real.pi_pos]
      have hA2_tenth : A2 ≤ (1 / 10 : ℝ) * Real.pi := by
        have h1 : r₂ + δ ≤ (5 / 32 : ℝ) := by simp only [r₂]; linarith only [hr₁_le_18, hδ_small]
        have h2 : (r₂ + δ) ^ 2 ≤ (5 / 32 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by simp only [r₂]; linarith only [hr₁_pos, hδ_pos]) h1 2
        nlinarith only [hA2_hi, h2, Real.pi_pos]
      have hE1_lo : -b ≤ E1 := (abs_le.mp hE1_le).1
      have hE1_hi : E1 ≤ b := (abs_le.mp hE1_le).2
      have hE2_lo : -b ≤ E2 := (abs_le.mp hE2_le).1
      have hE2_hi : E2 ≤ b := (abs_le.mp hE2_le).2
      have hE1_def : (Real.pi / 3) * Q1 = A1 + E1 := by simp only [E1, E, Q1, A1]; ring
      have hE2_def : (Real.pi / 3) * Q2 = A2 + E2 := by simp only [E2, E, Q2, A2]; ring
      have hpir1_pos : 0 < Real.pi * r₁ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr₁_pos)
      have hQ1_pos : 0 < Q1 := by
        have h2 : 0 < (Real.pi / 3) * Q1 := by
          linarith only [hE1_def, hA1_half, hE1_lo, hb_le1, hpir1_pos]
        exact pos_of_mul_pos_right h2 (by positivity)
      have hQ1_lt1 : Q1 < 1 := by
        have h2 : (Real.pi / 3) * Q1 < Real.pi / 3 := by
          linarith only [hE1_def, hA1_tenth, hE1_hi, hb_le2, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hQ2_pos : 0 < Q2 := by
        have h2 : 0 < (Real.pi / 3) * Q2 := by
          linarith only [hE2_def, hA2_half, hE2_lo, hb_le1, hpir1_pos]
        exact pos_of_mul_pos_right h2 (by positivity)
      have hQ2_lt1 : Q2 < 1 := by
        have h2 : (Real.pi / 3) * Q2 < Real.pi / 3 := by
          linarith only [hE2_def, hA2_tenth, hE2_hi, hb_le2, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hψ₂_plat' : ∀ z, ‖z‖ ≤ r₁ + 2 * δ → smoothDisk r₂ δ z = 1 := fun z hz =>
        hψ₂_plat z (by simp only [r₂]; linarith)
      have hψ₂_zero' : ∀ z, r₁ + 3 * δ + δ / 2 ≤ ‖z‖ → smoothDisk r₂ δ z = 0 := fun z hz =>
        hψ₂_zero z (by simp only [r₂]; linarith)
      obtain ⟨⟨i₁, hi₁, hdeg1, hlo1, hhi1⟩, ⟨i₂, hi₂, hdeg2, hlo2, hhi2⟩⟩ :=
        annulus_has_both_signs hδ_pos hψ₁_bd hψ₁_plat hψ₁_zero hψ₂_bd hψ₂_plat' hψ₂_zero'
          hQ1_pos hQ1_lt1 hQ2_pos hQ2_lt1
      refine ⟨⟨i₁, ?_, hlo1, hhi1⟩, ⟨i₂, ?_, hlo2, hhi2⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hchart (Finset.mem_filter.mp hi₁).2, hdeg1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hchart (Finset.mem_filter.mp hi₂).2, hdeg2⟩
    -- Double-counting helper: any `S : Finset (Fin N)` whose annuli cover `G` has `card ≥ c_lo √N`.
    have hcount : ∀ S : Finset (Fin N),
        (∀ w ∈ G, ∃ i ∈ S, r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ) →
        c_lo * Real.sqrt (N : ℝ) ≤ (S.card : ℝ) := by
      intro S hcov
      have hsub : G ⊆ ⋃ i ∈ S, {w : ℂ | r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ} := by
        intro w hw
        obtain ⟨i, hi, hlo, hhi⟩ := hcov w hw
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hlo, hhi⟩
      have hfin : volume (⋃ i ∈ S, {w : ℂ | r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ}) ≠ ⊤ := by
        refine ne_of_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
        refine ENNReal.sum_lt_top.mpr fun i _ => ?_
        have hsub_b : {w : ℂ | r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ} ⊆
            Metric.ball (p i) (r₁ + 4 * δ) := fun w hw => by
          simpa [Metric.mem_ball, dist_eq_norm] using hw.2
        exact (measure_mono hsub_b).trans_lt measure_ball_lt_top
      have hvol_le : volume.real G ≤ (S.card : ℝ) * (12 * Real.pi * r₁ * δ) := by
        calc volume.real G
            ≤ volume.real (⋃ i ∈ S, {w : ℂ | r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ}) :=
              measureReal_mono hsub hfin
          _ ≤ ∑ i ∈ S, volume.real {w : ℂ | r₁ - δ < ‖w - p i‖ ∧ ‖w - p i‖ < r₁ + 4 * δ} :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ S, (12 * Real.pi * r₁ * δ) :=
              Finset.sum_le_sum fun i _ => annulus_volume_le hδ_pos hδ_small (p i)
          _ = (S.card : ℝ) * (12 * Real.pi * r₁ * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hchain : (1 / 2 : ℝ) * Real.pi * r₀ ^ 2 ≤ (S.card : ℝ) * (12 * Real.pi * r₁ * δ) :=
        hG_vol.trans hvol_le
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN_pos)
      have hδ_eq : δ = K / Real.sqrt (N : ℝ) := by simp only [δ, h, div_eq_mul_inv]
      rw [hδ_eq] at hchain
      have h1 : (1 / 2 : ℝ) * Real.pi * r₀ ^ 2 * Real.sqrt (N : ℝ) ≤
          (S.card : ℝ) * (12 * Real.pi * r₁ * K) := by
        have hmul := mul_le_mul_of_nonneg_right hchain hsqrt_pos.le
        have hrhs : (S.card : ℝ) * (12 * Real.pi * r₁ * (K / Real.sqrt (N : ℝ))) * Real.sqrt (N : ℝ) =
            (S.card : ℝ) * (12 * Real.pi * r₁ * K) := by field_simp [hsqrt_pos.ne']
        linarith
      have h2 : c_lo * Real.sqrt (N : ℝ) * (12 * Real.pi * r₁ * K) =
          (1 / 2 : ℝ) * Real.pi * r₀ ^ 2 * Real.sqrt (N : ℝ) := by
        simp only [c_lo]; field_simp [hr₁_pos.ne', hK_pos.ne']; ring
      have hden_pos : 0 < 12 * Real.pi * r₁ * K := by positivity
      nlinarith
    exact ⟨hcount _ (fun w hw => (hG_both w hw).1), hcount _ (fun w hw => (hG_both w hw).2)⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨c_lo, N₀, hc_lo_pos, hN₀⟩

end ThomsonDefects.Sec4TwoSign
