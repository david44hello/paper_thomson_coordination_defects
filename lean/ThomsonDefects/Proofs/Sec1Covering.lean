-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Witnesses
public import ThomsonDefects.Proofs.Sec1Mesh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 1 (Part 2): Covering Radius and Convex-Hull Geometry

Completes Section 1 of this paper using the separation, cap-count, and dyadic-sum bounds
from `ThomsonDefects.Proofs.Sec1Mesh`:
1. Geodesic second-derivative control along great circles on `S²`.
2. Spherical maximum principle outside small `h/12`-caps around charges (`U ≤ m + 208/h`).
3. Interior Poisson bound `U((1 - t) y) ≤ m + 2600/h` for `h ≤ t ≤ 1/2`.
4. Hole comparison yielding covering radius `≤ C_cov * h`.
5. Convex-hull consequences: `0 ∈ interior (convexHull ℝ (Set.range x))`, face diameter
   `≤ 2 * C_cov * h`, and uniformly bounded triangulation degrees `τ.degree i ≤ D_max`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec1Covering

open Filter Topology MeasureTheory Real Sec1Mesh
open scoped Classical ENNReal

/-! ### Orthonormal frame at any unit vector and unit-speed great circles -/

/-- Construct an orthonormal frame `OrthoFrame` centered at any unit vector `p₀ ∈ S²`. -/
lemma exists_orthoFrame (p₀ : Point) (hp₀ : ‖p₀‖ = 1) :
    ∃ fr : OrthoFrame, fr.p₀ = p₀ := by
  let v : Point := if |p₀ 0| < 1 / 2 then Witnesses.stdVec 0 else Witnesses.stdVec 1
  have hv_norm : ‖v‖ = 1 := by
    by_cases h0 : |p₀ 0| < 1 / 2
    · have hv : v = Witnesses.stdVec 0 := ite_eq_left_iff.mpr fun h => (h h0).elim
      rw [hv]; exact Witnesses.norm_stdVec 0
    · have hv : v = Witnesses.stdVec 1 := ite_eq_right_iff.mpr fun h => (h0 h).elim
      rw [hv]; exact Witnesses.norm_stdVec 1
  have hv_inner : |inner ℝ v p₀| < 1 := by
    have hsq : (p₀ 0) ^ 2 + (p₀ 1) ^ 2 + (p₀ 2) ^ 2 = 1 := by
      have h1 : ‖p₀‖ ^ 2 = 1 := by rw [hp₀]; norm_num
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [Real.inner_apply] at h1
      linarith
    by_cases h0 : |p₀ 0| < 1 / 2
    · have hv : v = Witnesses.stdVec 0 := ite_eq_left_iff.mpr fun h => (h h0).elim
      rw [hv]
      simp only [Witnesses.stdVec, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      linarith
    · have hv : v = Witnesses.stdVec 1 := ite_eq_right_iff.mpr fun h => (h0 h).elim
      rw [hv]
      simp only [Witnesses.stdVec, EuclideanSpace.inner_single_left, one_mul, conj_trivial]
      push Not at h0
      have h0sq : (1 / 4 : ℝ) ≤ (p₀ 0) ^ 2 := by nlinarith [sq_abs (p₀ 0)]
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
      nlinarith [sq_abs (inner ℝ v p₀), abs_nonneg (inner ℝ v p₀)]
    nlinarith [norm_nonneg w]
  let e₁ : Point := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have he₁_orth : inner ℝ e₁ p₀ = 0 := by simp [e₁, inner_smul_left, hw_orth]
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

/-- Parseval identity in `ℝ³` for an orthonormal frame `fr`. -/
lemma orthoFrame_parseval (fr : OrthoFrame) (q : Point) :
    inner ℝ fr.e₁ q ^ 2 + inner ℝ fr.e₂ q ^ 2 + inner ℝ fr.p₀ q ^ 2 = ‖q‖ ^ 2 := by
  have h1 : inner ℝ fr.e₁ fr.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, fr.norm_e₁]; norm_num
  have h2 : inner ℝ fr.e₂ fr.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, fr.norm_e₂]; norm_num
  have h0 : inner ℝ fr.p₀ fr.p₀ = 1 := by rw [real_inner_self_eq_norm_sq, fr.norm_p₀]; norm_num
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  let b : Fin 3 → Point := ![fr.e₁, fr.e₂, fr.p₀]
  have hlin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hinner : ∀ u : Point, inner ℝ u (∑ k : Fin 3, c k • b k) = 0 := by
      intro u; rw [hc, inner_zero_right]
    fin_cases i
    · have := hinner fr.e₁
      simp only [b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_right, inner_smul_right, h1, fr.orth_₁₂, fr.orth_₁₀, mul_one, mul_zero,
        add_zero] at this
      exact this
    · have := hinner fr.e₂
      simp only [b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_right, inner_smul_right, h21, h2, fr.orth_₂₀, mul_one, mul_zero,
        add_zero, zero_add] at this
      exact this
    · have := hinner fr.p₀
      simp only [b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_right, inner_smul_right, h01, h02, h0, mul_one, mul_zero,
        add_zero, zero_add] at this
      exact this
  have htop : Submodule.span ℝ (Set.range b) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hlin, Fintype.card_fin, finrank_euclideanSpace_fin])
  let B := Module.Basis.mk hlin htop.ge
  have hq_eq : q = inner ℝ fr.e₁ q • fr.e₁ + inner ℝ fr.e₂ q • fr.e₂ + inner ℝ fr.p₀ q • fr.p₀ := by
    have hrep := (B.sum_repr q).symm
    have hc : ∀ k : Fin 3, B k = b k := fun k => Module.Basis.mk_apply hlin _ k
    simp only [Fin.sum_univ_three, hc, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hrep
    have h0' : B.repr q 0 = inner ℝ fr.e₁ q := by
      have := congrArg (inner ℝ fr.e₁) hrep
      simp only [inner_add_right, inner_smul_right, h1, fr.orth_₁₂, fr.orth_₁₀, mul_one,
        mul_zero, add_zero] at this
      exact this.symm
    have h1' : B.repr q 1 = inner ℝ fr.e₂ q := by
      have := congrArg (inner ℝ fr.e₂) hrep
      simp only [inner_add_right, inner_smul_right, h21, h2, fr.orth_₂₀, mul_one,
        mul_zero, add_zero, zero_add] at this
      exact this.symm
    have h2' : B.repr q 2 = inner ℝ fr.p₀ q := by
      have := congrArg (inner ℝ fr.p₀) hrep
      simp only [inner_add_right, inner_smul_right, h01, h02, h0, mul_one,
        mul_zero, add_zero, zero_add] at this
      exact this.symm
    rw [h0', h1', h2'] at hrep
    exact hrep
  conv_rhs => rw [← real_inner_self_eq_norm_sq, hq_eq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h1, h2, h0, fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02, mul_zero, mul_one, add_zero,
    zero_add]
  ring

/-- Unit-speed great circle `γ(t) = cos t • p + sin t • v`. -/
def geodesicPt (p v : Point) (t : ℝ) : Point :=
  Real.cos t • p + Real.sin t • v

lemma geodesicPt_norm {p v : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : inner ℝ p v = 0)
    (t : ℝ) : ‖geodesicPt p v t‖ = 1 := by
  have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hpv
  have hsq : ‖geodesicPt p v t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold geodesicPt
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hp, hv, hpv, hvp, mul_zero, add_zero, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (geodesicPt p v t)]

lemma geodesicPt_dist_sq {p v q : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : inner ℝ p v = 0)
    (hq : ‖q‖ = 1) (t : ℝ) :
    dist (geodesicPt p v t) q ^ 2 =
      2 - 2 * Real.cos t * inner ℝ p q - 2 * Real.sin t * inner ℝ v q := by
  have hgn : ‖geodesicPt p v t‖ = 1 := geodesicPt_norm hp hv hpv t
  have hcomm : inner ℝ q (geodesicPt p v t) = inner ℝ (geodesicPt p v t) q := real_inner_comm _ _
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hgn, hq, hcomm]
  unfold geodesicPt
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  ring

lemma geodesicPt_dist_self_le {p v : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : inner ℝ p v = 0) (s : ℝ) :
    dist (geodesicPt p v s) p ≤ |s| := by
  have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hpv
  have hds : dist (geodesicPt p v s) p ^ 2 = 2 - 2 * Real.cos s := by
    have h1 := geodesicPt_dist_sq hp hv hpv hp s
    rw [real_inner_self_eq_norm_sq, hp, hvp] at h1
    linarith
  have hcos : 2 - 2 * Real.cos s = 4 * Real.sin (s / 2) ^ 2 := by
    have h := Real.cos_two_mul (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rw [h2] at h
    nlinarith [Real.sin_sq_add_cos_sq (s / 2)]
  have hsin : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
  have hsq : dist (geodesicPt p v s) p ^ 2 ≤ |s| ^ 2 := by
    rw [hds, hcos]
    have h1 : |Real.sin (s / 2)| ^ 2 ≤ |s / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at h1
    have h2 : (s / 2) ^ 2 = s ^ 2 / 4 := by ring
    rw [sq_abs]; linarith
  nlinarith [dist_nonneg (x := geodesicPt p v s) (y := p), abs_nonneg s]

/-- Every pair of nearby unit vectors `p, y` (`dist y p ≤ 1`) is joined by a unit-speed geodesic
of length `θ ≤ 2 * dist y p`. -/
lemma exists_geodesic_join {p y : Point} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (hclose : dist y p ≤ 1) :
    ∃ (v : Point) (θ : ℝ), ‖v‖ = 1 ∧ inner ℝ p v = 0 ∧
      0 ≤ θ ∧ θ ≤ 2 * dist y p ∧ geodesicPt p v θ = y ∧
      ∀ s ∈ Set.Icc 0 θ, dist (geodesicPt p v s) p ≤ dist y p := by
  by_cases heq : y = p
  · obtain ⟨fr, hfr⟩ := exists_orthoFrame p hp
    refine ⟨fr.e₁, 0, fr.norm_e₁, ?_, le_rfl, by positivity, ?_, ?_⟩
    · rw [real_inner_comm, ← hfr]; exact fr.orth_₁₀
    · simp [geodesicPt, heq]
    · intro s hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      simp [hs0, geodesicPt, heq]
  · let a : ℝ := inner ℝ y p
    have hd_sq : dist y p ^ 2 = 2 - 2 * a := by
      have hcomm : inner ℝ p y = a := real_inner_comm y p
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy, hp, hcomm]
      change 1 ^ 2 - a - (a - 1 ^ 2) = 2 - 2 * a
      ring
    have ha_lo : 1 / 2 ≤ a := by
      have h1 : dist y p ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := y) (y := p)]
      linarith
    have ha_lt : a < 1 := by
      have hd_pos : 0 < dist y p := dist_pos.mpr heq
      nlinarith
    let w : Point := y - a • p
    have hw_orth : inner ℝ p w = 0 := by
      simp [w, inner_sub_right, inner_smul_right, hp, real_inner_comm p y, a]
    have hw_sq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, hy, hp, real_inner_comm p y, a]
      ring
    have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
    let v : Point := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
    have hv_orth : inner ℝ p v = 0 := by simp [v, inner_smul_right, hw_orth]
    let θ : ℝ := Real.arccos a
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg a
    have hθ_le_pi2 : θ ≤ Real.pi / 2 := by
      rw [Real.arccos_le_pi_div_two]; linarith
    have hcos : Real.cos θ = a := Real.cos_arccos (by linarith) (by linarith)
    have hsin : Real.sin θ = ‖w‖ := by
      have h1 : Real.sin θ = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
      rw [h1, ← hw_sq, Real.sqrt_sq hw_pos.le]
    have hjoin : geodesicPt p v θ = y := by
      unfold geodesicPt
      rw [hcos, hsin]
      simp only [v, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul, w]
      abel
    have hθ_le : θ ≤ 2 * dist y p := by
      have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ :=
        Real.mul_le_sin hθ_nn hθ_le_pi2
      have hw_le : ‖w‖ ≤ dist y p := by
        have : ‖w‖ ^ 2 ≤ dist y p ^ 2 := by rw [hw_sq, hd_sq]; nlinarith
        nlinarith [dist_nonneg (x := y) (y := p)]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h1 : θ / 2 ≤ (2 / Real.pi) * θ := by
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have : (1 / 2 : ℝ) ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) hpi_pos]; linarith
        nlinarith
      linarith
    refine ⟨v, θ, hv_norm, hv_orth, hθ_nn, hθ_le, hjoin, ?_⟩
    intro s hs
    have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hv_orth
    have hds : dist (geodesicPt p v s) p ^ 2 = 2 - 2 * Real.cos s := by
      have h1 := geodesicPt_dist_sq hp hv_norm hv_orth hp s
      rw [real_inner_self_eq_norm_sq, hp, hvp] at h1
      linarith
    have hcos_ge : Real.cos θ ≤ Real.cos s :=
      Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (hθ_le_pi2.trans (by linarith [Real.pi_pos])) hs.2
    rw [hcos] at hcos_ge
    have hsq_le : dist (geodesicPt p v s) p ^ 2 ≤ dist y p ^ 2 := by linarith [hds, hd_sq]
    nlinarith [dist_nonneg (x := geodesicPt p v s) (y := p), dist_nonneg (x := y) (y := p)]

/-! ### 1D second-derivative calculus along great circles -/

lemma hasDerivAt_inv_dist_geodesic {p v q : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : inner ℝ p v = 0) (hq : ‖q‖ = 1) (t : ℝ) (hpos : 0 < dist (geodesicPt p v t) q) :
    let u := fun s : ℝ => 2 - 2 * Real.cos s * inner ℝ p q - 2 * Real.sin s * inner ℝ v q
    let u' := fun s : ℝ => 2 * Real.sin s * inner ℝ p q - 2 * Real.cos s * inner ℝ v q
    let g := fun s : ℝ => (dist (geodesicPt p v s) q)⁻¹
    let g' := fun s : ℝ => -(1 / 2 : ℝ) * u' s * (u s) ^ (-(3 : ℝ) / 2)
    let g'' := fun s : ℝ =>
      (3 / 4 : ℝ) * (u' s) ^ 2 * (u s) ^ (-(5 : ℝ) / 2) -
        (1 / 2 : ℝ) * (2 - u s) * (u s) ^ (-(3 : ℝ) / 2)
    HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t := by
  intro u u' g g' g''
  have hu_eq : ∀ s, u s = dist (geodesicPt p v s) q ^ 2 := fun s =>
    (geodesicPt_dist_sq hp hv hpv hq s).symm
  have hu_pos : 0 < u t := by rw [hu_eq t]; positivity
  have hu_deriv : ∀ s, HasDerivAt u (u' s) s := by
    intro s
    have h1 := ((Real.hasDerivAt_cos s).const_mul 2).mul_const (inner ℝ p q)
    have h2 := ((Real.hasDerivAt_sin s).const_mul 2).mul_const (inner ℝ v q)
    have h3 := ((hasDerivAt_const s (2 : ℝ)).sub h1).sub h2
    convert h3 using 1
    simp only [u']; ring
  have hu'_deriv : ∀ s, HasDerivAt u' (2 - u s) s := by
    intro s
    have h1 := ((Real.hasDerivAt_sin s).const_mul 2).mul_const (inner ℝ p q)
    have h2 := ((Real.hasDerivAt_cos s).const_mul 2).mul_const (inner ℝ v q)
    have h3 := h1.sub h2
    convert h3 using 1
    simp only [u]; ring
  have hg_eq : ∀ s, 0 < u s → g s = (u s) ^ (-(1 : ℝ) / 2) := by
    intro s hus
    have hd_pos : 0 < dist (geodesicPt p v s) q := by
      have : 0 < dist (geodesicPt p v s) q ^ 2 := by rw [← hu_eq s]; exact hus
      nlinarith [dist_nonneg (x := geodesicPt p v s) (y := q)]
    change (dist (geodesicPt p v s) q)⁻¹ = (u s) ^ (-(1 : ℝ) / 2)
    rw [hu_eq s, ← Real.rpow_natCast (dist (geodesicPt p v s) q) 2,
      ← Real.rpow_mul dist_nonneg]
    norm_num
    rw [Real.rpow_neg_one]
  have hcont_u : Continuous u := by
    have h1 : Continuous (fun s => 2 * Real.cos s * inner ℝ p q) :=
      (continuous_const.mul Real.continuous_cos).mul continuous_const
    have h2 : Continuous (fun s => 2 * Real.sin s * inner ℝ v q) :=
      (continuous_const.mul Real.continuous_sin).mul continuous_const
    exact (continuous_const.sub h1).sub h2
  have h_nhds : ∀ᶠ s in 𝓝 t, g s = (u s) ^ (-(1 : ℝ) / 2) := by
    filter_upwards [(isOpen_lt continuous_const hcont_u).mem_nhds hu_pos] with s hs
    exact hg_eq s hs
  have hpow1 : HasDerivAt (fun s => (u s) ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (u t) ^ ((-(1 : ℝ) / 2) - 1) * u' t) t := by
    have h := (hu_deriv t).rpow_const (p := (-(1 : ℝ) / 2)) (Or.inl hu_pos.ne')
    exact h.congr_deriv (by ring)
  have hg1 : HasDerivAt g (g' t) t := by
    refine hpow1.congr_of_eventuallyEq h_nhds |>.congr_deriv ?_
    simp only [g']
    have : (-(1 : ℝ) / 2) - 1 = -(3 : ℝ) / 2 := by norm_num
    rw [this]; ring
  have hpow2 : HasDerivAt (fun s => (u s) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (u t) ^ ((-(3 : ℝ) / 2) - 1) * u' t) t := by
    have h := (hu_deriv t).rpow_const (p := (-(3 : ℝ) / 2)) (Or.inl hu_pos.ne')
    exact h.congr_deriv (by ring)
  have hg2 : HasDerivAt g' (g'' t) t := by
    have hmul : HasDerivAt (fun s => (-(1 / 2 : ℝ) * u' s) * (u s) ^ (-(3 : ℝ) / 2))
        ((-(1 / 2 : ℝ) * (2 - u t)) * (u t) ^ (-(3 : ℝ) / 2) +
          (-(1 / 2 : ℝ) * u' t) * ((-(3 : ℝ) / 2) * (u t) ^ ((-(3 : ℝ) / 2) - 1) * u' t)) t :=
      ((hu'_deriv t).const_mul (-(1 / 2 : ℝ))).mul hpow2
    refine hmul.congr_deriv ?_
    simp only [g'']
    have : (-(3 : ℝ) / 2) - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [this]; ring
  exact ⟨hg1, hg2⟩

/-- Pointwise bound `|g''(t)| ≤ 4 * |γ(t) - q|⁻³` along any great circle. -/
lemma geodesic_second_deriv_bound {p v q : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : inner ℝ p v = 0) (hq : ‖q‖ = 1) (t : ℝ) (hpos : 0 < dist (geodesicPt p v t) q) :
    let u := 2 - 2 * Real.cos t * inner ℝ p q - 2 * Real.sin t * inner ℝ v q
    let u' := 2 * Real.sin t * inner ℝ p q - 2 * Real.cos t * inner ℝ v q
    |(3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2) - (1 / 2 : ℝ) * (2 - u) * u ^ (-(3 : ℝ) / 2)| ≤
      4 * (dist (geodesicPt p v t) q)⁻¹ ^ 3 := by
  intro u u'
  have hu_eq : u = dist (geodesicPt p v t) q ^ 2 := (geodesicPt_dist_sq hp hv hpv hq t).symm
  have hd : 0 < dist (geodesicPt p v t) q := hpos
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hab : inner ℝ p q ^ 2 + inner ℝ v q ^ 2 ≤ 1 := by
    have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hpv
    have hnorm : 0 ≤ ‖q - inner ℝ p q • p - inner ℝ v q • v‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hp, hv, hq, hpv, hvp] at hnorm
    rw [real_inner_comm p q, real_inner_comm v q] at hnorm
    linarith
  have hu'_sq : u' ^ 2 + (2 - u) ^ 2 = 4 * (inner ℝ p q ^ 2 + inner ℝ v q ^ 2) := by
    have hsc := Real.sin_sq_add_cos_sq t
    have h1 : 2 - u = 2 * Real.cos t * inner ℝ p q + 2 * Real.sin t * inner ℝ v q := by
      simp only [u]; ring
    rw [h1]
    simp only [u']
    nlinarith [sq_nonneg (inner ℝ p q), sq_nonneg (inner ℝ v q)]
  have hu'_le : u' ^ 2 ≤ 4 * u := by
    have h1 : u' ^ 2 + (2 - u) ^ 2 ≤ 4 := by linarith
    nlinarith [sq_nonneg u]
  have h2mu : |2 - u| ≤ 2 := by
    have h1 : (2 - u) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u']
    rw [abs_le]
    constructor <;> nlinarith
  have hpow3 : u ^ (-(3 : ℝ) / 2) = (dist (geodesicPt p v t) q)⁻¹ ^ 3 := by
    rw [hu_eq, ← Real.rpow_natCast (dist (geodesicPt p v t) q) 2, ← Real.rpow_mul hd.le]
    have : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_neg hd.le, Real.rpow_natCast, inv_pow]
  have hpow5 : u * u ^ (-(5 : ℝ) / 2) = u ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hu_pos.le (by norm_num : (1 : ℝ) + (-(5 : ℝ) / 2) ≠ 0)]
    norm_num
  have hpow5_nn : 0 ≤ u ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg hu_pos.le _
  have hpow3_nn : 0 ≤ u ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hu_pos.le _
  have habs1 : |(3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2)| =
      (3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2) :=
    abs_of_nonneg (by positivity)
  have habs2 : |(1 / 2 : ℝ) * (2 - u) * u ^ (-(3 : ℝ) / 2)| =
      (1 / 2 : ℝ) * |2 - u| * u ^ (-(3 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hpow3_nn]
  calc |(3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2) - (1 / 2 : ℝ) * (2 - u) * u ^ (-(3 : ℝ) / 2)|
      ≤ |(3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2)| +
          |(1 / 2 : ℝ) * (2 - u) * u ^ (-(3 : ℝ) / 2)| := abs_sub _ _
    _ = (3 / 4 : ℝ) * u' ^ 2 * u ^ (-(5 : ℝ) / 2) +
          (1 / 2 : ℝ) * |2 - u| * u ^ (-(3 : ℝ) / 2) := by rw [habs1, habs2]
    _ ≤ (3 / 4 : ℝ) * (4 * u) * u ^ (-(5 : ℝ) / 2) +
          (1 / 2 : ℝ) * 2 * u ^ (-(3 : ℝ) / 2) := by gcongr
    _ = 3 * (u * u ^ (-(5 : ℝ) / 2)) + u ^ (-(3 : ℝ) / 2) := by ring
    _ = 4 * (dist (geodesicPt p v t) q)⁻¹ ^ 3 := by rw [hpow5, hpow3]; ring

/-- 1D second-derivative Taylor upper bound: `f θ - f 0 ≤ M * θ² / 2`. -/
lemma taylor_second_deriv_upper {f f' f'' : ℝ → ℝ} {θ M : ℝ} (hθ : 0 ≤ θ)
    (hf : ∀ s ∈ Set.Icc 0 θ, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc 0 θ, HasDerivAt f' (f'' s) s)
    (hf'0 : f' 0 = 0) (hM : ∀ s ∈ Set.Icc 0 θ, f'' s ≤ M) :
    f θ - f 0 ≤ M * θ ^ 2 / 2 := by
  have hmono1 : MonotoneOn (fun s => M * s - f' s) (Set.Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
    · refine (continuous_const.mul continuous_id).continuousOn.sub ?_
      exact fun s hs => (hf' s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (((hasDerivAt_id s).const_mul M).sub (hf' s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hd : HasDerivAt (fun t => M * t - f' t) (M * 1 - f'' s) s :=
        ((hasDerivAt_id s).const_mul M).sub (hf' s (interior_subset hs))
      rw [hd.deriv]
      linarith [hM s (interior_subset hs)]
  have hf'_le : ∀ s ∈ Set.Icc 0 θ, f' s ≤ M * s := by
    intro s hs
    have h1 := hmono1 ⟨le_rfl, hθ⟩ hs hs.1
    simp only [mul_zero, hf'0, sub_zero] at h1
    linarith
  have hmono2 : MonotoneOn (fun s => M * s ^ 2 / 2 - f s) (Set.Icc 0 θ) := by
    have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => M * t ^ 2 / 2) (M * s) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => M * (t * t) / 2) (M * (1 * s + s * 1) / 2) s :=
        ((((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul M).div_const 2)
      have heq : (fun t : ℝ => M * t ^ 2 / 2) = fun t : ℝ => M * (t * t) / 2 := by
        ext t; ring
      rw [heq]
      exact h1.congr_deriv (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
    · refine ((continuous_const.mul (continuous_id.pow 2)).div_const 2).continuousOn.sub ?_
      exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact ((hsq_deriv s).fun_sub (hf s (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((hsq_deriv s).fun_sub (hf s (interior_subset hs))).deriv]
      linarith [hf'_le s (interior_subset hs)]
  have h2 := hmono2 ⟨le_rfl, hθ⟩ ⟨hθ, le_rfl⟩ hθ
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_sub] at h2
  linarith

/-- At a local maximum `0` of a `C²` 1D function `f`, the second derivative is `≤ 0`. -/
lemma local_max_second_deriv_nonpos {f f' : ℝ → ℝ} {c ε : ℝ} (hε : 0 < ε)
    (hmax : IsLocalMax f 0)
    (hf : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt f (f' s) s)
    (hf'0 : HasDerivAt f' c 0) : c ≤ 0 := by
  have h0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero (hf 0 ⟨by linarith, hε⟩)
  by_contra! hc
  have hslope := hf'0.tendsto_slope_zero_right
  have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f' s := by
    filter_upwards [hslope.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with s hs hspos
    change 0 < s at hspos
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at hs
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hspos)).mp hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ₁, hδ₁, hpos_f'⟩ := hev1
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ₂, hδ₂, hmax_ball⟩ := hmax
  let δ := min (min δ₁ δ₂) ε / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_ε : δ < ε := by
    have h1 : min (min δ₁ δ₂) ε ≤ ε := min_le_right _ _
    simp only [δ]; linarith
  have hδ_lt_1 : δ < δ₁ := by
    have h1 : min (min δ₁ δ₂) ε ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    simp only [δ]; linarith
  have hδ_lt_2 : δ < δ₂ := by
    have h1 : min (min δ₁ δ₂) ε ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    simp only [δ]; linarith
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f f' hδ_pos
    (fun s hs => (hf s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
    (fun s hs => hf s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hξ_f' : 0 < f' ξ := hpos_f' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans hδ_lt_1) hξ.1
  have hlt : f 0 < f δ := by
    rw [sub_zero] at hmv
    have : 0 < (f δ - f 0) / δ := by linarith
    have : 0 < f δ - f 0 := (div_pos_iff_of_pos_right hδ_pos).mp this
    linarith
  have hle : f δ ≤ f 0 := hmax_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_2)
  linarith

/-! ### Minimum of `U` off poles, small-cap estimate, and spherical maximum principle -/

/-- Minimum `m = inf_{y ∈ S² \ X} U(y)` of the total Coulomb potential off the charges. -/
def potMin {n : ℕ} (x : Config n) : ℝ :=
  sInf {r : ℝ | ∃ y : Point, ‖y‖ = 1 ∧ (∀ j, y ≠ x j) ∧ r = pot x y}

lemma sphere_compl_finite_nonempty {n : ℕ} (x : Config n) :
    ∃ y : Point, ‖y‖ = 1 ∧ ∀ j, y ≠ x j := by
  have hinf : Set.Infinite (Set.range (stereoMap Witnesses.stdFrame)) :=
    Set.infinite_range_of_injective fun z₁ z₂ h => by
      have := congrArg (stereoInv Witnesses.stdFrame) h
      rwa [Witnesses.stereoInv_stereoMap, Witnesses.stereoInv_stereoMap] at this
  have hfin : (Set.range x).Finite := Set.finite_range x
  obtain ⟨y, ⟨z, rfl⟩, hy_not⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨stereoMap Witnesses.stdFrame z, Witnesses.stereoMap_norm _ z, fun j heq =>
    hy_not ⟨j, heq.symm⟩⟩

lemma delPot_le_potMin {n : ℕ} (x : Ground n) (i : Fin n) :
    delPot x.val i (x.val i) ≤ potMin x.val := by
  obtain ⟨y₀, hy₀, hne₀⟩ := sphere_compl_finite_nonempty x.val
  refine le_csInf ⟨pot x.val y₀, y₀, hy₀, hne₀, rfl⟩ ?_
  rintro _ ⟨y, hy, hne, rfl⟩
  have h1 := delPot_min_off_poles x i hy (fun j _ => hne j)
  have h2 : delPot x.val i y ≤ pot x.val y := by
    unfold delPot pot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith [inv_nonneg.mpr (dist_nonneg (x := y) (y := x.val i))]
  linarith

lemma potMin_le_pot {n : ℕ} (x : Config n) {y : Point} (hy : ‖y‖ = 1) (hne : ∀ j, y ≠ x j) :
    potMin x ≤ pot x y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, hne, rfl⟩
  rintro _ ⟨z, _, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg

/-- On the small cap `dist y (x i) ≤ h N / 12`, `delPot x i y ≤ potMin x + 196 / h N`. -/
lemma delPot_on_small_cap (hP : PoissonBallInput) {N : ℕ} (hN : 16 ≤ N) (x : Ground N)
    (i : Fin N) {y : Point} (hy : ‖y‖ = 1) (hclose : dist y (x.val i) ≤ h N / 12) :
    delPot x.val i y ≤ potMin x.val + 196 / h N := by
  have hN4 : 4 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have hh_half : h N ≤ 1 / 2 := h_le_half hN4
  obtain ⟨v, θ, hv_norm, hv_orth, hθ_nn, hθ_le, hjoin, hpath⟩ :=
    exists_geodesic_join (x.property.1.2 i) hy (by linarith)
  have hθ_bound : θ ≤ h N / 6 := by linarith
  have hsep_path : ∀ s ∈ Set.Icc (-(h N / 12)) (max θ (h N / 12)),
      ∀ j ∈ Finset.univ.erase i, h N / 4 ≤ dist (geodesicPt (x.val i) v s) (x.val j) := by
    intro s hs j hj
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hsep := separation_explicit hP hN4 x hji
    have hgs : dist (geodesicPt (x.val i) v s) (x.val i) ≤ h N / 12 := by
      by_cases hs0 : 0 ≤ s ∧ s ≤ θ
      · exact (hpath s hs0).trans hclose
      · have hs_abs : |s| ≤ h N / 12 := by
          rw [abs_le]
          by_cases hle : θ ≤ h N / 12
          · rw [max_eq_right hle] at hs; exact ⟨hs.1, hs.2⟩
          · push Not at hle
            rw [max_eq_left hle.le] at hs
            have : s < 0 := by
              by_contra! hnn
              exact hs0 ⟨hnn, hs.2⟩
            exact ⟨hs.1, by linarith⟩
        exact (geodesicPt_dist_self_le (x.property.1.2 i) hv_norm hv_orth s).trans hs_abs
    have htri := dist_triangle (x.val i) (geodesicPt (x.val i) v s) (x.val j)
    rw [dist_comm (x.val i) (geodesicPt (x.val i) v s)] at htri
    linarith
  let u_j (j : Fin N) (s : ℝ) : ℝ :=
    2 - 2 * Real.cos s * inner ℝ (x.val i) (x.val j) - 2 * Real.sin s * inner ℝ v (x.val j)
  let u'_j (j : Fin N) (s : ℝ) : ℝ :=
    2 * Real.sin s * inner ℝ (x.val i) (x.val j) - 2 * Real.cos s * inner ℝ v (x.val j)
  let f (s : ℝ) : ℝ := delPot x.val i (geodesicPt (x.val i) v s)
  let f' (s : ℝ) : ℝ :=
    ∑ j ∈ Finset.univ.erase i, -(1 / 2 : ℝ) * u'_j j s * (u_j j s) ^ (-(3 : ℝ) / 2)
  let f'' (s : ℝ) : ℝ :=
    ∑ j ∈ Finset.univ.erase i,
      ((3 / 4 : ℝ) * (u'_j j s) ^ 2 * (u_j j s) ^ (-(5 : ℝ) / 2) -
        (1 / 2 : ℝ) * (2 - u_j j s) * (u_j j s) ^ (-(3 : ℝ) / 2))
  have hf_deriv : ∀ s ∈ Set.Icc (-(h N / 12)) (max θ (h N / 12)),
      HasDerivAt f (f' s) s ∧ HasDerivAt f' (f'' s) s := by
    intro s hs
    have hd_each : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt (fun t => (dist (geodesicPt (x.val i) v t) (x.val j))⁻¹)
          (-(1 / 2 : ℝ) * u'_j j s * (u_j j s) ^ (-(3 : ℝ) / 2)) s ∧
        HasDerivAt (fun t => -(1 / 2 : ℝ) * u'_j j t * (u_j j t) ^ (-(3 : ℝ) / 2))
          ((3 / 4 : ℝ) * (u'_j j s) ^ 2 * (u_j j s) ^ (-(5 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 - u_j j s) * (u_j j s) ^ (-(3 : ℝ) / 2)) s := by
      intro j hj
      have hpos : 0 < dist (geodesicPt (x.val i) v s) (x.val j) :=
        lt_of_lt_of_le (by positivity) (hsep_path s hs j hj)
      exact hasDerivAt_inv_dist_geodesic (x.property.1.2 i) hv_norm hv_orth (x.property.1.2 j) s hpos
    exact ⟨HasDerivAt.fun_sum fun j hj => (hd_each j hj).1,
      HasDerivAt.fun_sum fun j hj => (hd_each j hj).2⟩
  have hf'0 : f' 0 = 0 := by
    have hmin : IsLocalMin f 0 := by
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
      refine ⟨h N / 12, by positivity, fun s hs => ?_⟩
      have hs_mem : s ∈ Set.Icc (-(h N / 12)) (max θ (h N / 12)) := by
        rw [Real.dist_eq, sub_zero, abs_lt] at hs
        exact ⟨hs.1.le, hs.2.le.trans (le_max_right _ _)⟩
      have hne : ∀ j, j ≠ i → geodesicPt (x.val i) v s ≠ x.val j := by
        intro j hji heq
        have hpos : h N / 4 ≤ dist (geodesicPt (x.val i) v s) (x.val j) :=
          hsep_path s hs_mem j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        rw [heq, dist_self] at hpos
        linarith
      have h0eq : f 0 = delPot x.val i (x.val i) := by simp [f, geodesicPt]
      rw [h0eq]
      exact delPot_min_off_poles x i (geodesicPt_norm (x.property.1.2 i) hv_norm hv_orth s) hne
    exact hmin.hasDerivAt_eq_zero (hf_deriv 0 ⟨by linarith, le_trans (by positivity) (le_max_right _ _)⟩).1
  have hf''_le : ∀ s ∈ Set.Icc 0 θ, f'' s ≤ 14112 / (h N) ^ 3 := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (-(h N / 12)) (max θ (h N / 12)) :=
      ⟨by linarith [hs.1], hs.2.trans (le_max_left _ _)⟩
    have h1 : f'' s ≤ ∑ j ∈ Finset.univ.erase i, 4 * (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3 := by
      apply Finset.sum_le_sum
      intro j hj
      have hpos : 0 < dist (geodesicPt (x.val i) v s) (x.val j) :=
        lt_of_lt_of_le (by positivity) (hsep_path s hs_mem j hj)
      exact (le_abs_self _).trans
        (geodesic_second_deriv_bound (x.property.1.2 i) hv_norm hv_orth (x.property.1.2 j) s hpos)
    rw [← Finset.mul_sum] at h1
    let A_far := (Finset.univ.erase i).filter fun j => h N ≤ dist (geodesicPt (x.val i) v s) (x.val j)
    let A_near := (Finset.univ.erase i).filter fun j => dist (geodesicPt (x.val i) v s) (x.val j) < h N
    have hpart : ∑ j ∈ Finset.univ.erase i, (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3 =
        (∑ j ∈ A_far, (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3) +
        (∑ j ∈ A_near, (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun j => h N ≤ dist (geodesicPt (x.val i) v s) (x.val j))]
      congr 2; ext j; simp [A_near]
    have hfar := dyadic_inv_cube_sum hP hN4 x
      (geodesicPt_norm (x.property.1.2 i) hv_norm hv_orth s) le_rfl A_far
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have hnear_card : (A_near.card : ℝ) ≤ 49 := by
      have hsub : A_near ⊆ Finset.univ.filter fun j => dist (x.val j) (geodesicPt (x.val i) v s) ≤ h N := by
        intro j hj
        simp only [A_near, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [dist_comm]; exact hj.2.le
      have hcap := cap_count_explicit hP hN4 x
        (geodesicPt_norm (x.property.1.2 i) hv_norm hv_orth s) (le_rfl (a := h N))
      rw [div_self hh_pos.ne', one_pow, mul_one] at hcap
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcap
    have hnear : ∑ j ∈ A_near, (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3 ≤
        49 * (h N / 4)⁻¹ ^ 3 := by
      calc ∑ j ∈ A_near, (dist (geodesicPt (x.val i) v s) (x.val j))⁻¹ ^ 3
          ≤ ∑ _j ∈ A_near, (h N / 4)⁻¹ ^ 3 := Finset.sum_le_sum fun j hj => by
            have hj_mem := (Finset.mem_filter.mp hj).1
            exact pow_le_pow_left₀ (by positivity)
              (inv_anti₀ (by positivity) (hsep_path s hs_mem j hj_mem)) 3
        _ = (A_near.card : ℝ) * (h N / 4)⁻¹ ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 49 * (h N / 4)⁻¹ ^ 3 := mul_le_mul_of_nonneg_right hnear_card (by positivity)
    have hfar_eq : 392 * (N : ℝ) / h N = 392 / (h N) ^ 3 := by
      have hsq := h_sq_mul hN_pos
      have hh' : h N ≠ 0 := hh_pos.ne'
      have hN_eq : (N : ℝ) = ((h N) ^ 2)⁻¹ := by
        field_simp [hh'] at hsq ⊢
        linarith
      rw [hN_eq]
      field_simp [hh']
    have hnear_eq : 49 * (h N / 4)⁻¹ ^ 3 = 3136 / (h N) ^ 3 := by
      have hh' : h N ≠ 0 := hh_pos.ne'
      field_simp [hh']; ring
    have hsum_all : 392 / (h N) ^ 3 + 3136 / (h N) ^ 3 = 3528 / (h N) ^ 3 := by ring
    have hmul4 : 4 * (3528 / (h N) ^ 3) = 14112 / (h N) ^ 3 := by ring
    linarith [h1, hpart, hfar, hnear, hfar_eq, hnear_eq, hsum_all, hmul4]
  have htay := taylor_second_deriv_upper hθ_nn
    (fun s hs => (hf_deriv s ⟨by linarith [hs.1], hs.2.trans (le_max_left _ _)⟩).1)
    (fun s hs => (hf_deriv s ⟨by linarith [hs.1], hs.2.trans (le_max_left _ _)⟩).2)
    hf'0 hf''_le
  have hfθ : f θ = delPot x.val i y := by simp [f, hjoin]
  have hf0 : f 0 = delPot x.val i (x.val i) := by simp [f, geodesicPt]
  have hθ2 : 14112 / (h N) ^ 3 * θ ^ 2 / 2 ≤ 196 / h N := by
    have hsq : θ ^ 2 ≤ (h N / 6) ^ 2 := pow_le_pow_left₀ hθ_nn hθ_bound 2
    have hh' : h N ≠ 0 := hh_pos.ne'
    have h1 : 14112 / (h N) ^ 3 * (h N / 6) ^ 2 / 2 = 196 / h N := by
      field_simp [hh']; ring
    have h2 : 14112 / (h N) ^ 3 * θ ^ 2 / 2 ≤ 14112 / (h N) ^ 3 * (h N / 6) ^ 2 / 2 := by
      gcongr
    linarith
  linarith [htay, hfθ, hf0, delPot_le_potMin x i, hθ2]

/-- Spherical maximum principle: outside all `h/12`-caps around charges, `U ≤ potMin + 208 / h`. -/
lemma pot_outside_caps (hP : PoissonBallInput) {N : ℕ} (hN : 16 ≤ N) (x : Ground N)
    {y : Point} (hy : ‖y‖ = 1) (hfar : ∀ i : Fin N, h N / 12 ≤ dist y (x.val i)) :
    pot x.val y ≤ potMin x.val + 208 / h N := by
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  let K : Set Point := {p : Point | ‖p‖ = 1 ∧ ∀ i : Fin N, h N / 12 ≤ dist p (x.val i)}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : Point | ‖p‖ = 1} := isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed {p : Point | ∀ i : Fin N, h N / 12 ≤ dist p (x.val i)} := by
      have : {p : Point | ∀ i : Fin N, h N / 12 ≤ dist p (x.val i)} =
          ⋂ i : Fin N, {p : Point | h N / 12 ≤ dist p (x.val i)} := by ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.dist continuous_const)
    exact h1.inter h2
  have hK_compact : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_sphere (0 : Point) 1) hK_closed ?_
    intro p hp; simpa [Metric.mem_sphere] using hp.1
  have hK_cont : ContinuousOn (pot x.val) K := by
    unfold pot
    have hsum : ∀ (s : Finset (Fin N)),
        ContinuousOn (fun p => ∑ i ∈ s, (dist p (x.val i))⁻¹) K := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have hfun : (fun p => ∑ i ∈ insert a s, (dist p (x.val i))⁻¹) =
            fun p => (dist p (x.val a))⁻¹ + ∑ i ∈ s, (dist p (x.val i))⁻¹ := by
          ext p; exact Finset.sum_insert ha
        rw [hfun]
        refine ContinuousOn.add ?_ ih
        refine (continuous_id.dist continuous_const).continuousOn.inv₀ fun p hp => ?_
        have : 0 < dist p (x.val a) := lt_of_lt_of_le (by positivity) (hp.2 a)
        exact this.ne'
    exact hsum Finset.univ
  obtain ⟨y₀, hy₀K, hy₀_max⟩ := hK_compact.exists_isMaxOn ⟨y, hy, hfar⟩ hK_cont
  suffices hbound : pot x.val y₀ ≤ potMin x.val + 208 / h N from
    (hy₀_max ⟨hy, hfar⟩).trans hbound
  by_cases hbdry : ∃ i : Fin N, dist y₀ (x.val i) = h N / 12
  · obtain ⟨i, hi⟩ := hbdry
    have hdel := delPot_on_small_cap hP hN x i hy₀K.1 hi.le
    have hsplit : pot x.val y₀ = delPot x.val i y₀ + (dist y₀ (x.val i))⁻¹ := by
      unfold pot delPot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
    have hinv : (dist y₀ (x.val i))⁻¹ = 12 / h N := by
      rw [hi]; field_simp [hh_pos.ne']
    have hsum : potMin x.val + 196 / h N + 12 / h N = potMin x.val + 208 / h N := by ring
    linarith
  · exfalso
    push Not at hbdry
    have hstrict : ∀ i : Fin N, h N / 12 < dist y₀ (x.val i) := fun i =>
      lt_of_le_of_ne (hy₀K.2 i) (Ne.symm (hbdry i))
    obtain ⟨fr, hfr⟩ := exists_orthoFrame y₀ hy₀K.1
    have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun i => dist y₀ (x.val i) - h N / 12) hne_fin
    let ε : ℝ := (dist y₀ (x.val i₀) - h N / 12) / 2
    have hε_pos : 0 < ε := by
      have := hstrict i₀; simp only [ε]; linarith
    have hmem_geo : ∀ (v : Point), ‖v‖ = 1 → inner ℝ y₀ v = 0 →
        ∀ s ∈ Set.Ioo (-ε) ε, geodesicPt y₀ v s ∈ K := by
      intro v hv hpv s hs
      refine ⟨geodesicPt_norm hy₀K.1 hv hpv s, fun i => ?_⟩
      have hle_abs := geodesicPt_dist_self_le hy₀K.1 hv hpv s
      have hs_lt : |s| < ε := abs_lt.mpr hs
      have htri := dist_triangle y₀ (geodesicPt y₀ v s) (x.val i)
      rw [dist_comm y₀ (geodesicPt y₀ v s)] at htri
      have hmin_i := hi₀_min i (Finset.mem_univ i)
      have : dist y₀ (x.val i) - h N / 12 ≥ 2 * ε := by simp only [ε]; linarith
      linarith
    have hsec : ∀ (v : Point), ‖v‖ = 1 → inner ℝ y₀ v = 0 →
        ∑ j : Fin N,
          ((3 / 4 : ℝ) * (-2 * inner ℝ v (x.val j)) ^ 2 * (dist y₀ (x.val j) ^ 2) ^ (-(5 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 - dist y₀ (x.val j) ^ 2) * (dist y₀ (x.val j) ^ 2) ^ (-(3 : ℝ) / 2)) ≤ 0 := by
      intro v hv hpv
      let u_j (j : Fin N) (s : ℝ) : ℝ :=
        2 - 2 * Real.cos s * inner ℝ y₀ (x.val j) - 2 * Real.sin s * inner ℝ v (x.val j)
      let u'_j (j : Fin N) (s : ℝ) : ℝ :=
        2 * Real.sin s * inner ℝ y₀ (x.val j) - 2 * Real.cos s * inner ℝ v (x.val j)
      let f (s : ℝ) : ℝ := pot x.val (geodesicPt y₀ v s)
      let f' (s : ℝ) : ℝ :=
        ∑ j : Fin N, -(1 / 2 : ℝ) * u'_j j s * (u_j j s) ^ (-(3 : ℝ) / 2)
      let c : ℝ := ∑ j : Fin N,
        ((3 / 4 : ℝ) * (u'_j j 0) ^ 2 * (u_j j 0) ^ (-(5 : ℝ) / 2) -
          (1 / 2 : ℝ) * (2 - u_j j 0) * (u_j j 0) ^ (-(3 : ℝ) / 2))
      have hmax : IsLocalMax f 0 := by
        rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
        refine ⟨ε, hε_pos, fun s hs => ?_⟩
        have hs' : s ∈ Set.Ioo (-ε) ε := abs_lt.mp (by simpa [Real.dist_eq] using hs)
        have h0 : f 0 = pot x.val y₀ := by simp [f, geodesicPt]
        rw [h0]
        exact hy₀_max (hmem_geo v hv hpv s hs')
      have hd1 : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt f (f' s) s := fun s hs => by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hpos : 0 < dist (geodesicPt y₀ v s) (x.val j) :=
          lt_of_lt_of_le (by positivity) ((hmem_geo v hv hpv s hs).2 j)
        exact (hasDerivAt_inv_dist_geodesic hy₀K.1 hv hpv (x.property.1.2 j) s hpos).1
      have hd2 : HasDerivAt f' c 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hpos : 0 < dist (geodesicPt y₀ v 0) (x.val j) := by
          simp only [geodesicPt, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
          exact lt_of_lt_of_le (by positivity) (hy₀K.2 j)
        exact (hasDerivAt_inv_dist_geodesic hy₀K.1 hv hpv (x.property.1.2 j) 0 hpos).2
      have hle0 := local_max_second_deriv_nonpos hε_pos hmax hd1 hd2
      have hceq : c = ∑ j : Fin N,
          ((3 / 4 : ℝ) * (-2 * inner ℝ v (x.val j)) ^ 2 * (dist y₀ (x.val j) ^ 2) ^ (-(5 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 - dist y₀ (x.val j) ^ 2) * (dist y₀ (x.val j) ^ 2) ^ (-(3 : ℝ) / 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hu0 : u_j j 0 = dist y₀ (x.val j) ^ 2 := by
          have := geodesicPt_dist_sq hy₀K.1 hv hpv (x.property.1.2 j) 0
          simp only [geodesicPt, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero,
            u_j] at this ⊢
          linarith
        have hu'0 : u'_j j 0 = -2 * inner ℝ v (x.val j) := by simp [u'_j]
        rw [hu0, hu'0]
      linarith
    have h1 := hsec fr.e₁ fr.norm_e₁ (by rw [real_inner_comm, ← hfr]; exact fr.orth_₁₀)
    have h2 := hsec fr.e₂ fr.norm_e₂ (by rw [real_inner_comm, ← hfr]; exact fr.orth_₂₀)
    have hsum_pos : 0 < ∑ j : Fin N,
        (((3 / 4 : ℝ) * (-2 * inner ℝ fr.e₁ (x.val j)) ^ 2 * (dist y₀ (x.val j) ^ 2) ^ (-(5 : ℝ) / 2) -
          (1 / 2 : ℝ) * (2 - dist y₀ (x.val j) ^ 2) * (dist y₀ (x.val j) ^ 2) ^ (-(3 : ℝ) / 2)) +
         ((3 / 4 : ℝ) * (-2 * inner ℝ fr.e₂ (x.val j)) ^ 2 * (dist y₀ (x.val j) ^ 2) ^ (-(5 : ℝ) / 2) -
          (1 / 2 : ℝ) * (2 - dist y₀ (x.val j) ^ 2) * (dist y₀ (x.val j) ^ 2) ^ (-(3 : ℝ) / 2))) := by
      refine Finset.sum_pos (fun j _ => ?_) hne_fin
      set d := dist y₀ (x.val j)
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (hy₀K.2 j)
      have hd_sq : d ^ 2 = 2 - 2 * inner ℝ y₀ (x.val j) := by
        have hcomm : inner ℝ (x.val j) y₀ = inner ℝ y₀ (x.val j) := real_inner_comm _ _
        change dist y₀ (x.val j) ^ 2 = 2 - 2 * inner ℝ y₀ (x.val j)
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy₀K.1,
          x.property.1.2 j, hcomm]
        ring
      have hpars := orthoFrame_parseval fr (x.val j)
      rw [hfr, x.property.1.2 j] at hpars
      have htan : inner ℝ fr.e₁ (x.val j) ^ 2 + inner ℝ fr.e₂ (x.val j) ^ 2 =
          d ^ 2 - d ^ 4 / 4 := by
        nlinarith [hpars, hd_sq]
      have hpow5 : (d ^ 2) * (d ^ 2) ^ (-(5 : ℝ) / 2) = (d ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (by positivity) (by norm_num : (1 : ℝ) + (-(5 : ℝ) / 2) ≠ 0)]
        norm_num
      have hpow3 : (d ^ 2) * (d ^ 2) ^ (-(3 : ℝ) / 2) = (d ^ 2) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (by positivity) (by norm_num : (1 : ℝ) + (-(3 : ℝ) / 2) ≠ 0)]
        norm_num
      have hpow3_pos : 0 < (d ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have hpow1_pos : 0 < (d ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have halg :
          ((3 / 4 : ℝ) * (-2 * inner ℝ fr.e₁ (x.val j)) ^ 2 * (d ^ 2) ^ (-(5 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 - d ^ 2) * (d ^ 2) ^ (-(3 : ℝ) / 2)) +
          ((3 / 4 : ℝ) * (-2 * inner ℝ fr.e₂ (x.val j)) ^ 2 * (d ^ 2) ^ (-(5 : ℝ) / 2) -
            (1 / 2 : ℝ) * (2 - d ^ 2) * (d ^ 2) ^ (-(3 : ℝ) / 2)) =
          (d ^ 2) ^ (-(3 : ℝ) / 2) + (1 / 4 : ℝ) * (d ^ 2) ^ (-(1 : ℝ) / 2) := by
        have h3 : (3 : ℝ) * (inner ℝ fr.e₁ (x.val j) ^ 2 + inner ℝ fr.e₂ (x.val j) ^ 2) *
              (d ^ 2) ^ (-(5 : ℝ) / 2) =
            3 * (d ^ 2) ^ (-(3 : ℝ) / 2) - (3 / 4 : ℝ) * (d ^ 2) ^ (-(1 : ℝ) / 2) := by
          rw [htan]
          calc 3 * (d ^ 2 - d ^ 4 / 4) * (d ^ 2) ^ (-(5 : ℝ) / 2)
              = 3 * (d ^ 2 * (d ^ 2) ^ (-(5 : ℝ) / 2)) -
                  (3 / 4 : ℝ) * (d ^ 2 * (d ^ 2 * (d ^ 2) ^ (-(5 : ℝ) / 2))) := by ring
            _ = 3 * (d ^ 2) ^ (-(3 : ℝ) / 2) - (3 / 4 : ℝ) * (d ^ 2) ^ (-(1 : ℝ) / 2) := by
                  rw [hpow5, hpow3]
        have h4 : (2 - d ^ 2) * (d ^ 2) ^ (-(3 : ℝ) / 2) =
            2 * (d ^ 2) ^ (-(3 : ℝ) / 2) - (d ^ 2) ^ (-(1 : ℝ) / 2) := by
          calc (2 - d ^ 2) * (d ^ 2) ^ (-(3 : ℝ) / 2)
              = 2 * (d ^ 2) ^ (-(3 : ℝ) / 2) - d ^ 2 * (d ^ 2) ^ (-(3 : ℝ) / 2) := by ring
            _ = 2 * (d ^ 2) ^ (-(3 : ℝ) / 2) - (d ^ 2) ^ (-(1 : ℝ) / 2) := by rw [hpow3]
        linarith
      rw [halg]
      positivity
    rw [Finset.sum_add_distrib] at hsum_pos
    linarith

/-! ### Singular cap integral, interior Poisson bound, covering radius, and hull geometry -/

/-- Dyadic ring bound: `∫_{dist z p < ρ} |z - p|⁻¹ dσ ≤ ρ` for `0 < ρ ≤ 1`. -/
lemma singular_cap_integral_le (hP : PoissonBallInput) {p : Point} (hp : ‖p‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ z in {z : Metric.sphere (0 : Point) 1 | dist (z : Point) p < ρ},
      (dist (z : Point) p)⁻¹ ∂sphereProb ≤ ρ := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  let B : Set (Metric.sphere (0 : Point) 1) := {z | dist (z : Point) p < ρ}
  let P0 : Set (Metric.sphere (0 : Point) 1) := {z | (z : Point) = p}
  have hint : IntegrableOn (fun z : Metric.sphere (0 : Point) 1 => (dist (z : Point) p)⁻¹)
      B sphereProb := (hP.inv_dist_integrable p hp).integrableOn
  let R : ℕ → Set (Metric.sphere (0 : Point) 1) :=
    fun k => {z | (2 : ℝ)⁻¹ ^ (k + 1) * ρ ≤ dist (z : Point) p ∧
      dist (z : Point) p < (2 : ℝ)⁻¹ ^ k * ρ}
  have hB_sub : B \ P0 ⊆ ⋃ k : ℕ, R k := by
    intro z ⟨hzB, hzne⟩
    have hd_pos : 0 < dist (z : Point) p := dist_pos.mpr hzne
    have hd_lt : dist (z : Point) p < ρ := hzB
    have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * ρ ≤ dist (z : Point) p := by
      have htend : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * ρ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := (h1.comp (tendsto_add_atTop_nat 1)).mul_const ρ
        simpa using h2
      exact (htend.eventually (ge_mem_nhds hd_pos)).exists
    let k := Nat.find hex
    have hk_le : (2 : ℝ)⁻¹ ^ (k + 1) * ρ ≤ dist (z : Point) p := Nat.find_spec hex
    have hk_lt : dist (z : Point) p < (2 : ℝ)⁻¹ ^ k * ρ := by
      cases hk : k with
      | zero => simpa using hd_lt
      | succ m =>
        have hnot := Nat.find_min hex (show m < k by omega)
        push Not at hnot
        exact hnot
    exact Set.mem_iUnion.mpr ⟨k, hk_le, hk_lt⟩
  have hlin_le : ∫⁻ z in B, ENNReal.ofReal (dist (z : Point) p)⁻¹ ∂sphereProb ≤
      ENNReal.ofReal ρ := by
    have hae : (B : Set (Metric.sphere (0 : Point) 1)) =ᵐ[sphereProb] (B \ P0) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun z hz => by
        simp only [Set.mem_sdiff, not_and, not_not] at hz
        exact hz.2 hz.1) (sphereProb_singleton_zero hP p hp), ?_⟩
      have : (B \ P0) \ B = ∅ := by ext z; simp
      rw [this, measure_empty]
    rw [setLIntegral_congr hae]
    calc ∫⁻ z in B \ P0, ENNReal.ofReal (dist (z : Point) p)⁻¹ ∂sphereProb
        ≤ ∫⁻ z in ⋃ k : ℕ, R k, ENNReal.ofReal (dist (z : Point) p)⁻¹ ∂sphereProb :=
          lintegral_mono_set hB_sub
      _ ≤ ∑' k : ℕ, ∫⁻ z in R k, ENNReal.ofReal (dist (z : Point) p)⁻¹ ∂sphereProb :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ρ) := by
          refine tsum_le_tsum fun k => ?_
          have h1 : ∀ z ∈ R k, ENNReal.ofReal (dist (z : Point) p)⁻¹ ≤
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ)⁻¹) := fun z hz =>
            ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hz.1)
          calc ∫⁻ z in R k, ENNReal.ofReal (dist (z : Point) p)⁻¹ ∂sphereProb
              ≤ ∫⁻ _z in R k, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ)⁻¹) ∂sphereProb :=
                setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall h1)
            _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ)⁻¹) * sphereProb (R k) := by
                rw [setLIntegral_const]
            _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ)⁻¹) *
                  sphereProb {z : Metric.sphere (0 : Point) 1 | dist (z : Point) p < (2 : ℝ)⁻¹ ^ k * ρ} := by
                refine mul_le_mul_right ?_ _
                exact measure_mono (s := R k)
                  (t := {z : Metric.sphere (0 : Point) 1 | dist (z : Point) p < (2 : ℝ)⁻¹ ^ k * ρ})
                  fun z hz => hz.2
            _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1) * ρ)⁻¹) *
                  ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k * ρ) ^ 2 / 4) := by
                have hrk : (2 : ℝ)⁻¹ ^ k * ρ ≤ 2 := by
                  have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                  nlinarith
                have hcap := hP.cap_measure p hp ((2 : ℝ)⁻¹ ^ k * ρ) (by positivity) hrk
                have hfin : sphereProb {z : Metric.sphere (0 : Point) 1 |
                    dist (z : Point) p < (2 : ℝ)⁻¹ ^ k * ρ} ≠ ⊤ := measure_ne_top _ _
                rw [← ENNReal.ofReal_toReal hfin]
                change ENNReal.ofReal _ * ENNReal.ofReal (sphereProb.real _) = _
                rw [hcap]
            _ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ρ) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
                rw [pow_succ, one_div, inv_pow, mul_pow, inv_pow]
                field_simp [h2k, hρ.ne']
                ring
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ρ) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
          have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          exact (hsum.mul_left (1 / 2 : ℝ)).mul_right ρ
      _ = ENNReal.ofReal ρ := by
          congr 1
          have htsum : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ρ) =
              (1 / 2 : ℝ) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ρ := by
            rw [tsum_mul_right, tsum_mul_left]
          rw [htsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr dist_nonneg)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hρ.le hlin_le

private lemma integrable_sum_finset' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Interior Poisson upper bound: `U((1 - t) y) ≤ m + 2600 / h` for `h ≤ t ≤ 1/2`. -/
lemma poisson_interior_upper (hP : PoissonBallInput) {N : ℕ} (hN : 16 ≤ N) (x : Ground N)
    {y : Point} (hy : ‖y‖ = 1) {t : ℝ} (ht_lo : h N ≤ t) (ht_hi : t ≤ 1 / 2) :
    pot x.val ((1 - t) • y) ≤ potMin x.val + 2600 / h N := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  have hN4 : 4 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have ht_pos : 0 < t := hh_pos.trans_le ht_lo
  let w : Point := (1 - t) • y
  have hw_norm : ‖w‖ = 1 - t := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hy, mul_one]
  have hw_lt : ‖w‖ < 1 := by linarith
  let K : Metric.sphere (0 : Point) 1 → ℝ :=
    fun z => (1 - ‖w‖ ^ 2) / (dist w (z : Point)) ^ 3
  have hK_nonneg : ∀ z, 0 ≤ K z := fun z =>
    div_nonneg (by nlinarith [norm_nonneg w]) (pow_nonneg dist_nonneg 3)
  have hK_int : Integrable K sphereProb := by
    have hcont : Continuous K := by
      have hden : ∀ z : Metric.sphere (0 : Point) 1, (dist w (z : Point)) ^ 3 ≠ 0 := fun z => by
        have hz : ‖(z : Point)‖ = 1 := by simp
        have hpos : 0 < dist w (z : Point) := dist_pos.mpr fun heq => by
          rw [heq, hz] at hw_lt; linarith
        positivity
      exact continuous_const.div ((continuous_const.dist continuous_subtypeVal).pow 3) hden
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  let B : Fin N → Set (Metric.sphere (0 : Point) 1) :=
    fun i => {z | dist (z : Point) (x.val i) < h N / 12}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i =>
    (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).measurableSet
  let G : Metric.sphere (0 : Point) 1 → ℝ := fun z =>
    K z * (potMin x.val + 208 / h N) +
      ∑ i : Fin N, (B i).indicator (fun z => K z * (dist (z : Point) (x.val i))⁻¹) z
  have hpt : ∀ z : Metric.sphere (0 : Point) 1, K z * pot x.val (z : Point) ≤ G z := by
    intro z
    have hz : ‖(z : Point)‖ = 1 := by simp
    by_cases hcap : ∃ i : Fin N, z ∈ B i
    · obtain ⟨i, hi⟩ := hcap
      have hdel := delPot_on_small_cap hP hN x i hz (le_of_lt hi)
      have hsplit : pot x.val (z : Point) = delPot x.val i (z : Point) + (dist (z : Point) (x.val i))⁻¹ := by
        unfold pot delPot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      have hsum_ge : K z * (dist (z : Point) (x.val i))⁻¹ ≤
          ∑ j : Fin N, (B j).indicator (fun z => K z * (dist (z : Point) (x.val j))⁻¹) z := by
        let term : Fin N → ℝ := fun j =>
          (B j).indicator (fun u => K u * (dist (u : Point) (x.val j))⁻¹) z
        have h1 : term i = K z * (dist (z : Point) (x.val i))⁻¹ := Set.indicator_of_mem hi _
        rw [← h1]
        exact Finset.single_le_sum (f := term)
          (fun j _ => Set.indicator_nonneg (fun u _ =>
            mul_nonneg (hK_nonneg u) (inv_nonneg.mpr dist_nonneg)) z)
          (Finset.mem_univ i)
      have hdel2 : delPot x.val i (z : Point) ≤ potMin x.val + 208 / h N := by
        have hfrac : (196 : ℝ) / h N ≤ 208 / h N :=
          div_le_div_of_nonneg_right (by norm_num) hh_pos.le
        exact hdel.trans (add_le_add le_rfl hfrac)
      have hmul : K z * delPot x.val i (z : Point) ≤ K z * (potMin x.val + 208 / h N) :=
        mul_le_mul_of_nonneg_left hdel2 (hK_nonneg z)
      rw [hsplit, mul_add]
      dsimp only [G]
      exact add_le_add hmul hsum_ge
    · push Not at hcap
      have hfar : ∀ i : Fin N, h N / 12 ≤ dist (z : Point) (x.val i) := fun i => not_lt.mp (hcap i)
      have hout := pot_outside_caps hP hN x hz hfar
      have hsum_nn : 0 ≤ ∑ j : Fin N,
          (B j).indicator (fun z => K z * (dist (z : Point) (x.val j))⁻¹) z :=
        Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ =>
          mul_nonneg (hK_nonneg _) (inv_nonneg.mpr dist_nonneg)) _
      have hmul := mul_le_mul_of_nonneg_left hout (hK_nonneg z)
      exact le_add_of_le_of_nonneg hmul hsum_nn
  have hprod_eq : (fun z : Metric.sphere (0 : Point) 1 => K z * pot x.val (z : Point)) =
      fun z => ∑ j : Fin N, K z * (dist (z : Point) (x.val j))⁻¹ := by
    ext z; simp only [pot, Finset.mul_sum]
  have hL_eq : pot x.val w = ∫ z, K z * pot x.val (z : Point) ∂sphereProb := by
    rw [hprod_eq, integral_sum_finset' Finset.univ _ fun j _ =>
      hP.poisson_prod_integrable (x.val j) (x.property.1.2 j) w hw_lt]
    unfold pot
    exact Finset.sum_congr rfl fun j _ =>
      hP.poisson_single_pole (x.val j) (x.property.1.2 j) w hw_lt
  have hL_int : Integrable (fun z => K z * pot x.val (z : Point)) sphereProb := by
    rw [hprod_eq]
    exact integrable_sum_finset' Finset.univ _ fun j _ =>
      hP.poisson_prod_integrable (x.val j) (x.property.1.2 j) w hw_lt
  have hG_int_ind : ∀ i : Fin N,
      Integrable ((B i).indicator fun z => K z * (dist (z : Point) (x.val i))⁻¹) sphereProb :=
    fun i => (hP.poisson_prod_integrable (x.val i) (x.property.1.2 i) w hw_lt).indicator (hB_meas i)
  have hG_int : Integrable G sphereProb :=
    (hK_int.mul_const _).add (integrable_sum_finset' Finset.univ _ fun i _ => hG_int_ind i)
  have hle_int := integral_mono hL_int hG_int hpt
  rw [← hL_eq] at hle_int
  have hG_eval : ∫ z, G z ∂sphereProb = (potMin x.val + 208 / h N) +
      ∑ i : Fin N, ∫ z in B i, K z * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb := by
    change ∫ z, (K z * (potMin x.val + 208 / h N) +
      ∑ i : Fin N, (B i).indicator (fun z => K z * (dist (z : Point) (x.val i))⁻¹) z) ∂sphereProb = _
    rw [integral_add (hK_int.mul_const _)
      (integrable_sum_finset' Finset.univ _ fun i _ => hG_int_ind i),
      integral_mul_const, hP.poisson_kernel_integral w hw_lt, one_mul,
      integral_sum_finset' Finset.univ _ fun i _ => hG_int_ind i]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_indicator (hB_meas i)
  have hterm_le : ∀ i : Fin N,
      ∫ z in B i, K z * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb ≤
        (4 / 3 : ℝ) * h N * t / (dist w (x.val i)) ^ 3 := by
    intro i
    have hdw_ge : t ≤ dist w (x.val i) := by
      have h1 := chord_radial_sq hy (x.property.1.2 i) t
      have : t ^ 2 ≤ dist w (x.val i) ^ 2 := by
        change t ^ 2 ≤ dist ((1 - t) • y) (x.val i) ^ 2
        rw [h1]; nlinarith [sq_nonneg (dist y (x.val i))]
      nlinarith [dist_nonneg (x := w) (y := x.val i)]
    have hK_bd : ∀ z ∈ B i, K z ≤ 16 * t / (dist w (x.val i)) ^ 3 := by
      intro z hz
      have htri := dist_triangle w (z : Point) (x.val i)
      have hdz : dist w (x.val i) / 2 ≤ dist w (z : Point) := by
        change dist (z : Point) (x.val i) < h N / 12 at hz
        linarith
      have hdw_pos : 0 < dist w (x.val i) := ht_pos.trans_le hdw_ge
      have hnum : 1 - ‖w‖ ^ 2 ≤ 2 * t := by rw [hw_norm]; nlinarith
      have hpow : (dist w (x.val i) / 2) ^ 3 ≤ (dist w (z : Point)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hdz 3
      calc K z = (1 - ‖w‖ ^ 2) / (dist w (z : Point)) ^ 3 := rfl
        _ ≤ (2 * t) / (dist w (x.val i) / 2) ^ 3 :=
            div_le_div₀ (by positivity) hnum (by positivity) hpow
        _ = 16 * t / (dist w (x.val i)) ^ 3 := by
            have hd_ne : dist w (x.val i) ≠ 0 := hdw_pos.ne'
            field_simp [hd_ne]; ring
    have hint1 : IntegrableOn (fun z : Metric.sphere (0 : Point) 1 =>
        K z * (dist (z : Point) (x.val i))⁻¹) (B i) sphereProb :=
      (hP.poisson_prod_integrable (x.val i) (x.property.1.2 i) w hw_lt).integrableOn
    have hint2 : IntegrableOn (fun z : Metric.sphere (0 : Point) 1 =>
        (16 * t / (dist w (x.val i)) ^ 3) * (dist (z : Point) (x.val i))⁻¹)
        (B i) sphereProb :=
      ((hP.inv_dist_integrable (x.val i) (x.property.1.2 i)).const_mul _).integrableOn
    have h1 : ∫ z in B i, K z * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb ≤
        ∫ z in B i, (16 * t / (dist w (x.val i)) ^ 3) * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb :=
      setIntegral_mono_on hint1 hint2 (hB_meas i) fun z hz =>
        mul_le_mul_of_nonneg_right (hK_bd z hz) (inv_nonneg.mpr dist_nonneg)
    rw [integral_const_mul] at h1
    have hcap := singular_cap_integral_le hP (x.property.1.2 i) (ρ := h N / 12)
      (by positivity) (by linarith [h_le_half hN4])
    calc ∫ z in B i, K z * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb
        ≤ (16 * t / (dist w (x.val i)) ^ 3) * (h N / 12) :=
          h1.trans (mul_le_mul_of_nonneg_left hcap (by positivity))
      _ = (4 / 3 : ℝ) * h N * t / (dist w (x.val i)) ^ 3 := by ring
  let S_near := Finset.univ.filter fun i : Fin N => dist (x.val i) y ≤ t
  let S_far := Finset.univ.filter fun i : Fin N => t < dist (x.val i) y
  have hsplit_sum : ∑ i : Fin N, ((dist w (x.val i)) ^ 3)⁻¹ =
      (∑ i ∈ S_near, ((dist w (x.val i)) ^ 3)⁻¹) +
      (∑ i ∈ S_far, ((dist w (x.val i)) ^ 3)⁻¹) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => dist (x.val i) y ≤ t)]
    congr 2; ext i; simp [S_far]
  have hnear_sum : ∑ i ∈ S_near, ((dist w (x.val i)) ^ 3)⁻¹ ≤ 49 * (t / h N) ^ 2 / t ^ 3 := by
    have hcard := cap_count_explicit hP hN4 x hy ht_lo
    calc ∑ i ∈ S_near, ((dist w (x.val i)) ^ 3)⁻¹
        ≤ ∑ _i ∈ S_near, (t ^ 3)⁻¹ := Finset.sum_le_sum fun i _ => by
          have h1 := chord_radial_sq hy (x.property.1.2 i) t
          have hdw : t ≤ dist w (x.val i) := by
            have : t ^ 2 ≤ dist w (x.val i) ^ 2 := by
              change t ^ 2 ≤ dist ((1 - t) • y) (x.val i) ^ 2
              rw [h1]; nlinarith [sq_nonneg (dist y (x.val i))]
            nlinarith [dist_nonneg (x := w) (y := x.val i)]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht_pos.le hdw 3)
      _ = (S_near.card : ℝ) * (t ^ 3)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (49 * (t / h N) ^ 2) * (t ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 49 * (t / h N) ^ 2 / t ^ 3 := by ring
  have hfar_sum : ∑ i ∈ S_far, ((dist w (x.val i)) ^ 3)⁻¹ ≤ 3 * (392 * (N : ℝ) / t) := by
    have h1 : ∀ i ∈ S_far, ((dist w (x.val i)) ^ 3)⁻¹ ≤ 3 * (dist y (x.val i))⁻¹ ^ 3 := by
      intro i hi
      have hgt : t < dist y (x.val i) := by
        rw [dist_comm]; exact (Finset.mem_filter.mp hi).2
      have hsq := chord_radial_sq hy (x.property.1.2 i) t
      have h2 : (1 / 2 : ℝ) * dist y (x.val i) ^ 2 ≤ dist w (x.val i) ^ 2 := by
        change (1 / 2 : ℝ) * dist y (x.val i) ^ 2 ≤ dist ((1 - t) • y) (x.val i) ^ 2
        rw [hsq]; nlinarith [sq_nonneg t, sq_nonneg (dist y (x.val i))]
      have h3 : (1 / 3 : ℝ) * dist y (x.val i) ^ 3 ≤ dist w (x.val i) ^ 3 := by
        have h2p : ((1 / 2 : ℝ) * dist y (x.val i) ^ 2) ^ 3 ≤ (dist w (x.val i) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h2 3
        have hsq3 : ((1 / 3 : ℝ) * dist y (x.val i) ^ 3) ^ 2 ≤ (dist w (x.val i) ^ 3) ^ 2 := by
          have : (1 / 9 : ℝ) * (dist y (x.val i) ^ 2) ^ 3 ≤ (1 / 8 : ℝ) * (dist y (x.val i) ^ 2) ^ 3 := by
            nlinarith [pow_nonneg (sq_nonneg (dist y (x.val i))) 3]
          nlinarith [h2p]
        nlinarith [pow_nonneg (dist_nonneg (x := w) (y := x.val i)) 3,
          pow_nonneg (dist_nonneg (x := y) (y := x.val i)) 3]
      have hd_pos : 0 < dist y (x.val i) := ht_pos.trans hgt
      rw [inv_pow]
      have h4 := inv_anti₀ (by positivity) h3
      have h5 : ((1 / 3 : ℝ) * dist y (x.val i) ^ 3)⁻¹ = 3 * (dist y (x.val i) ^ 3)⁻¹ := by
        field_simp [hd_pos.ne']
      linarith
    have hdyad := dyadic_inv_cube_sum hP hN4 x hy ht_lo S_far
      (fun i hi => by rw [dist_comm]; exact (Finset.mem_filter.mp hi).2.le)
    calc ∑ i ∈ S_far, ((dist w (x.val i)) ^ 3)⁻¹
        ≤ ∑ i ∈ S_far, 3 * (dist y (x.val i))⁻¹ ^ 3 := Finset.sum_le_sum h1
      _ = 3 * ∑ i ∈ S_far, (dist y (x.val i))⁻¹ ^ 3 := by rw [← Finset.mul_sum]
      _ ≤ 3 * (392 * (N : ℝ) / t) := mul_le_mul_of_nonneg_left hdyad (by norm_num)
  have hsum_final : ∑ i : Fin N, (4 / 3 : ℝ) * h N * t / (dist w (x.val i)) ^ 3 ≤ 2392 / h N := by
    have hrew : ∑ i : Fin N, (4 / 3 : ℝ) * h N * t / (dist w (x.val i)) ^ 3 =
        (4 / 3 : ℝ) * h N * t * ∑ i : Fin N, ((dist w (x.val i)) ^ 3)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hsplit_sum]
    have hbound1 : (4 / 3 : ℝ) * h N * t * (49 * (t / h N) ^ 2 / t ^ 3) = (196 / 3 : ℝ) / h N := by
      field_simp [hh_pos.ne', ht_pos.ne']; ring
    have hbound2 : (4 / 3 : ℝ) * h N * t * (3 * (392 * (N : ℝ) / t)) = 1568 / h N := by
      have hsq := h_sq_mul hN_pos
      field_simp [hh_pos.ne', ht_pos.ne']
      linear_combination 1568 * hsq
    have htot : (4 / 3 : ℝ) * h N * t *
        (∑ i ∈ S_near, ((dist w (x.val i)) ^ 3)⁻¹ + ∑ i ∈ S_far, ((dist w (x.val i)) ^ 3)⁻¹) ≤
        (196 / 3 : ℝ) / h N + 1568 / h N := by
      rw [mul_add]
      have h1 := mul_le_mul_of_nonneg_left hnear_sum (by positivity : 0 ≤ (4 / 3 : ℝ) * h N * t)
      have h2 := mul_le_mul_of_nonneg_left hfar_sum (by positivity : 0 ≤ (4 / 3 : ℝ) * h N * t)
      rw [hbound1] at h1
      rw [hbound2] at h2
      exact add_le_add h1 h2
    have hcoeff : (196 / 3 : ℝ) / h N + 1568 / h N ≤ 2392 / h N := by
      have h1 : (196 / 3 : ℝ) / h N + 1568 / h N = (4900 / 3 : ℝ) / h N := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by norm_num) hh_pos.le
    exact htot.trans hcoeff
  have hsum_int_le : ∑ i : Fin N, ∫ z in B i, K z * (dist (z : Point) (x.val i))⁻¹ ∂sphereProb ≤
      2392 / h N :=
    (Finset.sum_le_sum fun i _ => hterm_le i).trans hsum_final
  have hfinal_sum : (potMin x.val + 208 / h N) + 2392 / h N = potMin x.val + 2600 / h N := by ring
  exact hle_int.trans (by rw [hG_eval]; exact (add_le_add le_rfl hsum_int_le).trans_eq hfinal_sum)

/-- Elementary convexity bound `(a + b)^(-1/2) ≥ a^(-1/2) - (1/2) b a^(-3/2)` for `a > 0, b ≥ 0`. -/
lemma inv_sqrt_add_ge {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (Real.sqrt a)⁻¹ - (1 / 2 : ℝ) * b * (Real.sqrt a)⁻¹ ^ 3 ≤ (Real.sqrt (a + b))⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsab : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr (by linarith)
  have h1 : (Real.sqrt a)⁻¹ - (Real.sqrt (a + b))⁻¹ =
      b / (Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt a + Real.sqrt (a + b))) := by
    have hdiff : Real.sqrt (a + b) - Real.sqrt a = b / (Real.sqrt (a + b) + Real.sqrt a) := by
      have hne : Real.sqrt (a + b) + Real.sqrt a ≠ 0 := by positivity
      rw [eq_div_iff hne]
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ a + b by linarith)]
    have hne1 : Real.sqrt a ≠ 0 := hsa.ne'
    have hne2 : Real.sqrt (a + b) ≠ 0 := hsab.ne'
    have hne3 : Real.sqrt a + Real.sqrt (a + b) ≠ 0 := by positivity
    rw [inv_sub_inv hne1 hne2, hdiff]
    field_simp [hne1, hne2, hne3]
    ring
  have hle_sqrt : Real.sqrt a ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have hden : 2 * (Real.sqrt a) ^ 3 ≤
      Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt a + Real.sqrt (a + b)) := by
    have hprod : (Real.sqrt a) ^ 2 ≤ Real.sqrt a * Real.sqrt (a + b) := by nlinarith
    have hsum : 2 * Real.sqrt a ≤ Real.sqrt a + Real.sqrt (a + b) := by linarith
    have hmul := mul_le_mul hprod hsum (by positivity) (by positivity)
    linarith [show (Real.sqrt a) ^ 2 * (2 * Real.sqrt a) = 2 * (Real.sqrt a) ^ 3 by ring]
  have h2 : b / (Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt a + Real.sqrt (a + b))) ≤
      b / (2 * (Real.sqrt a) ^ 3) :=
    div_le_div_of_nonneg_left hb (by positivity) hden
  have h3 : b / (2 * (Real.sqrt a) ^ 3) = (1 / 2 : ℝ) * b * (Real.sqrt a)⁻¹ ^ 3 := by
    field_simp [hsa.ne']
  linarith

/-- Covering bound: every point of `S²` lies within `C_cov * h N` of some charge `x_i`. -/
theorem covering_bound (hP : PoissonBallInput) :
    ∃ C_cov : ℝ, 0 < C_cov ∧ ∀ᶠ N in atTop, ∀ (x : Ground N) (y : Point), ‖y‖ = 1 →
      ∃ i : Fin N, dist (x.val i) y ≤ C_cov * h N := by
  let C_cov : ℝ := 4704 * 20800
  refine ⟨C_cov, by positivity, eventually_atTop.mpr ⟨16, fun N hN x y hy => ?_⟩⟩
  have hN4 : 4 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  by_contra hno
  push Not at hno
  let imgs : Finset ℝ := Finset.univ.image fun i : Fin N => dist (x.val i) y
  have himgs_ne : imgs.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  set r : ℝ := imgs.min' himgs_ne
  have hr_all : ∀ i : Fin N, r ≤ dist y (x.val i) := fun i => by
    rw [dist_comm]
    exact Finset.min'_le imgs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hr_gt : C_cov * h N < r := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem imgs himgs_ne)
    change C_cov * h N < imgs.min' himgs_ne
    rw [← hi₀]; exact hno i₀
  have hr_le2 : r ≤ 2 := by
    have h1 := hr_all ⟨0, hN_pos⟩
    have h2 : dist y (x.val ⟨0, hN_pos⟩) ≤ 2 := by
      calc dist y (x.val ⟨0, hN_pos⟩) ≤ ‖y‖ + ‖x.val ⟨0, hN_pos⟩‖ := dist_le_norm_add_norm _ _
        _ = 2 := by rw [hy, x.property.1.2 _]; norm_num
    linarith
  let t : ℝ := r / 4704
  have ht_lo : h N ≤ t := by simp only [t, C_cov] at hr_gt ⊢; linarith
  have ht_hi : t ≤ 1 / 2 := by simp only [t]; linarith
  have ht_pos : 0 < t := hh_pos.trans_le ht_lo
  have hpot_upper := poisson_interior_upper hP hN x hy ht_lo ht_hi
  have hpot_y_ge_half : (N : ℝ) / 2 ≤ pot x.val y := by
    unfold pot
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (1 / 2 : ℝ) ≤ (dist y (x.val i))⁻¹ := fun i _ => by
      have hd_pos : 0 < dist y (x.val i) := (by positivity : 0 < C_cov * h N).trans (hr_gt.trans_le (hr_all i))
      have hd_le2 : dist y (x.val i) ≤ 2 := by
        calc dist y (x.val i) ≤ ‖y‖ + ‖x.val i‖ := dist_le_norm_add_norm _ _
          _ = 2 := by rw [hy, x.property.1.2 i]; norm_num
      rw [one_div]
      exact inv_anti₀ hd_pos hd_le2
    calc (N : ℝ) / 2 = ∑ _i : Fin N, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin N, (dist y (x.val i))⁻¹ := Finset.sum_le_sum h1
  have hpot_y_ge_m : potMin x.val ≤ pot x.val y := by
    refine potMin_le_pot x.val hy fun j heq => ?_
    have := hr_gt.trans_le (hr_all j)
    rw [heq, dist_self] at this
    linarith [show (0 : ℝ) < C_cov * h N by positivity]
  have h1mt_pos : 0 < 1 - t := by linarith
  have hinv_sqrt_ge : 1 + t / 2 ≤ (Real.sqrt (1 - t))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr h1mt_pos)]
    have h1 : (1 - t) * (1 + t / 2) ^ 2 ≤ 1 := by
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht_pos.le 3
      nlinarith [sq_nonneg t]
    have h2 : 1 - t ≤ ((1 + t / 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      exact h1
    exact (Real.sqrt_le_left (by positivity)).mpr h2
  have hinv_sqrt_cube_le : (Real.sqrt (1 - t))⁻¹ ^ 3 ≤ 3 := by
    have hsq : (1 / 2 : ℝ) ≤ 1 - t := by linarith
    have hcube : (1 / 3 : ℝ) ^ 2 ≤ (1 - t) ^ 3 := by
      have h1 : (1 / 2 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := pow_le_pow_left₀ (by norm_num) hsq 3
      linarith [show (1 / 3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 3 by norm_num]
    have hpos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt_pos
    have hge : (1 / 3 : ℝ) ≤ (Real.sqrt (1 - t)) ^ 3 := by
      have : ((1 / 3 : ℝ)) ^ 2 ≤ ((Real.sqrt (1 - t)) ^ 3) ^ 2 := by
        rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt h1mt_pos.le]
        exact hcube
      nlinarith [pow_nonneg hpos.le 3]
    rw [inv_pow]
    have h3 : ((Real.sqrt (1 - t)) ^ 3)⁻¹ ≤ ((1 / 3 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hge
    norm_num at h3
    exact h3
  have hterm_lower : ∀ i : Fin N,
      (1 + t / 2) * (dist y (x.val i))⁻¹ - (3 / 2 : ℝ) * t ^ 2 * (dist y (x.val i))⁻¹ ^ 3 ≤
        (dist ((1 - t) • y) (x.val i))⁻¹ := by
    intro i
    have hd_pos : 0 < dist y (x.val i) := (by positivity : 0 < C_cov * h N).trans (hr_gt.trans_le (hr_all i))
    have hsq := chord_radial_sq hy (x.property.1.2 i) t
    have hdist_eq : dist ((1 - t) • y) (x.val i) = Real.sqrt ((1 - t) * dist y (x.val i) ^ 2 + t ^ 2) := by
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    rw [hdist_eq]
    have hconv := inv_sqrt_add_ge (a := (1 - t) * dist y (x.val i) ^ 2) (b := t ^ 2)
      (by positivity) (sq_nonneg t)
    have hsqrt_a : Real.sqrt ((1 - t) * dist y (x.val i) ^ 2) = Real.sqrt (1 - t) * dist y (x.val i) := by
      rw [Real.sqrt_mul h1mt_pos.le, Real.sqrt_sq hd_pos.le]
    rw [hsqrt_a, mul_inv, mul_pow] at hconv
    have h1 : (1 + t / 2) * (dist y (x.val i))⁻¹ ≤ (Real.sqrt (1 - t))⁻¹ * (dist y (x.val i))⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_sqrt_ge (inv_nonneg.mpr hd_pos.le)
    have h2 : (1 / 2 : ℝ) * t ^ 2 * ((Real.sqrt (1 - t))⁻¹ ^ 3 * (dist y (x.val i))⁻¹ ^ 3) ≤
        (3 / 2 : ℝ) * t ^ 2 * (dist y (x.val i))⁻¹ ^ 3 := by
      have : (Real.sqrt (1 - t))⁻¹ ^ 3 * (dist y (x.val i))⁻¹ ^ 3 ≤ 3 * (dist y (x.val i))⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_right hinv_sqrt_cube_le (by positivity)
      nlinarith [sq_nonneg t]
    linarith
  have hsum_lower : (1 + t / 2) * pot x.val y -
      (3 / 2 : ℝ) * t ^ 2 * ∑ i : Fin N, (dist y (x.val i))⁻¹ ^ 3 ≤
      pot x.val ((1 - t) • y) := by
    unfold pot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hterm_lower i
  have hdyad := dyadic_inv_cube_sum hP hN4 x hy (ht_lo.trans (by simp only [t]; linarith)) Finset.univ
    (fun i _ => hr_all i)
  have hsub_bound : (3 / 2 : ℝ) * t ^ 2 * ∑ i : Fin N, (dist y (x.val i))⁻¹ ^ 3 ≤
      (1 / 8 : ℝ) * t * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hdyad (by positivity : 0 ≤ (3 / 2 : ℝ) * t ^ 2)
    have h2 : (3 / 2 : ℝ) * t ^ 2 * (392 * (N : ℝ) / r) = (1 / 8 : ℝ) * t * (N : ℝ) := by
      have hr_ne : r ≠ 0 := (by positivity : 0 < C_cov * h N).trans hr_gt |>.ne'
      simp only [t]
      field_simp [hr_ne]; ring
    linarith
  have hcomb : potMin x.val + (1 / 8 : ℝ) * t * (N : ℝ) ≤ potMin x.val + 2600 / h N := by
    have h1 : potMin x.val + (1 / 4 : ℝ) * t * (N : ℝ) ≤ (1 + t / 2) * pot x.val y := by
      nlinarith
    linarith
  have ht_le : t ≤ 20800 * h N := by
    have h1 : (1 / 8 : ℝ) * t * (N : ℝ) ≤ 2600 / h N := by linarith
    have hsq := h_sq_mul hN_pos
    have h2 : t * (N : ℝ) ≤ 20800 / h N := by
      have hmul8 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
      linarith [show 8 * ((1 / 8 : ℝ) * t * (N : ℝ)) = t * (N : ℝ) by ring,
        show 8 * (2600 / h N) = 20800 / h N by ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (h N))
    have h4 : (h N) ^ 2 * (t * (N : ℝ)) = t := by linear_combination t * hsq
    have h5 : (h N) ^ 2 * (20800 / h N) = 20800 * h N := by field_simp [hh_pos.ne']
    linarith
  have hr_le : r ≤ C_cov * h N := by simp only [t, C_cov] at ht_le ⊢; linarith
  linarith

/-- Combined Section 1 hull-geometry bounds (interior origin, separation, covering, face diameter,
and uniformly bounded triangulation degrees). -/
theorem hull_geometry_bounds (hP : PoissonBallInput) :
    ∃ (c_sep C_cov : ℝ) (D_max : ℕ), 0 < c_sep ∧ 0 < C_cov ∧
      ∀ᶠ N in atTop, ∀ (x : Ground N),
        (0 : Point) ∈ interior (convexHull ℝ (Set.range x.val)) ∧
        (∀ i j : Fin N, i ≠ j → c_sep * h N ≤ dist (x.val i) (x.val j)) ∧
        (∀ y : Point, ‖y‖ = 1 → ∃ i : Fin N, dist (x.val i) y ≤ C_cov * h N) ∧
        (∀ F : Finset (Fin N), IsHullFace x.val F →
          ∀ i ∈ F, ∀ j ∈ F, dist (x.val i) (x.val j) ≤ 2 * C_cov * h N) ∧
        (∀ (τ : HullTriangulation x.val) (i : Fin N), τ.degree i ≤ D_max) := by
  obtain ⟨c_sep, hc_sep, hsep_ev⟩ := separation_bound hP
  obtain ⟨C_cap, hC_cap, hcap_ev⟩ := cap_count_bound hP
  obtain ⟨C_cov, hC_cov, hcov_ev⟩ := covering_bound hP
  let D_max : ℕ := Nat.ceil (C_cap * (max 1 (2 * C_cov)) ^ 2)
  refine ⟨c_sep, C_cov, D_max, hc_sep, hC_cov, ?_⟩
  filter_upwards [hsep_ev, hcap_ev, hcov_ev, eventually_gt_atTop 0,
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C_cov) by positivity))]
    with N hsep hcap hcov hN_pos hsmall
  intro x
  have hh_pos : 0 < h N := h_pos hN_pos
  have hcov_lt : C_cov * h N < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hsmall hC_cov
    field_simp [hC_cov.ne'] at this
    linarith
  have h0_int : (0 : Point) ∈ interior (convexHull ℝ (Set.range x.val)) := by
    have hball : Metric.ball (0 : Point) (1 / 2) ⊆ convexHull ℝ (Set.range x.val) := by
      intro q hq
      by_contra hq_not
      have hcomp : IsCompact (convexHull ℝ (Set.range x.val)) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range x.val)
      obtain ⟨f, s, hf_hull, hf_q⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ (Set.range x.val)) hcomp.isClosed hq_not
      let v : Point := (InnerProductSpace.toDual ℝ Point).symm f
      have hv_apply : ∀ p : Point, f p = inner ℝ v p := fun p => by
        change f p = (InnerProductSpace.toDual ℝ Point) v p
        simp [v]
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hf0 : ∀ p, f p = 0 := fun p => by rw [hv_apply, hv0, inner_zero_left]
        have h0mem : x.val ⟨0, hN_pos⟩ ∈ convexHull ℝ (Set.range x.val) :=
          subset_convexHull ℝ _ ⟨⟨0, hN_pos⟩, rfl⟩
        linarith [hf_hull _ h0mem, hf0 (x.val ⟨0, hN_pos⟩), hf0 q]
      let u : Point := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv_ne).ne']
      obtain ⟨i, hi⟩ := hcov x u hu_norm
      have hfi : inner ℝ v (x.val i) < inner ℝ v q := by
        have h1 := hf_hull (x.val i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
        rw [hv_apply] at h1 hf_q
        linarith
      have hui : inner ℝ u (x.val i) < inner ℝ u q := by
        simp only [u, inner_smul_left, conj_trivial]
        exact mul_lt_mul_of_pos_left hfi (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
      have huq : inner ℝ u q < 1 / 2 := by
        have hcs := real_inner_le_norm u q
        rw [hu_norm, one_mul] at hcs
        have hqn : ‖q‖ < 1 / 2 := by simpa [Metric.mem_ball] using hq
        linarith
      have hd_sq : dist (x.val i) u ^ 2 = 2 - 2 * inner ℝ u (x.val i) := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          x.property.1.2 i, hu_norm, real_inner_comm (x.val i) u]
        ring
      have hd_gt : 1 < dist (x.val i) u := by
        have : 1 < dist (x.val i) u ^ 2 := by linarith
        nlinarith [dist_nonneg (x := x.val i) (y := u)]
      linarith
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  have hface : ∀ F : Finset (Fin N), IsHullFace x.val F →
      ∀ i ∈ F, ∀ j ∈ F, dist (x.val i) (x.val j) ≤ 2 * C_cov * h N := by
    intro F hF i hi j hj
    obtain ⟨_, u, c, hu_norm, _, hFeq, hFlt⟩ := hF
    obtain ⟨k, hk⟩ := hcov x u hu_norm
    have hck : inner ℝ (x.val k) u ≤ c := by
      by_cases hkF : k ∈ F
      · exact (hFeq k hkF).le
      · exact (hFlt k hkF).le
    have hdi : dist (x.val i) u ≤ C_cov * h N := by
      have hsq_i : dist (x.val i) u ^ 2 = 2 - 2 * c := by
        have hc : inner ℝ u (x.val i) = c := (real_inner_comm (x.val i) u).trans (hFeq i hi)
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          x.property.1.2 i, hu_norm, hc, hFeq i hi]
        ring
      have hsq_k : dist (x.val k) u ^ 2 = 2 - 2 * inner ℝ (x.val k) u := by
        have hc : inner ℝ u (x.val k) = inner ℝ (x.val k) u := real_inner_comm _ _
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          x.property.1.2 k, hu_norm, hc]
        ring
      have hle_sq : dist (x.val i) u ^ 2 ≤ dist (x.val k) u ^ 2 := by linarith
      have hle : dist (x.val i) u ≤ dist (x.val k) u := by
        nlinarith [dist_nonneg (x := x.val i) (y := u), dist_nonneg (x := x.val k) (y := u)]
      exact hle.trans hk
    have hdj : dist (x.val j) u ≤ C_cov * h N := by
      have hsq_j : dist (x.val j) u ^ 2 = 2 - 2 * c := by
        have hc : inner ℝ u (x.val j) = c := (real_inner_comm (x.val j) u).trans (hFeq j hj)
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          x.property.1.2 j, hu_norm, hc, hFeq j hj]
        ring
      have hsq_k : dist (x.val k) u ^ 2 = 2 - 2 * inner ℝ (x.val k) u := by
        have hc : inner ℝ u (x.val k) = inner ℝ (x.val k) u := real_inner_comm _ _
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          x.property.1.2 k, hu_norm, hc]
        ring
      have hle_sq : dist (x.val j) u ^ 2 ≤ dist (x.val k) u ^ 2 := by linarith
      have hle : dist (x.val j) u ≤ dist (x.val k) u := by
        nlinarith [dist_nonneg (x := x.val j) (y := u), dist_nonneg (x := x.val k) (y := u)]
      exact hle.trans hk
    have htri := dist_triangle (x.val i) u (x.val j)
    rw [dist_comm u (x.val j)] at htri
    linarith
  have hdeg : ∀ (τ : HullTriangulation x.val) (i : Fin N), τ.degree i ≤ D_max := by
    intro τ i
    let r : ℝ := max 1 (2 * C_cov) * h N
    have hr_ge : h N ≤ r := by
      have : (1 : ℝ) ≤ max 1 (2 * C_cov) := le_max_left _ _
      nlinarith
    have hsub : (Finset.univ.filter fun j => τ.HasEdge i j) ⊆
        Finset.univ.filter fun j => dist (x.val j) (x.val i) ≤ r := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨_, T, hT_mem, hiT, hjT⟩ := hj
      obtain ⟨F, hF, hTF⟩ := τ.subset_face T hT_mem
      have hd := hface F hF j (hTF hjT) i (hTF hiT)
      have : 2 * C_cov * h N ≤ r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le
      exact hd.trans this
    have hcap_i := hcap x (x.val i) (x.property.1.2 i) r hr_ge
    have hratio : r / h N = max 1 (2 * C_cov) := by
      simp only [r]; field_simp [hh_pos.ne']
    rw [hratio] at hcap_i
    have hcard_le : (τ.degree i : ℝ) ≤ C_cap * (max 1 (2 * C_cov)) ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcap_i
    have hceil : (τ.degree i : ℝ) ≤ (D_max : ℝ) :=
      hcard_le.trans (Nat.le_ceil (C_cap * (max 1 (2 * C_cov)) ^ 2))
    exact_mod_cast hceil
  exact ⟨h0_int, hsep x, hcov x, hface, hdeg⟩

end ThomsonDefects.Sec1Covering
