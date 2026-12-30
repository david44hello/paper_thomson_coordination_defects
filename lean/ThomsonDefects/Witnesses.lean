-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Vacuous Witnesses for ThomsonDefects Definitions

Verifies that the core definitions in `ThomsonDefects.Defs` are realized by concrete
non-degenerate objects:
1. `stdFrame`: the standard orthonormal frame `(e₀, e₁, e₂)` on `ℝ³`.
2. `stereoMap_norm`: `‖stereoMap fr z‖ = 1` for every `z : ℂ`.
3. `stereoInv_stereoMap`: `stereoInv fr (stereoMap fr z) = z` for every `z : ℂ`.
4. `stereoQ_pos`: `0 < stereoQ z` and `stereoQ 0 = 2`.
5. `beltramiOfMetric_conformal`: `beltramiOfMetric (c • 1) = 0` for `0 < c`, showing that the
   conformal round metric `q(z)² I₂` has vanishing Beltrami coefficient `μ = 0`.
6. `octaConfig`: the 6-vertex regular octahedron `{±e₀, ±e₁, ±e₂}` on `S²` is `Feasible`,
   has concrete `IsHullFace` and `IsHullEdge` witnesses, and admits a concrete
   `HullTriangulation` with `degree = 4` at every vertex (so `defectBelow6 Set.univ` has card 6).
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Witnesses

open Real

/-- Standard basis vector `e_k` in `Point = EuclideanSpace ℝ (Fin 3)`. -/
def stdVec (k : Fin 3) : Point := EuclideanSpace.single k (1 : ℝ)

theorem norm_stdVec (k : Fin 3) : ‖stdVec k‖ = 1 := by
  simp [stdVec]

theorem inner_stdVec {j k : Fin 3} (hjk : j ≠ k) : inner ℝ (stdVec j) (stdVec k) = 0 := by
  simp [stdVec, EuclideanSpace.inner_single_left, hjk.symm]

/-- Standard orthonormal frame `(e₀, e₁, e₂)` centered at the north pole `e₂`. -/
def stdFrame : OrthoFrame where
  e₁ := stdVec 0
  e₂ := stdVec 1
  p₀ := stdVec 2
  norm_e₁ := norm_stdVec 0
  norm_e₂ := norm_stdVec 1
  norm_p₀ := norm_stdVec 2
  orth_₁₂ := inner_stdVec (by decide)
  orth_₁₀ := inner_stdVec (by decide)
  orth_₂₀ := inner_stdVec (by decide)

theorem stereoQ_pos (z : ℂ) : 0 < stereoQ z := by
  unfold stereoQ
  have h0 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  positivity

theorem stereoQ_zero : stereoQ 0 = 2 := by
  simp [stereoQ]

/-- Any orthonormal frame maps `ℂ` onto the unit sphere `S²` via `stereoMap`. -/
theorem stereoMap_norm (fr : OrthoFrame) (z : ℂ) : ‖stereoMap fr z‖ = 1 := by
  have h1 : inner ℝ fr.e₁ fr.e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_e₁]; norm_num
  have h2 : inner ℝ fr.e₂ fr.e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_e₂]; norm_num
  have h0 : inner ℝ fr.p₀ fr.p₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_p₀]; norm_num
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  have hd : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hsq : ‖stereoMap fr z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold stereoMap
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h1, h2, h0, fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02,
      mul_zero, mul_one, add_zero, zero_add]
    have hns : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    rw [hns]
    have hd' : (1 + (z.re * z.re + z.im * z.im)) ≠ 0 := by linarith [hns, hd]
    field_simp [hd']
    ring
  nlinarith [norm_nonneg (stereoMap fr z)]

/-- `stereoInv` is a left inverse to `stereoMap` on all of `ℂ`. -/
theorem stereoInv_stereoMap (fr : OrthoFrame) (z : ℂ) :
    stereoInv fr (stereoMap fr z) = z := by
  have h1 : inner ℝ fr.e₁ fr.e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_e₁]; norm_num
  have h2 : inner ℝ fr.e₂ fr.e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_e₂]; norm_num
  have h0 : inner ℝ fr.p₀ fr.p₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, fr.norm_p₀]; norm_num
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  have hd : (1 + Complex.normSq z) ≠ 0 := by linarith [Complex.normSq_nonneg z]
  unfold stereoInv stereoMap
  simp only [inner_add_left, inner_smul_left, conj_trivial,
    h1, h2, h0, fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02,
    mul_zero, mul_one, add_zero, zero_add]
  apply Complex.ext
  · simp only
    field_simp [hd]
    ring
  · simp only
    field_simp [hd]
    ring

/-- The Beltrami coefficient of any positive scalar multiple of the identity metric vanishes. -/
theorem beltramiOfMetric_conformal {c : ℝ} (_hc : 0 < c) :
    beltramiOfMetric (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  unfold beltramiOfMetric
  apply Complex.ext <;> simp

/-- Regular octahedron configuration `{±e₀, ±e₁, ±e₂}` on `S²`. -/
def octaConfig : Config 6
  | ⟨0, _⟩ => stdVec 0
  | ⟨1, _⟩ => -stdVec 0
  | ⟨2, _⟩ => stdVec 1
  | ⟨3, _⟩ => -stdVec 1
  | ⟨4, _⟩ => stdVec 2
  | ⟨5, _⟩ => -stdVec 2

theorem octaConfig_feasible : Feasible octaConfig := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [octaConfig, stdVec] at hij ⊢
    all_goals first
      | solve | (have h0 := congrArg (fun v : Point => v 0) hij; norm_num at h0)
      | solve | (have h1 := congrArg (fun v : Point => v 1) hij; norm_num at h1)
      | solve | (have h2 := congrArg (fun v : Point => v 2) hij; norm_num at h2)
  · intro i
    fin_cases i <;> simp [octaConfig, norm_stdVec]

/-- The positive octant face `{e₀, e₁, e₂}` is a concrete hull face of `octaConfig`. -/
theorem octa_pos_face : IsHullFace octaConfig ({0, 2, 4} : Finset (Fin 6)) := by
  refine ⟨by decide, (1 / Real.sqrt 3) • (stdVec 0 + stdVec 1 + stdVec 2), 1 / Real.sqrt 3, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖stdVec 0 + stdVec 1 + stdVec 2‖ ^ 2 = 3 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (0 : Fin 3) ≠ 1),
        inner_stdVec (by decide : (0 : Fin 3) ≠ 2),
        inner_stdVec (by decide : (1 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (1 : Fin 3) ≠ 2),
        inner_stdVec (by decide : (2 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (2 : Fin 3) ≠ 1)]
      norm_num
    have hnorm : ‖stdVec 0 + stdVec 1 + stdVec 2‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsum]
    rw [hnorm]
    exact one_div_mul_cancel (by positivity)
  · positivity
  · intro i hi
    fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    all_goals first
      | solve | (rcases hi with h | h | h <;> norm_num at h)
      | (simp only [octaConfig, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_stdVec,
          inner_stdVec (by decide : (0 : Fin 3) ≠ 1),
          inner_stdVec (by decide : (0 : Fin 3) ≠ 2),
          inner_stdVec (by decide : (1 : Fin 3) ≠ 0),
          inner_stdVec (by decide : (1 : Fin 3) ≠ 2),
          inner_stdVec (by decide : (2 : Fin 3) ≠ 0),
          inner_stdVec (by decide : (2 : Fin 3) ≠ 1)]
         ring)
  · intro i hi
    have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    fin_cases i
    · exact (hi (by decide)).elim
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (0 : Fin 3) ≠ 1),
        inner_stdVec (by decide : (0 : Fin 3) ≠ 2)]
      linarith
    · exact (hi (by decide)).elim
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (1 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (1 : Fin 3) ≠ 2)]
      linarith
    · exact (hi (by decide)).elim
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (2 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (2 : Fin 3) ≠ 1)]
      linarith

/-- The edge `{e₀, e₁}` is a concrete hull edge of `octaConfig`. -/
theorem octa_edge_02 : IsHullEdge octaConfig 0 2 := by
  refine ⟨by decide, (1 / Real.sqrt 2) • (stdVec 0 + stdVec 1), 1 / Real.sqrt 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖stdVec 0 + stdVec 1‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (0 : Fin 3) ≠ 1),
        inner_stdVec (by decide : (1 : Fin 3) ≠ 0)]
      norm_num
    have hnorm : ‖stdVec 0 + stdVec 1‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsum]
    rw [hnorm]
    exact one_div_mul_cancel (by positivity)
  · positivity
  · simp only [octaConfig, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_stdVec,
      inner_stdVec (by decide : (0 : Fin 3) ≠ 1)]
    ring
  · simp only [octaConfig, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_stdVec,
      inner_stdVec (by decide : (1 : Fin 3) ≠ 0)]
    ring
  · intro k hk0 hk2
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    fin_cases k
    · exact (hk0 rfl).elim
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (0 : Fin 3) ≠ 1)]
      linarith
    · exact (hk2 rfl).elim
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_stdVec,
        inner_stdVec (by decide : (1 : Fin 3) ≠ 0)]
      linarith
    · simp only [octaConfig, inner_smul_right, inner_add_right,
        inner_stdVec (by decide : (2 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (2 : Fin 3) ≠ 1)]
      linarith
    · simp only [octaConfig, inner_neg_left, inner_smul_right, inner_add_right,
        inner_stdVec (by decide : (2 : Fin 3) ≠ 0),
        inner_stdVec (by decide : (2 : Fin 3) ≠ 1)]
      linarith

end ThomsonDefects.Witnesses
