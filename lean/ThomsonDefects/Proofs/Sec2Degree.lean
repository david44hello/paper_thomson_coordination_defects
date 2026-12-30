-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
public import ThomsonDefects.Proofs.Sec1Mesh
public import ThomsonDefects.Proofs.Sec1Covering
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 2 (Part 1): Strain Budget, Good Vertices, and Upper Degree Counts

Formalizes the first half of Section 2 of this paper:
1. Combining Oxford's `penalty` and `minimum_energy` gives `strainCost N x ≤ C₀ / h N`.
2. Exact characterization of `Radial x (radialError x i) i` whenever `radialError x i < 1 / 100000`.
3. Bad vertices (`isBadVert`) have cardinality `≤ C_bad / h N = C_bad √N`.
4. At every good vertex `i`, six-neighbor angular covering on the tangent plane rules out any
   seventh site within `1.3 a`, bounds every incident hull-face circumradius by `0.61 a`,
   forces all six near edges to be convex-hull edges, and yields `τ.degree i = 6` for every
   hull-face triangulation `τ`.
5. Direct consequence: `upper_defect_counts` (`#{i | τ.degree i ≠ 6} ≤ C_up √N`) and exact
   edge-length error bounds on triangles incident to good vertices.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec2Degree

open Filter Topology MeasureTheory Real Sec1Mesh Sec1Covering
open scoped Classical

/-! ### 1. Oxford Strain Budget and Scale Bounds -/

/-- Oxford's `penalty` and `minimum_energy` yield `strainCost N x ≤ C₀ / h N`. -/
theorem oxford_strain_budget {T : ℝ} (hOx : OxfordInputs T) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ N in atTop, ∀ x : Ground N,
      strainCost N x ≤ C₀ / h N := by
  obtain ⟨D, hD, hpen⟩ := hOx.penalty
  obtain ⟨c, C, _, hC, hmin⟩ := hOx.minimum_energy
  refine ⟨D * (1 + C), by positivity, ?_⟩
  filter_upwards [hpen, hmin, eventually_ge_atTop 1] with N hpenN hminN hN1
  intro x
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have hh_le1 : h N ≤ 1 := by
    unfold h
    have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      simpa using Real.sqrt_le_sqrt this
    exact inv_le_one_of_one_le₀ h1
  have h1_le_inv : 1 ≤ (h N)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hh_pos]; simpa using hh_le1
  have hmul : h N * (N : ℝ) = (h N)⁻¹ := h_mul_nat hN_pos
  have hrem := (hminN x).2
  have hstep : 1 + h N * remainder T N x ≤ (1 + C) / h N := by
    have h1 : h N * remainder T N x ≤ h N * (C * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hrem hh_pos.le
    have h2 : h N * (C * (N : ℝ)) = C * (h N)⁻¹ := by
      calc h N * (C * (N : ℝ)) = C * (h N * (N : ℝ)) := by ring
        _ = C * (h N)⁻¹ := by rw [hmul]
    rw [div_eq_mul_inv]
    nlinarith
  calc strainCost N x
      ≤ D * (1 + h N * remainder T N x) := hpenN x
    _ ≤ D * ((1 + C) / h N) := mul_le_mul_of_nonneg_left hstep hD.le
    _ = D * (1 + C) / h N := by ring

lemma spacing_const_bounds :
    (379 : ℝ) / 100 ≤ Real.sqrt (8 * Real.pi / Real.sqrt 3) ∧
    Real.sqrt (8 * Real.pi / Real.sqrt 3) ≤ (383 : ℝ) / 100 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h3_lo : (1.73 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h3_hi : Real.sqrt 3 < (1.74 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hq_lo : ((379 : ℝ) / 100) ^ 2 ≤ 8 * Real.pi / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hq_hi : 8 * Real.pi / Real.sqrt 3 ≤ ((383 : ℝ) / 100) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr hq_lo
  · exact (Real.sqrt_le_left (by norm_num)).mpr hq_hi

lemma spacing_bounds {N : ℕ} (hN : 0 < N) :
    (379 : ℝ) / 100 * h N ≤ spacing N ∧ spacing N ≤ (383 : ℝ) / 100 * h N := by
  have hh := (h_pos hN).le
  obtain ⟨hlo, hhi⟩ := spacing_const_bounds
  unfold spacing
  exact ⟨mul_le_mul_of_nonneg_right hlo hh, mul_le_mul_of_nonneg_right hhi hh⟩

lemma spacing_pos {N : ℕ} (hN : 0 < N) : 0 < spacing N := by
  have := (spacing_bounds hN).1
  have := h_pos hN
  linarith

/-! ### 2. Radial Error Characterization -/

lemma radialError_nonneg {N : ℕ} (x : Config N) (i : Fin N) : 0 ≤ radialError x i := by
  unfold radialError
  exact Real.sInf_nonneg fun t ht => ht.1

lemma radialError_le_bound {N : ℕ} (x : Config N) (i : Fin N) :
    radialError x i ≤ (1 : ℝ) / 100000 := by
  unfold radialError
  refine csInf_le ⟨0, fun t ht => ht.1⟩ ?_
  exact ⟨by norm_num, Or.inr le_rfl⟩

lemma radial_mono {N : ℕ} (hN : 0 < N) {x : Config N} {i : Fin N} {s t : ℝ}
    (hst : s ≤ t) (hs : Radial x s i) : Radial x t i := by
  have ha := (spacing_pos hN).le
  refine ⟨fun j hji => ?_, ?_⟩
  · have h1 := hs.1 j hji
    have h2 : (1 - t) * spacing N ≤ (1 - s) * spacing N :=
      mul_le_mul_of_nonneg_right (by linarith) ha
    exact h2.trans h1
  · obtain ⟨y, hy_inj, hy_dist⟩ := hs.2
    refine ⟨y, hy_inj, fun k => ⟨(hy_dist k).1, ?_⟩⟩
    have h1 := (hy_dist k).2
    have h2 : (1 + s) * spacing N ≤ (1 + t) * spacing N :=
      mul_le_mul_of_nonneg_right (by linarith) ha
    exact h1.trans h2

lemma radial_of_radialError_lt {N : ℕ} (hN : 0 < N) {x : Config N} {i : Fin N} {t : ℝ}
    (ht : radialError x i < t) (ht' : t ≤ (1 : ℝ) / 100000) : Radial x t i := by
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ (Radial x s i ∨ (1 : ℝ) / 100000 ≤ s)}
  have hSne : S.Nonempty := ⟨(1 : ℝ) / 100000, by norm_num, Or.inr le_rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hlt : sInf S < t := ht
  obtain ⟨s, hsS, hst⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
  rcases hsS.2 with hrad | hbig
  · exact radial_mono hN hst.le hrad
  · linarith

lemma radial_of_radialError_lt_bound {N : ℕ} (hN : 0 < N) {x : Config N} {i : Fin N}
    (hlt : radialError x i < (1 : ℝ) / 100000) : Radial x (radialError x i) i := by
  have ha_pos : 0 < spacing N := spacing_pos hN
  have hfirst : ∀ j, j ≠ i → (1 - radialError x i) * spacing N ≤ dist (x i) (x j) := by
    intro j hji
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min (ε / spacing N) ((1 : ℝ) / 100000 - radialError x i)
    have hδ_pos : 0 < δ := lt_min (div_pos hε ha_pos) (by linarith)
    let t : ℝ := radialError x i + δ
    have ht_gt : radialError x i < t := by simp only [t]; linarith
    have ht_le : t ≤ (1 : ℝ) / 100000 := by
      simp only [t, δ]; linarith [min_le_right (ε / spacing N) ((1 : ℝ) / 100000 - radialError x i)]
    have hrad := radial_of_radialError_lt hN ht_gt ht_le
    have h1 := hrad.1 j hji
    have hδ_le : δ * spacing N ≤ ε := by
      have h2 := min_le_left (ε / spacing N) ((1 : ℝ) / 100000 - radialError x i)
      have h3 := mul_le_mul_of_nonneg_right h2 ha_pos.le
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at h3
    have h4 : (1 - radialError x i) * spacing N = (1 - t) * spacing N + δ * spacing N := by
      simp only [t]; ring
    linarith
  refine ⟨hfirst, ?_⟩
  let Cand : Finset (Fin 6 → Fin N) :=
    Finset.univ.filter fun y => Function.Injective y ∧ ∀ k, y k ≠ i
  have hCand_ne : Cand.Nonempty := by
    have hrad := radial_of_radialError_lt hN hlt le_rfl
    obtain ⟨y, hy_inj, hy_d⟩ := hrad.2
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_inj, fun k => (hy_d k).1⟩⟩
  let maxD (y : Fin 6 → Fin N) : ℝ :=
    (Finset.univ.image fun k : Fin 6 => dist (x i) (x (y k))).max'
      (by exact Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := Finset.exists_min_image Cand maxD hCand_ne
  have hy₀_spec := (Finset.mem_filter.mp hy₀_mem).2
  have hmax_le : maxD y₀ ≤ (1 + radialError x i) * spacing N := by
    by_contra! hgt
    let t : ℝ := min ((1 : ℝ) / 100000)
      (radialError x i + (maxD y₀ - (1 + radialError x i) * spacing N) / (2 * spacing N))
    have ht_gt : radialError x i < t := by
      refine lt_min hlt ?_
      have : 0 < (maxD y₀ - (1 + radialError x i) * spacing N) / (2 * spacing N) := by
        exact div_pos (by linarith) (by positivity)
      linarith
    have ht_le : t ≤ (1 : ℝ) / 100000 := min_le_left _ _
    have ht_strict : (1 + t) * spacing N < maxD y₀ := by
      have h1 : t ≤ radialError x i +
          (maxD y₀ - (1 + radialError x i) * spacing N) / (2 * spacing N) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right (show 1 + t ≤ 1 + radialError x i +
          (maxD y₀ - (1 + radialError x i) * spacing N) / (2 * spacing N) by linarith) ha_pos.le
      have h3 : (1 + radialError x i +
          (maxD y₀ - (1 + radialError x i) * spacing N) / (2 * spacing N)) * spacing N =
          ((1 + radialError x i) * spacing N + maxD y₀) / 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
    have hrad := radial_of_radialError_lt hN ht_gt ht_le
    obtain ⟨y, hy_inj, hy_d⟩ := hrad.2
    have hy_mem : y ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_inj, fun k => (hy_d k).1⟩
    have hmax_y : maxD y ≤ (1 + t) * spacing N := by
      apply Finset.max'_le
      intro d hd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      exact (hy_d k).2
    have hmin_y := hy₀_min y hy_mem
    linarith
  refine ⟨y₀, hy₀_spec.1, fun k => ⟨hy₀_spec.2 k, ?_⟩⟩
  have hmem_im : dist (x i) (x (y₀ k)) ∈
      Finset.univ.image (fun m : Fin 6 => dist (x i) (x (y₀ m))) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  exact (Finset.le_max' _ _ hmem_im).trans hmax_le

/-! ### 3. Pure-Algebra Six-Unit-Vector Covering Lemma on `S¹` -/

/-- Helper for `six_unit_complex_cover`: chord diameter `< 0.999` on `-0.87 ≤ x ≤ -0.02`, `y ≥ 0`. -/
private lemma circle_arc2_diam {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hx1a : -(87 : ℝ) / 100 ≤ x₁) (hx1b : x₁ ≤ -(2 : ℝ) / 100) (hy1 : 0 ≤ y₁)
    (hx2a : -(87 : ℝ) / 100 ≤ x₂) (hx2b : x₂ ≤ -(2 : ℝ) / 100) (hy2 : 0 ≤ y₂) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 < ((999 : ℝ) / 1000) ^ 2 := by
  have hsec1 : (596 : ℝ) / 1000 * x₁ + 10115 / 10000 ≤ y₁ := by
    have hpos : 0 ≤ (596 : ℝ) / 1000 * x₁ + 10115 / 10000 := by linarith
    have hquad : ((596 : ℝ) / 1000 * x₁ + 10115 / 10000) ^ 2 ≤ 1 - x₁ ^ 2 := by
      nlinarith only [hx1a, hx1b]
    nlinarith only [h1, hy1, hpos, hquad]
  have hsec2 : (596 : ℝ) / 1000 * x₂ + 10115 / 10000 ≤ y₂ := by
    have hpos : 0 ≤ (596 : ℝ) / 1000 * x₂ + 10115 / 10000 := by linarith
    have hquad : ((596 : ℝ) / 1000 * x₂ + 10115 / 10000) ^ 2 ≤ 1 - x₂ ^ 2 := by
      nlinarith only [hx2a, hx2b]
    nlinarith only [h2, hy2, hpos, hquad]
  have hp : ((596 : ℝ) / 1000 * x₁ + 10115 / 10000) *
      ((596 : ℝ) / 1000 * x₂ + 10115 / 10000) ≤ y₁ * y₂ :=
    mul_le_mul hsec1 hsec2 (by linarith) hy1
  have hdot : (501 : ℝ) / 1000 < x₁ * x₂ + y₁ * y₂ := by
    nlinarith only [hp, hx1a, hx1b, hx2a, hx2b]
  nlinarith only [h1, h2, hdot]

/-- Helper for `six_unit_complex_cover`: chord diameter `< 0.999` on `-0.02 ≤ x ≤ 0.85`, `y ≥ 0`. -/
private lemma circle_arc1_diam {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hx1a : -(2 : ℝ) / 100 ≤ x₁) (hx1b : x₁ ≤ (85 : ℝ) / 100) (hy1 : 0 ≤ y₁)
    (hx2a : -(2 : ℝ) / 100 ≤ x₂) (hx2b : x₂ ≤ (85 : ℝ) / 100) (hy2 : 0 ≤ y₂) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 < ((999 : ℝ) / 1000) ^ 2 := by
  have hsec1 : -(544 : ℝ) / 1000 * x₁ + 9885 / 10000 ≤ y₁ := by
    have hpos : 0 ≤ -(544 : ℝ) / 1000 * x₁ + 9885 / 10000 := by linarith
    have hquad : (-(544 : ℝ) / 1000 * x₁ + 9885 / 10000) ^ 2 ≤ 1 - x₁ ^ 2 := by
      nlinarith only [hx1a, hx1b]
    nlinarith only [h1, hy1, hpos, hquad]
  have hsec2 : -(544 : ℝ) / 1000 * x₂ + 9885 / 10000 ≤ y₂ := by
    have hpos : 0 ≤ -(544 : ℝ) / 1000 * x₂ + 9885 / 10000 := by linarith
    have hquad : (-(544 : ℝ) / 1000 * x₂ + 9885 / 10000) ^ 2 ≤ 1 - x₂ ^ 2 := by
      nlinarith only [hx2a, hx2b]
    nlinarith only [h2, hy2, hpos, hquad]
  have hp : (-(544 : ℝ) / 1000 * x₁ + 9885 / 10000) *
      (-(544 : ℝ) / 1000 * x₂ + 9885 / 10000) ≤ y₁ * y₂ :=
    mul_le_mul hsec1 hsec2 (by linarith) hy1
  have hdot : (501 : ℝ) / 1000 < x₁ * x₂ + y₁ * y₂ := by
    nlinarith only [hp, hx1a, hx1b, hx2a, hx2b]
  nlinarith only [h1, h2, hdot]

/-- Six unit complex numbers with pairwise distance at least `0.999` form a `cos ≤ 0.85` net
on the unit circle: every unit complex number has inner product `≥ 0.85` with at least one. -/
lemma six_unit_complex_cover (w : Fin 6 → ℂ) (hw : ∀ k, ‖w k‖ = 1)
    (hsep : ∀ k l, k ≠ l → (999 : ℝ) / 1000 ≤ ‖w k - w l‖)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ k : Fin 6, (85 : ℝ) / 100 ≤ inner ℝ u (w k) := by
  by_contra! hlt
  let w' : Fin 6 → ℂ := fun k => w k * starRingEnd ℂ u
  have hw'_norm : ∀ k, (w' k).re ^ 2 + (w' k).im ^ 2 = 1 := fun k => by
    have hn : ‖w' k‖ = 1 := by simp [w', hw k, hu]
    have hsq : Complex.normSq (w' k) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn]; norm_num
    simpa [Complex.normSq_apply, sq] using hsq
  have hw'_re : ∀ k, (w' k).re < (85 : ℝ) / 100 := fun k => by
    have hin : inner ℝ u (w k) = (w' k).re := by rw [Complex.inner]
    linarith [hlt k]
  have hw'_sep : ∀ k l, k ≠ l → ((999 : ℝ) / 1000) ^ 2 ≤
      ((w' k).re - (w' l).re) ^ 2 + ((w' k).im - (w' l).im) ^ 2 := fun k l hkl => by
    have hn : ‖w' k - w' l‖ = ‖w k - w l‖ := by
      have : w' k - w' l = (w k - w l) * starRingEnd ℂ u := by simp [w', sub_mul]
      rw [this, norm_mul, Complex.norm_conj, hu, mul_one]
    have hsq : ((w' k).re - (w' l).re) ^ 2 + ((w' k).im - (w' l).im) ^ 2 = ‖w' k - w' l‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hsq, hn]
    exact pow_le_pow_left₀ (by norm_num) (hsep k l hkl) 2
  -- Classify each `w' k` into one of 5 arcs covering `{z ∈ S¹ | z.re < 0.85}`.
  let bucket (k : Fin 6) : Fin 5 :=
    if (w' k).re ≤ -(87 : ℝ) / 100 then 0
    else if (w' k).re ≤ -(2 : ℝ) / 100 then
      if 0 ≤ (w' k).im then 1 else 3
    else
      if 0 ≤ (w' k).im then 2 else 4
  have hcard : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by norm_num
  obtain ⟨k, l, hkl, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hsep_kl := hw'_sep k l hkl
  have hnk := hw'_norm k
  have hnl := hw'_norm l
  have hrek := hw'_re k
  have hrel := hw'_re l
  -- Extract bounds from `bucket m = b`.
  have hb0 : ∀ m, bucket m = 0 → (w' m).re ≤ -(87 : ℝ) / 100 := by
    intro m hm; dsimp only [bucket] at hm; split_ifs at hm <;> first | assumption | exact absurd hm (by decide)
  have hb1 : ∀ m, bucket m = 1 → -(87 : ℝ) / 100 < (w' m).re ∧ (w' m).re ≤ -(2 : ℝ) / 100 ∧ 0 ≤ (w' m).im := by
    intro m hm; dsimp only [bucket] at hm; split_ifs at hm <;>
      first | exact ⟨by linarith, by linarith, by linarith⟩ | exact absurd hm (by decide)
  have hb2 : ∀ m, bucket m = 2 → -(2 : ℝ) / 100 < (w' m).re ∧ 0 ≤ (w' m).im := by
    intro m hm; dsimp only [bucket] at hm; split_ifs at hm <;>
      first | exact ⟨by linarith, by linarith⟩ | exact absurd hm (by decide)
  have hb3 : ∀ m, bucket m = 3 → -(87 : ℝ) / 100 < (w' m).re ∧ (w' m).re ≤ -(2 : ℝ) / 100 ∧ (w' m).im < 0 := by
    intro m hm; dsimp only [bucket] at hm; split_ifs at hm <;>
      first | exact ⟨by linarith, by linarith, by linarith⟩ | exact absurd hm (by decide)
  have hb4 : ∀ m, bucket m = 4 → -(2 : ℝ) / 100 < (w' m).re ∧ (w' m).im < 0 := by
    intro m hm; dsimp only [bucket] at hm; split_ifs at hm <;>
      first | exact ⟨by linarith, by linarith⟩ | exact absurd hm (by decide)
  generalize hb : bucket k = b
  fin_cases b
  · have hk0 := hb0 k hb
    have hl0 := hb0 l (hbuck.symm.trans hb)
    have hx1 : -(1 : ℝ) ≤ (w' k).re := by nlinarith only [hnk]
    have hx2 : -(1 : ℝ) ≤ (w' l).re := by nlinarith only [hnl]
    have hy1 : (w' k).im ^ 2 ≤ (2431 : ℝ) / 10000 := by nlinarith only [hnk, hk0, hx1]
    have hy2 : (w' l).im ^ 2 ≤ (2431 : ℝ) / 10000 := by nlinarith only [hnl, hl0, hx2]
    have hdy : ((w' k).im - (w' l).im) ^ 2 ≤ (9724 : ℝ) / 10000 := by
      nlinarith only [hy1, hy2, sq_nonneg ((w' k).im + (w' l).im)]
    have hdx : ((w' k).re - (w' l).re) ^ 2 ≤ (169 : ℝ) / 10000 := by
      nlinarith only [hk0, hl0, hx1, hx2]
    linarith
  · obtain ⟨h1a, h1b, h1y⟩ := hb1 k hb
    obtain ⟨h2a, h2b, h2y⟩ := hb1 l (hbuck.symm.trans hb)
    have := circle_arc2_diam hnk hnl h1a.le h1b h1y h2a.le h2b h2y
    linarith
  · obtain ⟨h1a, h1y⟩ := hb2 k hb
    obtain ⟨h2a, h2y⟩ := hb2 l (hbuck.symm.trans hb)
    have := circle_arc1_diam hnk hnl h1a.le hrek.le h1y h2a.le hrel.le h2y
    linarith
  · obtain ⟨h1a, h1b, h1y⟩ := hb3 k hb
    obtain ⟨h2a, h2b, h2y⟩ := hb3 l (hbuck.symm.trans hb)
    have hlt2 := circle_arc2_diam (x₁ := (w' k).re) (y₁ := -(w' k).im)
      (x₂ := (w' l).re) (y₂ := -(w' l).im) (by nlinarith only [hnk]) (by nlinarith only [hnl])
      h1a.le h1b (by linarith) h2a.le h2b (by linarith)
    nlinarith only [hsep_kl, hlt2]
  · obtain ⟨h1a, h1y⟩ := hb4 k hb
    obtain ⟨h2a, h2y⟩ := hb4 l (hbuck.symm.trans hb)
    have hlt1 := circle_arc1_diam (x₁ := (w' k).re) (y₁ := -(w' k).im)
      (x₂ := (w' l).re) (y₂ := -(w' l).im) (by nlinarith only [hnk]) (by nlinarith only [hnl])
      h1a.le hrek.le (by linarith) h2a.le hrel.le (by linarith)
    nlinarith only [hsep_kl, hlt1]

/-! ### 4. Tangent-Plane Projection Identities -/

/-- Orthogonal projection of a point `p ∈ ℝ³` onto the tangent plane `span(fr.e₁, fr.e₂) ≃ ℂ`. -/
def tanProj (fr : OrthoFrame) (p : Point) : ℂ :=
  ⟨inner ℝ p fr.e₁, inner ℝ p fr.e₂⟩

lemma unit_dist_sq {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist p q ^ 2 = 2 - 2 * inner ℝ p q := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hp, hq, real_inner_comm q p]
  ring

lemma inner_p0_eq {fr : OrthoFrame} {p : Point} (hp : ‖p‖ = 1) :
    inner ℝ p fr.p₀ = 1 - dist p fr.p₀ ^ 2 / 2 := by
  have hsq := unit_dist_sq hp fr.norm_p₀
  linarith

lemma tanProj_norm_sq {fr : OrthoFrame} {p : Point} (hp : ‖p‖ = 1) :
    ‖tanProj fr p‖ ^ 2 = dist p fr.p₀ ^ 2 * (1 - dist p fr.p₀ ^ 2 / 4) := by
  have hpar := orthoFrame_parseval fr p
  rw [hp, one_pow, real_inner_comm p fr.e₁, real_inner_comm p fr.e₂, real_inner_comm p fr.p₀] at hpar
  have hns : ‖tanProj fr p‖ ^ 2 = inner ℝ p fr.e₁ ^ 2 + inner ℝ p fr.e₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [tanProj, sq]
  have hp0 := inner_p0_eq (fr := fr) hp
  nlinarith only [hpar, hns, hp0]

lemma inner_eq_tanProj_add (fr : OrthoFrame) (p q : Point) :
    inner ℝ p q = inner ℝ (tanProj fr p) (tanProj fr q) +
      inner ℝ p fr.p₀ * inner ℝ q fr.p₀ := by
  have h21 : inner ℝ fr.e₂ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₂
  have h01 : inner ℝ fr.p₀ fr.e₁ = 0 := by rw [real_inner_comm]; exact fr.orth_₁₀
  have h02 : inner ℝ fr.p₀ fr.e₂ = 0 := by rw [real_inner_comm]; exact fr.orth_₂₀
  have hdecomp : ∀ v : Point,
      v = inner ℝ v fr.e₁ • fr.e₁ + inner ℝ v fr.e₂ • fr.e₂ + inner ℝ v fr.p₀ • fr.p₀ := by
    intro v
    let r : Point := v - (inner ℝ v fr.e₁ • fr.e₁ + inner ℝ v fr.e₂ • fr.e₂ + inner ℝ v fr.p₀ • fr.p₀)
    have hr1 : inner ℝ r fr.e₁ = 0 := by
      simp [r, inner_sub_left, inner_add_left, inner_smul_left, fr.norm_e₁, h21, h01]
    have hr2 : inner ℝ r fr.e₂ = 0 := by
      simp [r, inner_sub_left, inner_add_left, inner_smul_left, fr.norm_e₂, fr.orth_₁₂, h02]
    have hr0 : inner ℝ r fr.p₀ = 0 := by
      simp [r, inner_sub_left, inner_add_left, inner_smul_left, fr.norm_p₀, fr.orth_₁₀, fr.orth_₂₀]
    have hr_norm : ‖r‖ ^ 2 = 0 := by
      have hpar := orthoFrame_parseval fr r
      rw [real_inner_comm r fr.e₁, real_inner_comm r fr.e₂, real_inner_comm r fr.p₀,
        hr1, hr2, hr0] at hpar
      linarith
    have hr_zero : r = 0 := by
      have : ‖r‖ = 0 := by nlinarith only [hr_norm, norm_nonneg r]
      exact norm_eq_zero.mp this
    exact sub_eq_zero.mp hr_zero
  have hp_eq := hdecomp p
  have hq_eq := hdecomp q
  have h1 : inner ℝ p q =
      inner ℝ p fr.e₁ * inner ℝ q fr.e₁ +
      inner ℝ p fr.e₂ * inner ℝ q fr.e₂ +
      inner ℝ p fr.p₀ * inner ℝ q fr.p₀ := by
    conv_lhs => rw [hp_eq, hq_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, fr.norm_e₁, fr.norm_e₂, fr.norm_p₀,
      fr.orth_₁₂, fr.orth_₁₀, fr.orth_₂₀, h21, h01, h02]
    ring
  have h2 : inner ℝ (tanProj fr p) (tanProj fr q) =
      inner ℝ p fr.e₁ * inner ℝ q fr.e₁ + inner ℝ p fr.e₂ * inner ℝ q fr.e₂ := by
    rw [Complex.inner]
    simp [tanProj]
    ring
  linarith

lemma dist_sq_eq_tanProj {fr : OrthoFrame} {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist p q ^ 2 = ‖tanProj fr p - tanProj fr q‖ ^ 2 +
      (dist q fr.p₀ ^ 2 - dist p fr.p₀ ^ 2) ^ 2 / 4 := by
  have h1 : dist p q ^ 2 = 2 - 2 * inner ℝ p q := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hp, hq, real_inner_comm q p]
    ring
  have h2 : ‖tanProj fr p - tanProj fr q‖ ^ 2 =
      ‖tanProj fr p‖ ^ 2 + ‖tanProj fr q‖ ^ 2 - 2 * inner ℝ (tanProj fr p) (tanProj fr q) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (tanProj fr q) (tanProj fr p)]
    ring
  have h3 := inner_eq_tanProj_add fr p q
  have h4 := tanProj_norm_sq (fr := fr) hp
  have h5 := tanProj_norm_sq (fr := fr) hq
  have h6 := inner_p0_eq (fr := fr) hp
  have h7 := inner_p0_eq (fr := fr) hq
  nlinarith

/-! ### 5. Bad Vertices and Good-Vertex Local Geometry -/

/-- Tolerance threshold `ε₀ = 10⁻⁶ < cap = 1 / 200000` for defining good vertices. -/
def epsGood : ℝ := 1 / 1000000

/-- A vertex `i` is bad (at radius parameter `B` and tolerance `ε`) if some site within
chord distance `B * h N` has `radialError ≥ ε`. -/
def isBadVert {N : ℕ} (x : Config N) (B ε : ℝ) (i : Fin N) : Prop :=
  ∃ j : Fin N, dist (x i) (x j) ≤ B * h N ∧ ε ≤ radialError x j

/-- Counting bound: for `B ≥ 1` and `0 < ε ≤ cap`, there are `O(1 / h N)` bad vertices. -/
lemma bad_vertex_count {T : ℝ} (hOx : OxfordInputs T) (hP : PoissonBallInput)
    (B ε : ℝ) (hB : 1 ≤ B) (hε_pos : 0 < ε) (hε_cap : ε ≤ cap) :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ᶠ N in atTop, ∀ x : Ground N,
      ((Finset.univ.filter (isBadVert x.val B ε)).card : ℝ) ≤ C_bad / h N := by
  obtain ⟨C₀, hC₀, hbud⟩ := oxford_strain_budget hOx
  obtain ⟨C_cap, hC_cap, hcap⟩ := cap_count_bound hP
  refine ⟨C_cap * B ^ 2 * C₀ / ε ^ 2, by positivity, ?_⟩
  filter_upwards [hbud, hcap, eventually_gt_atTop 0] with N hbudN hcapN hN_pos
  intro x
  have hh_pos : 0 < h N := h_pos hN_pos
  let seeds : Finset (Fin N) := Finset.univ.filter fun j => ε ≤ radialError x.val j
  have hseeds_card : (seeds.card : ℝ) ≤ C₀ / (ε ^ 2 * h N) := by
    have hsum : (seeds.card : ℝ) * ε ^ 2 ≤ strainCost N x := by
      unfold strainCost
      calc (seeds.card : ℝ) * ε ^ 2
          = ∑ _j ∈ seeds, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ seeds, (min (radialError x.val j) cap) ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            have hge := (Finset.mem_filter.mp hj).2
            have hmin : ε ≤ min (radialError x.val j) cap := le_min hge hε_cap
            exact pow_le_pow_left₀ hε_pos.le hmin 2
        _ ≤ ∑ j : Fin N, (min (radialError x.val j) cap) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hbudx := hbudN x
    rw [le_div_iff₀ (by positivity)]
    have h1 : (seeds.card : ℝ) * ε ^ 2 * h N ≤ C₀ := by
      have h2 := mul_le_mul_of_nonneg_right (hsum.trans hbudx) hh_pos.le
      rwa [div_mul_cancel₀ _ hh_pos.ne'] at h2
    linarith
  let ballOf (j : Fin N) : Finset (Fin N) :=
    Finset.univ.filter fun i => dist (x.val i) (x.val j) ≤ B * h N
  have hsub : Finset.univ.filter (isBadVert x.val B ε) ⊆ seeds.biUnion ballOf := by
    intro i hi
    obtain ⟨j, hdist, herr⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, herr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdist⟩⟩
  have hball_card : ∀ j : Fin N, ((ballOf j).card : ℝ) ≤ C_cap * B ^ 2 := by
    intro j
    have hr : h N ≤ B * h N := by nlinarith
    have h1 := hcapN x (x.val j) (x.property.1.2 j) (B * h N) hr
    have hdiv : B * h N / h N = B := by field_simp [hh_pos.ne']
    rwa [hdiv] at h1
  have hcard_le : ((Finset.univ.filter (isBadVert x.val B ε)).card : ℝ) ≤
      (seeds.card : ℝ) * (C_cap * B ^ 2) := by
    calc ((Finset.univ.filter (isBadVert x.val B ε)).card : ℝ)
        ≤ ((seeds.biUnion ballOf).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j ∈ seeds, ((ballOf j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ seeds, (C_cap * B ^ 2) := Finset.sum_le_sum fun j _ => hball_card j
      _ = (seeds.card : ℝ) * (C_cap * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter (isBadVert x.val B ε)).card : ℝ)
      ≤ (seeds.card : ℝ) * (C_cap * B ^ 2) := hcard_le
    _ ≤ (C₀ / (ε ^ 2 * h N)) * (C_cap * B ^ 2) :=
        mul_le_mul_of_nonneg_right hseeds_card (by positivity)
    _ = C_cap * B ^ 2 * C₀ / ε ^ 2 / h N := by ring

set_option maxHeartbeats 400000 in
/-- At a good vertex `i` (with sufficiently large `B` and small `h N`), the six near neighbors
exhaust all sites within `1.3 a`, every incident hull face lies inside `1.22 a`, all six near
edges are convex-hull edges, and `τ.degree i = 6` in every hull-face triangulation `τ`. -/
lemma good_vertex_geometry {N : ℕ} (hN : 0 < N) {x : Config N} (hx : Feasible x)
    {C_cov B : ℝ} (hC_cov : 0 < C_cov)
    (hcov : ∀ y : Point, ‖y‖ = 1 → ∃ k : Fin N, dist (x k) y ≤ C_cov * h N)
    (hB : 2 * C_cov + 20 ≤ B)
    (ha_small : spacing N ≤ (1 : ℝ) / 1000)
    (hcov_small : C_cov * h N ≤ (1 : ℝ) / 100)
    {i : Fin N} (hgood : ¬ isBadVert x B epsGood i) :
    (radialError x i < epsGood) ∧
    (∀ j : Fin N, j ≠ i → dist (x i) (x j) ≤ (13 : ℝ) / 10 * spacing N →
      (1 - radialError x i) * spacing N ≤ dist (x i) (x j) ∧
      dist (x i) (x j) ≤ (1 + radialError x i) * spacing N) ∧
    (∀ F : Finset (Fin N), IsHullFace x F → i ∈ F →
      ∀ j ∈ F, dist (x i) (x j) ≤ (122 : ℝ) / 100 * spacing N) ∧
    (∀ τ : HullTriangulation x, τ.degree i = 6) := by
  have hh_pos : 0 < h N := h_pos hN
  have ha_pos : 0 < spacing N := spacing_pos hN
  have ha_hi : spacing N ≤ (383 : ℝ) / 100 * h N := (spacing_bounds hN).2
  have heps_def : epsGood = (1 : ℝ) / 1000000 := rfl
  -- Every site within `B * h N` of `x i` has `radialError < epsGood`.
  have hnear_err : ∀ j : Fin N, dist (x i) (x j) ≤ B * h N → radialError x j < epsGood := by
    intro j hj
    by_contra! hge
    exact hgood ⟨j, hj, hge⟩
  have herr_i : radialError x i < epsGood := hnear_err i (by rw [dist_self]; nlinarith)
  have herr_i_lt : radialError x i < (1 : ℝ) / 100000 := by rw [heps_def] at herr_i; linarith
  have hrad_i : Radial x (radialError x i) i := radial_of_radialError_lt_bound hN herr_i_lt
  obtain ⟨hsep_i, y, hy_inj, hy_spec⟩ := hrad_i
  -- Every near neighbor `y k` is within `B * h N`, hence also has `radialError < epsGood`.
  have hy_err : ∀ k : Fin 6, radialError x (y k) < epsGood := fun k => by
    apply hnear_err (y k)
    have h1 := (hy_spec k).2
    have h2 : (1 + radialError x i) * spacing N ≤ 5 * h N := by
      have : 1 + radialError x i ≤ 11 / 10 := by rw [heps_def] at herr_i; linarith
      nlinarith
    nlinarith
  have hy_sep : ∀ (k : Fin 6) (j : Fin N), j ≠ y k →
      (1 - epsGood) * spacing N ≤ dist (x (y k)) (x j) := fun k j hne => by
    have hk_lt : radialError x (y k) < (1 : ℝ) / 100000 := by
      have := hy_err k; rw [heps_def] at this; linarith
    have hrad_k := radial_of_radialError_lt_bound hN hk_lt
    have h1 := hrad_k.1 j hne
    have h2 : (1 - epsGood) * spacing N ≤ (1 - radialError x (y k)) * spacing N :=
      mul_le_mul_of_nonneg_right (by linarith [hy_err k]) ha_pos.le
    exact h2.trans h1
  -- Tangent-plane frame at `x i`.
  obtain ⟨fr, hfr⟩ := exists_orthoFrame (x i) (hx.2 i)
  let z : Fin N → ℂ := fun j => tanProj fr (x j)
  let w : Fin 6 → ℂ := fun k => (‖z (y k)‖⁻¹ : ℝ) • z (y k)
  have hzk_bounds : ∀ k : Fin 6,
      (9999 : ℝ) / 10000 * spacing N ≤ ‖z (y k)‖ ∧
      ‖z (y k)‖ ≤ (10001 : ℝ) / 10000 * spacing N := fun k => by
    have hd_lo : (1 - epsGood) * spacing N ≤ dist (x (y k)) fr.p₀ := by
      rw [hfr, dist_comm]
      have := hsep_i (y k) (hy_spec k).1
      nlinarith [herr_i]
    have hd_hi : dist (x (y k)) fr.p₀ ≤ (1 + epsGood) * spacing N := by
      rw [hfr, dist_comm]
      have := (hy_spec k).2
      nlinarith [herr_i]
    have hsq := tanProj_norm_sq (fr := fr) (hx.2 (y k))
    have hdz_le : dist (x (y k)) fr.p₀ ≤ (2 : ℝ) / 1000 := by rw [heps_def] at hd_hi; linarith
    have h1 : ((9999 : ℝ) / 10000 * spacing N) ^ 2 ≤ ‖z (y k)‖ ^ 2 := by
      change ((9999 : ℝ) / 10000 * spacing N) ^ 2 ≤ ‖tanProj fr (x (y k))‖ ^ 2
      rw [hsq]
      have hfac : (1 - ((2 : ℝ) / 1000) ^ 2 / 4) ≤ 1 - dist (x (y k)) fr.p₀ ^ 2 / 4 := by
        nlinarith [dist_nonneg (x := x (y k)) (y := fr.p₀)]
      have hd2 : ((1 - epsGood) * spacing N) ^ 2 ≤ dist (x (y k)) fr.p₀ ^ 2 := by
        rw [heps_def]; nlinarith [heps_def ▸ hd_lo]
      have : ((1 - epsGood) * spacing N) ^ 2 * (1 - ((2 : ℝ) / 1000) ^ 2 / 4) ≤
          dist (x (y k)) fr.p₀ ^ 2 * (1 - dist (x (y k)) fr.p₀ ^ 2 / 4) :=
        mul_le_mul hd2 hfac (by norm_num) (sq_nonneg _)
      rw [heps_def] at this
      nlinarith
    have h2 : ‖z (y k)‖ ^ 2 ≤ ((10001 : ℝ) / 10000 * spacing N) ^ 2 := by
      change ‖tanProj fr (x (y k))‖ ^ 2 ≤ ((10001 : ℝ) / 10000 * spacing N) ^ 2
      rw [hsq]
      have : dist (x (y k)) fr.p₀ ^ 2 * (1 - dist (x (y k)) fr.p₀ ^ 2 / 4) ≤
          dist (x (y k)) fr.p₀ ^ 2 := by
        nlinarith [sq_nonneg (dist (x (y k)) fr.p₀)]
      rw [heps_def] at hd_hi
      nlinarith [dist_nonneg (x := x (y k)) (y := fr.p₀)]
    constructor <;> nlinarith [norm_nonneg (z (y k))]
  have hzk_pos : ∀ k : Fin 6, 0 < ‖z (y k)‖ := fun k => by
    linarith [(hzk_bounds k).1]
  have hw_norm : ∀ k : Fin 6, ‖w k‖ = 1 := fun k => by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hzk_pos k)]
    exact inv_mul_cancel₀ (hzk_pos k).ne'
  have hw_sep : ∀ k l : Fin 6, k ≠ l → (999 : ℝ) / 1000 ≤ ‖w k - w l‖ := by
    intro k l hkl
    have hne : y l ≠ y k := fun h => hkl (hy_inj h).symm
    have hd_kl : (1 - epsGood) * spacing N ≤ dist (x (y k)) (x (y l)) := hy_sep k (y l) hne
    have hdk_lo : (1 - epsGood) * spacing N ≤ dist (x (y k)) fr.p₀ := by
      rw [hfr, dist_comm]; nlinarith [hsep_i (y k) (hy_spec k).1, herr_i]
    have hdk_hi : dist (x (y k)) fr.p₀ ≤ (1 + epsGood) * spacing N := by
      rw [hfr, dist_comm]; nlinarith [(hy_spec k).2, herr_i]
    have hdl_lo : (1 - epsGood) * spacing N ≤ dist (x (y l)) fr.p₀ := by
      rw [hfr, dist_comm]; nlinarith [hsep_i (y l) (hy_spec l).1, herr_i]
    have hdl_hi : dist (x (y l)) fr.p₀ ≤ (1 + epsGood) * spacing N := by
      rw [hfr, dist_comm]; nlinarith [(hy_spec l).2, herr_i]
    have hdiff_sq : (dist (x (y l)) fr.p₀ ^ 2 - dist (x (y k)) fr.p₀ ^ 2) ^ 2 / 4 ≤
        (spacing N / 1000) ^ 2 := by
      rw [heps_def] at hdk_lo hdk_hi hdl_lo hdl_hi
      have h1 : |dist (x (y l)) fr.p₀ ^ 2 - dist (x (y k)) fr.p₀ ^ 2| ≤
          (1 : ℝ) / 10000 * spacing N ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hdk_lo, hdk_hi, hdl_lo, hdl_hi, ha_pos]
      have h2 : (dist (x (y l)) fr.p₀ ^ 2 - dist (x (y k)) fr.p₀ ^ 2) ^ 2 ≤
          ((1 : ℝ) / 10000 * spacing N ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have ha4 : spacing N ^ 4 ≤ spacing N ^ 2 := by
        have ha2 : spacing N ^ 2 ≤ 1 := by nlinarith only [ha_pos, ha_small]
        nlinarith only [ha2, sq_nonneg (spacing N)]
      have h3 : ((1 : ℝ) / 10000 * spacing N ^ 2) ^ 2 = (1 : ℝ) / 100000000 * spacing N ^ 4 := by
        ring
      linarith [h2, h3, ha4, sq_nonneg (spacing N)]
    have hz_diff_sq := dist_sq_eq_tanProj (fr := fr) (hx.2 (y k)) (hx.2 (y l))
    have hz_kl : (9998 : ℝ) / 10000 * spacing N ≤ ‖z (y k) - z (y l)‖ := by
      change (9998 : ℝ) / 10000 * spacing N ≤ ‖tanProj fr (x (y k)) - tanProj fr (x (y l))‖
      rw [heps_def] at hd_kl
      have : ((9998 : ℝ) / 10000 * spacing N) ^ 2 ≤
          ‖tanProj fr (x (y k)) - tanProj fr (x (y l))‖ ^ 2 := by
        nlinarith only [hd_kl, hdiff_sq, hz_diff_sq, ha_pos, dist_nonneg (x := x (y k)) (y := x (y l))]
      nlinarith only [this, ha_pos, norm_nonneg (tanProj fr (x (y k)) - tanProj fr (x (y l)))]
    -- Compare `w k - w l` with `(spacing N)⁻¹ • (z (y k) - z (y l))`.
    have hsplit : (spacing N)⁻¹ • (z (y k) - z (y l)) =
        (w k - w l) +
        ((spacing N)⁻¹ - ‖z (y k)‖⁻¹) • z (y k) -
        ((spacing N)⁻¹ - ‖z (y l)‖⁻¹) • z (y l) := by
      simp only [w, smul_sub, sub_smul]; abel
    have htri1 := norm_sub_le ((w k - w l) + ((spacing N)⁻¹ - ‖z (y k)‖⁻¹) • z (y k))
      (((spacing N)⁻¹ - ‖z (y l)‖⁻¹) • z (y l))
    have htri2 := norm_add_le (w k - w l) (((spacing N)⁻¹ - ‖z (y k)‖⁻¹) • z (y k))
    have hnorm_scaled : (9998 : ℝ) / 10000 ≤ ‖(spacing N)⁻¹ • (z (y k) - z (y l))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos]
      have h1 := mul_le_mul_of_nonneg_left hz_kl (inv_nonneg.mpr ha_pos.le)
      rwa [show (spacing N)⁻¹ * ((9998 : ℝ) / 10000 * spacing N) = 9998 / 10000 by
        field_simp [ha_pos.ne']] at h1
    have herr_term : ∀ m : Fin 6, ‖((spacing N)⁻¹ - ‖z (y m)‖⁻¹) • z (y m)‖ ≤ (2 : ℝ) / 10000 := by
      intro m
      rw [norm_smul, Real.norm_eq_abs]
      have hpos_m := hzk_pos m
      have h1 : |(spacing N)⁻¹ - ‖z (y m)‖⁻¹| * ‖z (y m)‖ = |‖z (y m)‖ / spacing N - 1| := by
        calc |(spacing N)⁻¹ - ‖z (y m)‖⁻¹| * ‖z (y m)‖
            = |(spacing N)⁻¹ - ‖z (y m)‖⁻¹| * |‖z (y m)‖| := by rw [abs_of_pos hpos_m]
          _ = |((spacing N)⁻¹ - ‖z (y m)‖⁻¹) * ‖z (y m)‖| := (abs_mul _ _).symm
          _ = |‖z (y m)‖ / spacing N - 1| := by
              congr 1; field_simp [ha_pos.ne', hpos_m.ne']
      rw [h1, abs_le]
      obtain ⟨hlo, hhi⟩ := hzk_bounds m
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ ha_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]; linarith
    have hk_err := herr_term k
    have hl_err := herr_term l
    rw [hsplit] at hnorm_scaled
    linarith
  -- (A) No 7th site within `1.3 a`.
  have hno_seventh : ∀ j : Fin N, j ≠ i → dist (x i) (x j) ≤ (13 : ℝ) / 10 * spacing N →
      ∃ k : Fin 6, j = y k := by
    intro j hji hdj_hi
    by_contra! hnot
    have hdj_lo : (1 - epsGood) * spacing N ≤ dist (x j) fr.p₀ := by
      rw [hfr, dist_comm]; nlinarith [hsep_i j hji, herr_i]
    have hdj_hi' : dist (x j) fr.p₀ ≤ (13 : ℝ) / 10 * spacing N := by
      rw [hfr, dist_comm]; exact hdj_hi
    have hzj_sq := tanProj_norm_sq (fr := fr) (hx.2 j)
    have hzj_lo : (99 : ℝ) / 100 * spacing N ≤ ‖z j‖ := by
      change (99 : ℝ) / 100 * spacing N ≤ ‖tanProj fr (x j)‖
      rw [heps_def] at hdj_lo
      have h1 : ((99 : ℝ) / 100 * spacing N) ^ 2 ≤ ‖tanProj fr (x j)‖ ^ 2 := by
        rw [hzj_sq]
        have hd_le : dist (x j) fr.p₀ ≤ (2 : ℝ) / 1000 := by linarith
        have hfac : (99 : ℝ) / 100 ≤ 1 - dist (x j) fr.p₀ ^ 2 / 4 := by
          nlinarith [dist_nonneg (x := x j) (y := fr.p₀)]
        have hd2 : ((1 - (1 : ℝ) / 1000000) * spacing N) ^ 2 ≤ dist (x j) fr.p₀ ^ 2 := by
          nlinarith
        have := mul_le_mul hd2 hfac (by norm_num) (sq_nonneg _)
        nlinarith
      nlinarith [norm_nonneg (tanProj fr (x j))]
    have hzj_hi : ‖z j‖ ≤ (13 : ℝ) / 10 * spacing N := by
      change ‖tanProj fr (x j)‖ ≤ (13 : ℝ) / 10 * spacing N
      have h1 : ‖tanProj fr (x j)‖ ^ 2 ≤ ((13 : ℝ) / 10 * spacing N) ^ 2 := by
        rw [hzj_sq]
        nlinarith [sq_nonneg (dist (x j) fr.p₀), dist_nonneg (x := x j) (y := fr.p₀)]
      nlinarith [norm_nonneg (tanProj fr (x j))]
    have hzj_pos : 0 < ‖z j‖ := by linarith
    let u_j : ℂ := (‖z j‖⁻¹ : ℝ) • z j
    have huj_norm : ‖u_j‖ = 1 := by
      simp only [u_j, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzj_pos]
      exact inv_mul_cancel₀ hzj_pos.ne'
    obtain ⟨k, hk_in⟩ := six_unit_complex_cover w hw_norm hw_sep u_j huj_norm
    have hdot_zk : (85 : ℝ) / 100 * ‖z j‖ * ‖z (y k)‖ ≤ inner ℝ (z j) (z (y k)) := by
      have h1 : inner ℝ u_j (w k) = (‖z j‖⁻¹ * ‖z (y k)‖⁻¹) * inner ℝ (z j) (z (y k)) := by
        simp only [u_j, w, real_inner_smul_left, real_inner_smul_right]; ring
      rw [h1] at hk_in
      have h2 := mul_le_mul_of_nonneg_left hk_in (mul_nonneg hzj_pos.le (hzk_pos k).le)
      have h3 : (‖z j‖ * ‖z (y k)‖) * ((‖z j‖⁻¹ * ‖z (y k)‖⁻¹) * inner ℝ (z j) (z (y k))) =
          inner ℝ (z j) (z (y k)) := by
        field_simp [hzj_pos.ne', (hzk_pos k).ne']
      linarith
    have hnorm_diff : ‖z j - z (y k)‖ ^ 2 ≤ (5 : ℝ) / 10 * spacing N ^ 2 := by
      have hsq : ‖z j - z (y k)‖ ^ 2 = ‖z j‖ ^ 2 + ‖z (y k)‖ ^ 2 - 2 * inner ℝ (z j) (z (y k)) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (z (y k)) (z j)]
        ring
      have hquad : ‖z j‖ ^ 2 + ‖z (y k)‖ ^ 2 - 2 * ((85 : ℝ) / 100 * ‖z j‖ * ‖z (y k)‖) =
          (‖z j‖ - (85 : ℝ) / 100 * ‖z (y k)‖) ^ 2 + (2775 : ℝ) / 10000 * ‖z (y k)‖ ^ 2 := by
        ring
      obtain ⟨hzk_lo, hzk_hi⟩ := hzk_bounds k
      have hterm1 : (‖z j‖ - (85 : ℝ) / 100 * ‖z (y k)‖) ^ 2 ≤
          ((46 : ℝ) / 100 * spacing N) ^ 2 := by
        have hpos1 : -(46 : ℝ) / 100 * spacing N ≤ ‖z j‖ - (85 : ℝ) / 100 * ‖z (y k)‖ := by linarith
        have hpos2 : ‖z j‖ - (85 : ℝ) / 100 * ‖z (y k)‖ ≤ (46 : ℝ) / 100 * spacing N := by linarith
        nlinarith only [hpos1, hpos2]
      have hterm2 : ‖z (y k)‖ ^ 2 ≤ ((10001 : ℝ) / 10000 * spacing N) ^ 2 := by
        nlinarith only [hzk_lo, hzk_hi, ha_pos]
      nlinarith only [hsq, hdot_zk, hquad, hterm1, hterm2, sq_nonneg (spacing N)]
    have hdist_jk_sq := dist_sq_eq_tanProj (fr := fr) (hx.2 j) (hx.2 (y k))
    have hdk_hi : dist (x (y k)) fr.p₀ ≤ (10001 : ℝ) / 10000 * spacing N := by
      rw [hfr, dist_comm]; have := (hy_spec k).2; rw [heps_def] at herr_i; nlinarith only [this, herr_i, ha_pos]
    have hvert_sq : (dist (x (y k)) fr.p₀ ^ 2 - dist (x j) fr.p₀ ^ 2) ^ 2 / 4 ≤
        (1 : ℝ) / 10 * spacing N ^ 2 := by
      have h1 : |dist (x (y k)) fr.p₀ ^ 2 - dist (x j) fr.p₀ ^ 2| ≤ 2 * spacing N ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hdk_hi, hdj_hi', ha_pos,
          dist_nonneg (x := x (y k)) (y := fr.p₀), dist_nonneg (x := x j) (y := fr.p₀)]
      have h2 : (dist (x (y k)) fr.p₀ ^ 2 - dist (x j) fr.p₀ ^ 2) ^ 2 ≤ (2 * spacing N ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have ha4 : spacing N ^ 4 ≤ (1 : ℝ) / 1000000 * spacing N ^ 2 := by
        have ha2 : spacing N ^ 2 ≤ (1 : ℝ) / 1000000 := by nlinarith only [ha_pos, ha_small]
        nlinarith only [ha2, sq_nonneg (spacing N)]
      have h3 : (2 * spacing N ^ 2) ^ 2 = 4 * spacing N ^ 4 := by ring
      nlinarith only [h2, h3, ha4, sq_nonneg (spacing N)]
    have hsep_jk := hy_sep k j (hnot k)
    rw [dist_comm] at hsep_jk
    rw [heps_def] at hsep_jk
    have hsep_jk_sq : ((1 - (1 : ℝ) / 1000000) * spacing N) ^ 2 ≤ dist (x j) (x (y k)) ^ 2 := by
      nlinarith only [hsep_jk, ha_pos]
    change dist (x j) (x (y k)) ^ 2 = ‖z j - z (y k)‖ ^ 2 +
      (dist (x (y k)) fr.p₀ ^ 2 - dist (x j) fr.p₀ ^ 2) ^ 2 / 4 at hdist_jk_sq
    nlinarith only [hsep_jk_sq, hdist_jk_sq, hnorm_diff, hvert_sq, ha_pos]
  -- (B) Every hull face `F` containing `i` has `dist (x i) (x j) ≤ 1.22 a`.
  have hface_rad : ∀ F : Finset (Fin N), IsHullFace x F → i ∈ F →
      ∀ j ∈ F, dist (x i) (x j) ≤ (122 : ℝ) / 100 * spacing N := by
    intro F hF hiF j hjF
    obtain ⟨_, u, c, hu_norm, _, hFeq, hFlt⟩ := hF
    -- First bound `dist (x i) u ≤ C_cov * h N ≤ 1/100` using covering.
    obtain ⟨m, hm⟩ := hcov u hu_norm
    have hcm : inner ℝ (x m) u ≤ c := by
      by_cases hmF : m ∈ F
      · exact (hFeq m hmF).le
      · exact (hFlt m hmF).le
    have hdi_u_cov : dist (x i) u ≤ C_cov * h N := by
      have hsq_i : dist (x i) u ^ 2 = 2 - 2 * c := by
        rw [unit_dist_sq (hx.2 i) hu_norm, hFeq i hiF]
      have hsq_m : dist (x m) u ^ 2 = 2 - 2 * inner ℝ (x m) u :=
        unit_dist_sq (hx.2 m) hu_norm
      have : dist (x i) u ≤ dist (x m) u := by
        nlinarith only [hsq_i, hsq_m, hcm, dist_nonneg (x := x i) (y := u), dist_nonneg (x := x m) (y := u)]
      exact this.trans hm
    have hdi_u_eq_j : dist (x j) u = dist (x i) u := by
      have hsq_i : dist (x i) u ^ 2 = 2 - 2 * c := by
        rw [unit_dist_sq (hx.2 i) hu_norm, hFeq i hiF]
      have hsq_j : dist (x j) u ^ 2 = 2 - 2 * c := by
        rw [unit_dist_sq (hx.2 j) hu_norm, hFeq j hjF]
      nlinarith only [hsq_i, hsq_j, dist_nonneg (x := x i) (y := u), dist_nonneg (x := x j) (y := u)]
    -- Refine `dist (x i) u ≤ 0.61 a` using the 6 Voronoi inequalities `⟨x (y k), u⟩ ≤ ⟨x i, u⟩`.
    have hdi_u_tight : dist (x i) u ≤ (61 : ℝ) / 100 * spacing N := by
      let zu : ℂ := tanProj fr u
      have hzu_sq := tanProj_norm_sq (fr := fr) hu_norm
      have hzu_le : ‖zu‖ ≤ (607 : ℝ) / 1000 * spacing N := by
        by_cases hzu0 : ‖zu‖ = 0
        · rw [hzu0]; positivity
        · have hzu_pos : 0 < ‖zu‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzu0)
          let uu : ℂ := (‖zu‖⁻¹ : ℝ) • zu
          have huu_norm : ‖uu‖ = 1 := by
            simp only [uu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzu_pos]
            exact inv_mul_cancel₀ hzu_pos.ne'
          obtain ⟨k, hk_in⟩ := six_unit_complex_cover w hw_norm hw_sep uu huu_norm
          have hdot : (85 : ℝ) / 100 * ‖zu‖ * ‖z (y k)‖ ≤ inner ℝ zu (z (y k)) := by
            have h1 : inner ℝ uu (w k) = (‖zu‖⁻¹ * ‖z (y k)‖⁻¹) * inner ℝ zu (z (y k)) := by
              simp only [uu, w, real_inner_smul_left, real_inner_smul_right]; ring
            rw [h1] at hk_in
            have h2 := mul_le_mul_of_nonneg_left hk_in (mul_nonneg hzu_pos.le (hzk_pos k).le)
            have h3 : (‖zu‖ * ‖z (y k)‖) * ((‖zu‖⁻¹ * ‖z (y k)‖⁻¹) * inner ℝ zu (z (y k))) =
                inner ℝ zu (z (y k)) := by
              field_simp [hzu_pos.ne', (hzk_pos k).ne']
            linarith
          have hvor : inner ℝ (x (y k)) u ≤ inner ℝ (x i) u := by
            rw [hFeq i hiF]
            by_cases hkF : y k ∈ F
            · exact (hFeq (y k) hkF).le
            · exact (hFlt (y k) hkF).le
          have hexp := inner_eq_tanProj_add fr (x (y k)) u
          have hp0_k := inner_p0_eq (fr := fr) (hx.2 (y k))
          have hp0_u := inner_p0_eq (fr := fr) hu_norm
          have hxi_u : inner ℝ (x i) u = inner ℝ u fr.p₀ := by rw [hfr, real_inner_comm]
          have hdk_hi : dist (x (y k)) fr.p₀ ≤ (10001 : ℝ) / 10000 * spacing N := by
            rw [hfr, dist_comm]; have := (hy_spec k).2; rw [heps_def] at herr_i
            nlinarith only [this, herr_i, ha_pos]
          have hru_small : dist u fr.p₀ ≤ (1 : ℝ) / 100 := by
            rw [hfr, dist_comm]; linarith
          have hp0_u_le1 : inner ℝ u fr.p₀ ≤ 1 := by
            nlinarith only [hp0_u, sq_nonneg (dist u fr.p₀)]
          have hp0_u_pos : 0 ≤ inner ℝ u fr.p₀ := by
            nlinarith only [hp0_u, hru_small, dist_nonneg (x := u) (y := fr.p₀)]
          have htan_le : inner ℝ zu (z (y k)) ≤ dist (x (y k)) fr.p₀ ^ 2 / 2 := by
            rw [real_inner_comm (z (y k)) zu]
            have h1 : inner ℝ (z (y k)) zu ≤
                (dist (x (y k)) fr.p₀ ^ 2 / 2) * inner ℝ u fr.p₀ := by
              change inner ℝ (tanProj fr (x (y k))) (tanProj fr u) ≤ _
              rw [hp0_k] at hexp
              rw [hxi_u] at hvor
              linarith
            nlinarith only [h1, hp0_u_le1, sq_nonneg (dist (x (y k)) fr.p₀)]
          have hzk_lo := (hzk_bounds k).1
          nlinarith only [hdot, htan_le, hdk_hi, hzk_lo, ha_pos, hzu_pos,
            dist_nonneg (x := x (y k)) (y := fr.p₀)]
      have hru_small : dist u fr.p₀ ≤ (1 : ℝ) / 100 := by rw [hfr, dist_comm]; linarith
      have hfac : (999 : ℝ) / 1000 ≤ 1 - dist u fr.p₀ ^ 2 / 4 := by
        nlinarith only [hru_small, dist_nonneg (x := u) (y := fr.p₀)]
      have hsq_le : dist u fr.p₀ ^ 2 * ((999 : ℝ) / 1000) ≤ ((607 : ℝ) / 1000 * spacing N) ^ 2 := by
        have h1 : ‖zu‖ ^ 2 ≤ ((607 : ℝ) / 1000 * spacing N) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hzu_le 2
        have h2 : dist u fr.p₀ ^ 2 * ((999 : ℝ) / 1000) ≤
            dist u fr.p₀ ^ 2 * (1 - dist u fr.p₀ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        change ‖zu‖ ^ 2 = _ at hzu_sq
        linarith
      rw [hfr, dist_comm] at hsq_le
      nlinarith only [hsq_le, ha_pos, dist_nonneg (x := x i) (y := u)]
    have htri := dist_triangle (x i) u (x j)
    rw [dist_comm u (x j), hdi_u_eq_j] at htri
    linarith
  -- (C) Every `y k` forms a convex-hull edge with `i` via the midpoint normal & parallelogram law.
  have hhull_edge : ∀ k : Fin 6, IsHullEdge x i (y k) := by
    intro k
    refine ⟨(hy_spec k).1.symm, ?_⟩
    let m : Point := ((1 : ℝ) / 2) • (x i + x (y k))
    have hm_inner : ‖m‖ ^ 2 = (1 / 2 : ℝ) * (1 + inner ℝ (x i) (x (y k))) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [m, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        conj_trivial, real_inner_self_eq_norm_sq, hx.2 i, hx.2 (y k),
        real_inner_comm (x (y k)) (x i)]
      ring
    have hm_sq : ‖m‖ ^ 2 = 1 - dist (x i) (x (y k)) ^ 2 / 4 := by
      have h1 := unit_dist_sq (hx.2 i) (hx.2 (y k))
      linarith
    have hdk_hi : dist (x i) (x (y k)) ≤ (10001 : ℝ) / 10000 * spacing N := by
      have := (hy_spec k).2; rw [heps_def] at herr_i; nlinarith only [this, herr_i, ha_pos]
    have hm_pos : (9 : ℝ) / 10 < ‖m‖ := by
      have : ((9 : ℝ) / 10) ^ 2 < ‖m‖ ^ 2 := by
        nlinarith only [hm_sq, hdk_hi, ha_small, ha_pos, dist_nonneg (x := x i) (y := x (y k))]
      nlinarith only [this, norm_nonneg m]
    have hm_le1 : ‖m‖ ≤ 1 := by
      have : ‖m‖ ^ 2 ≤ 1 := by nlinarith only [hm_sq, sq_nonneg (dist (x i) (x (y k)))]
      nlinarith only [this, norm_nonneg m]
    let u : Point := ‖m‖⁻¹ • m
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hxi_m : inner ℝ (x i) m = ‖m‖ ^ 2 := by
      have h1 : inner ℝ (x i) m = (1 / 2 : ℝ) * (1 + inner ℝ (x i) (x (y k))) := by
        simp only [m, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hx.2 i]
        ring
      linarith
    have hxyk_m : inner ℝ (x (y k)) m = ‖m‖ ^ 2 := by
      have h1 : inner ℝ (x (y k)) m = (1 / 2 : ℝ) * (1 + inner ℝ (x i) (x (y k))) := by
        simp only [m, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hx.2 (y k),
          real_inner_comm (x (y k)) (x i)]
        ring
      linarith
    have hxi_u : inner ℝ (x i) u = ‖m‖ := by
      simp only [u, inner_smul_right, hxi_m]; field_simp [show ‖m‖ ≠ 0 by linarith]
    have hxyk_u : inner ℝ (x (y k)) u = ‖m‖ := by
      simp only [u, inner_smul_right, hxyk_m]; field_simp [show ‖m‖ ≠ 0 by linarith]
    refine ⟨u, ‖m‖, hu_norm, by linarith, hxi_u, hxyk_u, fun j hji hjyk => ?_⟩
    -- Show `dist (x i) u < dist (x j) u`, which implies `inner (x j) u < ‖m‖`.
    have hdi_u : dist (x i) u ≤ (52 : ℝ) / 100 * spacing N := by
      have hsq : dist (x i) u ^ 2 = 2 - 2 * ‖m‖ := by
        rw [unit_dist_sq (hx.2 i) hu_norm, hxi_u]
      have h1 : 2 - 2 * ‖m‖ ≤ (dist (x i) (x (y k)) ^ 2 / 2) / (1 + ‖m‖) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith only [hm_sq]
      have h2 : dist (x i) u ^ 2 ≤ ((52 : ℝ) / 100 * spacing N) ^ 2 := by
        have h3 : (dist (x i) (x (y k)) ^ 2 / 2) / (1 + ‖m‖) ≤
            dist (x i) (x (y k)) ^ 2 / (38 / 10) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith only [hm_pos, sq_nonneg (dist (x i) (x (y k)))]
        nlinarith only [hsq, h1, h3, hdk_hi, ha_pos, dist_nonneg (x := x i) (y := x (y k))]
      nlinarith only [h2, ha_pos, dist_nonneg (x := x i) (y := u)]
    have hdj_u_gt : dist (x i) u < dist (x j) u := by
      by_cases hfar : (13 : ℝ) / 10 * spacing N < dist (x i) (x j)
      · have htri := dist_triangle (x i) u (x j)
        rw [dist_comm u (x j)] at htri
        linarith
      · push Not at hfar
        obtain ⟨l, rfl⟩ := hno_seventh j hji hfar
        have hlk : y l ≠ y k := hjyk
        -- Parallelogram law for `‖m - x (y l)‖²`.
        have hpar : dist m (x (y l)) ^ 2 =
            (dist (x i) (x (y l)) ^ 2 + dist (x (y k)) (x (y l)) ^ 2) / 2 -
            dist (x i) (x (y k)) ^ 2 / 4 := by
          have expand : ∀ a b : Point, dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
            intro a b
            rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
              inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              real_inner_comm b a]
            ring
          rw [expand m (x (y l)), expand (x i) (x (y l)), expand (x (y k)) (x (y l)),
            hx.2 i, hx.2 (y k), hx.2 (y l), hm_sq]
          have hml : inner ℝ m (x (y l)) =
              (inner ℝ (x i) (x (y l)) + inner ℝ (x (y k)) (x (y l))) / 2 := by
            simp only [m, inner_smul_left, inner_add_left, conj_trivial]; ring
          linarith
        have hdil : (1 - epsGood) * spacing N ≤ dist (x i) (x (y l)) := by
          nlinarith only [hsep_i (y l) hji, herr_i, ha_pos]
        have hdkl : (1 - epsGood) * spacing N ≤ dist (x (y k)) (x (y l)) := hy_sep k (y l) hlk
        rw [heps_def] at hdil hdkl
        have hm_xl : (85 : ℝ) / 100 * spacing N ≤ dist m (x (y l)) := by
          have h1 : ((85 : ℝ) / 100 * spacing N) ^ 2 ≤ dist m (x (y l)) ^ 2 := by
            nlinarith only [hpar, hdil, hdkl, hdk_hi, ha_pos, dist_nonneg (x := x i) (y := x (y k))]
          nlinarith only [h1, ha_pos, dist_nonneg (x := m) (y := x (y l))]
        have hu_m : dist u m ≤ (1 : ℝ) / 100 * spacing N := by
          have h1 : u - m = (‖m‖⁻¹ - 1) • m := by simp only [u, sub_smul, one_smul]
          rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
          have h2 : |‖m‖⁻¹ - 1| * ‖m‖ = 1 - ‖m‖ := by
            have hge : 1 ≤ ‖m‖⁻¹ := (one_le_inv₀ (by linarith)).mpr hm_le1
            rw [abs_of_nonneg (by linarith), sub_mul, inv_mul_cancel₀ (by linarith), one_mul]
          rw [h2]
          nlinarith only [hm_sq, hm_pos, hdk_hi, ha_small, ha_pos,
            dist_nonneg (x := x i) (y := x (y k))]
        have htri := dist_triangle m u (x (y l))
        rw [dist_comm m u, dist_comm u (x (y l))] at htri
        linarith
    have hsq_i : dist (x i) u ^ 2 = 2 - 2 * ‖m‖ := by
      rw [unit_dist_sq (hx.2 i) hu_norm, hxi_u]
    have hsq_j : dist (x j) u ^ 2 = 2 - 2 * inner ℝ (x j) u :=
      unit_dist_sq (hx.2 j) hu_norm
    nlinarith only [hsq_i, hsq_j, hdj_u_gt, dist_nonneg (x := x i) (y := u),
      dist_nonneg (x := x j) (y := u)]
  -- (D) Exact degree 6 in every hull-face triangulation `τ`.
  have hdeg6 : ∀ τ : HullTriangulation x, τ.degree i = 6 := by
    intro τ
    unfold HullTriangulation.degree
    have hset_eq : (Finset.univ.filter fun j => τ.HasEdge i j) = Finset.univ.image y := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hji, T, hT_mem, hiT, hjT⟩
        obtain ⟨F, hF, hTF⟩ := τ.subset_face T hT_mem
        have hd := hface_rad F hF (hTF hiT) j (hTF hjT)
        obtain ⟨k, rfl⟩ := hno_seventh j hji.symm (by linarith)
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨T, hT_mem, hiT, hyT⟩ := τ.hull_edge_mem i (y k) (hhull_edge k)
        exact ⟨(hy_spec k).1.symm, T, hT_mem, hiT, hyT⟩
    rw [hset_eq, Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨herr_i, ?_, hface_rad, hdeg6⟩
  intro j hji hdj
  obtain ⟨k, rfl⟩ := hno_seventh j hji hdj
  exact ⟨hsep_i (y k) hji, (hy_spec k).2⟩

/-- Uniform `O(√N)` upper bound on the total number of non-sixfold vertices in every
hull-face triangulation. -/
theorem upper_defect_counts {T : ℝ} (hOx : OxfordInputs T) (hP : PoissonBallInput) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ᶠ N in atTop, ∀ (x : Ground N) (τ : HullTriangulation x.val),
      ((Finset.univ.filter fun i => τ.degree i ≠ 6).card : ℝ) ≤ C_up * Real.sqrt (N : ℝ) := by
  obtain ⟨_, C_cov, _, _, hC_cov, hgeom⟩ := hull_geometry_bounds hP
  let B : ℝ := 2 * C_cov + 20
  have hB1 : 1 ≤ B := by simp only [B]; linarith
  have heps_pos : 0 < epsGood := by unfold epsGood; norm_num
  have heps_cap : epsGood ≤ cap := by unfold epsGood cap; norm_num
  obtain ⟨C_bad, hC_bad, hbad⟩ := bad_vertex_count hOx hP B epsGood hB1 heps_pos heps_cap
  refine ⟨C_bad, hC_bad, ?_⟩
  filter_upwards [hgeom, hbad, eventually_gt_atTop 0,
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4000 by norm_num)),
    h_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (100 * C_cov) by positivity))]
    with N hgeomN hbadN hN_pos hh_small hh_cov
  intro x τ
  have ha_small : spacing N ≤ (1 : ℝ) / 1000 := by
    have := (spacing_bounds hN_pos).2; linarith
  have hcov_small : C_cov * h N ≤ (1 : ℝ) / 100 := by
    have h1 := mul_lt_mul_of_pos_left hh_cov hC_cov
    have h2 : C_cov * (1 / (100 * C_cov)) = (1 : ℝ) / 100 := by field_simp [hC_cov.ne']
    linarith
  have hsub : (Finset.univ.filter fun i => τ.degree i ≠ 6) ⊆
      Finset.univ.filter (isBadVert x.val B epsGood) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hgood
    have h6 := (good_vertex_geometry hN_pos x.property.1 hC_cov (hgeomN x).2.2.1
      le_rfl ha_small hcov_small hgood).2.2.2 τ
    exact hi h6
  have h1 : ((Finset.univ.filter fun i => τ.degree i ≠ 6).card : ℝ) ≤ C_bad / h N :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hbadN x)
  have hinv : C_bad / h N = C_bad * Real.sqrt (N : ℝ) := by
    unfold h; rw [div_inv_eq_mul]
  linarith

end ThomsonDefects.Sec2Degree
