-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThomsonDefects.Defs
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 1: Mesh Bounds for Global Coulomb Minimizers

Formalizes Section 1 of this paper:
1. Deleted-potential minimality `U_i(x_i) ≤ U_i(y)` off poles and average bound `U_i(x_i) ≤ N - 1`.
2. Nearest-pair separation `dist (x i) (x j) ≥ (1/3) * h N` via the Poisson minimum principle
   at `(1 - h) x_i`.
3. Spherical cap counting `≤ 49 * (r / h N)²` for `r ≥ h N`.
4. Geodesic second-derivative bound + spherical maximum principle + hole comparison giving
   covering radius `≤ C_cov * h N`.
5. Convex-hull consequences: `0 ∈ interior (convexHull ℝ (Set.range x))`, face diameter
   `≤ 2 * C_cov * h N`, and uniformly bounded vertex degrees `τ.degree i ≤ D_max`.
-/

@[expose] public section

noncomputable section

namespace ThomsonDefects.Sec1Mesh

open Filter Topology MeasureTheory Real
open scoped Classical ENNReal

/-- Total Coulomb potential `U(y) = ∑_j |y - x_j|⁻¹`. -/
def pot {n : ℕ} (x : Config n) (y : Point) : ℝ :=
  ∑ j : Fin n, (dist y (x j))⁻¹

/-- Deleted Coulomb potential `U_i(y) = ∑_{j ≠ i} |y - x_j|⁻¹`. -/
def delPot {n : ℕ} (x : Config n) (i : Fin n) (y : Point) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (dist y (x j))⁻¹

/-! ### Basic scale and spherical-measure lemmas -/

lemma h_pos {n : ℕ} (hn : 0 < n) : 0 < h n := by
  unfold h; positivity

lemma h_le_half {n : ℕ} (hn : 4 ≤ n) : h n ≤ 1 / 2 := by
  unfold h
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h4 : Real.sqrt 4 = 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg 4]
    rw [← h4]
    exact Real.sqrt_le_sqrt hn'
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

lemma h_sq_mul {n : ℕ} (hn : 0 < n) : (h n) ^ 2 * (n : ℝ) = 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold h
  rw [inv_pow, Real.sq_sqrt hn'.le]
  exact inv_mul_cancel₀ hn'.ne'

lemma h_mul_nat {n : ℕ} (hn : 0 < n) : h n * (n : ℝ) = (h n)⁻¹ := by
  have h1 := h_sq_mul hn
  have hp := (h_pos hn).ne'
  field_simp [hp] at h1 ⊢
  linarith

lemma h_tendsto_zero : Tendsto h atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h1

/-- Exact chord identity `|(1 - t) y - z|² = (1 - t) |y - z|² + t²` for unit vectors `y, z`. -/
lemma chord_radial_sq {y z : Point} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (t : ℝ) :
    dist ((1 - t) • y) z ^ 2 = (1 - t) * dist y z ^ 2 + t ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, hy, hz, real_inner_comm z y]
  ring

/-- `sphereProb` is a probability measure on `S²`. -/
lemma isProbabilityMeasure_sphereProb : IsProbabilityMeasure sphereProb := by
  constructor
  unfold sphereProb
  rw [smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure Point).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hfin : Module.finrank ℝ Point = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    have hvol : (volume : Measure Point) (Metric.ball 0 1) ≠ 0 :=
      (Metric.measure_ball_pos volume (0 : Point) zero_lt_one).ne'
    exact mul_ne_zero (by norm_num) hvol
  have hnetop : (volume : Measure Point).toSphere Set.univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Singletons on `S²` have zero `sphereProb` measure. -/
lemma sphereProb_singleton_zero (hP : PoissonBallInput) (p : Point) (hp : ‖p‖ = 1) :
    sphereProb {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} = 0 := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  have hle : ∀ r : ℝ, 0 < r → r ≤ 2 →
      sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} ≤ r ^ 2 / 4 := by
    intro r hr hr2
    rw [← hP.cap_measure p hp r hr.le hr2]
    refine measureReal_mono ?_
    intro z hz
    change (z : Point) = p at hz
    change dist (z : Point) p < r
    rw [hz, dist_self]
    exact hr
  have hzero : sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra! hpos
    change 0 < sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} at hpos
    set r := min 1 (Real.sqrt (2 * sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p}))
    have hr_pos : 0 < r := lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
    have hr2 : r ≤ 2 := (min_le_left _ _).trans (by norm_num)
    have h1 := hle r hr_pos hr2
    have h2 : r ^ 2 ≤ 2 * sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} := by
      have hmin : r ≤ Real.sqrt (2 * sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p}) :=
        min_le_right _ _
      calc r ^ 2 ≤ (Real.sqrt (2 * sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p})) ^ 2 :=
            pow_le_pow_left₀ hr_pos.le hmin 2
        _ = 2 * sphereProb.real {z : Metric.sphere (0 : Point) 1 | (z : Point) = p} :=
            Real.sq_sqrt (by linarith)
    linarith
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top sphereProb _)

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### Deleted-potential minimality, average bound, and Poisson minimum principle -/

lemma energy_update_sub {n : ℕ} (x : Config n) (i : Fin n) (y : Point) :
    energy (Function.update x i y) - energy x = 2 * (delPot x i y - delPot x i (x i)) := by
  unfold energy delPot
  have split_outer : ∀ (f : Config n),
      (∑ a : Fin n, ∑ b : Fin n, (dist (f a) (f b))⁻¹) =
        (∑ b ∈ Finset.univ.erase i, (dist (f i) (f b))⁻¹) +
        (∑ a ∈ Finset.univ.erase i, (dist (f a) (f i))⁻¹) +
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, (dist (f a) (f b))⁻¹) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : ∑ b : Fin n, (dist (f i) (f b))⁻¹ =
        ∑ b ∈ Finset.univ.erase i, (dist (f i) (f b))⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dist_self, inv_zero, zero_add]
    have h2 : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin n, (dist (f a) (f b))⁻¹ =
        (∑ a ∈ Finset.univ.erase i, (dist (f a) (f i))⁻¹) +
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, (dist (f a) (f b))⁻¹) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [h1, h2]
    ring
  rw [split_outer (Function.update x i y), split_outer x]
  have h_eq1 : ∑ b ∈ Finset.univ.erase i, (dist (Function.update x i y i) (Function.update x i y b))⁻¹ =
      ∑ b ∈ Finset.univ.erase i, (dist y (x b))⁻¹ := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have h_eq2 : ∑ a ∈ Finset.univ.erase i, (dist (Function.update x i y a) (Function.update x i y i))⁻¹ =
      ∑ a ∈ Finset.univ.erase i, (dist y (x a))⁻¹ := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase ha), dist_comm]
  have h_eq3 : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        (dist (Function.update x i y a) (Function.update x i y b))⁻¹ =
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, (dist (x a) (x b))⁻¹ := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha),
      Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have h_sym : ∑ a ∈ Finset.univ.erase i, (dist (x a) (x i))⁻¹ =
      ∑ a ∈ Finset.univ.erase i, (dist (x i) (x a))⁻¹ :=
    Finset.sum_congr rfl fun a _ => by rw [dist_comm]
  rw [h_eq1, h_eq2, h_eq3, h_sym]
  ring

lemma delPot_min_off_poles {n : ℕ} (x : Ground n) (i : Fin n) {y : Point}
    (hy : ‖y‖ = 1) (hne : ∀ j, j ≠ i → y ≠ x.val j) :
    delPot x.val i (x.val i) ≤ delPot x.val i y := by
  have hfeas : Feasible (Function.update x.val i y) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact (hne b hb hab).elim
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact (hne a ha hab.symm).elim
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact x.property.1.1 hab
    · intro k
      by_cases hk : k = i
      · rw [hk, Function.update_self]; exact hy
      · rw [Function.update_of_ne hk]; exact x.property.1.2 k
  have hmin := x.property.2 (Function.update x.val i y) hfeas
  have hdiff := energy_update_sub x.val i y
  linarith

lemma delPot_min_ae (hP : PoissonBallInput) {n : ℕ} (x : Ground n) (i : Fin n) :
    ∀ᵐ (z : Metric.sphere (0 : Point) 1) ∂sphereProb,
      delPot x.val i (x.val i) ≤ delPot x.val i (z : Point) := by
  let S : Set (Metric.sphere (0 : Point) 1) :=
    ⋃ j ∈ Finset.univ.erase i, {z : Metric.sphere (0 : Point) 1 | (z : Point) = x.val j}
  have hnull : sphereProb S = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j _ => ?_
    exact sphereProb_singleton_zero hP (x.val j) (x.property.1.2 j)
  rw [ae_iff]
  refine measure_mono_null (s := {z : Metric.sphere (0 : Point) 1 |
      ¬ (delPot x.val i (x.val i) ≤ delPot x.val i (z : Point))}) (t := S) ?_ hnull
  intro z hz
  change ¬ (delPot x.val i (x.val i) ≤ delPot x.val i (z : Point)) at hz
  rw [not_le] at hz
  simp only [S, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  by_contra hno
  push Not at hno
  have hz_norm : ‖(z : Point)‖ = 1 := by simp
  exact hz.not_ge (delPot_min_off_poles x i hz_norm hno)

lemma delPot_le_sub_one (hP : PoissonBallInput) {n : ℕ} (hn : 1 ≤ n) (x : Ground n) (i : Fin n) :
    delPot x.val i (x.val i) ≤ (n : ℝ) - 1 := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  have hint_const : Integrable (fun _ : Metric.sphere (0 : Point) 1 => delPot x.val i (x.val i))
      sphereProb := integrable_const _
  have hint_del : Integrable (fun z : Metric.sphere (0 : Point) 1 => delPot x.val i (z : Point))
      sphereProb := by
    unfold delPot
    exact integrable_sum_finset _ _ fun j _ => hP.inv_dist_integrable (x.val j) (x.property.1.2 j)
  have hle := integral_mono_ae hint_const hint_del (delPot_min_ae hP x i)
  rw [integral_const, probReal_univ, one_smul] at hle
  have hval : ∫ z : Metric.sphere (0 : Point) 1, delPot x.val i (z : Point) ∂sphereProb =
      (n : ℝ) - 1 := by
    unfold delPot
    rw [integral_sum_finset _ _ fun j _ => hP.inv_dist_integrable (x.val j) (x.property.1.2 j)]
    have h1 : ∀ j ∈ Finset.univ.erase i,
        ∫ z : Metric.sphere (0 : Point) 1, (dist (z : Point) (x.val j))⁻¹ ∂sphereProb = 1 :=
      fun j _ => hP.inv_dist_integral (x.val j) (x.property.1.2 j)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
  linarith

lemma delPot_poisson_ge (hP : PoissonBallInput) {n : ℕ} (x : Ground n) (i : Fin n)
    {w : Point} (hw : ‖w‖ < 1) :
    delPot x.val i (x.val i) ≤ delPot x.val i w := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  let K : Metric.sphere (0 : Point) 1 → ℝ :=
    fun z => (1 - ‖w‖ ^ 2) / (dist w (z : Point)) ^ 3
  have hK_nonneg : ∀ z : Metric.sphere (0 : Point) 1, 0 ≤ K z := by
    intro z
    have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact div_nonneg h1 (pow_nonneg dist_nonneg 3)
  have hK_int : Integrable K sphereProb := by
    have hcont : Continuous K := by
      have hden : ∀ z : Metric.sphere (0 : Point) 1, (dist w (z : Point)) ^ 3 ≠ 0 := by
        intro z
        have hz : ‖(z : Point)‖ = 1 := by simp
        have hpos : 0 < dist w (z : Point) := by
          rw [dist_pos]
          intro heq
          rw [heq, hz] at hw
          linarith
        positivity
      exact continuous_const.div ((continuous_const.dist continuous_subtypeVal).pow 3) hden
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hprod_eq : (fun z : Metric.sphere (0 : Point) 1 => K z * delPot x.val i (z : Point)) =
      fun z => ∑ j ∈ Finset.univ.erase i, K z * (dist (z : Point) (x.val j))⁻¹ := by
    ext z; simp only [delPot, Finset.mul_sum]
  have hprod_int : Integrable (fun z : Metric.sphere (0 : Point) 1 =>
      K z * delPot x.val i (z : Point)) sphereProb := by
    rw [hprod_eq]
    exact integrable_sum_finset _ _ fun j _ =>
      hP.poisson_prod_integrable (x.val j) (x.property.1.2 j) w hw
  have hle : ∫ z, K z * delPot x.val i (x.val i) ∂sphereProb ≤
      ∫ z, K z * delPot x.val i (z : Point) ∂sphereProb := by
    refine integral_mono_ae (hK_int.mul_const _) hprod_int ?_
    filter_upwards [delPot_min_ae hP x i] with z hz
    exact mul_le_mul_of_nonneg_left hz (hK_nonneg z)
  have hlhs : ∫ z, K z * delPot x.val i (x.val i) ∂sphereProb = delPot x.val i (x.val i) := by
    rw [integral_mul_const, hP.poisson_kernel_integral w hw, one_mul]
  have hrhs : ∫ z, K z * delPot x.val i (z : Point) ∂sphereProb = delPot x.val i w := by
    rw [hprod_eq, integral_sum_finset _ _ fun j _ =>
      hP.poisson_prod_integrable (x.val j) (x.property.1.2 j) w hw]
    unfold delPot
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hP.poisson_single_pole (x.val j) (x.property.1.2 j) w hw).symm
  linarith

/-! ### Nearest-pair separation (`c_sep = 1/3` for `N ≥ 4`) -/

lemma separation_explicit (hP : PoissonBallInput) {N : ℕ} (hN : 4 ≤ N) (x : Ground N)
    {i j : Fin N} (hij : i ≠ j) :
    (1 / 3 : ℝ) * h N ≤ dist (x.val i) (x.val j) := by
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have hh_half : h N ≤ 1 / 2 := h_le_half hN
  let w : Point := (1 - h N) • x.val i
  have hw_norm : ‖w‖ = 1 - h N := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), x.property.1.2 i, mul_one]
  have hw_lt : ‖w‖ < 1 := by linarith
  have hmin := delPot_poisson_ge hP x i hw_lt
  have h1mh_pos : 0 < 1 - h N := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - h N) := Real.sqrt_pos.mpr h1mh_pos
  have h_inv_sqrt : (Real.sqrt (1 - h N))⁻¹ ≤ 1 + 2 * h N := by
    rw [inv_le_comm₀ hsq_pos (by positivity)]
    have h1 : 1 ≤ (1 + 2 * h N) ^ 2 * (1 - h N) := by
      have h3 : 4 * (h N) ^ 2 ≤ 3 := by nlinarith
      nlinarith
    have h2 : ((1 + 2 * h N)⁻¹) ^ 2 ≤ 1 - h N := by
      rw [inv_pow]
      exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
    exact (Real.le_sqrt (by positivity) h1mh_pos.le).mpr h2
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hj_bound : (dist w (x.val j))⁻¹ ≤ (h N)⁻¹ := by
    have hsq := chord_radial_sq (x.property.1.2 i) (x.property.1.2 j) (h N)
    have hdist : h N ≤ dist w (x.val j) := by
      have : (h N) ^ 2 ≤ dist w (x.val j) ^ 2 := by
        change (h N) ^ 2 ≤ dist ((1 - h N) • x.val i) (x.val j) ^ 2
        rw [hsq]
        nlinarith [sq_nonneg (dist (x.val i) (x.val j))]
      nlinarith [dist_nonneg (x := w) (y := x.val j)]
    exact inv_anti₀ hh_pos hdist
  have hk_bound : ∀ k ∈ (Finset.univ.erase i).erase j,
      (dist w (x.val k))⁻¹ ≤ (Real.sqrt (1 - h N))⁻¹ * (dist (x.val i) (x.val k))⁻¹ := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hdist_pos : 0 < dist (x.val i) (x.val k) :=
      dist_pos.mpr fun heq => hki (x.property.1.1 heq.symm)
    have hsq := chord_radial_sq (x.property.1.2 i) (x.property.1.2 k) (h N)
    have hdist : Real.sqrt (1 - h N) * dist (x.val i) (x.val k) ≤ dist w (x.val k) := by
      have : (Real.sqrt (1 - h N) * dist (x.val i) (x.val k)) ^ 2 ≤ dist w (x.val k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mh_pos.le]
        change (1 - h N) * dist (x.val i) (x.val k) ^ 2 ≤ dist ((1 - h N) • x.val i) (x.val k) ^ 2
        rw [hsq]
        nlinarith [sq_nonneg (h N)]
      nlinarith [dist_nonneg (x := w) (y := x.val k), mul_nonneg hsq_pos.le hdist_pos.le]
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hsq_pos hdist_pos) hdist
  have hsplit_w : delPot x.val i w =
      (dist w (x.val j))⁻¹ + ∑ k ∈ (Finset.univ.erase i).erase j, (dist w (x.val k))⁻¹ := by
    unfold delPot
    rw [← Finset.add_sum_erase _ _ hj_mem]
  have hsplit_xi : delPot x.val i (x.val i) =
      (dist (x.val i) (x.val j))⁻¹ +
        ∑ k ∈ (Finset.univ.erase i).erase j, (dist (x.val i) (x.val k))⁻¹ := by
    unfold delPot
    rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest_le : ∑ k ∈ (Finset.univ.erase i).erase j, (dist w (x.val k))⁻¹ ≤
      (Real.sqrt (1 - h N))⁻¹ * (delPot x.val i (x.val i) - (dist (x.val i) (x.val j))⁻¹) := by
    calc ∑ k ∈ (Finset.univ.erase i).erase j, (dist w (x.val k))⁻¹
        ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
            (Real.sqrt (1 - h N))⁻¹ * (dist (x.val i) (x.val k))⁻¹ :=
          Finset.sum_le_sum hk_bound
      _ = (Real.sqrt (1 - h N))⁻¹ *
            ∑ k ∈ (Finset.univ.erase i).erase j, (dist (x.val i) (x.val k))⁻¹ := by
          rw [Finset.mul_sum]
      _ = (Real.sqrt (1 - h N))⁻¹ * (delPot x.val i (x.val i) - (dist (x.val i) (x.val j))⁻¹) :=
          congrArg ((Real.sqrt (1 - h N))⁻¹ * ·) (by linarith [hsplit_xi])
  have hdel_le : delPot x.val i (x.val i) ≤ (N : ℝ) := by
    linarith [delPot_le_sub_one hP (by omega : 1 ≤ N) x i]
  have hdel_nn : 0 ≤ delPot x.val i (x.val i) :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg
  have hsq_le1 : Real.sqrt (1 - h N) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hinv_ge1 : 1 ≤ (Real.sqrt (1 - h N))⁻¹ :=
    (one_le_inv₀ hsq_pos).mpr hsq_le1
  have hd_pos : 0 < dist (x.val i) (x.val j) :=
    dist_pos.mpr fun heq => hij (x.property.1.1 heq)
  have hkey : (Real.sqrt (1 - h N))⁻¹ * (dist (x.val i) (x.val j))⁻¹ ≤
      (h N)⁻¹ + ((Real.sqrt (1 - h N))⁻¹ - 1) * delPot x.val i (x.val i) := by
    linarith [hmin, hsplit_w, hj_bound, hrest_le]
  have hprod_le : ((Real.sqrt (1 - h N))⁻¹ - 1) * delPot x.val i (x.val i) ≤
      2 * h N * (N : ℝ) := by
    calc ((Real.sqrt (1 - h N))⁻¹ - 1) * delPot x.val i (x.val i)
        ≤ (2 * h N) * (N : ℝ) :=
          mul_le_mul (by linarith) hdel_le hdel_nn (by positivity)
      _ = 2 * h N * (N : ℝ) := by ring
  have hinv_le : (dist (x.val i) (x.val j))⁻¹ ≤ 3 * (h N)⁻¹ := by
    have h1 : (dist (x.val i) (x.val j))⁻¹ ≤
        (Real.sqrt (1 - h N))⁻¹ * (dist (x.val i) (x.val j))⁻¹ := by
      nlinarith [inv_pos.mpr hd_pos]
    have h2 : h N * (N : ℝ) = (h N)⁻¹ := h_mul_nat hN_pos
    linarith
  have h3 : ((1 / 3 : ℝ) * h N)⁻¹ = 3 * (h N)⁻¹ := by
    field_simp [hh_pos.ne']
  rw [← h3] at hinv_le
  exact (inv_le_inv₀ hd_pos (by positivity)).mp hinv_le

/-- Separation bound: distinct points of a global Coulomb minimizer satisfy `|x_i - x_j| ≥ c h`. -/
theorem separation_bound (hP : PoissonBallInput) :
    ∃ c_sep : ℝ, 0 < c_sep ∧ ∀ᶠ N in atTop, ∀ (x : Ground N) (i j : Fin N),
      i ≠ j → c_sep * h N ≤ dist (x.val i) (x.val j) :=
  ⟨1 / 3, by norm_num, eventually_atTop.mpr ⟨4, fun _ hN x _ _ hij =>
    separation_explicit hP hN x hij⟩⟩

/-! ### Cap count bound (`C_cap = 49` for `N ≥ 4`) -/

lemma cap_count_explicit (hP : PoissonBallInput) {N : ℕ} (hN : 4 ≤ N) (x : Ground N)
    {y : Point} (hy : ‖y‖ = 1) {r : ℝ} (hr : h N ≤ r) :
    ((Finset.univ.filter fun i => dist (x.val i) y ≤ r).card : ℝ) ≤
      49 * (r / h N) ^ 2 := by
  have : IsProbabilityMeasure sphereProb := isProbabilityMeasure_sphereProb
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have hr_pos : 0 < r := hh_pos.trans_le hr
  have hh_half : h N ≤ 1 / 2 := h_le_half hN
  let S := Finset.univ.filter fun i => dist (x.val i) y ≤ r
  let B : Fin N → Set (Metric.sphere (0 : Point) 1) :=
    fun i => {z | dist (z : Point) (x.val i) < h N / 6}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i =>
    (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).measurableSet
  have hB_disj : (S : Set (Fin N)).PairwiseDisjoint B := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    change dist (z : Point) (x.val i) < h N / 6 at hzi
    change dist (z : Point) (x.val j) < h N / 6 at hzj
    have hsep := separation_explicit hP hN x hij
    have htri := dist_triangle (x.val i) (z : Point) (x.val j)
    rw [dist_comm (x.val i) (z : Point)] at htri
    linarith [hzi, hzj, hsep, htri]
  have hB_val : ∀ i, sphereProb.real (B i) = (h N / 6) ^ 2 / 4 := fun i =>
    hP.cap_measure (x.val i) (x.property.1.2 i) (h N / 6) (by positivity) (by linarith)
  have hunion_eq : sphereProb.real (⋃ i ∈ S, B i) = (S.card : ℝ) * ((h N / 6) ^ 2 / 4) := by
    rw [measureReal_biUnion_finset hB_disj (fun i _ => hB_meas i)]
    simp only [hB_val, Finset.sum_const, nsmul_eq_mul]
  have hunion_le : sphereProb.real (⋃ i ∈ S, B i) ≤ (r + h N / 6) ^ 2 / 4 := by
    by_cases hbig : r + h N / 6 ≤ 2
    · rw [← hP.cap_measure y hy (r + h N / 6) (by positivity) hbig]
      refine measureReal_mono ?_
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨i, hi, hzi⟩ := hz
      change dist (z : Point) (x.val i) < h N / 6 at hzi
      have hiy : dist (x.val i) y ≤ r := (Finset.mem_filter.mp hi).2
      have htri := dist_triangle (z : Point) (x.val i) y
      exact htri.trans_lt (by linarith [hzi, hiy])
    · push Not at hbig
      have h1 : sphereProb.real (⋃ i ∈ S, B i) ≤ 1 := by
        calc sphereProb.real (⋃ i ∈ S, B i) ≤ sphereProb.real Set.univ :=
              measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      nlinarith
  have hle2 : (S.card : ℝ) * ((h N) ^ 2 / 144) ≤ 49 * r ^ 2 / 144 := by
    have h1 : (h N / 6) ^ 2 / 4 = (h N) ^ 2 / 144 := by ring
    have h2 : (r + h N / 6) ^ 2 / 4 ≤ 49 * r ^ 2 / 144 := by nlinarith
    linarith [hunion_eq, hunion_le, h1, h2]
  have hden : 0 < (h N) ^ 2 / 144 := by positivity
  rw [div_pow]
  have h3 : (S.card : ℝ) * ((h N) ^ 2 / 144) ≤ (49 * (r ^ 2 / (h N) ^ 2)) * ((h N) ^ 2 / 144) := by
    have h4 : (49 * (r ^ 2 / (h N) ^ 2)) * ((h N) ^ 2 / 144) = 49 * r ^ 2 / 144 := by
      field_simp [hh_pos.ne']
    linarith
  exact le_of_mul_le_mul_right h3 hden

/-- Cap count bound: any radius-`r` cap (`r ≥ h`) contains at most `C (r/h)²` points. -/
theorem cap_count_bound (hP : PoissonBallInput) :
    ∃ C_cap : ℝ, 0 < C_cap ∧ ∀ᶠ N in atTop, ∀ (x : Ground N) (y : Point), ‖y‖ = 1 →
      ∀ r : ℝ, h N ≤ r →
        ((Finset.univ.filter fun i => dist (x.val i) y ≤ r).card : ℝ) ≤
          C_cap * (r / h N) ^ 2 :=
  ⟨49, by norm_num, eventually_atTop.mpr ⟨4, fun _ hN x _ hy _ hr =>
    cap_count_explicit hP hN x hy hr⟩⟩

/-- Dyadic inverse-cube sum bound: if all sites in `A` lie at distance `≥ ρ ≥ h N` from `y ∈ S²`,
then `∑_{i ∈ A} |y - x_i|⁻³ ≤ 392 N / ρ`. -/
lemma dyadic_inv_cube_sum (hP : PoissonBallInput) {N : ℕ} (hN : 4 ≤ N) (x : Ground N)
    {y : Point} (hy : ‖y‖ = 1) {ρ : ℝ} (hρ : h N ≤ ρ)
    (A : Finset (Fin N)) (hA : ∀ i ∈ A, ρ ≤ dist y (x.val i)) :
    ∑ i ∈ A, (dist y (x.val i))⁻¹ ^ 3 ≤ 392 * (N : ℝ) / ρ := by
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < h N := h_pos hN_pos
  have hρ_pos : 0 < ρ := hh_pos.trans_le hρ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 < (2 : ℝ) ^ K * ρ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ρ)
    refine ⟨K, ?_⟩
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have h1 : 2 / ρ < (2 : ℝ) ^ K := hK.trans h2K
    exact (div_lt_iff₀ hρ_pos).mp h1
  let shell (k : ℕ) : Finset (Fin N) :=
    A.filter fun i => (2 : ℝ) ^ k * ρ ≤ dist y (x.val i) ∧ dist y (x.val i) < (2 : ℝ) ^ (k + 1) * ρ
  have hcover : ∀ i ∈ A, ∃ k ∈ Finset.range K, i ∈ shell k := by
    intro i hi
    have hd_lo : ρ ≤ dist y (x.val i) := hA i hi
    have hd_hi : dist y (x.val i) < (2 : ℝ) ^ K * ρ := by
      have h2 : dist y (x.val i) ≤ 2 := by
        calc dist y (x.val i) ≤ ‖y‖ + ‖x.val i‖ := dist_le_norm_add_norm _ _
          _ = 2 := by rw [hy, x.property.1.2 i]; norm_num
      exact h2.trans_lt hK
    have hex : ∃ k : ℕ, dist y (x.val i) < (2 : ℝ) ^ (k + 1) * ρ := ⟨K, hd_hi.trans_le (by
      have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
      exact mul_le_mul_of_nonneg_right this hρ_pos.le)⟩
    let k := Nat.find hex
    have hk_lt : dist y (x.val i) < (2 : ℝ) ^ (k + 1) * ρ := Nat.find_spec hex
    have hk_ge : (2 : ℝ) ^ k * ρ ≤ dist y (x.val i) := by
      cases hk : k with
      | zero => simpa using hd_lo
      | succ m =>
        have hnot := Nat.find_min hex (show m < k by omega)
        push Not at hnot
        exact hnot
    have hk_range : k < K := by
      by_contra! hge
      have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hge
      have : (2 : ℝ) ^ K * ρ ≤ dist y (x.val i) :=
        (mul_le_mul_of_nonneg_right hpow hρ_pos.le).trans hk_ge
      linarith
    exact ⟨k, Finset.mem_range.mpr hk_range, Finset.mem_filter.mpr ⟨hi, hk_ge, hk_lt⟩⟩
  have hsub : A ⊆ (Finset.range K).biUnion shell := fun i hi => by
    obtain ⟨k, hk, hmem⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨k, hk, hmem⟩
  have hsum_le : ∑ i ∈ A, (dist y (x.val i))⁻¹ ^ 3 ≤
      ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3 := by
    have hbiUnion : ∀ (s : Finset ℕ),
        ∑ i ∈ s.biUnion shell, (dist y (x.val i))⁻¹ ^ 3 ≤
          ∑ k ∈ s, ∑ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hun : ∑ i ∈ shell a ∪ s.biUnion shell, (dist y (x.val i))⁻¹ ^ 3 ≤
            (∑ i ∈ shell a, (dist y (x.val i))⁻¹ ^ 3) +
              ∑ i ∈ s.biUnion shell, (dist y (x.val i))⁻¹ ^ 3 := by
          have h1 := Finset.sum_union_inter (s₁ := shell a) (s₂ := s.biUnion shell)
            (f := fun i => (dist y (x.val i))⁻¹ ^ 3)
          have h2 : 0 ≤ ∑ i ∈ shell a ∩ s.biUnion shell, (dist y (x.val i))⁻¹ ^ 3 :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        linarith
    calc ∑ i ∈ A, (dist y (x.val i))⁻¹ ^ 3
        ≤ ∑ i ∈ (Finset.range K).biUnion shell, (dist y (x.val i))⁻¹ ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3 := hbiUnion _
  have hshell_bound : ∀ k : ℕ,
      ∑ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3 ≤
        196 * ((N : ℝ) / ρ) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hrk : h N ≤ (2 : ℝ) ^ (k + 1) * ρ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hcard : (shell k).card ≤ (Finset.univ.filter fun i =>
        dist (x.val i) y ≤ (2 : ℝ) ^ (k + 1) * ρ).card := by
      apply Finset.card_le_card
      intro i hi
      simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [dist_comm]
      exact hi.2.2.le
    have hcard_r : ((shell k).card : ℝ) ≤ 49 * ((2 : ℝ) ^ (k + 1) * ρ / h N) ^ 2 :=
      (Nat.cast_le.mpr hcard).trans (cap_count_explicit hP hN x hy hrk)
    have hterm : ∀ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3 ≤ ((2 : ℝ) ^ k * ρ)⁻¹ ^ 3 := by
      intro i hi
      have hge := (Finset.mem_filter.mp hi).2.1
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 3
    calc ∑ i ∈ shell k, (dist y (x.val i))⁻¹ ^ 3
        ≤ ∑ _i ∈ shell k, ((2 : ℝ) ^ k * ρ)⁻¹ ^ 3 := Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * ((2 : ℝ) ^ k * ρ)⁻¹ ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (49 * ((2 : ℝ) ^ (k + 1) * ρ / h N) ^ 2) * ((2 : ℝ) ^ k * ρ)⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 196 * ((N : ℝ) / ρ) * ((1 / 2 : ℝ) ^ k) := by
          have hsq := h_sq_mul hN_pos
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hh' : h N ≠ 0 := hh_pos.ne'
          have hρ' : ρ ≠ 0 := hρ_pos.ne'
          have hNp : (N : ℝ) ≠ 0 := by positivity
          have hinv_sq : (h N) ^ 2 = (N : ℝ)⁻¹ := by
            field_simp [hNp] at hsq ⊢
            linarith
          have hpow1 : ((2 : ℝ) ^ (k + 1) * ρ / h N) ^ 2 =
              4 * ((2 : ℝ) ^ k) ^ 2 * ρ ^ 2 * (N : ℝ) := by
            rw [div_pow, mul_pow, pow_succ, hinv_sq]
            field_simp [hNp]
            ring
          have hpow2 : ((2 : ℝ) ^ k * ρ)⁻¹ ^ 3 = (((2 : ℝ) ^ k) ^ 3 * ρ ^ 3)⁻¹ := by
            rw [inv_pow, mul_pow]
          rw [hpow1, hpow2, one_div, inv_pow]
          field_simp [h2k, hρ', hNp]
          ring
  have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    linarith
  calc ∑ i ∈ A, (dist y (x.val i))⁻¹ ^ 3
      ≤ ∑ k ∈ Finset.range K, 196 * ((N : ℝ) / ρ) * ((1 / 2 : ℝ) ^ k) :=
        hsum_le.trans (Finset.sum_le_sum fun k _ => hshell_bound k)
    _ = 196 * ((N : ℝ) / ρ) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ 196 * ((N : ℝ) / ρ) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 392 * (N : ℝ) / ρ := by ring

end ThomsonDefects.Sec1Mesh
