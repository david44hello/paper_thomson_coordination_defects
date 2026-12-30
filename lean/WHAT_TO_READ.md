# Reading guide for ThomsonDefects
Version 1.00. Proof structure, external inputs, formalization conventions and verification checks.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers follow version 1 of *Thomson's (1904) Problem: Positive and Negative Coordination Defects Each Scale as √N in Every Fixed Patch* (Theorem 1.1; `Sec1*`–`Sec4*` module names and `CLAIM_MAP.tsv` reflect the pre-publication section numbering shifted by one from published Sections 2–5).

## Comment convention

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File layout

| File | Role |
| --- | --- |
| `ThomsonDefects/Defs.lean` | All definitions appearing in the main theorem statement and all typed external input structures (`OxfordInputs`, `PoissonBallInput`, `BeltramiConformalInput`, `DiskFourierInput`, `ClassicalAnalyticInputs`). |
| `RegistryChallenge.lean` | Standalone comparison file containing the exact definitions from `ThomsonDefects/Defs.lean` (importing only Mathlib) and the single compared theorem `ThomsonDefects.Paper.local_defect_counts` with an intentional open body (`:= by sorry`). |
| `RegistrySolution.lean` | Solution entry point importing `ThomsonDefects.Paper.Statements` without importing `RegistryChallenge`. |
| `ThomsonDefects.lean` | Root library umbrella importing all modules of the proof. |
| `ThomsonDefects/Witnesses.lean` | Concrete non-vacuous witnesses: standard orthonormal frame `stdFrame`, positivity and inversion of stereographic projection `stereoMap`/`stereoInv`, vanishing Beltrami coefficient of a conformal metric, and the 6-point regular octahedron `octaConfig` with verified `Feasible`, `IsHullFace`, and `IsHullEdge`. |
| `ThomsonDefects/Proofs/Sec1Mesh.lean` | §1 first part: deleted potential minimality `delPot_min_off_poles`, upper bound `delPot_le_sub_one`, Poisson lower bound `delPot_poisson_ge`, nearest-pair separation `separation_bound` (`≥ (1/3) h`), cap counts `cap_count_bound` (`≤ 49 (r/h)²`), and dyadic inverse-cube sum `dyadic_inv_cube_sum` (`≤ 392 N/ρ`). |
| `ThomsonDefects/Proofs/Sec1Covering.lean` | §1 second part: great-circle geodesic calculus, tangential second derivative bound `geodesic_second_deriv_bound` (`O(h⁻³)`), spherical maximum principle `pot_outside_caps`, singular cap integral `singular_cap_integral_le`, interior Poisson upper bound `poisson_interior_upper`, covering radius `covering_bound` (`≤ C_cov h`), and convex-hull geometry `hull_geometry_bounds` (origin in interior of `conv(x)`, face diameters `≤ 2 C_cov h`, uniform degree bound `D_max`). |
| `ThomsonDefects/Proofs/Sec2Degree.lean` | §2 first part: Oxford strain budget `oxford_strain_budget` (`∑ eᵢ² ≤ C/h`), bounded-overlap bad vertex count `bad_vertex_count` (`O(1/h)`), six-neighbor angular spacing and Voronoi cell containment forcing degree 6 at good vertices `good_vertex_geometry`, and upper defect counts `upper_defect_counts` (`≤ C √N`). |
| `ThomsonDefects/Proofs/Sec2Geom.lean` | §2 geometry helpers: 3D Cramer identity `cramer3D`, circumcircle area formula `circumcircle_area_sq`, radial-projection triangle covering `exists_projected_triangle`, stereographic derivative `hasFDerivAt_stereoMap`, quadratic form of `equilateralMetricOn`, uniform ellipticity `metric_ellipticity_bounds`, and near-identity Gram comparison `metric_near_id_bounds`. |
| `ThomsonDefects/Proofs/Sec2Metric.lean` | §2 second part: `equilateral_metric_L2_bound` establishing radial covering of the stereographic disk `B(0, R)`, positivity of `det H`, uniform ellipticity `‖μ‖ ≤ k_ell < 1`, Borel measurability of `meshBeltrami` and `log √(det H) − 2 log q`, and L² bounds `≤ C_met h` for both. |
| `ThomsonDefects/Proofs/Sec3Conformal.lean` | §3 conformal comparison: exact identity `stereo_log_laplacian` (`−Δ(log q) = q²`), 2D integration by parts `laplacian2D_ibp_stereoQ`, dyadic radial kernel bound `lintegral_norm_rpow_ball_le`, 1-Lipschitz bound for `log q`, pure `‖s‖² + ‖t‖² + ‖s‖ᵖ` weighted Jacobian log-squared bound `jac_log_sq_bound`, Beltrami `L²`/`Lᵖ` estimates `beltrami_Lp_bounds`, Cauchy `L^∞` and `L²` displacement bounds `cauchy_unif_and_L2_bounds`, `conformal_factor_L2_bound` (`‖u − log q‖₂² ≤ C h`), and `conformal_comparison`. |
| `ThomsonDefects/Proofs/Sec4TwoSign.lean` | §4 two-sign detection: 2D scaling of Fourier transform `integral_comp_smul_complex`, Laplacian Fourier decay `fourier2D_laplacian_decay`, smooth compactly supported mollified disk indicators `smoothDisk_properties` built from Mathlib's `ContDiffBump` and convolution, `smoothed_area_bounds`, `smoothed_charge_L2_bound` (`O(h/δ)`), intermediate-integer rounding contradiction `annulus_has_both_signs`, `annulus_volume_le` (`O(δ)`), and `lower_defect_counts_of_conformal`. |
| `ThomsonDefects/Paper/Statements.lean` | Assembles `ThomsonDefects.Paper.local_defect_counts` by picking an orthonormal frame centered at a point `p₀ ∈ U ∩ S²`, fitting a stereographic chart disk `B(0, R)` inside `U`, and combining `Sec2Metric.upper_defect_counts` with `Sec4TwoSign.lower_defect_counts_of_conformal`. |
| `PrintAxioms.lean` | Public kernel dependency probe printing `#check` and `#print axioms` for the main theorem, all section milestones, and the octahedron witnesses. |
| `scripts/check.sh`, `scripts/audit.py` | Reproducible verification scripts checking frozen hashes, scanning all Lean files for forbidden constructs, rebuilding the library, running `PrintAxioms.lean`, and checking every declaration in `CLAIM_MAP.tsv`. |

## External inputs (all explicit typed hypotheses; zero custom axioms)

No proof step of this paper is assumed. Every outside input is passed explicitly as a field of `OxfordInputs T` or `ClassicalAnalyticInputs`:

1. **`OxfordInputs T`** — two theorems from Nicholas Oxford, *thomson-defect-rates*, commit `a1373260b4dbaac912805a72a7b5062bc013f2d4`:
   - `penalty`: `Thomson.Email.Imported.penalty` (`AtomicImportedProof.lean`, lines 140–143), bounding `strainCost n x ≤ D * (1 + h n * remainder T n x)` eventually as `n → ∞`.
   - `minimum_energy`: `Thomson.Email.Verified.minimum_energy` (`ThomsonConclusion.lean`, lines 19–22), giving `c n ≤ remainder T n x ≤ C n` eventually as `n → ∞` with the same `T` (`Triangle.constant`). (Its upstream proof imports the pinned atomic triangular-lattice minimum-energy theorem in Oxford's repository.)
2. **`PoissonBallInput`** — classical 3D spherical surface measure and Poisson kernel on `B³` (Axler–Bourdon–Ramey, *Harmonic Function Theory*, Ch. 1; Evans, *PDE*, §2.2):
   - `cap_measure`: normalized spherical area `r² / 4` of a chord cap of radius `r ∈ [0, 2]`.
   - `inv_dist_integrable`, `inv_dist_integral`: `∫_{S²} |z − p|⁻¹ dσ(z) = 1` for `‖p‖ = 1`.
   - `poisson_kernel_integral`: `∫_{S²} (1 − ‖x‖²) / |x − z|³ dσ(z) = 1` for `‖x‖ < 1`.
   - `poisson_prod_integrable`, `poisson_single_pole`: Poisson representation `|x − p|⁻¹ = ∫_{S²} ((1 − ‖x‖²)/|x − z|³) |z − p|⁻¹ dσ(z)` for `‖p‖ = 1`, `‖x‖ < 1`.
3. **`BeltramiConformalInput`** — classical planar quasiconformal theory (Astala–Iwaniec–Martin, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane*, Ch. 4–5) and Zhang's local equilateral curvature identity (`2612.00494v1`, §6.1, p. 16):
   - `principal_exists`: for every `0 < k < 1` and `R > 0`, existence of `p > 2` and `C_B > 0` with `k C_B < 1` such that every measurable `μ` supported in `B(0, R)` with `‖μ‖_∞ ≤ k` admits a principal Beltrami solution `Φ = id + v` (`PrincipalBeltramiData μ R p C_B`: explicit parameter bounds `0 < R`, `2 < p`, `0 < C_B`, homeomorphism `Φ`, `L² ∩ Lᵖ` functions `t, s` identified as the distributional Wirtinger derivatives `t = ∂̄(Φ − id)` and `s = ∂(Φ − id)` via `dbar_weak` and `dz_weak`, weak Beltrami equation `t = μ + μ s` a.e., `t` supported in `B(0, R)`, Beurling `L²` isometry and `Lᵖ` bound `C_B`, Cauchy integral formula for `Φ(z) − z`, a.e. positivity of Jacobian `J = |1 + s|² − |t|²`, and area change-of-variables formula on `B(0, R)`).
   - `zhang_equilateral_curvature`: for a feasible configuration `x` with `0 ∈ int conv(x)`, hull triangulation `τ`, chart `fr`, and principal Beltrami solution `sol` of `meshBeltrami x τ fr R` on `B(0, R)` (`0 < R < 1`) where the projected triangles cover `B(0, R)` with `det H > 0`, the distributional curvature identity
     `∫ u (-Δψ) = (π/3) ∑_{xᵢ ∈ stereoMap fr '' B(0,R)} (6 − dᵢ) ψ(Φ(stereoInv fr (xᵢ)))`
     holds for every smooth compactly supported `ψ` with `tsupport ψ ⊆ Φ '' B(0, R)`, where `u = (log √(det H ∘ Φ⁻¹) − log(J ∘ Φ⁻¹))/2`. This identity is printed in Zhang §6.1 (page 16) and also argued locally in §3 of the paper via edge unfolding and cone power charts.
4. **`DiskFourierInput`** — classical 2D planar Fourier analysis (Stein–Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV §3):
   - `unit_disk_fourier_decay`: `‖𝓕(1_{B(0,1)})(ξ)‖ ≤ C_J (1 + ‖ξ‖)^{-3/2}` (from the Bessel `J₁` formula).
   - `fourier_conv_eq_mul`: `𝓕(g * φ) = 𝓕(g) · 𝓕(φ)` for `g, φ ∈ L¹(ℂ)`.
   - `plancherel_laplacian_conv`: `∫ (f * (−Δψ))² ≤ M² ∫ f²` whenever `f ∈ L²(ℂ)`, `ψ ∈ C_c^∞(ℂ)`, and `(2π‖ξ‖)² ‖𝓕ψ(ξ)‖ ≤ M`.

## Formalization conventions and notes

- **Coulomb energy convention:** `energy x = ∑ i, ∑ j, (dist (x i) (x j))⁻¹` sums over all ordered pairs `(i, j)`; diagonal terms vanish by Lean's convention `0⁻¹ = 0`, matching Oxford's `Coulomb.lean` verbatim.
- **Radial error convention:** `radialError x i` is `sInf {t : ℝ | 0 ≤ t ∧ (Radial x t i ∨ 1/100000 ≤ t)}`, bounded below by `0` and nonempty because `1/100000` always belongs to the set; `strainCost` caps each term at `1/200000`, matching Oxford's `Cumulative.lean` and `StrainGround.lean`.
- **Smooth disk mollifiers:** In `Sec4TwoSign.lean`, the mollified disk indicators are constructed explicitly using Mathlib's `ContDiffBump` and convolution (`HasCompactSupport.contDiff_convolution_left`), avoiding any axiomatized bump function.
- **Scope precision:** The theorem proves uniform `[c(U)√N, C√N]` counts of both `< 6` and `> 6` degree vertices in every fixed nonempty open patch `U` meeting `S²` (with `C` independent of `U`, and `c(U), N₀(U)` depending on `U`). It does not claim global priority, an exact coefficient, shrinking patches, or the logarithmic energy case.

## Verification checkers

- **Lean 4 kernel (`lake build`, `PrintAxioms.lean`, `scripts/audit.py`):** elaborates and typechecks all modules and confirms that every mapped declaration in `CLAIM_MAP.tsv` depends only on Lean's three standard axioms.
- **`lake comparator` (standard and `--paranoid`):** compares the elaborated theorem type and definitions of `ThomsonDefects.Paper.local_defect_counts` in `RegistryChallenge` against `RegistrySolution`, checking that the proved theorem matches the independent statement and uses only permitted axioms.
- **`nanoda`:** independent external proof-term checker written outside Lean that re-verifies the exported kernel proof terms.
