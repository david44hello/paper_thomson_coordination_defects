<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The single compared theorem covers the paper's main result using explicit external inputs, which are not proved here: Oxford's squared radial strain theorems (`a1373260`), the classical 3D Poisson ball kernel, the Ahlfors–Bers–Beurling principal Beltrami theorem with Zhang's §6.1 equilateral curvature identity, and 2D planar disk Fourier decay and Plancherel. Zero custom axioms are declared, and no proof step of this paper is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | A separate kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thomson_coordination_defects/
<!-- LIVE-LINKS-END -->

# Thomson's (1904) Problem: Positive and Negative Coordination Defects Each Scale as √N in Every Fixed Patch
Version 1.00. Scope, assumptions and reproduction of the formal proofs.

Dave Goel

Copyright (C) Dave Goel 2026–now. All rights reserved.

Theorem numbers as in version 1 of the paper.

In version 1 the headline result is Theorem 1.1; the pre-publication draft numbered Sections 2–5 as Sections 1–4, reflected in module filenames and `CLAIM_MAP.tsv`.

## Results and inputs

A configuration of size N consists of N distinct points on the unit two-sphere S² in ℝ³. Its ordered Coulomb energy is ∑ᵢ ∑ⱼ |xᵢ − xⱼ|⁻¹ (diagonal terms vanish), and a global Coulomb minimizer minimizes this energy among all feasible N-point configurations on S². A hull-face triangulation triangulates every 2-dimensional face of the convex hull of the configuration into non-crossing triangles using arbitrary diagonals while preserving every convex-hull edge. Vertex degrees are combinatorial degrees in the triangulation, and defect vertices are counted directly without multiplicity from charge size.

[The main theorem](ThomsonDefects/Paper/Statements.lean) proves the single headline result of the paper (**Theorem 1.1**, version 1): there exists a patch-independent constant C > 0 such that for every nonempty open set U ⊂ ℝ³ meeting S², there exist c(U) > 0 and N₀(U) such that for every N ≥ N₀(U), every global Coulomb minimizer of size N, and every arbitrary diagonal triangulation of its convex-hull faces, the number of vertices in U of degree below 6 and the number of vertices in U of degree above 6 each lie in [c(U) √N, C √N], uniformly in the minimizer and triangulation.

The formalization declares no custom axioms and uses no external computer checks. All outside mathematical inputs appear as explicit typed hypotheses in [ThomsonDefects/Defs.lean](ThomsonDefects/Defs.lean) and are not proved here:

* [`OxfordInputs T`](ThomsonDefects/Defs.lean): two theorems from Nicholas Oxford's Lean repository [thomson-defect-rates (commit `a1373260`)](https://github.com/nicholasoxford/thomson-defect-rates/tree/a1373260b4dbaac912805a72a7b5062bc013f2d4/lean/proof), namely `Thomson.Email.Imported.penalty` (`AtomicImportedProof.lean`) and `Thomson.Email.Verified.minimum_energy` (`ThomsonConclusion.lean`), sharing the same triangular-lattice constant `T` (`Triangle.constant`). Together they supply the squared radial strain bound ∑ᵢ eᵢ² ≤ C/h proved in [ThomsonDefects/Proofs/Sec2Degree.lean](ThomsonDefects/Proofs/Sec2Degree.lean).
* [`PoissonBallInput`](ThomsonDefects/Defs.lean): classical 3D spherical surface measure and the Poisson integral representation of the inverse-distance potential on the unit ball B³ (Axler–Bourdon–Ramey, *Harmonic Function Theory*, Ch. 1; Evans, *Partial Differential Equations*, §2.2).
* [`BeltramiConformalInput`](ThomsonDefects/Defs.lean): the classical Ahlfors–Bers–Beurling existence and Cauchy–Beurling L²/Lᵖ estimates for the principal Beltrami homeomorphism Φ = id + v (Astala–Iwaniec–Martin, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane*, Ch. 4–5), together with Zhang's local equilateral curvature identity −Δu = (π/3) ∑ᵢ (6 − dᵢ) δ_{Φ(xᵢ)} in conformal coordinates from [Zhang §6.1 (page 16)](https://hexagonmath.org/pdf/2612.00494v1#page=16) (also argued locally in §3 of the paper).
* [`DiskFourierInput`](ThomsonDefects/Defs.lean): classical 2D planar Fourier analysis inputs (Stein–Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV §3): O((1 + |ξ|)⁻³ᐟ²) decay of the unit-disk Fourier transform via the Bessel function J₁, convolution-to-multiplication, and Plancherel's L² multiplier bound for −Δψ.

| Section | Lean module | Summary of proved content |
| --- | --- | --- |
| Abstract and theorem | [Paper/Statements.lean](ThomsonDefects/Paper/Statements.lean) | Main theorem `ThomsonDefects.Paper.local_defect_counts`: two-sided `[c(U)√N, C√N]` counts of both `< 6` and `> 6` degree vertices in every nonempty open patch U meeting S². |
| §1 Mesh bounds | [Proofs/Sec1Mesh.lean](ThomsonDefects/Proofs/Sec1Mesh.lean), [Proofs/Sec1Covering.lean](ThomsonDefects/Proofs/Sec1Covering.lean) | Separation ≥ c h, cap counts ≤ C (r/h)², dyadic inverse-cube sum ≤ C N/ρ, tangential Hessian and spherical maximum principle, covering radius ≤ C h, origin inside hull, bounded face diameters and bounded degrees. |
| §2 Radial errors to metric | [Proofs/Sec2Degree.lean](ThomsonDefects/Proofs/Sec2Degree.lean), [Proofs/Sec2Geom.lean](ThomsonDefects/Proofs/Sec2Geom.lean), [Proofs/Sec2Metric.lean](ThomsonDefects/Proofs/Sec2Metric.lean) | Squared strain budget ∑ eᵢ² ≤ C/h, O(1/h) bad vertices, six-neighbor Voronoi geometry forcing degree 6 at good vertices, upper defect counts ≤ C √N, radial projection covering, uniform ellipticity, and L² bounds ≤ C h for the Beltrami coefficient and log-determinant error of the pullback equilateral metric H. |
| §3 Conformal comparison | [Proofs/Sec3Conformal.lean](ThomsonDefects/Proofs/Sec3Conformal.lean) | Exact identity −Δ(log q) = q², Beltrami L²/Lᵖ estimates, uniform o(1) and L² displacement bounds, weighted Jacobian log-squared bound, ‖u − log q‖₂² ≤ C h, and distributional curvature identity for u − log q. |
| §4 Detecting both signs | [Proofs/Sec4TwoSign.lean](ThomsonDefects/Proofs/Sec4TwoSign.lean) | Smooth mollified disk indicators at r₁ and r₁ + 3δ (δ = K h), Plancherel L² bound O(h/δ), intermediate-integer rounding contradiction for good centers, and annulus double counting yielding ≥ c(U) √N vertices of each sign. |
| Witnesses | [Witnesses.lean](ThomsonDefects/Witnesses.lean) | Concrete non-vacuous witnesses: standard frame, stereographic identities, and the 6-point regular octahedron configuration with verified hull face and hull edge. |

The paper builds on Nicholas Oxford's squared radial strain theorem and audit, Zhang's equilateral conformal comparison (§6.1), and the earlier local hexagonal metric question (Goel, `2612.02883v2`, Question 7.1). The theorem makes no priority claim for the global count, and makes no assertion on the exact coefficient, localization to shrinking caps, or the logarithmic energy case.

The [reading guide](WHAT_TO_READ.md) documents the proof architecture, the exact fields of each external input structure, and the verification checkers. The [claim map](CLAIM_MAP.tsv) and [audit](AUDIT.md) record all mapped declarations and their kernel dependencies.

## Reproduce the checks

Use Lean and Mathlib 4.37.1. Run these commands from this directory.

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

The first command verifies selected file hashes, scans all Lean files for forbidden constructs, builds the library and solution, runs [PrintAxioms.lean](PrintAxioms.lean), and audits every declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The other commands compare the statement in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean), with independent external kernel replay in the last command. The single open proof body in [RegistryChallenge.lean](RegistryChallenge.lean) is intentional and is not imported by the library or by [RegistrySolution.lean](RegistrySolution.lean).
