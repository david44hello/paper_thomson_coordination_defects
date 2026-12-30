# Thomson's (1904) Problem: Positive and Negative Coordination Defects Each Scale as √N in Every Fixed Patch

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/VVVPF.WPZMF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771743  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771742

## Abstract

Let X = {x₁, …, x_N} minimize the Coulomb energy ∑_{1 ≤ i ≠ j ≤ N} |x_i − x_j|⁻¹ (with Euclidean chord distance |·| in ℝ³) over N distinct points on the unit two-sphere S². For sufficiently large N, triangulate every polygonal face of the convex hull of X by arbitrary non-crossing diagonals. We prove that in every fixed nonempty open subset U ⊂ S², the number of vertices of graph degree strictly below six and the number of vertices of graph degree strictly above six are each between c√N and C√N for all sufficiently large N, where C > 0 is an absolute constant, c > 0 and the threshold depend only on U, and all bounds hold uniformly over all global Coulomb minimizers and all choices of face diagonals.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_thomson_coordination_defects/tree/main/lean (checked with `lake comparator` and `nanoda`). The sole main theorem of version 1 of the paper (Theorem 1.1, `ThomsonDefects.Paper.local_defect_counts`) is proved using only Lean's three standard axioms, with no custom axioms, no computer checks, and no proof step of this paper assumed, given explicit typed external inputs from the literature that are not proved here: Nicholas Oxford's squared radial strain theorems (`a1373260`), the classical 3D Poisson ball kernel, the Ahlfors–Bers–Beurling principal Beltrami theorem with Zhang's §6.1 equilateral curvature identity, and 2D planar disk Fourier decay and Plancherel. See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for details and reproduction instructions.

## Contents

- `paper/thomson_coordination_defects_v1.pdf`: the paper (v1, 10 pages).
- `paper/thomson_coordination_defects_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: license for the Lean 4 files and repository documentation.
- `NOTICE`: third-party dependency notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thomson_coordination_defects/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_thomson_coordination_defects/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:28:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982235** (`2026-12-30 01:46:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thomson_coordination_defects/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_thomson_coordination_defects/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (27 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 01:47:00 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 01:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
