# Audit notes
Version 1.00.

Copyright (C) Dave Goel 2026–now. All rights reserved.

- `CLAIM_MAP.tsv` maps 17 declarations across 15 rows covering the main theorem (`ThomsonDefects.Paper.local_defect_counts`), all section milestones from §§1–4, and the non-vacuous regular-octahedron witnesses.
- `RegistryChallenge.lean` contains exactly one intentional open proof body (`:= by sorry`) for `ThomsonDefects.Paper.local_defect_counts`. Neither `ThomsonDefects` nor `RegistrySolution` imports `RegistryChallenge`.
- All external mathematical inputs are explicit typed hypotheses (`OxfordInputs T` and `ClassicalAnalyticInputs`); zero custom axioms are declared anywhere in the package.
- Run `scripts/check.sh --test` to verify the audit parser and challenge-scan negative controls, and `scripts/check.sh` to run the full build, hash check, source scan, `PrintAxioms.lean`, and mapped-declaration audit.
