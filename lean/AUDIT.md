# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThomsonDefects.Paper.local_defect_counts` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec1Covering.covering_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec1Covering.hull_geometry_bounds` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec1Mesh.cap_count_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec1Mesh.dyadic_inv_cube_sum` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec1Mesh.separation_bound` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec2Degree.bad_vertex_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec2Degree.good_vertex_geometry` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec2Degree.oxford_strain_budget` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec2Degree.upper_defect_counts` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec2Metric.equilateral_metric_L2_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec3Conformal.conformal_comparison` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec3Conformal.stereo_log_laplacian` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Sec4TwoSign.lower_defect_counts_of_conformal` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Witnesses.octaConfig_feasible` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Witnesses.octa_edge_02` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThomsonDefects.Witnesses.octa_pos_face` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
