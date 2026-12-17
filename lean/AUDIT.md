# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 15.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinorFull.card_Y` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.filtration_piece_triangulated` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.invariant_weight_zero` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.lemma_5_1_bwb` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.lemma_5_1_cond2_bwb` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_3_1_2_bwb` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_3_1_3_bwb` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_3_1_length` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_3_2_induction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_3_2_pieri` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_4_1_bwb` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_4_2_1_bwb` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_4_2_2_bwb` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_caseA` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_caseB` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_caseC` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_step2_bwb` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_step3_fiber` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_5_2_step3_row0` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_6_1_triangulated` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.prop_7_1_bwb` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.sec1_kp_length` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.sec7_chains` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.thm_1_1_partA` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.thm_1_1_partA_triangulated` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.thm_1_1_partB` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinorFull.thm_1_1_twist_closed` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
