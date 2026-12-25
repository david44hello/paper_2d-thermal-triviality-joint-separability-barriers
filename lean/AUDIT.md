# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThermalTriviality.barrier_B3_cmi` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.barrier_B3_formula` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.barrier_B3_swap` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.cor_9_7` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.eq_2_4_lower` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_1_a` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_1_bc` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_4` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_4_mono` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_B_2` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_fails` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_scalar` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_b` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_11_a` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_11_b` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_i` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_ii` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_iii` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_a` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_b` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_c` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_c_cor_9_7_remark` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_14` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_8` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_9` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_full` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_iii_ball` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_unconditional` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_9_3_ratio_dist` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_B_3_i` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_B_3_ii` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_9_6_prefixP` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_9_6_strongPrefixP` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
