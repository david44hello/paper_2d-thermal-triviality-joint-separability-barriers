# Kernel axiom audit

Lean reported dependencies for 40 distinct declarations in 40 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThermalTriviality.barrier_B3_cmi` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.barrier_B3_formula` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.barrier_B3_swap` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.cor_9_7` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.eq_2_4_lower` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_8_2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_8_3` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_1_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_1_bc` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_9_4_mono` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_B_2` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_fails` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_scalar` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_b` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_11_a` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_11_b` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_i` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_ii` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_iii` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_a` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_b` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_c` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_c_cor_9_7_remark` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_14` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_8` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_9` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_full` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_iii_ball` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_unconditional` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_9_3_ratio_dist` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_B_3_i` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_B_3_ii` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_9_6_prefixP` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_9_6_strongPrefixP` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_D_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_D_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.thm_D_3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
