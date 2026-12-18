# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ThermalTriviality.barrier_B3_formula` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.barrier_B3_swap` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.eq_2_4_lower` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.lem_B_2` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_fails` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_a_scalar` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_10_b` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_i` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_ii` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_12_iii` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_b` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_13_c` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_9_14` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_iii_ball` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.prop_B_1_unconditional` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ThermalTriviality.rem_B_3_i` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
