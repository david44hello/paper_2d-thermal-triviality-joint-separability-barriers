-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ThermalTriviality
public import RegistrySolution

@[expose] public section

#check @HiddenCoherence.hidden_coherence_barrier
#print axioms HiddenCoherence.hidden_coherence_barrier
#check @ThermalTriviality.prop_B_1_unconditional
#print axioms ThermalTriviality.prop_B_1_unconditional
#check @ThermalTriviality.prop_B_1_iii_ball
#print axioms ThermalTriviality.prop_B_1_iii_ball
