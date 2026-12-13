/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import CyclesMod3.Foundations
public import CyclesMod3.WalkCycleAlgebra
public import CyclesMod3.Diwan2kMinus1
public import CyclesMod3.EvenParityK4
public import CyclesMod3.ConnectedDeficitK3
public import CyclesMod3.ExtremalAndBarriers
public import CyclesMod3.PendantTailK3
public import CyclesMod3.CoreClosureK3
public import CyclesMod3.StalledC2LargeK3
public import CyclesMod3.CycleMod3MinDeg4

public import Solution

/-! # Axiom Footprint and Non-Vacuity Audit Harness (`S1Graphs.Audit`) -/

#print axioms S1Graphs.exists_cycle_weight_dvd_three
#print axioms S1Graphs.exists_cycle_weight_dvd_le_three
#print axioms S1Graphs.exists_zero_edge_cycle_of_two_torsion
#print axioms S1Graphs.exists_cycle_weight_dvd_four_of_even_vertex_weights
#print axioms S1Graphs.exists_cycle_weight_dvd_of_two_mul_sub_one
#print axioms S1Graphs.exists_arbitrarily_large_sharpness
#print axioms S1Graphs.k5MinusEdge_sharpness
#print axioms S1Graphs.exists_cycle_weight_dvd_three_of_fin5_edges_ge_ten
#print axioms S1Graphs.diwanBarrierGraph_clique_removal_barrier

#print axioms Arxiv2407_01198.exists_cycle_weight_dvd_three
#print axioms Arxiv2407_01198.exists_cycle_weight_dvd_le_three
#print axioms Arxiv2407_01198.exists_zero_edge_cycle_of_two_torsion
#print axioms Arxiv2407_01198.exists_cycle_weight_dvd_four_of_even_vertex_weights
#print axioms Arxiv2407_01198.exists_cycle_weight_dvd_of_two_mul_sub_one
#print axioms Arxiv2407_01198.exists_arbitrarily_large_sharpness
