import TriangleConfluence

/-! Axiom audit. `lake build` prints the axioms each main result depends on.
    Expected: `ARS.newman` and `SwapConfluence.swap_dynamics_not_confluent` use no axioms;
    the other results use only `propext` and `Quot.sound`. -/

#print axioms ARS.newman
#print axioms SwapConfluence.swap_dynamics_not_confluent
#print axioms SwapConfluence.terminating_Step
#print axioms SwapConfluence.swap_step_not_locallyConfluent
#print axioms TriangleConfluence.locallyConfluent_of_noObstruction
#print axioms TriangleConfluence.terminating_Step
#print axioms TriangleConfluence.confluent_of_noObstruction
#print axioms TriangleConfluence.unique_outcome
#print axioms TriangleConfluence.not_confluent_of_obstruction
#print axioms TriangleConfluence.confluent_iff_noObstruction_three
#print axioms TriangleConfluence.section42_not_confluent
