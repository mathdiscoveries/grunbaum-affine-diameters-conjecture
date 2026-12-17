/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Basic
public import GrunbaumAffineDiametersConjecture.Sanity

/-!
# GrunbaumAffineDiametersConjecture Verification Entrypoint

Audits every explicitly queried public theorem exported by `Basic.lean` and `Sanity.lean` via
`#print axioms`, restricting axioms to `{propext, Classical.choice, Quot.sound}`
(no `native_decide`). Compiler-generated auxiliary equations (e.g. `*.eq_1`) and
privately imported helper modules (`ConvexGeom`, `TheoremA`, `Persistence`, `Mod2Chains`,
`Mod2Excision`, `BundleParity`) are not separately queried here.
-/

#print axioms GrunbaumAffineDiametersConjecture.exists_minkowskiCenter
#print axioms GrunbaumAffineDiametersConjecture.theoremA
#print axioms GrunbaumAffineDiametersConjecture.grunbaumConjecture3
#print axioms GrunbaumAffineDiametersConjecture.theoremB_local
#print axioms GrunbaumAffineDiametersConjecture.theoremB
#print axioms GrunbaumAffineDiametersConjecture.grunbaumConjecture4
#print axioms GrunbaumAffineDiametersConjecture.isAffineDiameter_iff_unit_normal
#print axioms GrunbaumAffineDiametersConjecture.isAffineDiameter_comm
#print axioms GrunbaumAffineDiametersConjecture.IsAffineDiameter.ne
#print axioms GrunbaumAffineDiametersConjecture.isConvexBody_closedBall
#print axioms GrunbaumAffineDiametersConjecture.isMinkowskiRatio_closedBall_zero
#print axioms GrunbaumAffineDiametersConjecture.isMinkowskiCenter_closedBall
#print axioms GrunbaumAffineDiametersConjecture.isAffineDiameter_closedBall
#print axioms GrunbaumAffineDiametersConjecture.segment_mem_diametersThrough_zero
#print axioms GrunbaumAffineDiametersConjecture.conjecture2_conclusion_closedBall
#print axioms GrunbaumAffineDiametersConjecture.exists_minkowskiCenter_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.theoremA_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.grunbaumConjecture3_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.theoremB_local_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.theoremB_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.grunbaumConjecture4_nonvacuous
#print axioms GrunbaumAffineDiametersConjecture.not_isConvexBody_empty
#print axioms GrunbaumAffineDiametersConjecture.not_isAffineDiameter_self
#print axioms GrunbaumAffineDiametersConjecture.not_isMinkowskiRatio_lt_one
#print axioms GrunbaumAffineDiametersConjecture.not_isMinkowskiCenter_empty
#print axioms GrunbaumAffineDiametersConjecture.not_mem_affineDiameters_empty
#print axioms GrunbaumAffineDiametersConjecture.conjecture_three_holds
#print axioms GrunbaumAffineDiametersConjecture.not_conjecture_zero
