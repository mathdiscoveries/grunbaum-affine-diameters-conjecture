/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Spec
import GrunbaumAffineDiametersConjecture.ConvexGeom
import GrunbaumAffineDiametersConjecture.TheoremA
import GrunbaumAffineDiametersConjecture.BundleParity

/-!
# Grunbaum's affine diameters conjecture (`GrunbaumAffineDiametersConjecture.Basic`)

Public pure-kernel theorems for `grunbaum-affine-diameters-conjecture`, matching
`Challenge.lean` verbatim while keeping internal proof modules (`ConvexGeom`, `TheoremA`,
`Persistence`, `Mod2Chains`, `Mod2Excision`, `BundleParity`) privately imported.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

/-- C1: Every convex body in `ℝ^d` has a Minkowski center. -/
theorem exists_minkowskiCenter {d : ℕ} (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ p : E d, IsMinkowskiCenter K p :=
  exists_minkowskiCenter_impl K hK

/-- C2 (Theorem A): For `d ≥ 3`, every Minkowski center `p` of a convex body `K ⊆ ℝ^d` lies in
`interior K` and on at least `4` distinct affine diameters. -/
theorem theoremA (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp : IsMinkowskiCenter K p) :
    p ∈ interior K ∧ ((4 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | p ∈ S}.encard :=
  theoremA_impl d hd K hK p hp

/-- C3: Grünbaum's interior-point affine diameters conjecture holds for `d = 3`. -/
theorem grunbaumConjecture3 : GrunbaumConjecture3 :=
  grunbaumConjecture3_impl

/-- C4 (Theorem B, local): For `d ≥ 3`, every open neighborhood of any Minkowski center of a
convex body `K ⊆ ℝ^d` contains an interior point on at least `5` distinct affine diameters. -/
theorem theoremB_local (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp : IsMinkowskiCenter K p)
    (U : Set (E d)) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U ∩ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard :=
  theoremB_local_impl d hd K hK p hp U hU hpU

/-- C5 (Theorem B): For `d ≥ 3`, every convex body `K ⊆ ℝ^d` has an interior point on at least
`5` distinct affine diameters. -/
theorem theoremB (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ q ∈ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard :=
  theoremB_impl d hd K hK

/-- C6: Grünbaum's interior-point affine diameters conjecture holds for `d = 4`. -/
theorem grunbaumConjecture4 : GrunbaumConjecture4 :=
  grunbaumConjecture4_impl

end GrunbaumAffineDiametersConjecture
