/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Card

/-!
# Four Affine Diameters at a Minkowski Center and Five Near It

Statement-first pure-kernel Lean 4 specification exposing all six claims: existence of a
Minkowski center, Theorem A (`N(p) ≥ 4` at every Minkowski center for `d ≥ 3`), Grünbaum's
interior-point conjecture for `d = 3`, Theorem B in both its local neighborhood form and its
global form (`N(q) ≥ 5` for `d ≥ 3`), and Grünbaum's interior-point conjecture for `d = 4`.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

/-- The ambient space `ℝ^d` with its Euclidean structure. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The chord `[a, b]` of `K` is an affine diameter: `a` maximizes and `b` minimizes some
continuous linear functional `f` over `K`, with `f b < f a` (distinct parallel planes). -/
def IsAffineDiameter {d : ℕ} (K : Set (E d)) (a b : E d) : Prop :=
  a ∈ K ∧ b ∈ K ∧
    ∃ f : E d →L[ℝ] ℝ, f b < f a ∧ ∀ x ∈ K, f b ≤ f x ∧ f x ≤ f a

/-- The affine diameters of `K`, as segments. -/
def affineDiameters {d : ℕ} (K : Set (E d)) : Set (Set (E d)) :=
  {S | ∃ a b, IsAffineDiameter K a b ∧ S = segment ℝ a b}

/-- `r ≥ 1` is an achievable Minkowski asymmetry ratio of `K` about `p ∈ K`:
`K - p ⊆ -r (K - p)`. -/
def IsMinkowskiRatio {d : ℕ} (K : Set (E d)) (p : E d) (r : ℝ) : Prop :=
  p ∈ K ∧ 1 ≤ r ∧ ∀ x ∈ K, ∃ y ∈ K, x - p = (-r) • (y - p)

/-- A Minkowski center of `K`: a point `p ∈ K` attaining the least `r ≥ 1` with
`K - p ⊆ -r (K - p)`, minimized jointly over `p` and `r`. -/
def IsMinkowskiCenter {d : ℕ} (K : Set (E d)) (p : E d) : Prop :=
  ∃ r : ℝ, IsMinkowskiRatio K p r ∧ ∀ q s, IsMinkowskiRatio K q s → r ≤ s

/-- Interior-point form in dimension `d`: some interior point of every convex body lies on
at least `d + 1` distinct affine diameters. -/
def Conjecture (d : ℕ) : Prop :=
  ∀ K : Set (E d), IsConvexBody K →
    ∃ p ∈ interior K, ((d + 1 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | p ∈ S}.encard

/-- Dimension `d = 3`: some interior point on at least four affine diameters. -/
def GrunbaumConjecture3 : Prop := Conjecture 3

/-- Dimension `d = 4`: some interior point on at least five affine diameters. -/
def GrunbaumConjecture4 : Prop := Conjecture 4

/-- C1: Every convex body in `ℝ^d` has a Minkowski center. -/
theorem exists_minkowskiCenter {d : ℕ} (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ p : E d, IsMinkowskiCenter K p := by sorry

/-- C2 (Theorem A): For `d ≥ 3`, every Minkowski center `p` of a convex body `K ⊆ ℝ^d` lies in
`interior K` and on at least `4` distinct affine diameters. -/
theorem theoremA (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp : IsMinkowskiCenter K p) :
    p ∈ interior K ∧ ((4 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | p ∈ S}.encard := by sorry

/-- C3: Grünbaum's interior-point affine diameters conjecture holds for `d = 3`. -/
theorem grunbaumConjecture3 : GrunbaumConjecture3 := by sorry

/-- C4 (Theorem B, local): For `d ≥ 3`, every open neighborhood of any Minkowski center of a
convex body `K ⊆ ℝ^d` contains an interior point on at least `5` distinct affine diameters. -/
theorem theoremB_local (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp : IsMinkowskiCenter K p)
    (U : Set (E d)) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U ∩ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard := by sorry

/-- C5 (Theorem B): For `d ≥ 3`, every convex body `K ⊆ ℝ^d` has an interior point on at least
`5` distinct affine diameters. -/
theorem theoremB (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ q ∈ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard := by sorry

/-- C6: Grünbaum's interior-point affine diameters conjecture holds for `d = 4`. -/
theorem grunbaumConjecture4 : GrunbaumConjecture4 := by sorry

end GrunbaumAffineDiametersConjecture
