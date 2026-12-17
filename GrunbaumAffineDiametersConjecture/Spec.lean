/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Card

/-!
# Frozen statements: Grunbaum's affine diameters conjecture (interior-point form)

Statement-first Spec; nothing here is proved. Self-contained (Mathlib imports only).

* `IsConvexBody K`: `K ⊆ ℝ^d` is compact, convex, with nonempty interior.
* `IsAffineDiameter K a b`: `a, b ∈ K` and some continuous linear `f` has `f b < f a` and
  `f b ≤ f x ≤ f a` on `K`, i.e. `a` and `b` lie in two distinct parallel supporting
  hyperplanes `{f = f a}` and `{f = f b}` of `K` (so `a ≠ b` and `f ≠ 0`).
* `affineDiameters K`: the affine diameters of `K` as segments (sets), so `[a, b] = [b, a]`
  counts once.
* `IsMinkowskiRatio K p r`: `p ∈ K`, `1 ≤ r`, and `K - p ⊆ -r (K - p)`.
* `IsMinkowskiCenter K p`: `p` attains the minimum Minkowski ratio `r` jointly over `(p, r)`.
* `Conjecture d`: every convex body in `ℝ^d` has an interior point on at least `d + 1`
  distinct affine diameters (`encard`, so infinitely many counts as `⊤ ≥ d + 1`).
* `GrunbaumConjecture` (all `d ≥ 2`), `GrunbaumConjecture3` (`d = 3`, four diameters),
  `GrunbaumConjecture4` (`d = 4`, five diameters), `GrunbaumConjecture2` (planar, three
  diameters).

No formal-conjectures match found (searched 2026-12-14): in google-deepmind/formal-conjectures,
code search for "affine diameter" returns nothing, the "Grunbaum" hits inspected are Erdos
problems on other topics, and no file path at tree d7374a80e898 names this conjecture.

Attribution: Generated and checked by AI systems.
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

/-- Grunbaum's affine diameters conjecture, all dimensions `d ≥ 2`. -/
def GrunbaumConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → Conjecture d

/-- Dimension `d = 3`: some interior point on at least four affine diameters. -/
def GrunbaumConjecture3 : Prop :=
  Conjecture 3

/-- Dimension `d = 4`: some interior point on at least five affine diameters. -/
def GrunbaumConjecture4 : Prop :=
  Conjecture 4

/-- Planar case: `d = 2`, some interior point on at least three affine diameters. -/
def GrunbaumConjecture2 : Prop :=
  Conjecture 2

end GrunbaumAffineDiametersConjecture
