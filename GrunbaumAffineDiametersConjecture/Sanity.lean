/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Spec
public import GrunbaumAffineDiametersConjecture.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Sanity tests of the `Spec.lean` definitions

* `IsAffineDiameter` is symmetric (`isAffineDiameter_comm`) and forces `a ≠ b`
  (`IsAffineDiameter.ne`).
* The closed unit ball is a convex body in every dimension (`isConvexBody_closedBall`), has
  `0` as a Minkowski center (`isMinkowskiCenter_closedBall`), and `[v, -v]` is an affine
  diameter of it for every unit vector `v` (`isAffineDiameter_closedBall`); its centre lies
  on that diameter (`segment_mem_diametersThrough_zero`).
* The conclusion of `Conjecture 2` holds for the unit disk with `p = 0`
  (`conjecture2_conclusion_closedBall`), via three distinct diameters along
  `(1, 0)`, `(0, 1)`, `(3/5, 4/5)`.
* Non-vacuousness witnesses for all six main theorem hypotheses (`exists_minkowskiCenter_nonvacuous`,
  `theoremA_nonvacuous`, `grunbaumConjecture3_nonvacuous`, `theoremB_local_nonvacuous`,
  `theoremB_nonvacuous`, `grunbaumConjecture4_nonvacuous`), plus affirmative and negative
  definition checks (`conjecture_three_holds`, `not_isConvexBody_empty`,
  `not_isAffineDiameter_self`, `not_mem_affineDiameters_empty`,
  `not_isMinkowskiRatio_lt_one`, `not_isMinkowskiCenter_empty`, `not_conjecture_zero`).

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem isAffineDiameter_iff_unit_normal {K : Set (E d)} {a b : E d} :
    IsAffineDiameter K a b ↔
      a ∈ K ∧ b ∈ K ∧
        ∃ u : E d, ‖u‖ = 1 ∧ ⟪u, b⟫ < ⟪u, a⟫ ∧
          ∀ x ∈ K, ⟪u, b⟫ ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ ⟪u, a⟫ := by
  constructor
  · rintro ⟨ha, hb, f, hlt, hK⟩
    let w : E d := (InnerProductSpace.toDual ℝ (E d)).symm f
    have hw_apply : ∀ x : E d, ⟪w, x⟫ = f x := fun x => by
      simp [w]
    have hw_ne : w ≠ 0 := by
      intro h0
      have ha0 : f a = 0 := by rw [← hw_apply a, h0, inner_zero_left]
      have hb0 : f b = 0 := by rw [← hw_apply b, h0, inner_zero_left]
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let u : E d := ‖w‖⁻¹ • w
    refine ⟨ha, hb, u, ?_, ?_, ?_⟩
    · simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hw_pos.ne'
    · simp only [u, inner_smul_left, RCLike.conj_to_real, hw_apply]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hw_pos)
    · intro x hx
      obtain ⟨h1, h2⟩ := hK x hx
      simp only [u, inner_smul_left, RCLike.conj_to_real, hw_apply]
      exact ⟨mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw_pos.le),
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hw_pos.le)⟩
  · rintro ⟨ha, hb, u, -, hlt, hK⟩
    refine ⟨ha, hb, innerSL ℝ u, ?_, ?_⟩
    · simpa only [innerSL_apply_apply] using hlt
    · intro x hx
      simpa only [innerSL_apply_apply] using hK x hx

theorem isAffineDiameter_comm {K : Set (E d)} {a b : E d} :
    IsAffineDiameter K a b ↔ IsAffineDiameter K b a := by
  constructor <;>
  · rintro ⟨ha, hb, f, hlt, hK⟩
    refine ⟨hb, ha, -f, by simpa using hlt, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hK x hx
    simp only [neg_apply, neg_le_neg_iff]
    exact ⟨h2, h1⟩

theorem IsAffineDiameter.ne {K : Set (E d)} {a b : E d}
    (h : IsAffineDiameter K a b) : a ≠ b := by
  obtain ⟨-, -, f, hlt, -⟩ := h
  rintro rfl
  exact lt_irrefl _ hlt

theorem isConvexBody_closedBall : IsConvexBody (closedBall (0 : E d) 1) :=
  ⟨isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩⟩

theorem isMinkowskiRatio_closedBall_zero :
    IsMinkowskiRatio (closedBall (0 : E d) 1) 0 1 := by
  refine ⟨by simp, le_rfl, fun x hx => ⟨-x, by simpa using hx, ?_⟩⟩
  simp

theorem isMinkowskiCenter_closedBall :
    IsMinkowskiCenter (closedBall (0 : E d) 1) 0 :=
  ⟨1, isMinkowskiRatio_closedBall_zero, fun _ _ hs => hs.2.1⟩

theorem isAffineDiameter_closedBall {v : E d} (hv : ‖v‖ = 1) :
    IsAffineDiameter (closedBall (0 : E d) 1) v (-v) := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  refine ⟨by simp [hv], by simp [hv], innerSL ℝ v, ?_, fun x hx => ?_⟩
  · simp only [innerSL_apply_apply, inner_neg_right, hvv]
    norm_num
  · rw [mem_closedBall_zero_iff] at hx
    have h := abs_real_inner_le_norm v x
    rw [hv, one_mul] at h
    simp only [innerSL_apply_apply, inner_neg_right, hvv]
    constructor <;> linarith [abs_le.mp (h.trans hx)]

theorem segment_mem_diametersThrough_zero {v : E d} (hv : ‖v‖ = 1) :
    segment ℝ v (-v) ∈
      {S ∈ affineDiameters (closedBall (0 : E d) 1) | (0 : E d) ∈ S} := by
  refine ⟨⟨v, -v, isAffineDiameter_closedBall hv, rfl⟩, ?_⟩
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [smul_neg, add_neg_cancel]

theorem conjecture2_conclusion_closedBall :
    ((2 + 1 : ℕ) : ℕ∞) ≤
      {S ∈ affineDiameters (closedBall (0 : E 2) 1) | (0 : E 2) ∈ S}.encard := by
  have hsmul : ∀ v p : E 2, p ∈ segment ℝ v (-v) → ∃ s : ℝ, p = s • v := by
    rintro v p ⟨a, b, -, -, -, rfl⟩
    exact ⟨a - b, by rw [smul_neg, sub_smul, sub_eq_add_neg]⟩
  set e₀ : E 2 := !₂[1, 0]
  set e₁ : E 2 := !₂[0, 1]
  set u : E 2 := !₂[3 / 5, 4 / 5]
  have hnorm : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ‖(!₂[x, y] : E 2)‖ = 1 := by
    intro x y hxy
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hxy]
  have h₀ : ‖e₀‖ = 1 := hnorm 1 0 (by norm_num)
  have h₁ : ‖e₁‖ = 1 := hnorm 0 1 (by norm_num)
  have hu : ‖u‖ = 1 := hnorm (3 / 5) (4 / 5) (by norm_num)
  have m₀ : e₀ ∈ segment ℝ e₀ (-e₀) := left_mem_segment _ _ _
  have m₁ : e₁ ∈ segment ℝ e₁ (-e₁) := left_mem_segment _ _ _
  have n₀₁ : e₀ ∉ segment ℝ e₁ (-e₁) := fun h => by
    obtain ⟨s, hs⟩ := hsmul _ _ h
    have := congrArg (· 0) hs
    simp [e₀, e₁] at this
  have n₀u : e₀ ∉ segment ℝ u (-u) := fun h => by
    obtain ⟨s, hs⟩ := hsmul _ _ h
    have h0 := congrArg (· 0) hs
    have h1 := congrArg (· 1) hs
    simp [e₀, u] at h0 h1
    subst h1
    norm_num at h0
  have n₁u : e₁ ∉ segment ℝ u (-u) := fun h => by
    obtain ⟨s, hs⟩ := hsmul _ _ h
    have h0 := congrArg (· 0) hs
    have h1 := congrArg (· 1) hs
    simp [e₁, u] at h0 h1
    subst h0
    norm_num at h1
  have hsub : ({segment ℝ e₀ (-e₀), segment ℝ e₁ (-e₁), segment ℝ u (-u)} :
      Set (Set (E 2))) ⊆
      {S ∈ affineDiameters (closedBall (0 : E 2) 1) | (0 : E 2) ∈ S} := by
    rintro S (rfl | rfl | rfl)
    exacts [segment_mem_diametersThrough_zero h₀,
      segment_mem_diametersThrough_zero h₁, segment_mem_diametersThrough_zero hu]
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem, Set.encard_pair]
  · norm_num
  · exact fun h => n₁u (h ▸ m₁)
  · rintro (h | h)
    · exact n₀₁ (h ▸ m₀)
    · exact n₀u (h ▸ m₀)

/-! ### Non-vacuousness witnesses and negative definition checks -/

theorem exists_minkowskiCenter_nonvacuous :
    ∃ (d : ℕ) (K : Set (E d)) (_ : IsConvexBody K), True :=
  ⟨3, closedBall 0 1, isConvexBody_closedBall, trivial⟩

theorem theoremA_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (K : Set (E d)) (_ : IsConvexBody K) (p : E d)
      (_ : IsMinkowskiCenter K p), True :=
  ⟨3, le_rfl, closedBall 0 1, isConvexBody_closedBall, 0, isMinkowskiCenter_closedBall, trivial⟩

theorem grunbaumConjecture3_nonvacuous :
    ∃ (K : Set (E 3)) (_ : IsConvexBody K), True :=
  ⟨closedBall 0 1, isConvexBody_closedBall, trivial⟩

theorem theoremB_local_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (K : Set (E d)) (_ : IsConvexBody K) (p : E d)
      (_ : IsMinkowskiCenter K p) (U : Set (E d)) (_ : IsOpen U) (_ : p ∈ U), True :=
  ⟨3, le_rfl, closedBall 0 1, isConvexBody_closedBall, 0, isMinkowskiCenter_closedBall,
    Set.univ, isOpen_univ, Set.mem_univ 0, trivial⟩

theorem theoremB_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (K : Set (E d)) (_ : IsConvexBody K), True :=
  ⟨3, le_rfl, closedBall 0 1, isConvexBody_closedBall, trivial⟩

theorem grunbaumConjecture4_nonvacuous :
    ∃ (K : Set (E 4)) (_ : IsConvexBody K), True :=
  ⟨closedBall 0 1, isConvexBody_closedBall, trivial⟩

theorem not_isConvexBody_empty : ¬ IsConvexBody (∅ : Set (E d)) := by
  rintro ⟨-, -, ⟨x, hx⟩⟩
  exact Set.notMem_empty x (interior_subset hx)

theorem not_isAffineDiameter_self {K : Set (E d)} {a : E d} :
    ¬ IsAffineDiameter K a a :=
  fun h => h.ne rfl

theorem not_isMinkowskiRatio_lt_one {K : Set (E d)} {p : E d} {r : ℝ} (hr : r < 1) :
    ¬ IsMinkowskiRatio K p r :=
  fun h => not_le_of_gt hr h.2.1

theorem not_isMinkowskiCenter_empty : ¬ IsMinkowskiCenter (∅ : Set (E d)) 0 :=
  fun ⟨_, hr, _⟩ => Set.notMem_empty 0 hr.1

theorem not_mem_affineDiameters_empty {S : Set (E d)} :
    ¬ (S ∈ affineDiameters (∅ : Set (E d))) := by
  rintro ⟨a, _, hab, -⟩
  exact Set.notMem_empty a hab.1

theorem conjecture_three_holds : Conjecture 3 :=
  grunbaumConjecture3

theorem not_conjecture_zero : ¬ Conjecture 0 := by
  intro h
  obtain ⟨p, -, hcard⟩ := h (closedBall (0 : E 0) 1) isConvexBody_closedBall
  have hempty : {S ∈ affineDiameters (closedBall (0 : E 0) 1) | p ∈ S} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a, b, hab, -⟩ _
    exact hab.ne (by ext i; exact Fin.elim0 i)
  rw [hempty, Set.encard_empty, zero_add, Nat.cast_one] at hcard
  exact one_ne_zero (le_antisymm hcard zero_le)

end GrunbaumAffineDiametersConjecture
