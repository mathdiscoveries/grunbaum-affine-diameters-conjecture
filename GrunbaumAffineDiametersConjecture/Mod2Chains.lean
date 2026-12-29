/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Self-Contained Mod-2 Singular Homology and Lemma B6

Implements ordered singular chains with `ZMod 2` coefficients directly from `Finsupp`:
* `sum_eq_zero_of_involution`: master mod-2 cancellation lemma for fixed-point-free involutions.
* `Simplex n`: compact standard `n`-simplex `{t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}`.
* `Chain n Y`, `chainMap`, `bdry`, `bdry_bdry`, `aug`, `aug_bdry`.
* `RelHomology n Y A`, `RedHomology n Y`, `connectMap`, and naturality.
* **Lemma B6:**
  - Prism homotopy operator `prismOp` (`bdry_prismOp`), homotopy invariance of relative and
    reduced homology, and vanishing of reduced homology on contractible nonempty spaces.
  - Affine barycentric subdivision `affSubdiv` and coning homotopy `affHomotopy`, diameter
    contraction factor `k / (k + 1)`, Lebesgue number lemma on `Simplex n`, and the
    small-chains isomorphism (`smallInclMap_bijective`) for pairs `(Y, A)` and any open
    cover of `Y`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped Topology

/-- Shorthand for `unitInterval` avoiding the `σ` (`unitInterval.symm`) notation collision. -/
abbrev I : Type := unitInterval

/-! ### Master mod-2 involution cancellation lemma -/

/-- In any 2-torsion additive group (such as `Chain n Y` over `ZMod 2`), a finite sum over a
type equipped with a fixed-point-free involution preserving the summand vanishes. -/
theorem sum_eq_zero_of_involution {α M : Type*} [Fintype α] [AddCommGroup M]
    (h2 : ∀ x : M, x + x = 0) (τ : α → α) (hτ_inv : ∀ a, τ (τ a) = a)
    (hτ_ne : ∀ a, τ a ≠ a) (f : α → M) (hf : ∀ a, f (τ a) = f a) :
    ∑ a : α, f a = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let lt : α → α → Prop := fun a b => e a < e b
  let S₁ : Finset α := Finset.univ.filter (fun a => lt a (τ a))
  let S₂ : Finset α := Finset.univ.filter (fun a => lt (τ a) a)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have ha1 : e a < e (τ a) := (Finset.mem_filter.mp h1).2
    have ha2 : e (τ a) < e a := (Finset.mem_filter.mp h2).2
    exact lt_asymm ha1 ha2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext a
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, lt]
    have hne : e a ≠ e (τ a) := fun h => hτ_ne a (e.injective h).symm
    exact lt_or_gt_of_ne hne
  have hsum2 : ∑ a ∈ S₂, f a = ∑ a ∈ S₁, f a := by
    refine Finset.sum_bij (fun a _ => τ a) ?_ ?_ ?_ ?_
    · intro a ha
      have hlt : e (τ a) < e a := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lt, hτ_inv a] using hlt⟩
    · intro a₁ _ a₂ _ heq
      have := congrArg τ heq; simpa [hτ_inv] using this
    · intro b hb
      refine ⟨τ b, ?_, hτ_inv b⟩
      have hlt : e b < e (τ b) := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lt, hτ_inv b] using hlt⟩
    · intro a _; exact (hf a).symm
  rw [← hunion, Finset.sum_union hdisj, hsum2, h2]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem lmapDomain_zmod2_single {α β : Type*} (f : α → β) (x : α) (a : ZMod 2) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) f (Finsupp.single x a) = Finsupp.single (f x) a :=
  Finsupp.mapDomain_single

theorem finsupp_zmod2_add_self {α : Type*} (c : α →₀ ZMod 2) : c + c = 0 := by
  ext a; simp [zmod2_add_self]

theorem finsupp_zmod2_neg_eq {α : Type*} (c : α →₀ ZMod 2) : -c = c := by
  have h := finsupp_zmod2_add_self c
  exact eq_neg_of_add_eq_zero_left h |>.symm

/-! ### Standard `n`-simplex `Simplex n` -/

/-- Standard topological `n`-simplex in `Fin (n + 1) → ℝ` with the sup metric. -/
abbrev Simplex (n : ℕ) : Type :=
  {t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

theorem simplex_coord_le_one {n : ℕ} (t : Simplex n) (i : Fin (n + 1)) : t.1 i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => t.2.1 j) (Finset.mem_univ i)).trans_eq t.2.2

theorem isCompact_simplex_set (n : ℕ) :
    IsCompact {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
  have hcl : IsClosed {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    have h1 : IsClosed {t : Fin (n + 1) → ℝ | ∀ i, 0 ≤ t i} := by
      have : {t : Fin (n + 1) → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t | 0 ≤ t i} := by ext t; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {t : Fin (n + 1) → ℝ | ∑ i, t i = 1} :=
      isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i)
    exact h1.inter h2
  have hsub : {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} ⊆
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro t ⟨h0, hsum⟩ i _
    exact ⟨h0 i, hsum ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

instance (n : ℕ) : CompactSpace (Simplex n) :=
  isCompact_iff_compactSpace.mp (isCompact_simplex_set n)

/-- Vertex `i` of `Simplex n`. -/
def simplexVert {n : ℕ} (i : Fin (n + 1)) : Simplex n :=
  ⟨fun j => if j = i then 1 else 0,
    ⟨fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

instance (n : ℕ) : Nonempty (Simplex n) := ⟨simplexVert 0⟩

/-- Affine map `Simplex k → Simplex n` sending vertex `j` to `v j`. -/
def affSimp {k n : ℕ} (v : Fin (k + 1) → Simplex n) : C(Simplex k, Simplex n) where
  toFun t := ⟨fun m => ∑ j : Fin (k + 1), t.1 j * (v j).1 m,
    ⟨fun m => Finset.sum_nonneg fun j _ => mul_nonneg (t.2.1 j) ((v j).2.1 m),
     by
       rw [Finset.sum_comm]
       simp_rw [← Finset.mul_sum, (v _).2.2, mul_one]
       exact t.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun m => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

@[simp]
theorem affSimp_apply {k n : ℕ} (v : Fin (k + 1) → Simplex n) (t : Simplex k) (m : Fin (n + 1)) :
    (affSimp v t).1 m = ∑ j : Fin (k + 1), t.1 j * (v j).1 m := rfl

theorem affSimp_vert {k n : ℕ} (v : Fin (k + 1) → Simplex n) (i : Fin (k + 1)) :
    affSimp v (simplexVert i) = v i := by
  apply Subtype.ext; ext m
  simp [affSimp, simplexVert]

theorem affSimp_id (n : ℕ) : affSimp (simplexVert (n := n)) = ContinuousMap.id (Simplex n) := by
  ext t m
  simp [affSimp, simplexVert]

theorem affSimp_comp {j k n : ℕ} (v : Fin (k + 1) → Simplex n) (w : Fin (j + 1) → Simplex k) :
    (affSimp v).comp (affSimp w) = affSimp (fun i => affSimp v (w i)) := by
  ext t m
  simp only [ContinuousMap.comp_apply, affSimp_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `i`-th face map `d_i : Simplex n → Simplex (n + 1)` omitting vertex `i`. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  affSimp (fun j : Fin (n + 1) => simplexVert (i.succAbove j))

theorem faceMap_apply_succAbove {n : ℕ} (i : Fin (n + 2)) (t : Simplex n) (j : Fin (n + 1)) :
    (faceMap i t).1 (i.succAbove j) = t.1 j := by
  simp only [faceMap, affSimp_apply, simplexVert]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    have : i.succAbove j ≠ i.succAbove b := fun h => hbj (Fin.succAbove_right_injective h).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem faceMap_apply_self {n : ℕ} (i : Fin (n + 2)) (t : Simplex n) :
    (faceMap i t).1 i = 0 := by
  simp only [faceMap, affSimp_apply, simplexVert]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Fin.succAbove_ne i j |>.symm]

/-- Simplicial index identity for `Fin.succAbove`: for `i ≤ j`,
`j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k)`. -/
theorem fin_succAbove_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (k : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  have hij_val : i.val ≤ j.val := hij
  by_cases h1 : k.castSucc < i
  · have h2 : k.castSucc < j := lt_of_lt_of_le h1 hij
    have h3 : (i.succAbove k).castSucc < j.succ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      change k.val < j.val + 1; have : k.val < i.val := h1; omega
    have h4 : (j.succAbove k).castSucc < i.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h2]; exact h1
    rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h4,
      Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
  · have hi_le : i ≤ k.castSucc := not_lt.mp h1
    by_cases h2 : k.castSucc < j
    · have h3 : (i.succAbove k).castSucc < j.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ hi_le]
        change k.val + 1 < j.val + 1; have : k.val < j.val := h2; omega
      have h4 : i.castSucc ≤ (j.succAbove k).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ h2]; exact hi_le
      rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_le_castSucc _ _ h4,
        Fin.succAbove_of_le_castSucc _ _ hi_le, Fin.succAbove_of_castSucc_lt _ _ h2]
      apply Fin.ext; simp
    · have hj_le : j ≤ k.castSucc := not_lt.mp h2
      have h3 : j.succ ≤ (i.succAbove k).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ hi_le]
        change j.val + 1 ≤ k.val + 1; have : j.val ≤ k.val := hj_le; omega
      have h4 : i.castSucc ≤ (j.succAbove k).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ hj_le]
        change i.val ≤ k.val + 1; have : j.val ≤ k.val := hj_le; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succAbove_of_le_castSucc _ _ h4,
        Fin.succAbove_of_le_castSucc _ _ hi_le, Fin.succAbove_of_le_castSucc _ _ hj_le]

/-- Simplicial face identity: for `i ≤ j` (`i : Fin (n + 2)`, `j : Fin (n + 2)`),
`faceMap i.castSucc ∘ faceMap j = faceMap j.succ ∘ faceMap i`. -/
theorem faceMap_comp_faceMap {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    (faceMap j.succ).comp (faceMap i) = (faceMap i.castSucc).comp (faceMap j) := by
  simp only [faceMap, affSimp_comp]
  congr 1; funext k
  rw [affSimp_vert, affSimp_vert]
  congr 1
  exact fin_succAbove_succAbove_of_le hij k

/-- Distance between two points in `affSimp v` is bounded by max vertex distance. -/
theorem dist_affSimp_le {k n : ℕ} (v : Fin (k + 1) → Simplex n) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (s t : Simplex k) :
    dist (affSimp v s) (affSimp v t) ≤ D := by
  change dist (affSimp v s).1 (affSimp v t).1 ≤ D
  rw [dist_pi_le_iff hD]
  intro m
  rw [Real.dist_eq]
  have hdiff : (affSimp v s).1 m - (affSimp v t).1 m =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), s.1 i * t.1 j * ((v i).1 m - (v j).1 m) := by
    have h1 : (affSimp v s).1 m =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), s.1 i * t.1 j * (v i).1 m := by
      simp only [affSimp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin (k + 1), s.1 i * t.1 j * (v i).1 m =
          (s.1 i * (v i).1 m) * ∑ j : Fin (k + 1), t.1 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, t.2.2, mul_one]
    have h2 : (affSimp v t).1 m =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), s.1 i * t.1 j * (v j).1 m := by
      rw [Finset.sum_comm]
      simp only [affSimp_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ i : Fin (k + 1), s.1 i * t.1 j * (v j).1 m =
          (t.1 j * (v j).1 m) * ∑ i : Fin (k + 1), s.1 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, s.2.2, mul_one]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i, ∑ j, s.1 i * t.1 j * ((v i).1 m - (v j).1 m)|
      ≤ ∑ i, |∑ j, s.1 i * t.1 j * ((v i).1 m - (v j).1 m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |s.1 i * t.1 j * ((v i).1 m - (v j).1 m)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, s.1 i * t.1 j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (s.2.1 i), abs_of_nonneg (t.2.1 j)]
        have hdm : |(v i).1 m - (v j).1 m| ≤ D := by
          have := (dist_pi_le_iff hD).mp (hv i j) m
          rwa [Real.dist_eq] at this
        exact mul_le_mul_of_nonneg_left hdm (mul_nonneg (s.2.1 i) (t.2.1 j))
    _ = D := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t.2.2, mul_one, s.2.2, one_mul]

/-- Barycenter of `k + 1` points in `Simplex n`. -/
noncomputable def barycenter {k n : ℕ} (v : Fin (k + 1) → Simplex n) : Simplex n :=
  ⟨fun m => ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).1 m,
    ⟨fun m => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).2.1 m),
     by
       rw [← Finset.mul_sum, Finset.sum_comm]
       simp_rw [(v _).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
       push_cast
       exact inv_mul_cancel₀ (by positivity)⟩⟩

/-- Distance from `barycenter v` to any vertex `v j` is at most `(k / (k + 1)) * D`. -/
theorem dist_barycenter_vert_le {k n : ℕ} (v : Fin (k + 1) → Simplex n) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (k + 1)) :
    dist (barycenter v) (v j) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  change dist (barycenter v).1 (v j).1 ≤ _
  rw [dist_pi_le_iff (by positivity)]
  intro m
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff : (barycenter v).1 m - (v j).1 m =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.univ.erase j, ((v i).1 m - (v j).1 m) := by
    simp only [barycenter]
    have hsum : ∑ i : Fin (k + 1), ((v i).1 m - (v j).1 m) =
        (∑ i : Fin (k + 1), (v i).1 m) - ((k : ℝ) + 1) * (v j).1 m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have herase : ∑ i ∈ Finset.univ.erase j, ((v i).1 m - (v j).1 m) =
        ∑ i : Fin (k + 1), ((v i).1 m - (v j).1 m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_add]
    rw [herase, hsum, mul_sub, inv_mul_cancel_left₀ hpos.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  have habs : |∑ i ∈ Finset.univ.erase j, ((v i).1 m - (v j).1 m)| ≤ (k : ℝ) * D := by
    calc |∑ i ∈ Finset.univ.erase j, ((v i).1 m - (v j).1 m)|
        ≤ ∑ i ∈ Finset.univ.erase j, |(v i).1 m - (v j).1 m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D := Finset.sum_le_sum fun i _ => by
            have := (dist_pi_le_iff hD).mp (hv i j) m; rwa [Real.dist_eq] at this
      _ = (k : ℝ) * D := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc ((k : ℝ) + 1)⁻¹ * |∑ i ∈ Finset.univ.erase j, ((v i).1 m - (v j).1 m)|
      ≤ ((k : ℝ) + 1)⁻¹ * ((k : ℝ) * D) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by ring

/-- Distance from `barycenter v` to any convex combination `affSimp v t` is at most `(k / (k + 1)) * D`. -/
theorem dist_barycenter_affSimp_le {k n : ℕ} (v : Fin (k + 1) → Simplex n) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (t : Simplex k) :
    dist (barycenter v) (affSimp v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  change dist (barycenter v).1 (affSimp v t).1 ≤ _
  rw [dist_pi_le_iff (by positivity)]
  intro m
  rw [Real.dist_eq]
  have hdiff : (barycenter v).1 m - (affSimp v t).1 m =
      ∑ j : Fin (k + 1), t.1 j * ((barycenter v).1 m - (v j).1 m) := by
    simp only [affSimp_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t.2.2, one_mul]
  rw [hdiff]
  calc |∑ j, t.1 j * ((barycenter v).1 m - (v j).1 m)|
      ≤ ∑ j, |t.1 j * ((barycenter v).1 m - (v j).1 m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, t.1 j * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 j)]
        have hdj := (dist_pi_le_iff (by positivity)).mp (dist_barycenter_vert_le v hD hv j) m
        rw [Real.dist_eq] at hdj
        exact mul_le_mul_of_nonneg_left hdj (t.2.1 j)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Lebesgue number lemma on compact `Simplex n`. -/
theorem simplex_lebesgue_number {n : ℕ} {ι : Type*} {U : ι → Set (Simplex n)}
    (hU_open : ∀ i, IsOpen (U i)) (hU_cov : ∀ t : Simplex n, ∃ i, t ∈ U i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Simplex n, ∃ i, ball t δ ⊆ U i := by
  have hex_r : ∀ t : Simplex n, ∃ (i : ι) (r : ℝ), 0 < r ∧ ball t (2 * r) ⊆ U i := fun t => by
    obtain ⟨i, hi⟩ := hU_cov t
    obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.mp (hU_open i) t hi
    have h2 : 2 * (r₀ / 2) = r₀ := by ring
    exact ⟨i, r₀ / 2, by positivity, h2.symm ▸ hb⟩
  choose idx rad hrad_pos hrad_sub using hex_r
  have hcov : (Set.univ : Set (Simplex n)) ⊆ ⋃ t : Simplex n, ball t (rad t) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t, mem_ball_self (hrad_pos t)⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover (fun t : Simplex n => ball t (rad t))
    (fun _ => isOpen_ball) hcov
  have hFne : F.Nonempty := by
    have h0 := hFcov (Set.mem_univ (simplexVert 0))
    simp only [Set.mem_iUnion] at h0
    obtain ⟨t, htF, _⟩ := h0
    exact ⟨t, htF⟩
  set δ := F.inf' hFne rad
  have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun t _ => hrad_pos t
  refine ⟨δ, hδ, fun t => ?_⟩
  have hmem := hFcov (Set.mem_univ t)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨t₀, ht₀F, hdist⟩ := hmem
  refine ⟨idx t₀, fun s hs => hrad_sub t₀ ?_⟩
  rw [mem_ball] at hs hdist ⊢
  have hle : δ ≤ rad t₀ := Finset.inf'_le rad ht₀F
  linarith [dist_triangle s t t₀]

/-! ### Mod-2 Singular Chains, Boundary, Augmentation, and Homology -/

/-- Singular `n`-simplex in `Y`. -/
abbrev SingSimplex (n : ℕ) (Y : Type*) [TopologicalSpace Y] : Type _ :=
  C(Simplex n, Y)

/-- Singular `n`-chain in `Y` with `ZMod 2` coefficients. -/
abbrev Chain (n : ℕ) (Y : Type*) [TopologicalSpace Y] : Type _ :=
  SingSimplex n Y →₀ ZMod 2

/-- Pushforward of chains along a continuous map `f : C(Y, Z)`. -/
noncomputable def chainMap {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) : Chain n Y →ₗ[ZMod 2] Chain n Z :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun σ => f.comp σ)

theorem chainMap_single {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (σ : SingSimplex n Y) (a : ZMod 2) :
    chainMap f (Finsupp.single σ a) = Finsupp.single (f.comp σ) a :=
  Finsupp.mapDomain_single

theorem chainMap_id {n : ℕ} {Y : Type*} [TopologicalSpace Y] (c : Chain n Y) :
    chainMap (ContinuousMap.id Y) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a => simp [chainMap_single]

theorem chainMap_comp {n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (c : Chain n X) :
    chainMap (g.comp f) c = chainMap g (chainMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a => simp [chainMap_single, ContinuousMap.comp_assoc]

/-- Mod-2 singular boundary operator `∂ : Chain (n + 1) Y →ₗ[ZMod 2] Chain n Y`. -/
noncomputable def bdry {n : ℕ} {Y : Type*} [TopologicalSpace Y] :
    Chain (n + 1) Y →ₗ[ZMod 2] Chain n Y :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun a => ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) a
      map_add' := fun a b => by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finsupp.smul_single, Finset.smul_sum] }

theorem bdry_single {n : ℕ} {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex (n + 1) Y)
    (a : ZMod 2) :
    bdry (Finsupp.single σ a) = ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) a := by
  simp [bdry]

theorem bdry_chainMap {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (c : Chain (n + 1) Y) :
    bdry (chainMap f c) = chainMap f (bdry c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    simp only [chainMap_single, bdry_single, map_sum, ContinuousMap.comp_assoc]

/-- Fundamental identity `∂ ∘ ∂ = 0` over `ZMod 2`, via involution pairing on codim-2 faces. -/
theorem bdry_bdry {n : ℕ} {Y : Type*} [TopologicalSpace Y] (c : Chain (n + 2) Y) :
    bdry (bdry c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    simp only [bdry_single, map_sum, ← Fintype.sum_prod_type']
    -- Pair `(i, j) : Fin (n + 3) × Fin (n + 2)` via `(i, j) ↦ (j.succ, i)` when `i ≤ j`, else `(j.castSucc, i.pred)`
    let τ : Fin (n + 3) × Fin (n + 2) → Fin (n + 3) × Fin (n + 2) := fun p =>
      if h : p.1.val ≤ p.2.val then
        (p.2.succ, ⟨p.1.val, by omega⟩)
      else
        (p.2.castSucc, ⟨p.1.val - 1, by omega⟩)
    refine sum_eq_zero_of_involution finsupp_zmod2_add_self τ ?_ ?_ _ ?_
    · rintro ⟨i, j⟩
      simp only [τ]
      split_ifs with h1 h2 h3
      · exfalso; simp at h2; omega
      · apply Prod.ext
        · apply Fin.ext; simp
        · apply Fin.ext; simp
      · apply Prod.ext
        · apply Fin.ext; simp; omega
        · apply Fin.ext; simp
      · exfalso; simp at h3; omega
    · rintro ⟨i, j⟩ heq
      simp only [τ] at heq
      split_ifs at heq with h1
      · have := congrArg (fun p : Fin (n + 3) × Fin (n + 2) => p.1.val) heq
        simp at this; omega
      · have := congrArg (fun p : Fin (n + 3) × Fin (n + 2) => p.1.val) heq
        simp at this; omega
    · rintro ⟨i, j⟩
      simp only [τ]
      split_ifs with h1
      · have hij : (⟨i.val, by omega⟩ : Fin (n + 2)) ≤ j := h1
        have hcomp := faceMap_comp_faceMap hij
        have hi_eq : (⟨i.val, by omega⟩ : Fin (n + 2)).castSucc = i := Fin.ext rfl
        rw [hi_eq] at hcomp
        simp only [ContinuousMap.comp_assoc, hcomp]
      · push Not at h1
        have hji : j ≤ (⟨i.val - 1, by omega⟩ : Fin (n + 2)) := by
          change j.val ≤ i.val - 1; omega
        have hcomp := faceMap_comp_faceMap hji
        have hi_eq : (⟨i.val - 1, by omega⟩ : Fin (n + 2)).succ = i := Fin.ext (by simp; omega)
        rw [hi_eq] at hcomp
        simp only [ContinuousMap.comp_assoc, hcomp]

/-- Augmentation `ε : Chain 0 Y →ₗ[ZMod 2] ZMod 2` summing all coefficients. -/
noncomputable def aug {Y : Type*} [TopologicalSpace Y] : Chain 0 Y →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun _ => LinearMap.id

theorem aug_single {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex 0 Y) (a : ZMod 2) :
    aug (Finsupp.single σ a) = a := by
  simp [aug]

theorem aug_chainMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (c : Chain 0 Y) : aug (chainMap f c) = aug c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a => simp [chainMap_single, aug_single]

theorem aug_bdry {Y : Type*} [TopologicalSpace Y] (c : Chain 1 Y) : aug (bdry c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    simp [bdry_single, aug_single, Fin.sum_univ_two, zmod2_add_self]

/-! ### Subspace chains, Relative Homology, Reduced Homology, and Connecting Map -/

/-- Chains supported on simplices whose image lies in `A ⊆ Y`. -/
noncomputable def subspaceChains (n : ℕ) {Y : Type*} [TopologicalSpace Y] (A : Set Y) :
    Submodule (ZMod 2) (Chain n Y) where
  carrier := {c | ∀ σ ∈ c.support, ∀ t : Simplex n, σ t ∈ A}
  zero_mem' := by simp
  add_mem' := fun {c₁ c₂} h₁ h₂ σ hσ => by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
    · exact h₁ σ h
    · exact h₂ σ h
  smul_mem' := fun r c hc σ hσ => hc σ (Finsupp.support_smul hσ)

@[simp]
theorem mem_subspaceChains {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y} {c : Chain n Y} :
    c ∈ subspaceChains n A ↔ ∀ σ ∈ c.support, ∀ t : Simplex n, σ t ∈ A := Iff.rfl

theorem single_mem_subspaceChains {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {σ : SingSimplex n Y} {a : ZMod 2} (hσ : ∀ t, σ t ∈ A) :
    Finsupp.single σ a ∈ subspaceChains n A := by
  rw [mem_subspaceChains]
  intro τ hτ
  have h1 := Finsupp.support_single_subset hτ
  rw [Finset.mem_singleton.mp h1]
  exact hσ

theorem bdry_mem_subspaceChains {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {c : Chain (n + 1) Y} (hc : c ∈ subspaceChains (n + 1) A) :
    bdry c ∈ subspaceChains n A := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [bdry_single]
  refine Submodule.sum_mem _ fun i _ =>
    single_mem_subspaceChains fun t => mem_subspaceChains.mp hc σ hσ (faceMap i t)

theorem chainMap_mem_subspaceChains {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} {f : C(Y, Z)} (hf : ∀ y ∈ A, f y ∈ B)
    {c : Chain n Y} (hc : c ∈ subspaceChains n A) :
    chainMap f c ∈ subspaceChains n B := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [chainMap_single]
  exact single_mem_subspaceChains fun t => hf _ (mem_subspaceChains.mp hc σ hσ t)

/-- Relative `n`-cycles of `(Y, A)`: chains `c` in `Y` with `∂c` supported in `A` (all chains for `n = 0`). -/
noncomputable def RelCycles : (n : ℕ) → (Y : Type*) → [TopologicalSpace Y] → Set Y → Submodule (ZMod 2) (Chain n Y)
  | 0, _, _, _ => ⊤
  | n + 1, _, _, A => (subspaceChains n A).comap bdry

noncomputable instance instAddCommGroupSubmoduleChain {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (p : Submodule (ZMod 2) (Chain n Y)) : AddCommGroup (↥p) :=
  Submodule.addCommGroup p

/-- Relative `n`-boundaries of `(Y, A)`: relative cycles of the form `∂b + a` (`a ∈ C_n(A)`). -/
noncomputable def RelBdrys (n : ℕ) (Y : Type*) [TopologicalSpace Y] (A : Set Y) :
    Submodule (ZMod 2) (RelCycles n Y A) where
  carrier := {c | ∃ (b : Chain (n + 1) Y) (a : Chain n Y), a ∈ subspaceChains n A ∧ c.1 = bdry b + a}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := fun {c₁ c₂} ⟨b₁, a₁, ha₁, h₁⟩ ⟨b₂, a₂, ha₂, h₂⟩ =>
    ⟨b₁ + b₂, a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, by
      show c₁.1 + c₂.1 = _; rw [h₁, h₂, map_add]; abel⟩
  smul_mem' := fun r c ⟨b, a, ha, h⟩ =>
    ⟨r • b, r • a, Submodule.smul_mem _ r ha, by
      show r • c.1 = _; rw [h, map_smul, smul_add]⟩

/-- Mod-2 relative singular homology `H_n(Y, A; ℤ/2)`. -/
abbrev RelHomology (n : ℕ) (Y : Type*) [TopologicalSpace Y] (A : Set Y) : Type _ :=
  (RelCycles n Y A) ⧸ (RelBdrys n Y A)

/-- Induced linear map `f_* : H_n(Y, A) →ₗ[ZMod 2] H_n(Z, B)` for a continuous map of pairs. -/
noncomputable def relMap {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (f : C(Y, Z)) (hf : ∀ y ∈ A, f y ∈ B) :
    RelHomology n Y A →ₗ[ZMod 2] RelHomology n Z B :=
  Submodule.mapQ (RelBdrys n Y A) (RelBdrys n Z B)
    { toFun := fun c => ⟨chainMap f c.1, by
        cases n with
        | zero => trivial
        | succ k =>
          change bdry (chainMap f c.1) ∈ subspaceChains k B
          rw [bdry_chainMap]
          exact chainMap_mem_subspaceChains hf c.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      rintro c ⟨b, a, ha, h⟩
      refine ⟨chainMap f b, chainMap f a, chainMap_mem_subspaceChains hf ha, ?_⟩
      change chainMap f c.1 = _
      rw [h, map_add, bdry_chainMap])

theorem relMap_id {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (x : RelHomology n Y A) :
    relMap (ContinuousMap.id Y) (fun _ h => h) x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk c
    congr 1; apply Subtype.ext; exact chainMap_id c.1

theorem relMap_comp {n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {Cset : Set Z}
    (g : C(Y, Z)) (hg : ∀ y ∈ B, g y ∈ Cset) (f : C(X, Y)) (hf : ∀ x ∈ A, f x ∈ B)
    (x : RelHomology n X A) :
    relMap (g.comp f) (fun x hx => hg _ (hf x hx)) x = relMap g hg (relMap f hf x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; exact chainMap_comp g f c.1

/-- Reduced `n`-cycles of `Y` (`ker aug` for `n = 0`, `ker bdry` for `n ≥ 1`). -/
noncomputable def RedCycles : (n : ℕ) → (Y : Type*) → [TopologicalSpace Y] → Submodule (ZMod 2) (Chain n Y)
  | 0, _, _ => LinearMap.ker aug
  | _ + 1, _, _ => LinearMap.ker bdry

/-- Reduced `n`-boundaries of `Y`: `{∂b | b ∈ Chain (n + 1) Y}`. -/
noncomputable def RedBdrys (n : ℕ) (Y : Type*) [TopologicalSpace Y] :
    Submodule (ZMod 2) (RedCycles n Y) where
  carrier := {c | ∃ b : Chain (n + 1) Y, c.1 = bdry b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {c₁ c₂} ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ =>
    ⟨b₁ + b₂, by show c₁.1 + c₂.1 = _; rw [h₁, h₂, map_add]⟩
  smul_mem' := fun r c ⟨b, h⟩ =>
    ⟨r • b, by show r • c.1 = _; rw [h, map_smul]⟩

/-- Reduced mod-2 singular homology `H̃_n(Y; ℤ/2)`. -/
abbrev RedHomology (n : ℕ) (Y : Type*) [TopologicalSpace Y] : Type _ :=
  (RedCycles n Y) ⧸ (RedBdrys n Y)

/-- Induced linear map `f_* : H̃_n(Y) →ₗ[ZMod 2] H̃_n(Z)` on reduced homology. -/
noncomputable def redMap {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) : RedHomology n Y →ₗ[ZMod 2] RedHomology n Z :=
  Submodule.mapQ (RedBdrys n Y) (RedBdrys n Z)
    { toFun := fun c => ⟨chainMap f c.1, by
        cases n with
        | zero => change aug (chainMap f c.1) = 0; rw [aug_chainMap]; exact c.2
        | succ k => change bdry (chainMap f c.1) = 0; rw [bdry_chainMap, c.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      rintro c ⟨b, h⟩
      refine ⟨chainMap f b, ?_⟩
      change chainMap f c.1 = _; rw [h, bdry_chainMap])

theorem redMap_id {n : ℕ} {Y : Type*} [TopologicalSpace Y] (x : RedHomology n Y) :
    redMap (ContinuousMap.id Y) x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk c
    congr 1; apply Subtype.ext; exact chainMap_id c.1

theorem redMap_comp {n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : RedHomology n X) :
    redMap (g.comp f) x = redMap g (redMap f x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext; exact chainMap_comp g f c.1

/-- Inclusion `A → Y` as a continuous map. -/
def inclMap {Y : Type*} [TopologicalSpace Y] (A : Set Y) : C(A, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Pull back a chain supported in `A` along `Subtype.val : A → Y`. -/
noncomputable def liftSubspaceChain {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y} :
    subspaceChains n A →ₗ[ZMod 2] Chain n A where
  toFun c := by
    classical
    exact Finsupp.onFinset
      (c.1.support.attach.image fun σ =>
        (⟨fun t => ⟨σ.1 t, mem_subspaceChains.mp c.2 σ.1 σ.2 t⟩,
          Continuous.subtype_mk σ.1.continuous _⟩ : SingSimplex n A))
      (fun τ => c.1 ((inclMap A).comp τ))
      (fun τ hτ => by
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨(inclMap A).comp τ, Finsupp.mem_support_iff.mpr hτ, ?_⟩
        ext t; rfl)
  map_add' c₁ c₂ := by ext τ; simp [Finsupp.onFinset_apply]
  map_smul' r c := by ext τ; simp [Finsupp.onFinset_apply]

theorem chainMap_incl_lift {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (c : subspaceChains n A) :
    chainMap (inclMap A) (liftSubspaceChain c) = c.1 := by
  ext σ
  classical
  have hinj : Function.Injective (fun τ : SingSimplex n A => (inclMap A).comp τ) := by
    intro τ₁ τ₂ h; ext t; exact congrArg (fun f : SingSimplex n Y => f t) h
  by_cases hσ : ∀ t, σ t ∈ A
  · let τ : SingSimplex n A := ⟨fun t => ⟨σ t, hσ t⟩, Continuous.subtype_mk σ.continuous _⟩
    have hcomp : (inclMap A).comp τ = σ := by ext t; rfl
    rw [← hcomp]
    change Finsupp.mapDomain (fun τ => (inclMap A).comp τ) (liftSubspaceChain c) ((inclMap A).comp τ) = _
    rw [Finsupp.mapDomain_apply_of_injective hinj]
    simp [liftSubspaceChain, Finsupp.onFinset_apply]
  · have hleft : chainMap (inclMap A) (liftSubspaceChain c) σ = 0 := by
      by_contra hne
      have hmem := Finsupp.mem_support_iff.mpr hne
      have hsub := Finsupp.mapDomain_support hmem
      rcases Finset.mem_image.mp hsub with ⟨τ, _, rfl⟩
      exact hσ fun t => (τ t).2
    have hright : c.1 σ = 0 := by
      by_contra hne
      exact hσ (mem_subspaceChains.mp c.2 σ (Finsupp.mem_support_iff.mpr hne))
    rw [hleft, hright]

theorem liftSubspaceChain_chainMap_incl {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (c : Chain n A) :
    liftSubspaceChain ⟨chainMap (inclMap A) c,
      chainMap_mem_subspaceChains (A := Set.univ) (fun y _ => y.2)
        (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)⟩ = c := by
  have hinj : Function.Injective (fun τ : SingSimplex n A => (inclMap A).comp τ) := by
    intro τ₁ τ₂ h; ext t; exact congrArg (fun f : SingSimplex n Y => f t) h
  ext τ
  simp only [liftSubspaceChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply]
  change Finsupp.mapDomain (fun τ => (inclMap A).comp τ) c ((inclMap A).comp τ) = c τ
  exact Finsupp.mapDomain_apply_of_injective hinj c τ

theorem bdry_liftSubspaceChain {n : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (c : subspaceChains (n + 1) A) :
    bdry (liftSubspaceChain c) = liftSubspaceChain ⟨bdry c.1, bdry_mem_subspaceChains c.2⟩ := by
  have h1 : chainMap (inclMap A) (bdry (liftSubspaceChain c)) = bdry c.1 := by
    rw [← bdry_chainMap, chainMap_incl_lift]
  have h2 := liftSubspaceChain_chainMap_incl (bdry (liftSubspaceChain c))
  rw [← h2]
  congr 1; apply Subtype.ext; exact h1

theorem aug_liftSubspaceChain {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (c : subspaceChains 0 A) :
    aug (liftSubspaceChain c) = aug c.1 := by
  rw [← aug_chainMap (inclMap A), chainMap_incl_lift]

/-- Connecting homomorphism `∂_* : H_{n+1}(Y, A) →ₗ[ZMod 2] H̃_n(A)`. -/
noncomputable def connectMap (n : ℕ) (Y : Type*) [TopologicalSpace Y] (A : Set Y) :
    RelHomology (n + 1) Y A →ₗ[ZMod 2] RedHomology n A :=
  Submodule.mapQ (RelBdrys (n + 1) Y A) (RedBdrys n A)
    { toFun := fun c => ⟨liftSubspaceChain ⟨bdry c.1, c.2⟩, by
        cases n with
        | zero =>
          change aug (liftSubspaceChain ⟨bdry c.1, c.2⟩) = 0
          rw [aug_liftSubspaceChain, aug_bdry]
        | succ k =>
          change bdry (liftSubspaceChain ⟨bdry c.1, c.2⟩) = 0
          rw [bdry_liftSubspaceChain]
          have h0 : bdry (bdry c.1) = 0 := bdry_bdry c.1
          have : (⟨bdry (bdry c.1), bdry_mem_subspaceChains c.2⟩ : subspaceChains k A) = 0 :=
            Subtype.ext h0
          rw [this, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (by
        show liftSubspaceChain _ = liftSubspaceChain _ + liftSubspaceChain _
        rw [← map_add]; congr 1; apply Subtype.ext; exact map_add bdry _ _)
      map_smul' := fun r _ => Subtype.ext (by
        show liftSubspaceChain _ = r • liftSubspaceChain _
        rw [← map_smul]; congr 1; apply Subtype.ext; exact map_smul bdry r _) }
    (by
      rintro c ⟨b, a, ha, h⟩
      refine ⟨liftSubspaceChain ⟨a, ha⟩, ?_⟩
      change liftSubspaceChain ⟨bdry c.1, c.2⟩ = bdry (liftSubspaceChain ⟨a, ha⟩)
      rw [bdry_liftSubspaceChain]
      congr 1; apply Subtype.ext
      change bdry c.1 = bdry a
      rw [h, map_add, bdry_bdry, zero_add])

/-- Naturality of the connecting homomorphism `∂_*`. -/
theorem connectMap_natural {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (f : C(Y, Z)) (hf : ∀ y ∈ A, f y ∈ B)
    (x : RelHomology (n + 1) Y A) :
    connectMap n Z B (relMap f hf x) =
      redMap (⟨fun a => ⟨f a.1, hf a.1 a.2⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩ : C(A, B))
        (connectMap n Y A x) := by
  let fA : C(A, B) := ⟨fun a => ⟨f a.1, hf a.1 a.2⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    change liftSubspaceChain ⟨bdry (chainMap f c.1), _⟩ =
      chainMap fA (liftSubspaceChain ⟨bdry c.1, c.2⟩)
    have hcomm : (inclMap B).comp fA = f.comp (inclMap A) := by ext a; rfl
    have h1 : chainMap (inclMap B) (chainMap fA (liftSubspaceChain ⟨bdry c.1, c.2⟩)) =
        bdry (chainMap f c.1) := by
      rw [← chainMap_comp, hcomm, chainMap_comp, chainMap_incl_lift, bdry_chainMap]
    rw [← liftSubspaceChain_chainMap_incl (chainMap fA (liftSubspaceChain ⟨bdry c.1, c.2⟩))]
    congr 1; apply Subtype.ext; exact h1.symm

/-! ### Lemma B6, Part 1: Prism Homotopy Operator and Homotopy Invariance -/

/-- The `i`-th prism simplex map `Simplex (n + 1) → I × Simplex n` corresponding to
`[v_0^0, ..., v_i^0, v_i^1, ..., v_n^1]`. -/
def prismSimp {n : ℕ} (i : Fin (n + 1)) : C(Simplex (n + 1), I × Simplex n) where
  toFun t :=
    (⟨∑ j : Fin (n + 2), if i.val < j.val then t.1 j else 0,
      ⟨Finset.sum_nonneg fun j _ => by split_ifs; exact t.2.1 j; exact le_rfl,
       (Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact t.2.1 j).trans_eq t.2.2⟩⟩,
     ⟨fun k : Fin (n + 1) =>
        if k < i then t.1 k.castSucc
        else if k = i then t.1 i.castSucc + t.1 i.succ
        else t.1 k.succ,
      ⟨fun k => by
        dsimp only
        split_ifs
        · exact t.2.1 _
        · exact add_nonneg (t.2.1 _) (t.2.1 _)
        · exact t.2.1 _,
       by
         -- Sum of coordinates equals `∑ j : Fin (n + 2), t.1 j = 1`
         have hsum : ∑ k : Fin (n + 1),
             (if k < i then t.1 k.castSucc
              else if k = i then t.1 i.castSucc + t.1 i.succ
              else t.1 k.succ) = ∑ j : Fin (n + 2), t.1 j := by
           rw [Fin.sum_univ_succAbove (fun j => t.1 j) i.succ]
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
               ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
           have hi_l : (if i < i then t.1 i.castSucc
               else if i = i then t.1 i.castSucc + t.1 i.succ
               else t.1 i.succ) = t.1 i.castSucc + t.1 i.succ := by simp
           have hi_r : i.succ.succAbove i = i.castSucc :=
             Fin.succAbove_succ_self i
           rw [hi_l, hi_r, add_comm (t.1 i.castSucc) (t.1 i.succ), add_assoc]
           congr 1; congr 1
           refine Finset.sum_congr rfl fun k hk => ?_
           have hki : k ≠ i := (Finset.mem_erase.mp hk).1
           by_cases hlt : k < i
           · have h1 : k.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr hlt.le
             simp [hlt, Fin.succAbove_of_castSucc_lt _ _ h1]
           · have hgt : i < k := lt_of_le_of_ne (not_lt.mp hlt) hki.symm
             have h1 : i.succ ≤ k.castSucc := by
               change i.val + 1 ≤ k.val; exact hgt
             simp [hlt, hki, Fin.succAbove_of_le_castSucc _ _ h1]
         rw [hsum, t.2.2]⟩⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs
      · exact (continuous_apply j).comp continuous_subtype_val
      · exact continuous_const
    · refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      split_ifs
      · exact (continuous_apply _).comp continuous_subtype_val
      · exact ((continuous_apply _).comp continuous_subtype_val).add
          ((continuous_apply _).comp continuous_subtype_val)
      · exact (continuous_apply _).comp continuous_subtype_val

/-- Prism homotopy operator `P_H : Chain n Y →ₗ[ZMod 2] Chain (n + 1) Z` for `H : C(I × Y, Z)`. -/
noncomputable def prismOp {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) : Chain n Y →ₗ[ZMod 2] Chain (n + 1) Z :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun a =>
        ∑ i : Fin (n + 1),
          Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id I) σ).comp (prismSimp i))) a
      map_add' := fun a b => by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finsupp.smul_single, Finset.smul_sum] }

/-- Endpoint map `H_0(y) = H(0, y)` of a homotopy `H : C(I × Y, Z)`. -/
def hmtZero {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (H : C(I × Y, Z)) : C(Y, Z) :=
  H.comp (ContinuousMap.prodMk (ContinuousMap.const Y (0 : I)) (ContinuousMap.id Y))

/-- Endpoint map `H_1(y) = H(1, y)` of a homotopy `H : C(I × Y, Z)`. -/
def hmtOne {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (H : C(I × Y, Z)) : C(Y, Z) :=
  H.comp (ContinuousMap.prodMk (ContinuousMap.const Y (1 : I)) (ContinuousMap.id Y))

private theorem prismSimp_face_zero {n : ℕ} :
    (prismSimp (n := n) 0).comp (faceMap 0) =
      ContinuousMap.prodMk (ContinuousMap.const (Simplex n) (1 : I)) (ContinuousMap.id (Simplex n)) := by
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · apply Subtype.ext
    change ∑ j : Fin (n + 2), (if 0 < j.val then (faceMap 0 t).1 j else 0) = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
    have hpos : ∀ j : Fin (n + 1), (0 : ℕ) < j.succ.val := fun j => Nat.succ_pos _
    simp only [hpos, ↓reduceIte]
    have hfa : ∀ j : Fin (n + 1), (faceMap 0 t).1 j.succ = t.1 j := fun j =>
      faceMap_apply_succAbove 0 t j
    simp_rw [hfa]
    exact t.2.2
  · apply Subtype.ext; funext k
    change (if k < 0 then (faceMap 0 t).1 k.castSucc
      else if k = 0 then (faceMap 0 t).1 (0 : Fin (n + 1)).castSucc + (faceMap 0 t).1 (0 : Fin (n + 1)).succ
      else (faceMap 0 t).1 k.succ) = t.1 k
    by_cases hk : k = 0
    · subst hk
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      have h1 : (0 : Fin (n + 1)).succ = (0 : Fin (n + 2)).succAbove 0 := rfl
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [h0, h1, faceMap_apply_self, faceMap_apply_succAbove, zero_add]
    · have hnlt : ¬ k < 0 := by intro h; exact absurd h (Fin.not_lt_zero k)
      have hsucc : k.succ = (0 : Fin (n + 2)).succAbove k := rfl
      simp only [hnlt, hk, ↓reduceIte]
      rw [hsucc, faceMap_apply_succAbove]

private theorem prismSimp_face_last {n : ℕ} :
    (prismSimp (n := n) (Fin.last n)).comp (faceMap (Fin.last (n + 1))) =
      ContinuousMap.prodMk (ContinuousMap.const (Simplex n) (0 : I)) (ContinuousMap.id (Simplex n)) := by
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · apply Subtype.ext
    change ∑ j : Fin (n + 2), (if n < j.val then (faceMap (Fin.last (n + 1)) t).1 j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hj : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [hj, faceMap_apply_self]
    · rfl
  · apply Subtype.ext; funext k
    change (if k < Fin.last n then (faceMap (Fin.last (n + 1)) t).1 k.castSucc
      else if k = Fin.last n then
        (faceMap (Fin.last (n + 1)) t).1 (Fin.last n).castSucc +
        (faceMap (Fin.last (n + 1)) t).1 (Fin.last n).succ
      else (faceMap (Fin.last (n + 1)) t).1 k.succ) = t.1 k
    by_cases hlt : k < Fin.last n
    · have hsa : (Fin.last (n + 1)).succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last k)
      simp only [hlt, ↓reduceIte]
      rw [← hsa, faceMap_apply_succAbove]
    · have hk : k = Fin.last n := le_antisymm (Fin.le_last k) (not_lt.mp hlt)
      subst hk
      have hsa : (Fin.last (n + 1)).succAbove (Fin.last n) = (Fin.last n).castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      simp only [hlt, ↓reduceIte]
      rw [← hsa, hlast, faceMap_apply_succAbove, faceMap_apply_self, add_zero]

private theorem prismSimp_internal_cancel {n : ℕ} (i : Fin n) :
    (prismSimp i.castSucc).comp (faceMap i.castSucc.succ) =
      (prismSimp i.succ).comp (faceMap i.castSucc.succ) := by
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · apply Subtype.ext
    change ∑ j : Fin (n + 2), (if i.val < j.val then (faceMap i.castSucc.succ t).1 j else 0) =
      ∑ j : Fin (n + 2), (if i.val + 1 < j.val then (faceMap i.castSucc.succ t).1 j else 0)
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i.val < j.val <;> by_cases h2 : i.val + 1 < j.val <;> simp [h1, h2]
    · have hj : j = i.castSucc.succ := Fin.ext (by simp; omega)
      rw [hj, faceMap_apply_self]
    · omega
  · apply Subtype.ext; funext k
    change (if k < i.castSucc then (faceMap i.castSucc.succ t).1 k.castSucc
      else if k = i.castSucc then
        (faceMap i.castSucc.succ t).1 i.castSucc.castSucc +
        (faceMap i.castSucc.succ t).1 i.castSucc.succ
      else (faceMap i.castSucc.succ t).1 k.succ) =
      (if k < i.succ then (faceMap i.castSucc.succ t).1 k.castSucc
      else if k = i.succ then
        (faceMap i.castSucc.succ t).1 i.succ.castSucc +
        (faceMap i.castSucc.succ t).1 i.succ.succ
      else (faceMap i.castSucc.succ t).1 k.succ)
    have hself : (faceMap i.castSucc.succ t).1 i.castSucc.succ = 0 := faceMap_apply_self _ _
    have heq_idx : i.succ.castSucc = i.castSucc.succ := Fin.ext (by simp)
    by_cases h1 : k < i.castSucc
    · have h2 : k < i.succ := lt_trans h1 (Fin.castSucc_lt_succ (i := i))
      simp [h1, h2]
    · by_cases h2 : k = i.castSucc
      · subst h2
        have h3 : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
        simp [h3, hself]
      · by_cases h3 : k = i.succ
        · subst h3
          simp [h1, h2, heq_idx, hself]
        · have hnlt : ¬ k < i.succ := by
            intro hlt
            have : k.val < i.val + 1 := hlt
            have : i.val < k.val := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm fun h => h2 (Fin.ext (by simp [h])))
            omega
          simp [h1, h2, h3, hnlt]

private theorem prismSimp_face_lt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 2)} (h : j < i) :
    (prismSimp i).comp (faceMap j.castSucc) =
      (ContinuousMap.prodMap (ContinuousMap.id I) (faceMap j)).comp
        (prismSimp (⟨i.val - 1, by omega⟩ : Fin (n + 1))) := by
  let i' : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hi_val : i.val = i'.val + 1 := by simp [i']; omega
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · apply Subtype.ext
    change ∑ m : Fin (n + 3), (if i.val < m.val then (faceMap j.castSucc t).1 m else 0) =
      ∑ r : Fin (n + 2), (if i'.val < r.val then t.1 r else 0)
    rw [Fin.sum_univ_succAbove _ j.castSucc]
    rw [faceMap_apply_self]; simp only [ite_self, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [faceMap_apply_succAbove]
    have hiff : i.val < (j.castSucc.succAbove r).val ↔ i'.val < r.val := by
      by_cases hr : r < j
      · have h1 : (j.castSucc.succAbove r).val = r.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show r.castSucc < j.castSucc from hr)]; rfl
        have hjlt : j.val < i.val := h
        have hrlt : r.val < j.val := hr
        rw [h1]; omega
      · have h1 : (j.castSucc.succAbove r).val = r.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show j.castSucc ≤ r.castSucc from not_lt.mp hr)]; rfl
        rw [h1]; omega
    simp [hiff]
  · apply Subtype.ext; funext k
    change (if k < i then (faceMap j.castSucc t).1 k.castSucc
      else if k = i then (faceMap j.castSucc t).1 i.castSucc + (faceMap j.castSucc t).1 i.succ
      else (faceMap j.castSucc t).1 k.succ) =
      (faceMap j (prismSimp i' t).2).1 k
    by_cases hkj : k = j
    · subst hkj
      rw [faceMap_apply_self]
      simp [h, faceMap_apply_self]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [faceMap_apply_succAbove]
      have hr_iff_lt : j.succAbove r < i ↔ r < i' := by
        by_cases hr : r.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
          have : r.val < j.val := hr
          have : j.val < i.val := h
          show r.val < i.val ↔ r.val < i'.val; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
          show r.val + 1 < i.val ↔ r.val < i'.val; omega
      have hr_iff_eq : j.succAbove r = i ↔ r = i' := by
        by_cases hr : r.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
          have : r.val < j.val := hr
          have : j.val < i.val := h
          constructor
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · intro heq; have := congrArg Fin.val heq; dsimp only [i'] at this; omega
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
          constructor <;> (intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp at this ⊢; omega)
      change _ = (if r < i' then t.1 r.castSucc else if r = i' then t.1 i'.castSucc + t.1 i'.succ else t.1 r.succ)
      simp only [hr_iff_lt, hr_iff_eq]
      split_ifs with h1 h2
      · have hsa : j.castSucc.succAbove r.castSucc = (j.succAbove r).castSucc := by
          by_cases hr : r.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt _ _ hr,
              Fin.succAbove_of_castSucc_lt _ _ (show r.castSucc.castSucc < j.castSucc from hr)]
          · have hge : j ≤ r.castSucc := not_lt.mp hr
            rw [Fin.succAbove_of_le_castSucc _ _ hge,
              Fin.succAbove_of_le_castSucc _ _ (show j.castSucc ≤ r.castSucc.castSucc from hge)]
            rfl
        rw [← hsa, faceMap_apply_succAbove]
      · subst h2
        have hsa1 : j.castSucc.succAbove i'.castSucc = i.castSucc := by
          have hge : j.castSucc ≤ i'.castSucc.castSucc := by
            change j.val ≤ i'.val; have : j.val < i.val := h; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]; apply Fin.ext; simp; omega
        have hsa2 : j.castSucc.succAbove i'.succ = i.succ := by
          have hge : j.castSucc ≤ i'.succ.castSucc := by
            change j.val ≤ i'.val + 1; have : j.val < i.val := h; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]; apply Fin.ext; simp; omega
        rw [← hsa1, ← hsa2, faceMap_apply_succAbove, faceMap_apply_succAbove]
      · have hsa : j.castSucc.succAbove r.succ = (j.succAbove r).succ := by
          have hgt : i' < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          have hge : j ≤ r.castSucc := by
            change j.val ≤ r.val; have : j.val < i.val := h; have : i'.val < r.val := hgt; omega
          have hge2 : j.castSucc ≤ r.succ.castSucc := by
            change j.val ≤ r.val + 1; have : j.val < i.val := h; have : i'.val < r.val := hgt; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge2]
        rw [← hsa, faceMap_apply_succAbove]

private theorem prismSimp_face_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 2)} (h : i < j) :
    (prismSimp i).comp (faceMap j.succ) =
      (ContinuousMap.prodMap (ContinuousMap.id I) (faceMap j)).comp
        (prismSimp (⟨i.val, by omega⟩ : Fin (n + 1))) := by
  let i' : Fin (n + 1) := ⟨i.val, by omega⟩
  apply ContinuousMap.ext; intro t; apply Prod.ext
  · apply Subtype.ext
    change ∑ m : Fin (n + 3), (if i.val < m.val then (faceMap j.succ t).1 m else 0) =
      ∑ r : Fin (n + 2), (if i'.val < r.val then t.1 r else 0)
    rw [Fin.sum_univ_succAbove _ j.succ]
    rw [faceMap_apply_self]; simp only [ite_self, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [faceMap_apply_succAbove]
    have hiff : i.val < (j.succ.succAbove r).val ↔ i'.val < r.val := by
      by_cases hr : r.castSucc < j.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hr]; rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
        have hjlt : i.val < j.val := h
        have hrge : j.val + 1 ≤ r.val := not_lt.mp hr
        show i.val < r.val + 1 ↔ i.val < r.val; omega
    simp [hiff]
  · apply Subtype.ext; funext k
    change (if k < i then (faceMap j.succ t).1 k.castSucc
      else if k = i then (faceMap j.succ t).1 i.castSucc + (faceMap j.succ t).1 i.succ
      else (faceMap j.succ t).1 k.succ) =
      (faceMap j (prismSimp i' t).2).1 k
    by_cases hkj : k = j
    · subst hkj
      rw [faceMap_apply_self]
      have hnlt : ¬ k < i := not_lt.mpr h.le
      have hne : k ≠ i := h.ne'
      simp only [hnlt, hne, ↓reduceIte, faceMap_apply_self]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [faceMap_apply_succAbove]
      have hr_iff_lt : j.succAbove r < i ↔ r < i' := by
        by_cases hr : r.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt _ _ hr]; rfl
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
          have : i.val < j.val := h
          have : j.val ≤ r.val := not_lt.mp hr
          show r.val + 1 < i.val ↔ r.val < i.val; omega
      have hr_iff_eq : j.succAbove r = i ↔ r = i' := by
        by_cases hr : r.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
          constructor
          · intro heq; apply Fin.ext; exact congrArg (fun x : Fin (n + 2) => x.val) heq
          · intro heq; apply Fin.ext; exact congrArg (fun x : Fin (n + 1) => x.val) heq
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
          have : i.val < j.val := h
          have : j.val ≤ r.val := not_lt.mp hr
          constructor
          · intro heq; have := congrArg Fin.val heq; simp at this; omega
          · intro heq; have := congrArg Fin.val heq; dsimp only [i'] at this; omega
      change _ = (if r < i' then t.1 r.castSucc else if r = i' then t.1 i'.castSucc + t.1 i'.succ else t.1 r.succ)
      simp only [hr_iff_lt, hr_iff_eq]
      split_ifs with h1 h2
      · have hsa : j.succ.succAbove r.castSucc = (j.succAbove r).castSucc := by
          have hr : r.castSucc < j := by
            change r.val < j.val; have : r.val < i.val := h1; have : i.val < j.val := h; omega
          have hr2 : r.castSucc.castSucc < j.succ := by
            change r.val < j.val + 1; have : r.val < i.val := h1; have : i.val < j.val := h; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.succAbove_of_castSucc_lt _ _ hr2]
        rw [← hsa, faceMap_apply_succAbove]
      · subst h2
        have hsa1 : j.succ.succAbove i'.castSucc = i.castSucc := by
          have hlt : i'.castSucc.castSucc < j.succ := by
            change i.val < j.val + 1; have : i.val < j.val := h; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
        have hsa2 : j.succ.succAbove i'.succ = i.succ := by
          have hlt : i'.succ.castSucc < j.succ := by
            change i.val + 1 < j.val + 1; have : i.val < j.val := h; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact Fin.ext rfl
        rw [← hsa1, ← hsa2, faceMap_apply_succAbove, faceMap_apply_succAbove]
      · have hsa : j.succ.succAbove r.succ = (j.succAbove r).succ := by
          by_cases hr : r.castSucc < j
          · have hr2 : r.succ.castSucc < j.succ := by
              change r.val + 1 < j.val + 1; have : r.val < j.val := hr; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.succAbove_of_castSucc_lt _ _ hr2]
            exact Fin.ext rfl
          · have hge : j ≤ r.castSucc := not_lt.mp hr
            have hge2 : j.succ ≤ r.succ.castSucc := by
              change j.val + 1 ≤ r.val + 1; have : j.val ≤ r.val := hge; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge2]
        rw [← hsa, faceMap_apply_succAbove]

/-- Degree-0 prism boundary identity: `∂ (P_H c) = H₁# c + H₀# c`. -/
theorem bdry_prismOp_zero {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) (c : Chain 0 Y) :
    bdry (prismOp H c) = chainMap (hmtOne H) c + chainMap (hmtZero H) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]; abel
  | single σ a =>
    rw [prismOp, Finsupp.lsum_single]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    simp only [bdry_single, chainMap_single, ContinuousMap.comp_assoc]
    rw [Fin.sum_univ_two]
    have h0 := prismSimp_face_zero (n := 0)
    have h1 := prismSimp_face_last (n := 0)
    have h0' : (ContinuousMap.prodMap (ContinuousMap.id I) σ).comp ((prismSimp 0).comp (faceMap 0)) =
        (ContinuousMap.prodMk (ContinuousMap.const Y (1 : I)) (ContinuousMap.id Y)).comp σ := by
      rw [h0]; ext t <;> rfl
    have h1' : (ContinuousMap.prodMap (ContinuousMap.id I) σ).comp ((prismSimp 0).comp (faceMap 1)) =
        (ContinuousMap.prodMk (ContinuousMap.const Y (0 : I)) (ContinuousMap.id Y)).comp σ := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 1) = Fin.last 0 from rfl, h1]
      ext t <;> rfl
    simp only [hmtOne, hmtZero, ContinuousMap.comp_assoc, ← h0', ← h1']

/-- General prism chain-homotopy identity (Lemma B6): `∂(P_H c) + P_H(∂ c) = H₁# c + H₀# c`. -/
theorem bdry_prismOp {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) (c : Chain (n + 1) Y) :
    bdry (prismOp H c) + prismOp H (bdry c) = chainMap (hmtOne H) c + chainMap (hmtZero H) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    simp only [map_add]
    calc bdry (prismOp H c₁) + bdry (prismOp H c₂) + (prismOp H (bdry c₁) + prismOp H (bdry c₂))
        = (bdry (prismOp H c₁) + prismOp H (bdry c₁)) + (bdry (prismOp H c₂) + prismOp H (bdry c₂)) := by abel
      _ = (chainMap (hmtOne H) c₁ + chainMap (hmtZero H) c₁) +
          (chainMap (hmtOne H) c₂ + chainMap (hmtZero H) c₂) := by rw [h₁, h₂]
      _ = chainMap (hmtOne H) c₁ + chainMap (hmtOne H) c₂ +
          (chainMap (hmtZero H) c₁ + chainMap (hmtZero H) c₂) := by abel
  | single σ a =>
    -- Expand `bdry (prismOp H (single σ a))` over `(i, k) : Fin (n + 2) × Fin (n + 3)`
    let F : Fin (n + 2) → Fin (n + 3) → Chain (n + 1) Z := fun i k =>
      Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id I) σ).comp
        ((prismSimp i).comp (faceMap k)))) a
    have hL : bdry (prismOp H (Finsupp.single σ a)) = ∑ i : Fin (n + 2), ∑ k : Fin (n + 3), F i k := by
      simp only [prismOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        bdry_single, ContinuousMap.comp_assoc, F]
    have hR : prismOp H (bdry (Finsupp.single σ a)) =
        ∑ j : Fin (n + 2), ∑ r : Fin (n + 1),
          Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id I) (σ.comp (faceMap j))).comp
            (prismSimp r))) a := by
      simp only [bdry_single, map_sum, prismOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
    -- Split `∑ i, ∑ k, F i k` into 4 disjoint classes of `(i, k)`:
    -- (1) `(0, 0)` = `H₁# σ`, `(last, last)` = `H₀# σ`
    -- (2) internal faces `k = i.succ` (`i < last`) paired with `(i+1, i.succ)` — cancel mod 2!
    -- (3) `k < i` (`k = j.castSucc`, `j < i`) matches `(j, i - 1)` in `hR`
    -- (4) `k > i + 1` (`k = j.succ`, `i < j`) matches `(j, i)` in `hR`
    have hprod_split : ∑ p : Fin (n + 2) × Fin (n + 3), F p.1 p.2 =
        F 0 0 + F (Fin.last (n + 1)) (Fin.last (n + 2)) +
        prismOp H (bdry (Finsupp.single σ a)) := by
      -- Partition `Fin (n + 2) × Fin (n + 3)` into:
      -- `S_end = {(0, 0), (last, last)}`, `S_int = {k = i.val ∧ i > 0} ∪ {k = i.val + 1 ∧ i < last}`,
      -- `S_lt = {k.val < i.val}`, `S_gt = {i.val + 1 < k.val}`
      let S_end : Finset (Fin (n + 2) × Fin (n + 3)) := {(0, 0), (Fin.last (n + 1), Fin.last (n + 2))}
      let S_int : Finset (Fin (n + 2) × Fin (n + 3)) :=
        Finset.univ.filter fun p =>
          (p.2.val = p.1.val ∧ 0 < p.1.val) ∨ (p.2.val = p.1.val + 1 ∧ p.1.val < n + 1)
      let S_lt : Finset (Fin (n + 2) × Fin (n + 3)) :=
        Finset.univ.filter fun p => p.2.val < p.1.val
      let S_gt : Finset (Fin (n + 2) × Fin (n + 3)) :=
        Finset.univ.filter fun p => p.1.val + 1 < p.2.val
      have huniv : Finset.univ = S_end ∪ (S_int ∪ (S_lt ∪ S_gt)) := by
        ext ⟨i, k⟩
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, true_and, true_iff, S_end, S_int, S_lt, S_gt, Prod.mk.injEq]
        by_cases hlt : k.val < i.val
        · exact Or.inr (Or.inr (Or.inl hlt))
        by_cases hgt : i.val + 1 < k.val
        · exact Or.inr (Or.inr (Or.inr hgt))
        by_cases heq0 : k.val = i.val
        · by_cases hi0 : i.val = 0
          · exact Or.inl (Or.inl ⟨Fin.ext hi0, Fin.ext (by change k.val = 0; omega)⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨heq0, by omega⟩))
        · have heq1 : k.val = i.val + 1 := by omega
          by_cases hil : i.val = n + 1
          · exact Or.inl (Or.inr ⟨Fin.ext hil, Fin.ext (by simp; omega)⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨heq1, by omega⟩))
      have hd1 : Disjoint S_end (S_int ∪ (S_lt ∪ S_gt)) := by
        rw [Finset.disjoint_left]; rintro ⟨i, k⟩ h1 h2
        simp only [S_end, S_int, S_lt, S_gt, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h2
      have hd2 : Disjoint S_int (S_lt ∪ S_gt) := by
        rw [Finset.disjoint_left]; rintro ⟨i, k⟩ h1 h2
        simp only [S_int, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hd3 : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; rintro ⟨i, k⟩ h1 h2
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
      -- Sum on `S_end`
      have hSend : ∑ p ∈ S_end, F p.1 p.2 = F 0 0 + F (Fin.last (n + 1)) (Fin.last (n + 2)) := by
        refine Finset.sum_pair ?_
        intro heq
        have := congrArg (fun p : Fin (n + 2) × Fin (n + 3) => p.1.val) heq
        simp at this
      -- Sum on `S_int` = 0 via involution swapping `(i.castSucc, i.castSucc.succ) ↔ (i.succ, i.castSucc.succ)`
      have hSint : ∑ p ∈ S_int, F p.1 p.2 = 0 := by
        rw [← Finset.sum_coe_sort S_int]
        let τ : S_int → S_int := fun p =>
          if h : p.1.2.val = p.1.1.val then
            ⟨(⟨p.1.1.val - 1, by
                have := (Finset.mem_filter.mp p.2).2; omega⟩, p.1.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by
                have := (Finset.mem_filter.mp p.2).2; dsimp only; omega, by
                have := (Finset.mem_filter.mp p.2).2; dsimp only; omega⟩⟩⟩
          else
            ⟨(⟨p.1.1.val + 1, by
                have := (Finset.mem_filter.mp p.2).2; omega⟩, p.1.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by
                have := (Finset.mem_filter.mp p.2).2; dsimp only; omega,
                Nat.succ_pos _⟩⟩⟩
        refine sum_eq_zero_of_involution finsupp_zmod2_add_self τ ?_ ?_ _ ?_
        · rintro ⟨⟨i, k⟩, hp⟩
          have hmem := (Finset.mem_filter.mp hp).2
          dsimp only at hmem
          simp only [τ]
          split_ifs with h1 h2 h3
          · exfalso; dsimp only at h2; omega
          · apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; dsimp only; omega
            · rfl
          · apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; dsimp only; omega
            · rfl
          · exfalso; dsimp only at h3; omega
        · rintro ⟨⟨i, k⟩, hp⟩ heq
          have hmem := (Finset.mem_filter.mp hp).2
          dsimp only at hmem
          simp only [τ] at heq
          split_ifs at heq with h1
          · have hval := congrArg (fun x : S_int => x.1.1.val) heq
            dsimp only at hval; omega
          · have hval := congrArg (fun x : S_int => x.1.1.val) heq
            dsimp only at hval; omega
        · rintro ⟨⟨i, k⟩, hp⟩
          have hmem := (Finset.mem_filter.mp hp).2
          dsimp only at hmem
          simp only [τ, F]
          split_ifs with h1
          · let i0 : Fin (n + 1) := ⟨i.val - 1, by omega⟩
            have hi_eq : i = i0.succ := Fin.ext (by simp [i0]; omega)
            have hk_eq : k = i0.castSucc.succ := Fin.ext (by simp [i0]; omega)
            have hi0_eq : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = i0.castSucc := Fin.ext rfl
            have hface : (prismSimp (⟨i.val - 1, by omega⟩ : Fin (n + 2))).comp (faceMap k) =
                (prismSimp i).comp (faceMap k) := by
              rw [hi0_eq, hi_eq, hk_eq]
              exact prismSimp_internal_cancel i0
            dsimp only
            rw [hface]
          · let i0 : Fin (n + 1) := ⟨i.val, by omega⟩
            have hi_eq : i = i0.castSucc := Fin.ext rfl
            have hk_eq : k = i0.castSucc.succ := Fin.ext (by simp [i0]; omega)
            have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i0.succ := Fin.ext rfl
            have hface : (prismSimp (⟨i.val + 1, by omega⟩ : Fin (n + 2))).comp (faceMap k) =
                (prismSimp i).comp (faceMap k) := by
              rw [hi1_eq, hi_eq, hk_eq]
              exact (prismSimp_internal_cancel i0).symm
            dsimp only
            rw [hface]
      -- Sum on `S_lt ∪ S_gt` matches `prismOp H (bdry (single σ a))`!
      have hS_rest : ∑ p ∈ S_lt, F p.1 p.2 + ∑ p ∈ S_gt, F p.1 p.2 =
          prismOp H (bdry (Finsupp.single σ a)) := by
        rw [hR, ← Finset.sum_product']
        let R_lt := (Finset.univ : Finset (Fin (n + 2) × Fin (n + 1))).filter fun p => p.1.val ≤ p.2.val
        let R_gt := (Finset.univ : Finset (Fin (n + 2) × Fin (n + 1))).filter fun p => p.2.val < p.1.val
        have hRuniv : (Finset.univ : Finset (Fin (n + 2) × Fin (n + 1))) = R_lt ∪ R_gt := by
          ext ⟨j, r⟩; simp [R_lt, R_gt, le_or_gt]
        have hRdisj : Disjoint R_lt R_gt := by
          rw [Finset.disjoint_left]; rintro ⟨j, r⟩ h1 h2
          simp only [R_lt, R_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hprod_eq : Finset.univ ×ˢ Finset.univ = (Finset.univ : Finset (Fin (n + 2) × Fin (n + 1))) := by
          ext p; simp
        rw [hprod_eq, hRuniv, Finset.sum_union hRdisj]
        congr 1
        · -- `S_lt` ↔ `R_lt` via `(i, k) ↦ (⟨k.val, ...⟩, ⟨i.val - 1, ...⟩)`
          refine Finset.sum_bij (fun p hp =>
            (⟨p.2.val, by have := (Finset.mem_filter.mp hp).2; omega⟩,
             ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
          · intro p hp; have hlt := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
          · rintro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
            have hl₁ : k₁.val < i₁.val := (Finset.mem_filter.mp h₁).2
            have hl₂ : k₂.val < i₂.val := (Finset.mem_filter.mp h₂).2
            have h1 : k₁.val = k₂.val :=
              congrArg (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val) heq
            have h2 : i₁.val - 1 = i₂.val - 1 :=
              congrArg (fun p : Fin (n + 2) × Fin (n + 1) => p.2.val) heq
            exact congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (by omega))
          · rintro ⟨j, r⟩ hr
            have hle := (Finset.mem_filter.mp hr).2; dsimp only at hle
            refine ⟨(r.succ, j.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
            apply Prod.ext <;> apply Fin.ext <;> simp
          · rintro ⟨i, k⟩ hp
            have hlt := (Finset.mem_filter.mp hp).2; dsimp only at hlt
            let j : Fin (n + 2) := ⟨k.val, by omega⟩
            have hk_eq : k = j.castSucc := Fin.ext rfl
            have hji : j < i := hlt
            simp only [F, hk_eq, prismSimp_face_lt hji]
            rfl
        · -- `S_gt` ↔ `R_gt` via `(i, k) ↦ (⟨k.val - 1, ...⟩, ⟨i.val, ...⟩)`
          refine Finset.sum_bij (fun p hp =>
            (⟨p.2.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
             ⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
          · intro p hp; have hgt := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
          · rintro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
            have hg₁ : i₁.val + 1 < k₁.val := (Finset.mem_filter.mp h₁).2
            have hg₂ : i₂.val + 1 < k₂.val := (Finset.mem_filter.mp h₂).2
            have h1 : k₁.val - 1 = k₂.val - 1 :=
              congrArg (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val) heq
            have h2 : i₁.val = i₂.val :=
              congrArg (fun p : Fin (n + 2) × Fin (n + 1) => p.2.val) heq
            exact congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (by omega))
          · rintro ⟨j, r⟩ hr
            have hlt := (Finset.mem_filter.mp hr).2; dsimp only at hlt
            refine ⟨(r.castSucc, j.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
            apply Prod.ext <;> apply Fin.ext <;> simp
          · rintro ⟨i, k⟩ hp
            have hgt := (Finset.mem_filter.mp hp).2; dsimp only at hgt
            let j : Fin (n + 2) := ⟨k.val - 1, by omega⟩
            have hk_eq : k = j.succ := Fin.ext (by simp [j]; omega)
            have hij : i < j := by show i.val < k.val - 1; omega
            simp only [F, hk_eq, prismSimp_face_gt hij]
            rfl
      rw [hSend, hSint, zero_add, hS_rest]
    rw [hL, ← Fintype.sum_prod_type', hprod_split]
    have hcancel : ∀ x y : Chain (n + 1) Z, x + y + y = x := fun x y => by
      rw [add_assoc, finsupp_zmod2_add_self, add_zero]
    rw [hcancel]
    have h0 : F 0 0 = chainMap (hmtOne H) (Finsupp.single σ a) := by
      simp only [F, chainMap_single, hmtOne, ContinuousMap.comp_assoc]
      congr 2; rw [prismSimp_face_zero]; ext t <;> rfl
    have h1 : F (Fin.last (n + 1)) (Fin.last (n + 2)) = chainMap (hmtZero H) (Finsupp.single σ a) := by
      simp only [F, chainMap_single, hmtZero, ContinuousMap.comp_assoc]
      congr 2; rw [prismSimp_face_last]; ext t <;> rfl
    rw [h0, h1]

theorem prismOp_mem_subspaceChains {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} {H : C(I × Y, Z)} (hH : ∀ t : I, ∀ y ∈ A, H (t, y) ∈ B)
    {c : Chain n Y} (hc : c ∈ subspaceChains n A) :
    prismOp H c ∈ subspaceChains (n + 1) B := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  simp only [prismOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun i _ => single_mem_subspaceChains fun t => ?_
  exact hH _ _ (mem_subspaceChains.mp hc σ hσ _)

/-- **Lemma B6 (homotopy invariance of relative homology):** homotopic maps of pairs induce
equal maps on `RelHomology`. -/
theorem relMap_homotopy {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (H : C(I × Y, Z))
    (hH : ∀ t : I, ∀ y ∈ A, H (t, y) ∈ B) :
    relMap (n := n) (hmtZero H) (hH 0) = relMap (n := n) (hmtOne H) (hH 1) := by
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    cases n with
    | zero =>
      refine ⟨prismOp H c.1, 0, Submodule.zero_mem _, ?_⟩
      change chainMap (hmtZero H) c.1 - chainMap (hmtOne H) c.1 = bdry (prismOp H c.1) + 0
      rw [sub_eq_add_neg, finsupp_zmod2_neg_eq, add_zero, bdry_prismOp_zero, add_comm]
    | succ k =>
      refine ⟨prismOp H c.1, prismOp H (bdry c.1), prismOp_mem_subspaceChains hH c.2, ?_⟩
      change chainMap (hmtZero H) c.1 - chainMap (hmtOne H) c.1 =
        bdry (prismOp H c.1) + prismOp H (bdry c.1)
      rw [sub_eq_add_neg, finsupp_zmod2_neg_eq, bdry_prismOp]
      exact add_comm _ _

/-- **Lemma B6 (homotopy invariance of reduced homology):** homotopic maps induce equal maps
on `RedHomology`. -/
theorem redMap_homotopy {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) :
    redMap (n := n) (hmtZero H) = redMap (n := n) (hmtOne H) := by
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    cases n with
    | zero =>
      refine ⟨prismOp H c.1, ?_⟩
      change chainMap (hmtZero H) c.1 - chainMap (hmtOne H) c.1 = bdry (prismOp H c.1)
      rw [sub_eq_add_neg, finsupp_zmod2_neg_eq, bdry_prismOp_zero, add_comm]
    | succ k =>
      refine ⟨prismOp H c.1, ?_⟩
      change chainMap (hmtZero H) c.1 - chainMap (hmtOne H) c.1 = bdry (prismOp H c.1)
      have hc0 : bdry c.1 = 0 := c.2
      rw [sub_eq_add_neg, finsupp_zmod2_neg_eq]
      have h := bdry_prismOp H c.1
      rw [hc0, map_zero, add_zero] at h
      rw [h]
      exact add_comm _ _

/-- Reduced homology of a contractible space vanishes in every degree. -/
theorem redHomology_eq_zero_of_contractible {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y₀ : Y) (H : C(I × Y, Y)) (hH0 : ∀ y, H (0, y) = y) (hH1 : ∀ y, H (1, y) = y₀)
    (x : RedHomology n Y) : x = 0 := by
  have h0_eq : hmtZero H = ContinuousMap.id Y := by ext y; exact hH0 y
  have h1_eq : hmtOne H = ContinuousMap.const Y y₀ := by ext y; exact hH1 y
  have heq : redMap (n := n) (ContinuousMap.id Y) x = redMap (n := n) (ContinuousMap.const Y y₀) x := by
    rw [← h0_eq, ← h1_eq]; exact congrArg (fun f => f x) (redMap_homotopy H)
  rw [redMap_id] at heq
  rw [heq]
  -- Every reduced cycle in a constant-image chain bounds!
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk _ = (0 : RedHomology n Y)
    rw [Submodule.Quotient.mk_eq_zero]
    let ptSimp : ∀ k, SingSimplex k Y := fun k => ContinuousMap.const (Simplex k) y₀
    have hconst : ∀ (k : ℕ) (z : Chain k Y),
        chainMap (ContinuousMap.const Y y₀) z =
          Finsupp.single (ptSimp k)
            (Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) z) := by
      intro k z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, Finsupp.single_add]
      | single σ a =>
        rw [chainMap_single, Finsupp.lsum_single]; rfl
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      change chainMap (ContinuousMap.const Y y₀) c.1 = bdry 0
      rw [hconst 0 c.1, map_zero]
      have haug : Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) c.1 = 0 := c.2
      rw [haug, Finsupp.single_zero]
    | succ k =>
      have hbdry_pt : ∀ m, bdry (Finsupp.single (ptSimp (m + 1)) (1 : ZMod 2)) =
          if Even m then 0 else Finsupp.single (ptSimp m) 1 := by
        intro m
        rw [bdry_single]
        have hcomp : ∀ i : Fin (m + 2), (ptSimp (m + 1)).comp (faceMap i) = ptSimp m := fun _ => rfl
        simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Finsupp.smul_single, nsmul_eq_mul, mul_one]
        by_cases he : Even m
        · obtain ⟨r, rfl⟩ := he
          have : ((r + r + 2 : ℕ) : ZMod 2) = 0 := by
            push_cast; rw [show (2 : ZMod 2) = 0 by decide, add_zero, zmod2_add_self]
          simp [show Even (r + r) from ⟨r, rfl⟩, this]
        · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
          have : ((2 * r + 1 + 2 : ℕ) : ZMod 2) = 1 := by
            push_cast; rw [show (2 : ZMod 2) = 0 by decide]; ring
          simp [hr, this]
      set coeff := Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) c.1
      have hcm : chainMap (ContinuousMap.const Y y₀) c.1 = Finsupp.single (ptSimp (k + 1)) coeff :=
        hconst (k + 1) c.1
      change ∃ b, chainMap (ContinuousMap.const Y y₀) c.1 = bdry b
      rw [hcm]
      by_cases hodd : Even (k + 1)
      · -- `k + 1` is even → `k` is odd → `bdry (ptSimp (k + 1)) = ptSimp k ≠ 0`, so `bdry c = 0` forces `coeff = 0`!
        have hbdry0 : bdry (Finsupp.single (ptSimp (k + 1)) coeff) = 0 := by
          rw [← hcm, bdry_chainMap, c.2, map_zero]
        have hcoeff_smul : Finsupp.single (ptSimp (k + 1)) coeff =
            coeff • Finsupp.single (ptSimp (k + 1)) (1 : ZMod 2) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hcoeff_smul, map_smul, hbdry_pt k] at hbdry0
        have hne_even : ¬ Even k := by
          obtain ⟨r, hr⟩ := hodd; intro ⟨s, hs⟩; omega
        simp only [hne_even, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one] at hbdry0
        have hc0 : coeff = 0 := by
          have := congrArg (fun f : Chain k Y => f (ptSimp k)) hbdry0
          simpa using this
        exact ⟨0, by rw [hc0, Finsupp.single_zero, map_zero]⟩
      · -- `k + 1` is odd → `bdry (ptSimp (k + 2)) = ptSimp (k + 1)`!
        refine ⟨coeff • Finsupp.single (ptSimp (k + 2)) (1 : ZMod 2), ?_⟩
        rw [map_smul, hbdry_pt (k + 1)]
        simp [hodd, Finsupp.smul_single]

/-! ### Lemma B6, Part 2: Affine Barycentric Subdivision and Small Chains -/

/-- Formal `ZMod 2`-linear combinations of affine `k`-simplices inside `Simplex n`. -/
abbrev AffChain (k n : ℕ) : Type := (Fin (k + 1) → Simplex n) →₀ ZMod 2

/-- Affine boundary `∂_aff : AffChain (k + 1) n →ₗ[ZMod 2] AffChain k n`. -/
noncomputable def affBdry {k n : ℕ} : AffChain (k + 1) n →ₗ[ZMod 2] AffChain k n :=
  Finsupp.lsum (ZMod 2) fun v =>
    { toFun := fun a => ∑ i : Fin (k + 2), Finsupp.single (fun j => v (i.succAbove j)) a
      map_add' := fun a b => by simp [Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finsupp.smul_single, Finset.smul_sum] }

theorem affBdry_single {k n : ℕ} (v : Fin (k + 2) → Simplex n) (a : ZMod 2) :
    affBdry (Finsupp.single v a) = ∑ i : Fin (k + 2), Finsupp.single (fun j => v (i.succAbove j)) a := by
  simp [affBdry]

theorem affBdry_affBdry {k n : ℕ} (c : AffChain (k + 2) n) : affBdry (affBdry c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single v a =>
    simp only [affBdry_single, map_sum, ← Fintype.sum_prod_type']
    let τ : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
      if h : p.1.val ≤ p.2.val then (p.2.succ, ⟨p.1.val, by omega⟩)
      else (p.2.castSucc, ⟨p.1.val - 1, by omega⟩)
    refine sum_eq_zero_of_involution finsupp_zmod2_add_self τ ?_ ?_ _ ?_
    · rintro ⟨i, j⟩; simp only [τ]; split_ifs with h1 h2 h3
      · exfalso; simp at h2; omega
      · apply Prod.ext
        · apply Fin.ext; simp
        · apply Fin.ext; simp
      · apply Prod.ext
        · apply Fin.ext; simp; omega
        · apply Fin.ext; simp
      · exfalso; simp at h3; omega
    · rintro ⟨i, j⟩ heq; simp only [τ] at heq; split_ifs at heq with h1
      · have := congrArg (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val) heq; simp at this; omega
      · have := congrArg (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val) heq; simp at this; omega
    · rintro ⟨i, j⟩; simp only [τ]; split_ifs with h1
      · congr 1; funext m; congr 1
        have hij : (⟨i.val, by omega⟩ : Fin (k + 2)) ≤ j := h1
        have hi : (⟨i.val, by omega⟩ : Fin (k + 2)).castSucc = i := Fin.ext rfl
        dsimp only
        have hcomp := fin_succAbove_succAbove_of_le hij m
        rwa [hi] at hcomp
      · congr 1; funext m; congr 1
        have hji : j ≤ (⟨i.val - 1, by omega⟩ : Fin (k + 2)) := by
          change j.val ≤ i.val - 1; omega
        have hi : (⟨i.val - 1, by omega⟩ : Fin (k + 2)).succ = i := Fin.ext (by simp; omega)
        dsimp only
        have hcomp := (fin_succAbove_succAbove_of_le hji m).symm
        rwa [hi] at hcomp

/-- Affine cone operator `K_p : AffChain k n →ₗ[ZMod 2] AffChain (k + 1) n`, prepending vertex `p`. -/
noncomputable def affCone {k n : ℕ} (p : Simplex n) : AffChain k n →ₗ[ZMod 2] AffChain (k + 1) n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun v : Fin (k + 1) → Simplex n => (Fin.cons (α := fun _ => Simplex n) p v))

theorem affCone_single {k n : ℕ} (p : Simplex n) (v : Fin (k + 1) → Simplex n) (a : ZMod 2) :
    affCone p (Finsupp.single v a) = Finsupp.single (Fin.cons (α := fun _ => Simplex n) p v) a :=
  Finsupp.mapDomain_single

theorem affBdry_affCone_zero {n : ℕ} (p : Simplex n) (c : AffChain 0 n) :
    affBdry (affCone p c) =
      c + Finsupp.single (fun _ : Fin 1 => p)
        (Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, Finsupp.single_add]; abel
  | single v a =>
    rw [affCone_single, affBdry_single, Fin.sum_univ_two, Finsupp.lsum_single]
    have h0 : (fun j : Fin 1 => Fin.cons (α := fun _ => Simplex n) p v ((0 : Fin 2).succAbove j)) = v := by
      funext j; simp
    have h1 : (fun j : Fin 1 => Fin.cons (α := fun _ => Simplex n) p v ((1 : Fin 2).succAbove j)) =
        (fun _ => p) := by
      funext j; fin_cases j; simp [Fin.succAbove]
    rw [h0, h1]; rfl

theorem affBdry_affCone_succ {k n : ℕ} (p : Simplex n) (c : AffChain (k + 1) n) :
    affBdry (affCone p c) = c + affCone p (affBdry c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]; abel
  | single v a =>
    rw [affCone_single, affBdry_single, Fin.sum_univ_succ, affBdry_single, map_sum]
    have h0 : (fun j : Fin (k + 2) => Fin.cons (α := fun _ => Simplex n) p v ((0 : Fin (k + 3)).succAbove j)) = v := by
      funext j; simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [affCone_single]
    congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · simp [Fin.succAbove_of_castSucc_lt _ _ (show (0 : Fin (k + 2)).castSucc < i.succ from Fin.succ_pos i)]
    · intro m; simp [Fin.succ_succAbove_succ]

/-- Recursive affine barycentric subdivision `S_aff : AffChain k n →ₗ[ZMod 2] AffChain k n`. -/
noncomputable def affSubdiv : (k : ℕ) → {n : ℕ} → AffChain k n →ₗ[ZMod 2] AffChain k n
  | 0, _ => LinearMap.id
  | k + 1, _ =>
    Finsupp.lsum (ZMod 2) fun v =>
      { toFun := fun a => affCone (barycenter v) (affSubdiv k (affBdry (Finsupp.single v a)))
        map_add' := fun a b => by simp [Finsupp.single_add]
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, ← Finsupp.smul_single, map_smul] }

theorem affSubdiv_zero {n : ℕ} (c : AffChain 0 n) : affSubdiv 0 c = c := rfl

theorem affSubdiv_succ_single {k n : ℕ} (v : Fin (k + 2) → Simplex n) (a : ZMod 2) :
    affSubdiv (k + 1) (Finsupp.single v a) =
      affCone (barycenter v) (affSubdiv k (affBdry (Finsupp.single v a))) := by
  simp [affSubdiv]

theorem affSubdiv_aug_zero {n : ℕ} (c : AffChain 0 n) :
    Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) (affSubdiv 0 c) =
      Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) c := rfl

theorem affBdry_affSubdiv : ∀ (k : ℕ) {n : ℕ} (c : AffChain (k + 1) n),
    affBdry (affSubdiv (k + 1) c) = affSubdiv k (affBdry c)
  | 0, n, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
    | single v a =>
      rw [affSubdiv_succ_single, affSubdiv_zero, affBdry_affCone_zero]
      have haug : Finsupp.lsum (ZMod 2) (fun _ => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2))
          (affBdry (Finsupp.single v a)) = 0 := by
        rw [affBdry_single, Fin.sum_univ_two, map_add, Finsupp.lsum_single, Finsupp.lsum_single]
        exact zmod2_add_self a
      rw [haug, Finsupp.single_zero, add_zero]
  | k + 1, n, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
    | single v a =>
      rw [affSubdiv_succ_single, affBdry_affCone_succ, affBdry_affSubdiv k,
        affBdry_affBdry, map_zero, map_zero, add_zero]

/-- Recursive affine chain homotopy `H_aff : AffChain k n →ₗ[ZMod 2] AffChain (k + 1) n`
between `id` and `affSubdiv`. -/
noncomputable def affHomotopy : (k : ℕ) → {n : ℕ} → AffChain k n →ₗ[ZMod 2] AffChain (k + 1) n
  | 0, _ => 0
  | k + 1, _ =>
    Finsupp.lsum (ZMod 2) fun v =>
      { toFun := fun a =>
          affCone (barycenter v)
            (Finsupp.single v a + affSubdiv (k + 1) (Finsupp.single v a) +
              affHomotopy k (affBdry (Finsupp.single v a)))
        map_add' := fun a b => by
          simp only [Finsupp.single_add, map_add]; abel
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, ← Finsupp.smul_single, map_smul, ← smul_add] }

theorem affHomotopy_zero {n : ℕ} (c : AffChain 0 n) : affHomotopy 0 c = 0 := rfl

theorem affHomotopy_succ_single {k n : ℕ} (v : Fin (k + 2) → Simplex n) (a : ZMod 2) :
    affHomotopy (k + 1) (Finsupp.single v a) =
      affCone (barycenter v)
        (Finsupp.single v a + affSubdiv (k + 1) (Finsupp.single v a) +
          affHomotopy k (affBdry (Finsupp.single v a))) := by
  simp [affHomotopy]

theorem affBdry_affHomotopy : ∀ (k : ℕ) {n : ℕ} (c : AffChain (k + 1) n),
    affBdry (affHomotopy (k + 1) c) + affHomotopy k (affBdry c) =
      c + affSubdiv (k + 1) c
  | 0, n, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc affBdry (affHomotopy 1 c₁) + affBdry (affHomotopy 1 c₂) +
            (affHomotopy 0 (affBdry c₁) + affHomotopy 0 (affBdry c₂))
          = (affBdry (affHomotopy 1 c₁) + affHomotopy 0 (affBdry c₁)) +
            (affBdry (affHomotopy 1 c₂) + affHomotopy 0 (affBdry c₂)) := by abel
        _ = (c₁ + affSubdiv 1 c₁) + (c₂ + affSubdiv 1 c₂) := by rw [h₁, h₂]
        _ = c₁ + c₂ + (affSubdiv 1 c₁ + affSubdiv 1 c₂) := by abel
    | single v a =>
      rw [affHomotopy_succ_single, affHomotopy_zero, add_zero, add_zero, affBdry_affCone_succ,
        map_add, affBdry_affSubdiv 0, affSubdiv_zero, finsupp_zmod2_add_self, map_zero, add_zero]
  | k + 1, n, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ =>
      simp only [map_add]
      calc affBdry (affHomotopy (k + 2) c₁) + affBdry (affHomotopy (k + 2) c₂) +
            (affHomotopy (k + 1) (affBdry c₁) + affHomotopy (k + 1) (affBdry c₂))
          = (affBdry (affHomotopy (k + 2) c₁) + affHomotopy (k + 1) (affBdry c₁)) +
            (affBdry (affHomotopy (k + 2) c₂) + affHomotopy (k + 1) (affBdry c₂)) := by abel
        _ = (c₁ + affSubdiv (k + 2) c₁) + (c₂ + affSubdiv (k + 2) c₂) := by rw [h₁, h₂]
        _ = c₁ + c₂ + (affSubdiv (k + 2) c₁ + affSubdiv (k + 2) c₂) := by abel
    | single v a =>
      rw [affHomotopy_succ_single, affBdry_affCone_succ]
      have hcycle : affBdry (Finsupp.single v a + affSubdiv (k + 1 + 1) (Finsupp.single v a) +
          affHomotopy (k + 1) (affBdry (Finsupp.single v a))) = 0 := by
        rw [map_add, map_add, affBdry_affSubdiv (k + 1)]
        have ih := affBdry_affHomotopy k (affBdry (Finsupp.single v a))
        rw [affBdry_affBdry, map_zero, add_zero] at ih
        rw [ih, finsupp_zmod2_add_self]
      rw [hcycle, map_zero, add_zero,
        add_assoc (Finsupp.single v a + affSubdiv (k + 1 + 1) (Finsupp.single v a)),
        finsupp_zmod2_add_self, add_zero]

/-- Every simplex in `affSubdiv k (single v 1)` has all vertices in `range (affSimp v)` and
diameter at most `(k / (k + 1)) * D`. -/
theorem affSubdiv_mem_hull_and_diam : ∀ (k : ℕ) {n : ℕ} (v : Fin (k + 1) → Simplex n)
    {D : ℝ} (_hD : 0 ≤ D) (_hv : ∀ i j, dist (v i) (v j) ≤ D),
    ∀ w ∈ (affSubdiv k (Finsupp.single v 1)).support,
      (∀ i, ∃ t : Simplex k, w i = affSimp v t) ∧
      (∀ i j, dist (w i) (w j) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, _, v, D, hD, _, w, hw => by
    rw [affSubdiv_zero] at hw
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rcases hweq.symm with rfl
    refine ⟨fun i => ⟨simplexVert i, (affSimp_vert v i).symm⟩, fun i j => ?_⟩
    fin_cases i; fin_cases j; simp
  | k + 1, n, v, D, hD, hv, w, hw => by
    rw [affSubdiv_succ_single, affBdry_single, map_sum, map_sum] at hw
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw) with ⟨faceIdx, -, hw_face⟩
    rw [affCone] at hw_face
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw_face) with ⟨u, hu_supp, rfl⟩
    let vFace : Fin (k + 1) → Simplex n := fun j => v (faceIdx.succAbove j)
    have hvFace : ∀ i j, dist (vFace i) (vFace j) ≤ D := fun i j => hv _ _
    obtain ⟨hu_hull, hu_diam⟩ := affSubdiv_mem_hull_and_diam k vFace hD hvFace u hu_supp
    have hfac_le : ((k : ℝ) / ((k : ℝ) + 1)) * D ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcons_hull : ∀ i : Fin (k + 2), ∃ t : Simplex (k + 1),
        Fin.cons (α := fun _ => Simplex n) (barycenter v) u i = affSimp v t := by
      refine Fin.cases ?_ ?_
      · refine ⟨barycenter (simplexVert (n := k + 1)), ?_⟩
        apply Subtype.ext; ext m
        simp only [Fin.cons_zero, barycenter, affSimp_apply, simplexVert]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsum1 : ∑ i : Fin (k + 2), (if j = i then (1 : ℝ) else 0) = 1 := by simp
        rw [hsum1]; ring
      · intro j
        obtain ⟨t, ht⟩ := hu_hull j
        refine ⟨faceMap faceIdx t, ?_⟩
        rw [Fin.cons_succ, ht]
        change affSimp vFace t = (affSimp v).comp (faceMap faceIdx) t
        simp only [faceMap, affSimp_comp]
        congr 2; funext m; exact (affSimp_vert v _).symm
    refine ⟨hcons_hull, ?_⟩
    refine Fin.cases ?_ ?_
    · refine Fin.cases (by simp; positivity) fun j => ?_
      obtain ⟨t, ht⟩ := hcons_hull j.succ
      rw [Fin.cons_zero, ht]
      exact dist_barycenter_affSimp_le v hD hv t
    · intro i
      refine Fin.cases ?_ fun j => ?_
      · obtain ⟨t, ht⟩ := hcons_hull i.succ
        rw [Fin.cons_zero, dist_comm, ht]
        exact dist_barycenter_affSimp_le v hD hv t
      · simp only [Fin.cons_succ]
        exact (hu_diam i j).trans hfac_le

/-- Evaluate an affine chain in `Simplex m` along a singular simplex `σ : C(Simplex m, Y)`. -/
noncomputable def evalAff {k m : ℕ} {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex m Y) :
    AffChain k m →ₗ[ZMod 2] Chain k Y :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v => σ.comp (affSimp v))

theorem evalAff_single {k m : ℕ} {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex m Y)
    (v : Fin (k + 1) → Simplex m) (a : ZMod 2) :
    evalAff σ (Finsupp.single v a) = Finsupp.single (σ.comp (affSimp v)) a :=
  Finsupp.mapDomain_single

theorem bdry_evalAff {k m : ℕ} {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex m Y)
    (c : AffChain (k + 1) m) :
    bdry (evalAff σ c) = evalAff σ (affBdry c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single v a =>
    rw [evalAff_single, bdry_single, affBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, ContinuousMap.comp_assoc]
    congr 2
    simp only [faceMap, affSimp_comp]
    congr 1; funext j; exact affSimp_vert v _

theorem evalAff_faceMap {k m : ℕ} {Y : Type*} [TopologicalSpace Y] (σ : SingSimplex (m + 1) Y)
    (i : Fin (m + 2)) (c : AffChain k m) :
    evalAff (σ.comp (faceMap i)) c =
      evalAff σ (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single v a =>
    rw [lmapDomain_zmod2_single, evalAff_single, evalAff_single, ContinuousMap.comp_assoc]
    congr 2
    ext t r
    simp only [ContinuousMap.comp_apply, faceMap, affSimp_apply, simplexVert]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

/-- Applying any map `f : Simplex m → Simplex m'` to the vertices commutes with `affBdry`. -/
private theorem lmap_face_affBdry {k m m' : ℕ} (f : Simplex m → Simplex m')
    (c : AffChain (k + 1) m) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => f (v j)) (affBdry c) =
      affBdry (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => f (v j)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single v a =>
    simp only [affBdry_single, map_sum, lmapDomain_zmod2_single]

private theorem faceMap_barycenter {k m : ℕ} (i : Fin (m + 2)) (v : Fin (k + 1) → Simplex m) :
    faceMap i (barycenter v) = barycenter (fun j => faceMap i (v j)) := by
  apply Subtype.ext; ext r
  simp only [faceMap, affSimp_apply, barycenter, simplexVert]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

private theorem lmap_faceMap_affSubdiv : ∀ (k : ℕ) {m : ℕ} (i : Fin (m + 2)) (c : AffChain k m),
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j)) (affSubdiv k c) =
      affSubdiv k (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j)) c)
  | 0, _, _, _ => rfl
  | k + 1, m, i, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | single v a =>
      rw [lmapDomain_zmod2_single, affSubdiv_succ_single, affSubdiv_succ_single]
      have hcone : ∀ z : AffChain k m,
          Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun w j => faceMap i (w j)) (affCone (barycenter v) z) =
            affCone (barycenter (fun j => faceMap i (v j)))
              (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun w j => faceMap i (w j)) z) := by
        intro z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
        | single w b =>
          rw [affCone_single, lmapDomain_zmod2_single, lmapDomain_zmod2_single, affCone_single]
          congr 1; funext j
          refine Fin.cases ?_ ?_ j
          · simp [faceMap_barycenter]
          · intro r; simp
      rw [hcone, lmap_faceMap_affSubdiv k i, lmap_face_affBdry (faceMap i), lmapDomain_zmod2_single]

private theorem lmap_faceMap_affHomotopy : ∀ (k : ℕ) {m : ℕ} (i : Fin (m + 2)) (c : AffChain k m),
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j)) (affHomotopy k c) =
      affHomotopy k (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v j => faceMap i (v j)) c)
  | 0, _, _, _ => by simp [affHomotopy_zero]
  | k + 1, m, i, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | single v a =>
      rw [lmapDomain_zmod2_single, affHomotopy_succ_single, affHomotopy_succ_single]
      have hcone : ∀ z : AffChain (k + 1) m,
          Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun w j => faceMap i (w j)) (affCone (barycenter v) z) =
            affCone (barycenter (fun j => faceMap i (v j)))
              (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun w j => faceMap i (w j)) z) := by
        intro z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
        | single w b =>
          rw [affCone_single, lmapDomain_zmod2_single, lmapDomain_zmod2_single, affCone_single]
          congr 1; funext j
          refine Fin.cases ?_ ?_ j
          · simp [faceMap_barycenter]
          · intro r; simp
      rw [hcone]; congr 1
      rw [map_add, map_add, lmapDomain_zmod2_single,
        lmap_faceMap_affSubdiv (k + 1) i, lmapDomain_zmod2_single,
        lmap_faceMap_affHomotopy k i, lmap_face_affBdry (faceMap i), lmapDomain_zmod2_single]

/-- Singular barycentric subdivision operator `S : Chain k Y →ₗ[ZMod 2] Chain k Y`. -/
noncomputable def subdivOp (k : ℕ) {Y : Type*} [TopologicalSpace Y] :
    Chain k Y →ₗ[ZMod 2] Chain k Y :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun a => evalAff σ (affSubdiv k (Finsupp.single simplexVert a))
      map_add' := fun a b => by simp [Finsupp.single_add]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, ← Finsupp.smul_single, map_smul] }

/-- Singular chain homotopy `H : Chain k Y →ₗ[ZMod 2] Chain (k + 1) Y` from `id` to `S`. -/
noncomputable def subdivHomotopy (k : ℕ) {Y : Type*} [TopologicalSpace Y] :
    Chain k Y →ₗ[ZMod 2] Chain (k + 1) Y :=
  Finsupp.lsum (ZMod 2) fun σ =>
    { toFun := fun a => evalAff σ (affHomotopy k (Finsupp.single simplexVert a))
      map_add' := fun a b => by simp [Finsupp.single_add]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, ← Finsupp.smul_single, map_smul] }

theorem subdivOp_zero {Y : Type*} [TopologicalSpace Y] (c : Chain 0 Y) :
    subdivOp 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    simp [subdivOp, affSubdiv_zero, evalAff_single, affSimp_id]

theorem subdivHomotopy_zero {Y : Type*} [TopologicalSpace Y] (c : Chain 0 Y) :
    subdivHomotopy 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    rw [subdivHomotopy, Finsupp.lsum_single]
    simp [affHomotopy_zero]

theorem bdry_subdivOp (k : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain (k + 1) Y) :
    bdry (subdivOp (k + 1) c) = subdivOp k (bdry c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    simp only [subdivOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, bdry_evalAff,
      affBdry_affSubdiv, affBdry_single, map_sum, bdry_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_faceMap, lmap_faceMap_affSubdiv, lmapDomain_zmod2_single]
    congr 3; funext j
    exact (affSimp_vert (fun j => simplexVert (i.succAbove j)) j).symm

theorem bdry_subdivHomotopy (k : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain (k + 1) Y) :
    bdry (subdivHomotopy (k + 1) c) + subdivHomotopy k (bdry c) = c + subdivOp (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    simp only [map_add]
    calc bdry (subdivHomotopy (k + 1) c₁) + bdry (subdivHomotopy (k + 1) c₂) +
          (subdivHomotopy k (bdry c₁) + subdivHomotopy k (bdry c₂))
        = (bdry (subdivHomotopy (k + 1) c₁) + subdivHomotopy k (bdry c₁)) +
          (bdry (subdivHomotopy (k + 1) c₂) + subdivHomotopy k (bdry c₂)) := by abel
      _ = (c₁ + subdivOp (k + 1) c₁) + (c₂ + subdivOp (k + 1) c₂) := by rw [h₁, h₂]
      _ = c₁ + c₂ + (subdivOp (k + 1) c₁ + subdivOp (k + 1) c₂) := by abel
  | single σ a =>
    have hbdry_H : subdivHomotopy k (bdry (Finsupp.single σ a)) =
        evalAff σ (affHomotopy k (affBdry (Finsupp.single simplexVert a))) := by
      simp only [bdry_single, map_sum, subdivHomotopy, Finsupp.lsum_single, LinearMap.coe_mk,
        AddHom.coe_mk, affBdry_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalAff_faceMap, lmap_faceMap_affHomotopy, lmapDomain_zmod2_single]
      congr 3; funext j
      exact affSimp_vert (fun j => simplexVert (i.succAbove j)) j
    simp only [subdivHomotopy, subdivOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
      bdry_evalAff] at hbdry_H ⊢
    rw [hbdry_H, ← map_add, affBdry_affHomotopy, map_add, evalAff_single, affSimp_id,
      ContinuousMap.comp_id]

/-- Support-preservation: every simplex produced by `subdivOp` or `subdivHomotopy` factors
through a simplex already in `c.support` (so both preserve `subspaceChains` and `SmallChains`). -/
theorem subdivOp_preserves_prop {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (P : SingSimplex k Y → Prop)
    (hP : ∀ σ (f : C(Simplex k, Simplex k)), P σ → P (σ.comp f))
    {c : Chain k Y} (hc : ∀ σ ∈ c.support, P σ) :
    ∀ τ ∈ (subdivOp k c).support, P τ := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  intro τ hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨σ, hσ, hτ'⟩
  simp only [subdivOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, evalAff] at hτ'
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ') with ⟨v, -, rfl⟩
  exact hP σ (affSimp v) (hc σ hσ)

theorem subdivHomotopy_preserves_prop {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (P : ∀ m, SingSimplex m Y → Prop)
    (hP : ∀ σ (f : C(Simplex (k + 1), Simplex k)), P k σ → P (k + 1) (σ.comp f))
    {c : Chain k Y} (hc : ∀ σ ∈ c.support, P k σ) :
    ∀ τ ∈ (subdivHomotopy k c).support, P (k + 1) τ := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  intro τ hτ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨σ, hσ, hτ'⟩
  simp only [subdivHomotopy, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, evalAff] at hτ'
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ') with ⟨v, -, rfl⟩
  exact hP σ (affSimp v) (hc σ hσ)

/-- Chains small with respect to a cover `𝒰 : ι → Set Y`. -/
noncomputable def SmallChains (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (𝒰 : ι → Set Y) :
    Submodule (ZMod 2) (Chain n Y) where
  carrier := {c | ∀ σ ∈ c.support, ∃ i, ∀ t : Simplex n, σ t ∈ 𝒰 i}
  zero_mem' := by simp
  add_mem' := fun {c₁ c₂} h₁ h₂ σ hσ => by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
    · exact h₁ σ h
    · exact h₂ σ h
  smul_mem' := fun r c hc σ hσ => hc σ (Finsupp.support_smul hσ)

@[simp]
theorem mem_SmallChains {n : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y} {c : Chain n Y} :
    c ∈ SmallChains n 𝒰 ↔ ∀ σ ∈ c.support, ∃ i, ∀ t : Simplex n, σ t ∈ 𝒰 i := Iff.rfl

theorem bdry_mem_SmallChains {n : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y}
    {c : Chain (n + 1) Y} (hc : c ∈ SmallChains (n + 1) 𝒰) :
    bdry c ∈ SmallChains n 𝒰 := by
  classical
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  obtain ⟨i, hi⟩ := mem_SmallChains.mp hc σ hσ
  rw [bdry_single]
  refine Submodule.sum_mem _ fun j _ => mem_SmallChains.mpr fun τ hτ => ⟨i, fun t => ?_⟩
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)]
  exact hi (faceMap j t)

theorem subdivOp_mem_SmallChains {k : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y}
    {c : Chain k Y} (hc : c ∈ SmallChains k 𝒰) : subdivOp k c ∈ SmallChains k 𝒰 :=
  mem_SmallChains.mpr <| subdivOp_preserves_prop (fun σ => ∃ i, ∀ t, σ t ∈ 𝒰 i)
    (fun _ f ⟨i, hi⟩ => ⟨i, fun t => hi (f t)⟩) (mem_SmallChains.mp hc)

theorem subdivHomotopy_mem_SmallChains {k : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y}
    {c : Chain k Y} (hc : c ∈ SmallChains k 𝒰) : subdivHomotopy k c ∈ SmallChains (k + 1) 𝒰 :=
  mem_SmallChains.mpr <| subdivHomotopy_preserves_prop (fun m σ => ∃ i, ∀ t : Simplex m, σ t ∈ 𝒰 i)
    (fun _ f ⟨i, hi⟩ => ⟨i, fun t => hi (f t)⟩) (mem_SmallChains.mp hc)

theorem subdivOp_mem_subspaceChains {k : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {c : Chain k Y} (hc : c ∈ subspaceChains k A) : subdivOp k c ∈ subspaceChains k A :=
  mem_subspaceChains.mpr <| subdivOp_preserves_prop (fun σ => ∀ t, σ t ∈ A)
    (fun _ f h t => h (f t)) (mem_subspaceChains.mp hc)

theorem subdivHomotopy_mem_subspaceChains {k : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {c : Chain k Y} (hc : c ∈ subspaceChains k A) : subdivHomotopy k c ∈ subspaceChains (k + 1) A :=
  mem_subspaceChains.mpr <| subdivHomotopy_preserves_prop (fun m σ => ∀ t : Simplex m, σ t ∈ A)
    (fun _ f h t => h (f t)) (mem_subspaceChains.mp hc)

/-- Iterated barycentric subdivision `S^m` on `Chain k Y`. -/
noncomputable def iterSubdiv (k : ℕ) {Y : Type*} [TopologicalSpace Y] :
    ℕ → (Chain k Y →ₗ[ZMod 2] Chain k Y)
  | 0 => LinearMap.id
  | m + 1 => (subdivOp k).comp (iterSubdiv k m)

/-- Iterated chain homotopy `D_m = ∑ r < m, H ∘ S^r` satisfying `∂ D_m + D_m ∂ = id + S^m`. -/
noncomputable def iterHomotopy (k : ℕ) {Y : Type*} [TopologicalSpace Y] (m : ℕ) :
    Chain k Y →ₗ[ZMod 2] Chain (k + 1) Y :=
  ∑ r ∈ Finset.range m, (subdivHomotopy k).comp (iterSubdiv k r)

theorem bdry_iterSubdiv (k m : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain (k + 1) Y) :
    bdry (iterSubdiv (k + 1) m c) = iterSubdiv k m (bdry c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change bdry (subdivOp (k + 1) (iterSubdiv (k + 1) m c)) = subdivOp k (iterSubdiv k m (bdry c))
    rw [bdry_subdivOp, ih]

theorem bdry_iterHomotopy (k m : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain (k + 1) Y) :
    bdry (iterHomotopy (k + 1) m c) + iterHomotopy k m (bdry c) = c + iterSubdiv (k + 1) m c := by
  induction m with
  | zero => simp [iterHomotopy, iterSubdiv, finsupp_zmod2_add_self]
  | succ m ih =>
    simp only [iterHomotopy, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have hstep := bdry_subdivHomotopy k (iterSubdiv (k + 1) m c)
    rw [bdry_iterSubdiv] at hstep
    calc bdry (iterHomotopy (k + 1) m c) + bdry (subdivHomotopy (k + 1) (iterSubdiv (k + 1) m c)) +
          (iterHomotopy k m (bdry c) + subdivHomotopy k (iterSubdiv k m (bdry c)))
        = (bdry (iterHomotopy (k + 1) m c) + iterHomotopy k m (bdry c)) +
          (bdry (subdivHomotopy (k + 1) (iterSubdiv (k + 1) m c)) +
            subdivHomotopy k (iterSubdiv k m (bdry c))) := by abel
      _ = (c + iterSubdiv (k + 1) m c) +
          (iterSubdiv (k + 1) m c + subdivOp (k + 1) (iterSubdiv (k + 1) m c)) := by
            rw [ih, hstep]
      _ = c + (iterSubdiv (k + 1) m c + iterSubdiv (k + 1) m c) +
          iterSubdiv (k + 1) (m + 1) c := by abel
      _ = c + iterSubdiv (k + 1) (m + 1) c := by rw [finsupp_zmod2_add_self, add_zero]

theorem iterSubdiv_zero (m : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain 0 Y) :
    iterSubdiv 0 m c = c := by
  induction m with
  | zero => rfl
  | succ m ih => change subdivOp 0 (iterSubdiv 0 m c) = c; rw [subdivOp_zero, ih]

theorem iterHomotopy_zero (m : ℕ) {Y : Type*} [TopologicalSpace Y] (c : Chain 0 Y) :
    iterHomotopy 0 m c = 0 := by
  simp [iterHomotopy, subdivHomotopy_zero]

theorem iterSubdiv_mem_SmallChains {k m : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y}
    {c : Chain k Y} (hc : c ∈ SmallChains k 𝒰) : iterSubdiv k m c ∈ SmallChains k 𝒰 := by
  induction m with
  | zero => exact hc
  | succ m ih => exact subdivOp_mem_SmallChains ih

theorem iterHomotopy_mem_SmallChains {k m : ℕ} {Y ι : Type*} [TopologicalSpace Y] {𝒰 : ι → Set Y}
    {c : Chain k Y} (hc : c ∈ SmallChains k 𝒰) : iterHomotopy k m c ∈ SmallChains (k + 1) 𝒰 := by
  simp only [iterHomotopy, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun r _ => subdivHomotopy_mem_SmallChains (iterSubdiv_mem_SmallChains hc)

theorem iterSubdiv_mem_subspaceChains {k m : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {c : Chain k Y} (hc : c ∈ subspaceChains k A) : iterSubdiv k m c ∈ subspaceChains k A := by
  induction m with
  | zero => exact hc
  | succ m ih => exact subdivOp_mem_subspaceChains ih

theorem iterHomotopy_mem_subspaceChains {k m : ℕ} {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {c : Chain k Y} (hc : c ∈ subspaceChains k A) : iterHomotopy k m c ∈ subspaceChains (k + 1) A := by
  simp only [iterHomotopy, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun r _ => subdivHomotopy_mem_subspaceChains (iterSubdiv_mem_subspaceChains hc)

/-- Every singular chain becomes `𝒰`-small after finitely many barycentric subdivisions! -/
theorem exists_iterSubdiv_mem_SmallChains {k : ℕ} {Y ι : Type*} [TopologicalSpace Y]
    {𝒰 : ι → Set Y} (hU_open : ∀ i, IsOpen (𝒰 i)) (hU_cov : ∀ y : Y, ∃ i, y ∈ 𝒰 i)
    (c : Chain k Y) : ∃ m : ℕ, iterSubdiv k m c ∈ SmallChains k 𝒰 := by
  classical
  -- First prove for a single simplex `σ`
  have hsingle : ∀ (σ : SingSimplex k Y), ∃ m : ℕ, iterSubdiv k m (Finsupp.single σ 1) ∈ SmallChains k 𝒰 := by
    intro σ
    cases k with
    | zero =>
      refine ⟨0, mem_SmallChains.mpr fun τ hτ => ?_⟩
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)]
      obtain ⟨i, hi⟩ := hU_cov (σ (simplexVert 0))
      refine ⟨i, fun t => ?_⟩
      have ht : t = simplexVert 0 := by
        apply Subtype.ext; ext j; fin_cases j
        have h1 := t.2.2; simp at h1; simp [simplexVert, h1]
      rw [ht]; exact hi
    | succ k' =>
      -- Pull back the open cover to compact `Simplex (k' + 1)` and get Lebesgue number `δ > 0`
      obtain ⟨δ, hδ, hleb⟩ := simplex_lebesgue_number
        (U := fun i => σ ⁻¹' 𝒰 i) (fun i => (hU_open i).preimage σ.continuous)
        (fun t => hU_cov (σ t))
      -- Show by induction on `m` that `iterSubdiv (k'+1) m (single σ 1) = evalAff σ (affSubdiv^[m] (single simplexVert 1))`
      -- and every affine simplex in `affSubdiv^[m]` has vertex diameter `≤ ((k'+1)/(k'+2))^m`!
      let iterAff : ℕ → AffChain (k' + 1) (k' + 1) :=
        fun m => Nat.rec (Finsupp.single simplexVert 1) (fun _ acc => affSubdiv (k' + 1) acc) m
      have heval_iter : ∀ m, iterSubdiv (k' + 1) m (Finsupp.single σ 1) = evalAff σ (iterAff m) := by
        intro m
        induction m with
        | zero => simp [iterSubdiv, iterAff, evalAff_single, affSimp_id]
        | succ m ih =>
          change subdivOp (k' + 1) (iterSubdiv (k' + 1) m (Finsupp.single σ 1)) =
            evalAff σ (affSubdiv (k' + 1) (iterAff m))
          rw [ih]
          -- Show `subdivOp (k'+1) (evalAff σ z) = evalAff σ (affSubdiv (k'+1) z)` for any `z : AffChain (k'+1) (k'+1)`
          have hcomm : ∀ z : AffChain (k' + 1) (k' + 1),
              subdivOp (k' + 1) (evalAff σ z) = evalAff σ (affSubdiv (k' + 1) z) := by
            intro z
            induction z using Finsupp.induction_linear with
            | zero => simp
            | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
            | single v a =>
              rw [evalAff_single]
              simp only [subdivOp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
              -- `evalAff (σ.comp (affSimp v)) (affSubdiv (k'+1) (single simplexVert a)) = evalAff σ (affSubdiv (k'+1) (single v a))`
              have haff_map : ∀ (r : ℕ) (w : AffChain r (k' + 1)),
                  evalAff (σ.comp (affSimp v)) w =
                    evalAff σ (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun u j => affSimp v (u j)) w) := by
                intro r w
                induction w using Finsupp.induction_linear with
                | zero => simp
                | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
                | single u b =>
                  rw [lmapDomain_zmod2_single, evalAff_single, evalAff_single,
                    ContinuousMap.comp_assoc, affSimp_comp]
              have haff_bary : ∀ (r : ℕ) (u : Fin (r + 1) → Simplex (k' + 1)),
                  affSimp v (barycenter u) = barycenter (fun j => affSimp v (u j)) := by
                intro r u
                apply Subtype.ext; ext q
                simp only [affSimp_apply, barycenter]
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
              have haff_subdiv : ∀ (r : ℕ) (w : AffChain r (k' + 1)),
                  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun u j => affSimp v (u j)) (affSubdiv r w) =
                    affSubdiv r (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun u j => affSimp v (u j)) w) := by
                intro r
                induction r with
                | zero => intro w; rfl
                | succ r ihr =>
                  intro w
                  induction w using Finsupp.induction_linear with
                  | zero => simp
                  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
                  | single u b =>
                    rw [lmapDomain_zmod2_single, affSubdiv_succ_single, affSubdiv_succ_single]
                    have hcone : ∀ z' : AffChain r (k' + 1),
                        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x j => affSimp v (x j)) (affCone (barycenter u) z') =
                          affCone (barycenter (fun j => affSimp v (u j)))
                            (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x j => affSimp v (x j)) z') := by
                      intro z'
                      induction z' using Finsupp.induction_linear with
                      | zero => simp
                      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
                      | single x d =>
                        rw [affCone_single, lmapDomain_zmod2_single, lmapDomain_zmod2_single, affCone_single]
                        congr 1; funext j
                        refine Fin.cases (by simp [haff_bary]) (fun s => by simp) j
                    rw [hcone, ihr, lmap_face_affBdry (affSimp v), lmapDomain_zmod2_single]
              rw [haff_map, haff_subdiv, lmapDomain_zmod2_single]
              congr 3; funext j; exact affSimp_vert v j
          exact hcomm (iterAff m)
      have hdiam_iter : ∀ m, ∀ v ∈ (iterAff m).support,
          ∀ i j, dist (v i) (v j) ≤ (((k' + 1 : ℕ) : ℝ) / (((k' + 1 : ℕ) : ℝ) + 1)) ^ m := by
        intro m
        induction m with
        | zero =>
          intro v hv i j
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]
          change dist (simplexVert i).1 (simplexVert j).1 ≤ 1
          rw [dist_pi_le_iff zero_le_one]
          intro q; rw [Real.dist_eq]; simp only [simplexVert]; split_ifs <;> norm_num
        | succ m ih =>
          intro w hw i j
          have hdecomp : iterAff m = ∑ v ∈ (iterAff m).support, Finsupp.single v (iterAff m v) :=
            (Finsupp.sum_single _).symm
          change w ∈ (affSubdiv (k' + 1) (iterAff m)).support at hw
          rw [hdecomp, map_sum] at hw
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw) with ⟨v, hv, hw'⟩
          have hval1 : iterAff m v = 1 := zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          rw [hval1] at hw'
          have hbound := (affSubdiv_mem_hull_and_diam (k' + 1) v (by positivity) (ih v hv) w hw').2 i j
          simpa [pow_succ'] using hbound
      -- Choose `m` so `((k'+1)/(k'+2))^m < δ`
      set q : ℝ := ((k' + 1 : ℕ) : ℝ) / (((k' + 1 : ℕ) : ℝ) + 1)
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; linarith
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hq1
      refine ⟨m, ?_⟩
      rw [heval_iter m, mem_SmallChains]
      intro τ hτ
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨v, hv, rfl⟩
      obtain ⟨idx, hidx⟩ := hleb (v 0)
      refine ⟨idx, fun t => hidx ?_⟩
      rw [mem_ball]
      have hdist_le : dist (affSimp v t) (v 0) ≤ q ^ m := by
        rw [← affSimp_vert v 0]
        exact dist_affSimp_le v (by positivity) (hdiam_iter m v hv) t (simplexVert 0)
      exact lt_of_le_of_lt hdist_le hm
  -- Combine finitely many `m_σ` over `c.support` by taking `Finset.sup`!
  choose mfun hmfun using hsingle
  set M := c.support.sup mfun
  refine ⟨M, ?_⟩
  have hdecomp : c = ∑ σ ∈ c.support, Finsupp.single σ (c σ) := (Finsupp.sum_single c).symm
  rw [hdecomp, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  have hval1 : c σ = 1 := zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hσ)
  rw [hval1]
  have hle : mfun σ ≤ M := Finset.le_sup hσ
  have hsplit : ∀ a b, iterSubdiv k (a + b) (Finsupp.single σ 1) =
      iterSubdiv k b (iterSubdiv k a (Finsupp.single σ 1)) := by
    intro a b
    induction b with
    | zero => rfl
    | succ b ih =>
      change subdivOp k (iterSubdiv k (a + b) _) = subdivOp k (iterSubdiv k b _)
      rw [ih]
  rw [show M = mfun σ + (M - mfun σ) by omega, hsplit]
  exact iterSubdiv_mem_SmallChains (hmfun σ)

/-- Small relative cycles of `(Y, A)` with respect to a cover `𝒰`. -/
noncomputable def SmallRelCycles (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y) (𝒰 : ι → Set Y) :
    Submodule (ZMod 2) (Chain n Y) :=
  SmallChains n 𝒰 ⊓ RelCycles n Y A

/-- Small relative boundaries of `(Y, A)` with respect to `𝒰`. -/
noncomputable def SmallRelBdrys (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y) (𝒰 : ι → Set Y) :
    Submodule (ZMod 2) (SmallRelCycles n A 𝒰) where
  carrier := {c | ∃ (b : Chain (n + 1) Y) (a : Chain n Y),
    b ∈ SmallChains (n + 1) 𝒰 ∧ a ∈ SmallChains n 𝒰 ∧ a ∈ subspaceChains n A ∧ c.1 = bdry b + a}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  add_mem' := fun {c₁ c₂} ⟨b₁, a₁, hb₁, ha₁, hA₁, h₁⟩ ⟨b₂, a₂, hb₂, ha₂, hA₂, h₂⟩ =>
    ⟨b₁ + b₂, a₁ + a₂, Submodule.add_mem _ hb₁ hb₂, Submodule.add_mem _ ha₁ ha₂,
      Submodule.add_mem _ hA₁ hA₂, by show c₁.1 + c₂.1 = _; rw [h₁, h₂, map_add]; abel⟩
  smul_mem' := fun r c ⟨b, a, hb, ha, hA, h⟩ =>
    ⟨r • b, r • a, Submodule.smul_mem _ r hb, Submodule.smul_mem _ r ha,
      Submodule.smul_mem _ r hA, by show r • c.1 = _; rw [h, map_smul, smul_add]⟩

/-- Mod-2 relative homology computed by `𝒰`-small chains. -/
abbrev SmallRelHomology (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y) (𝒰 : ι → Set Y) :
    Type _ :=
  (SmallRelCycles n A 𝒰) ⧸ (SmallRelBdrys n A 𝒰)

/-- Canonical inclusion map `SmallRelHomology n A 𝒰 →ₗ[ZMod 2] RelHomology n Y A`. -/
noncomputable def smallInclMap (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y)
    (𝒰 : ι → Set Y) : SmallRelHomology n A 𝒰 →ₗ[ZMod 2] RelHomology n Y A :=
  Submodule.mapQ (SmallRelBdrys n A 𝒰) (RelBdrys n Y A)
    { toFun := fun c => ⟨c.1, c.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ ⟨b, a, _, _, hA, h⟩ => ⟨b, a, hA, h⟩)

/-- **Lemma B6 (Small-chains isomorphism for pairs):** For any open cover `𝒰` of `Y`, the
inclusion `SmallRelHomology n A 𝒰 →ₗ[ZMod 2] RelHomology n Y A` is bijective. -/
theorem smallInclMap_bijective (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y)
    {𝒰 : ι → Set Y} (hU_open : ∀ i, IsOpen (𝒰 i)) (hU_cov : ∀ y : Y, ∃ i, y ∈ 𝒰 i) :
    Function.Bijective (smallInclMap n A 𝒰) := by
  constructor
  · -- Injective
    intro x₁ x₂ heq
    have hdiff : smallInclMap n A 𝒰 (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
    revert hdiff; generalize x₁ - x₂ = x; intro hdiff
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      change Submodule.Quotient.mk ⟨z.1, z.2.2⟩ = (0 : RelHomology n Y A) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff ⊢
      obtain ⟨b, a, haA, hza⟩ := hdiff
      obtain ⟨m₁, hm₁⟩ := exists_iterSubdiv_mem_SmallChains hU_open hU_cov b
      obtain ⟨m₂, hm₂⟩ := exists_iterSubdiv_mem_SmallChains hU_open hU_cov a
      set m := max m₁ m₂
      have hb_sm : iterSubdiv (n + 1) m b ∈ SmallChains (n + 1) 𝒰 := by
        have hsp : ∀ r s (c : Chain (n + 1) Y), iterSubdiv (n + 1) (r + s) c =
            iterSubdiv (n + 1) s (iterSubdiv (n + 1) r c) := by
          intro r s c; induction s with
          | zero => rfl
          | succ s ih => change subdivOp (n + 1) (iterSubdiv (n + 1) (r + s) c) = _; rw [ih]; rfl
        rw [show m = m₁ + (m - m₁) by omega, hsp]
        exact iterSubdiv_mem_SmallChains hm₁
      have ha_sm : iterSubdiv n m a ∈ SmallChains n 𝒰 := by
        have hsp : ∀ r s (c : Chain n Y), iterSubdiv n (r + s) c =
            iterSubdiv n s (iterSubdiv n r c) := by
          intro r s c; induction s with
          | zero => rfl
          | succ s ih => change subdivOp n (iterSubdiv n (r + s) c) = _; rw [ih]; rfl
        rw [show m = m₂ + (m - m₂) by omega, hsp]
        exact iterSubdiv_mem_SmallChains hm₂
      cases n with
      | zero =>
        refine ⟨iterSubdiv 1 m b, iterSubdiv 0 m a, hb_sm, ha_sm,
          iterSubdiv_mem_subspaceChains haA, ?_⟩
        rw [bdry_iterSubdiv, ← map_add, ← hza, iterSubdiv_zero]
      | succ k =>
        refine ⟨iterSubdiv (k + 2) m b + iterHomotopy (k + 1) m z.1,
          iterSubdiv (k + 1) m a + iterHomotopy k m (bdry z.1),
          Submodule.add_mem _ hb_sm (iterHomotopy_mem_SmallChains z.2.1),
          Submodule.add_mem _ ha_sm (iterHomotopy_mem_SmallChains (bdry_mem_SmallChains z.2.1)),
          Submodule.add_mem _ (iterSubdiv_mem_subspaceChains haA) (iterHomotopy_mem_subspaceChains z.2.2),
          ?_⟩
        have hht := bdry_iterHomotopy k m z.1
        rw [map_add, bdry_iterSubdiv]
        have hz_sub : iterSubdiv (k + 1) m z.1 = iterSubdiv (k + 1) m (bdry b) + iterSubdiv (k + 1) m a := by
          rw [hza, map_add]
        calc z.1 = z.1 + (iterSubdiv (k + 1) m z.1 + iterSubdiv (k + 1) m z.1) := by
              rw [finsupp_zmod2_add_self, add_zero]
          _ = (z.1 + iterSubdiv (k + 1) m z.1) + iterSubdiv (k + 1) m z.1 := by abel
          _ = (bdry (iterHomotopy (k + 1) m z.1) + iterHomotopy k m (bdry z.1)) +
              (iterSubdiv (k + 1) m (bdry b) + iterSubdiv (k + 1) m a) := by rw [← hht, hz_sub]
          _ = iterSubdiv (k + 1) m (bdry b) + bdry (iterHomotopy (k + 1) m z.1) +
              (iterSubdiv (k + 1) m a + iterHomotopy k m (bdry z.1)) := by abel
  · -- Surjective
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨m, hm⟩ := exists_iterSubdiv_mem_SmallChains hU_open hU_cov z.1
      have hcy : iterSubdiv n m z.1 ∈ RelCycles n Y A := by
        cases n with
        | zero => trivial
        | succ k =>
          change bdry (iterSubdiv (k + 1) m z.1) ∈ subspaceChains k A
          rw [bdry_iterSubdiv]
          exact iterSubdiv_mem_subspaceChains z.2
      refine ⟨Submodule.Quotient.mk ⟨iterSubdiv n m z.1, hm, hcy⟩, ?_⟩
      change Submodule.Quotient.mk ⟨iterSubdiv n m z.1, hcy⟩ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      cases n with
      | zero =>
        refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
        change iterSubdiv 0 m z.1 - z.1 = bdry 0 + 0
        rw [iterSubdiv_zero, sub_self, map_zero, add_zero]
      | succ k =>
        refine ⟨iterHomotopy (k + 1) m z.1, iterHomotopy k m (bdry z.1),
          iterHomotopy_mem_subspaceChains z.2, ?_⟩
        change iterSubdiv (k + 1) m z.1 - z.1 =
          bdry (iterHomotopy (k + 1) m z.1) + iterHomotopy k m (bdry z.1)
        rw [sub_eq_add_neg, finsupp_zmod2_neg_eq, bdry_iterHomotopy]
        exact add_comm _ _

/-- Linear equivalence version of Lemma B6 (`smallInclEquiv`). -/
noncomputable def smallInclEquiv (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (A : Set Y)
    {𝒰 : ι → Set Y} (hU_open : ∀ i, IsOpen (𝒰 i)) (hU_cov : ∀ y : Y, ∃ i, y ∈ 𝒰 i) :
    SmallRelHomology n A 𝒰 ≃ₗ[ZMod 2] RelHomology n Y A :=
  LinearEquiv.ofBijective (smallInclMap n A 𝒰) (smallInclMap_bijective n A hU_open hU_cov)

/-- Small reduced cycles and homology for an open cover `𝒰` (used in two-set Mayer–Vietoris). -/
noncomputable def SmallRedCycles (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (𝒰 : ι → Set Y) :
    Submodule (ZMod 2) (Chain n Y) :=
  SmallChains n 𝒰 ⊓ RedCycles n Y

noncomputable def SmallRedBdrys (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (𝒰 : ι → Set Y) :
    Submodule (ZMod 2) (SmallRedCycles n 𝒰) where
  carrier := {c | ∃ b : Chain (n + 1) Y, b ∈ SmallChains (n + 1) 𝒰 ∧ c.1 = bdry b}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := fun {c₁ c₂} ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩ =>
    ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, by show c₁.1 + c₂.1 = _; rw [h₁, h₂, map_add]⟩
  smul_mem' := fun r c ⟨b, hb, h⟩ =>
    ⟨r • b, Submodule.smul_mem _ r hb, by show r • c.1 = _; rw [h, map_smul]⟩

abbrev SmallRedHomology (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (𝒰 : ι → Set Y) : Type _ :=
  (SmallRedCycles n 𝒰) ⧸ (SmallRedBdrys n 𝒰)

noncomputable def smallRedInclMap (n : ℕ) {Y ι : Type*} [TopologicalSpace Y] (𝒰 : ι → Set Y) :
    SmallRedHomology n 𝒰 →ₗ[ZMod 2] RedHomology n Y :=
  Submodule.mapQ (SmallRedBdrys n 𝒰) (RedBdrys n Y)
    { toFun := fun c => ⟨c.1, c.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ ⟨b, _, h⟩ => ⟨b, h⟩)

/-- Small-chains isomorphism for reduced homology `H̃_n(Y)`. -/
theorem smallRedInclMap_bijective (n : ℕ) {Y ι : Type*} [TopologicalSpace Y]
    {𝒰 : ι → Set Y} (hU_open : ∀ i, IsOpen (𝒰 i)) (hU_cov : ∀ y : Y, ∃ i, y ∈ 𝒰 i) :
    Function.Bijective (smallRedInclMap n 𝒰) := by
  constructor
  · intro x₁ x₂ heq
    have hdiff : smallRedInclMap n 𝒰 (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
    revert hdiff; generalize x₁ - x₂ = x; intro hdiff
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      change Submodule.Quotient.mk ⟨z.1, z.2.2⟩ = (0 : RedHomology n Y) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff ⊢
      obtain ⟨b, hzb⟩ := hdiff
      dsimp only at hzb
      obtain ⟨m, hm⟩ := exists_iterSubdiv_mem_SmallChains hU_open hU_cov b
      cases n with
      | zero =>
        refine ⟨iterSubdiv 1 m b, hm, ?_⟩
        rw [bdry_iterSubdiv, ← hzb, iterSubdiv_zero]
      | succ k =>
        refine ⟨iterSubdiv (k + 2) m b + iterHomotopy (k + 1) m z.1,
          Submodule.add_mem _ hm (iterHomotopy_mem_SmallChains z.2.1), ?_⟩
        have hht := bdry_iterHomotopy k m z.1
        have hz0 : bdry z.1 = 0 := z.2.2
        rw [hz0, map_zero, add_zero] at hht
        rw [map_add, bdry_iterSubdiv, ← hzb, hht]
        calc z.1 = (z.1 + iterSubdiv (k + 1) m z.1) + iterSubdiv (k + 1) m z.1 := by
              rw [add_assoc z.1, finsupp_zmod2_add_self, add_zero]
          _ = iterSubdiv (k + 1) m z.1 + (z.1 + iterSubdiv (k + 1) m z.1) := by abel
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨m, hm⟩ := exists_iterSubdiv_mem_SmallChains hU_open hU_cov z.1
      have hcy : iterSubdiv n m z.1 ∈ RedCycles n Y := by
        cases n with
        | zero => change aug (iterSubdiv 0 m z.1) = 0; rw [iterSubdiv_zero]; exact z.2
        | succ k =>
          change bdry (iterSubdiv (k + 1) m z.1) = 0
          rw [bdry_iterSubdiv, z.2, map_zero]
      refine ⟨Submodule.Quotient.mk ⟨iterSubdiv n m z.1, hm, hcy⟩, ?_⟩
      change Submodule.Quotient.mk ⟨iterSubdiv n m z.1, hcy⟩ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        change iterSubdiv 0 m z.1 - z.1 = bdry 0
        rw [iterSubdiv_zero, sub_self, map_zero]
      | succ k =>
        refine ⟨iterHomotopy (k + 1) m z.1, ?_⟩
        change iterSubdiv (k + 1) m z.1 - z.1 = bdry (iterHomotopy (k + 1) m z.1)
        have hht := bdry_iterHomotopy k m z.1
        have hz0 : bdry z.1 = 0 := z.2
        rw [hz0, map_zero, add_zero] at hht
        rw [sub_eq_add_neg, finsupp_zmod2_neg_eq, hht]
        exact add_comm _ _

noncomputable def smallRedInclEquiv (n : ℕ) {Y ι : Type*} [TopologicalSpace Y]
    {𝒰 : ι → Set Y} (hU_open : ∀ i, IsOpen (𝒰 i)) (hU_cov : ∀ y : Y, ∃ i, y ∈ 𝒰 i) :
    SmallRedHomology n 𝒰 ≃ₗ[ZMod 2] RedHomology n Y :=
  LinearEquiv.ofBijective (smallRedInclMap n 𝒰) (smallRedInclMap_bijective n hU_open hU_cov)

end GrunbaumAffineDiametersConjecture
