/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Mod2Chains
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Connected.PathConnected

/-!
# Lemmas B7 and B8: Finite-Point Excision and Local Homology Generator

* **Lemma B7 (`excisionEquiv`, `excisionOneEquiv`, `excision_forget_compat`):**
  For distinct points `z : Fin k → Y` in a `T2Space` and pairwise disjoint open neighborhoods
  `O i ∋ z i`, inclusion induces an `F₂`-linear equivalence
  `(∀ i, H_n(O i, O i \ {z i})) ≃ₗ[ZMod 2] H_n(Y, Y \ range z)` whose inverse composed with
  projection onto summand `i` equals forgetting `range z \ {z i}` and applying the inverse of
  one-point excision.
* **Lemma B8 (`connectMap_equiv_of_contractible`, `mayerVietoris_connect`,
  `redHomology_simplexBdy_equiv`, `relHomology_simplex_int_equiv`,
  `relHomology_embedded_simplex_equiv`, `relHomology_euclid_equiv`):**
  For `n ≥ 1`, `H_n(ℝ^n, ℝ^n \ {a}) ≃ₗ[ZMod 2] ZMod 2`, and any continuous injective
  `e : C(Simplex n, Y)` into a `T2Space` with `e '' SimplexInt n` open represents the unique
  nonzero class in `H_n(Y, Y \ {e a}) ≃ₗ[ZMod 2] ZMod 2` for every `a ∈ SimplexInt n`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped Topology

/-! ### Lemma B7: Excision at finitely many points -/

section Excision

variable {n k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Helper: filter a `Finsupp` chain to simplices satisfying predicate `P`. -/
noncomputable def filterChain {m : ℕ} {X : Type*} [TopologicalSpace X]
    (P : SingSimplex m X → Prop) [DecidablePred P] :
    Chain m X →ₗ[ZMod 2] Chain m X where
  toFun c := Finsupp.filter P c
  map_add' _ _ := Finsupp.filter_add
  map_smul' r c := by ext σ; simp [Finsupp.filter_apply]

theorem filterChain_add_compl {m : ℕ} {X : Type*} [TopologicalSpace X]
    (P : SingSimplex m X → Prop) [DecidablePred P] (c : Chain m X) :
    filterChain P c + filterChain (fun σ => ¬ P σ) c = c := by
  ext σ; simp only [Finsupp.add_apply, filterChain, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.filter_apply]
  split_ifs <;> simp

theorem inclMap_ne_mem_compl_range {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (z : Fin k → Y) (O : Fin k → Set Y)
    (hzO : ∀ i, z i ∈ O i) (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (i : Fin k) :
    ∀ p : O i, p ∈ {p : O i | p.1 ≠ z i} → inclMap (O i) p ∈ (Set.range z)ᶜ := by
  intro p hp ⟨j, hj⟩
  have hjp : z j = p.1 := hj
  by_cases hij : j = i
  · subst hij; exact hp hjp.symm
  · exact Set.disjoint_left.mp (hO_disj i j (Ne.symm hij)) p.2 (hjp ▸ hzO j)

/-- Direct-sum inclusion map from pairwise disjoint open neighborhoods `O i ∋ z i` into
`(Y, Y \ range z)`. -/
noncomputable def excisionMap (z : Fin k → Y) (O : Fin k → Set Y)
    (hzO : ∀ i, z i ∈ O i) (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) :
    ((i : Fin k) → RelHomology n (O i) {p : O i | p.1 ≠ z i}) →ₗ[ZMod 2]
      RelHomology n Y (Set.range z)ᶜ where
  toFun v := ∑ i : Fin k,
    relMap (A := {p : O i | p.1 ≠ z i}) (B := (Set.range z)ᶜ) (inclMap (O i))
      (inclMap_ne_mem_compl_range z O hzO hO_disj i) (v i)
  map_add' v₁ v₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [map_smul, Finset.smul_sum]

/-- **Lemma B7 (Finite-point excision):** `excisionMap` is an `F₂`-linear equivalence. -/
theorem excisionMap_bijective (z : Fin k → Y) (O : Fin k → Set Y)
    (hO_open : ∀ i, IsOpen (O i)) (hzO : ∀ i, z i ∈ O i)
    (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) :
    Function.Bijective (excisionMap (n := n) z O hzO hO_disj) := by
  classical
  -- Open cover `𝒰 : Option (Fin k) → Set Y` by `(range z)ᶜ` and each `O i`
  let 𝒰 : Option (Fin k) → Set Y
    | none => (Set.range z)ᶜ
    | some i => O i
  have hU_open : ∀ idx, IsOpen (𝒰 idx)
    | none => (Set.finite_range z).isClosed.isOpen_compl
    | some i => hO_open i
  have hU_cov : ∀ y : Y, ∃ idx, y ∈ 𝒰 idx := fun y => by
    by_cases hy : y ∈ Set.range z
    · rcases hy with ⟨i, rfl⟩; exact ⟨some i, hzO i⟩
    · exact ⟨none, hy⟩
  -- For any `𝒰`-small chain `c`, decompose `c = ∑ i, part i c + rem c` where
  -- `part i c` keeps simplices lying in `O i` and hitting `z i`, and `rem c ∈ subspaceChains (range z)ᶜ`!
  let hits : Fin k → ∀ m, SingSimplex m Y → Prop :=
    fun i _ σ => (∀ t, σ t ∈ O i) ∧ ∃ t, σ t = z i
  let part : Fin k → ∀ m, Chain m Y →ₗ[ZMod 2] Chain m Y :=
    fun i m => filterChain (hits i m)
  have hpart_in_O : ∀ i m (c : Chain m Y), part i m c ∈ subspaceChains m (O i) := by
    intro i m c σ hσ
    have h1 := (Finsupp.mem_support_iff.mp hσ)
    simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at h1
    split_ifs at h1 with hh
    · exact hh.1
    · exact absurd rfl h1
  have hhits_disj : ∀ m (σ : SingSimplex m Y) i j, hits i m σ → hits j m σ → i = j := by
    intro m σ i j hi hj
    by_contra hne
    obtain ⟨t, ht⟩ := hi.2
    exact Set.disjoint_left.mp (hO_disj i j hne) (hi.1 t) (hj.1 t)
  have hsmall_decomp : ∀ m (c : Chain m Y), c ∈ SmallChains m 𝒰 →
      c - ∑ i : Fin k, part i m c ∈ subspaceChains m (Set.range z)ᶜ := by
    intro m c hc σ hσ t hmem
    rcases hmem with ⟨j, hj⟩
    have hcoeff : (c - ∑ i : Fin k, part i m c) σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hσ_supp : σ ∈ c.support := by
      by_contra hnot
      have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hnot
      have hp0 : ∀ i, part i m c σ = 0 := fun i => by
        simp [part, filterChain, Finsupp.filter_apply, hc0]
      simp [hc0, hp0] at hcoeff
    obtain ⟨idx, hidx⟩ := hc σ hσ_supp
    have hj_hits : hits j m σ := by
      cases idx with
      | none => exact False.elim (hidx t ⟨j, hj⟩)
      | some i =>
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hO_disj i j hne) (hidx t) (hj ▸ hzO j)
        subst hij
        exact ⟨hidx, t, hj.symm⟩
    have hsum_val : (∑ i : Fin k, part i m c) σ = c σ := by
      rw [Finset.sum_apply']
      rw [Finset.sum_eq_single j]
      · simp [part, filterChain, hj_hits]
      · intro i _ hij
        have hnot : ¬ hits i m σ := fun hi => hij (hhits_disj m σ i j hi hj_hits)
        simp [part, filterChain, hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [Finsupp.sub_apply, hsum_val, sub_self] at hcoeff
    exact hcoeff rfl
  -- Face restriction on `part i c`: any simplex of `bdry c` that hits `z i` comes ONLY from `bdry (part i c)`!
  have hbdry_part_diff : ∀ m (c : Chain (m + 1) Y), c ∈ SmallChains (m + 1) 𝒰 →
      ∀ i : Fin k, bdry (part i (m + 1) c) - part i m (bdry c) ∈ subspaceChains m (Set.range z)ᶜ := by
    intro m c hc i
    -- Every simplex of `bdry (part i c)` lies in `O i`; if it hits `z j` then `j = i`,
    -- and every simplex of `c - part i c` either avoids `O i` or avoids `z i`, so its faces cannot hit `z i` inside `O i`!
    have hdecomp_i : c = part i (m + 1) c + filterChain (fun σ => ¬ hits i (m + 1) σ) c :=
      (filterChain_add_compl _ c).symm
    have hrest_no_zi : ∀ σ ∈ (bdry (filterChain (fun σ => ¬ hits i (m + 1) σ) c)).support,
        ¬ hits i m σ := by
      intro τ hτ hhit
      have hdecomp_r : filterChain (fun σ => ¬ hits i (m + 1) σ) c =
          ∑ σ ∈ (filterChain (fun σ => ¬ hits i (m + 1) σ) c).support,
            Finsupp.single σ (filterChain (fun σ => ¬ hits i (m + 1) σ) c σ) :=
        (Finsupp.sum_single _).symm
      rw [hdecomp_r, map_sum] at hτ
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨σ, hσ, hτ'⟩
      rw [bdry_single] at hτ'
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ') with ⟨faceIdx, -, hτ''⟩
      have hτ_eq : τ = σ.comp (faceMap faceIdx) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hτ'')
      have hσ_not : ¬ hits i (m + 1) σ := by
        intro hhit
        have hne := Finsupp.mem_support_iff.mp hσ
        simp [filterChain, hhit] at hne
      have hσ_supp : σ ∈ c.support := by
        have hne := Finsupp.mem_support_iff.mp hσ
        simpa [filterChain, hσ_not] using hne
      obtain ⟨t₀, ht₀⟩ := hhit.2
      rw [hτ_eq] at ht₀
      obtain ⟨idx, hidx⟩ := hc σ hσ_supp
      cases idx with
      | none => exact hidx (faceMap faceIdx t₀) ⟨i, ht₀.symm⟩
      | some j =>
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hO_disj j i hne) (hidx (faceMap faceIdx t₀)) (ht₀ ▸ hzO i)
        subst hji
        exact hσ_not ⟨hidx, faceMap faceIdx t₀, ht₀⟩
    have hpart_bdry : part i m (bdry c) = part i m (bdry (part i (m + 1) c)) := by
      conv_lhs => rw [hdecomp_i, map_add, map_add]
      have h0 : part i m (bdry (filterChain (fun σ => ¬ hits i (m + 1) σ) c)) = 0 := by
        ext τ
        simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
          Finsupp.zero_apply]
        split_ifs with h
        · by_contra hne
          exact hrest_no_zi τ (Finsupp.mem_support_iff.mpr hne) h
        · rfl
      rw [h0, add_zero]
    rw [hpart_bdry]
    intro τ hτ t ⟨j, hj⟩
    have hcoeff := Finsupp.mem_support_iff.mp hτ
    have hτ_supp : τ ∈ (bdry (part i (m + 1) c)).support := by
      by_contra hnot
      have h0 := Finsupp.notMem_support_iff.mp hnot
      have h0' : part i m (bdry (part i (m + 1) c)) τ = 0 := by
        simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
        split_ifs
        · exact h0
        · rfl
      rw [Finsupp.sub_apply, h0, h0', sub_self] at hcoeff
      exact hcoeff rfl
    have hτ_in_O : ∀ s, τ s ∈ O i := bdry_mem_subspaceChains (hpart_in_O i (m + 1) c) τ hτ_supp
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hO_disj i j (Ne.symm hne)) (hτ_in_O t) (hj ▸ hzO j)
    subst hji
    have hhit : hits j m τ := ⟨hτ_in_O, t, hj.symm⟩
    simp [part, filterChain, hhit] at hcoeff
  -- Now prove both injectivity and surjectivity via `smallInclEquiv`!
  have hsm_bij := smallInclMap_bijective n (Set.range z)ᶜ hU_open hU_cov
  constructor
  · -- Injective
    intro v₁ v₂ heq
    have hdiff : excisionMap (n := n) z O hzO hO_disj (v₁ - v₂) = 0 := by
      rw [map_sub, heq, sub_self]
    suffices h0 : v₁ - v₂ = 0 from sub_eq_zero.mp h0
    set v := v₁ - v₂
    ext i
    -- Represent each `v j` by a relative cycle `c j` in `O j`
    have hrep : ∀ j, ∃ c : RelCycles n (O j) {p : O j | p.1 ≠ z j}, Submodule.Quotient.mk c = v j :=
      fun j => Submodule.Quotient.mk_surjective _ (v j)
    choose c hc_mk using hrep
    -- The sum `S = ∑ j, chainMap (inclMap (O j)) (c j).1` is a `𝒰`-small relative cycle mapping to 0!
    let S : Chain n Y := ∑ j : Fin k, chainMap (inclMap (O j)) (c j).1
    have hS_small : S ∈ SmallChains n 𝒰 := by
      refine Submodule.sum_mem _ fun j _ σ hσ => ⟨some j, ?_⟩
      exact chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2)
        (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _) σ hσ
    have hS_cyc : S ∈ RelCycles n Y (Set.range z)ᶜ := by
      cases n with
      | zero => trivial
      | succ m =>
        change bdry S ∈ subspaceChains m (Set.range z)ᶜ
        rw [map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [bdry_chainMap]
        exact chainMap_mem_subspaceChains (inclMap_ne_mem_compl_range z O hzO hO_disj j) (c j).2
    have hS_zero : smallInclMap n (Set.range z)ᶜ 𝒰
        (Submodule.Quotient.mk ⟨S, hS_small, hS_cyc⟩) = 0 := by
      have hmk : smallInclMap n (Set.range z)ᶜ 𝒰 (Submodule.Quotient.mk ⟨S, hS_small, hS_cyc⟩) =
          excisionMap (n := n) z O hzO hO_disj v := by
        simp only [excisionMap, LinearMap.coe_mk, AddHom.coe_mk, ← hc_mk]
        let term : Fin k → RelCycles n Y (Set.range z)ᶜ := fun j =>
          ⟨chainMap (inclMap (O j)) (c j).1, by
            cases n with
            | zero => trivial
            | succ m =>
              change bdry (chainMap (inclMap (O j)) (c j).1) ∈ subspaceChains m (Set.range z)ᶜ
              rw [bdry_chainMap]
              exact chainMap_mem_subspaceChains (inclMap_ne_mem_compl_range z O hzO hO_disj j) (c j).2⟩
        have hterm : ∀ j : Fin k,
            relMap (A := {p : O j | p.1 ≠ z j}) (B := (Set.range z)ᶜ) (inclMap (O j))
              (inclMap_ne_mem_compl_range z O hzO hO_disj j) (Submodule.Quotient.mk (c j)) =
            Submodule.mkQ (RelBdrys n Y (Set.range z)ᶜ) (term j) :=
          fun _ => rfl
        simp_rw [hterm, ← map_sum]
        change Submodule.mkQ (RelBdrys n Y (Set.range z)ᶜ) ⟨S, hS_cyc⟩ = _
        congr 1; apply Subtype.ext
        have hsum_val : (∑ j : Fin k, term j).1 = ∑ j : Fin k, (term j).1 :=
          map_sum (Submodule.subtype (RelCycles n Y (Set.range z)ᶜ)) term Finset.univ
        exact hsum_val.symm
      rw [hmk, hdiff]
    have hS_sm_zero : (Submodule.Quotient.mk ⟨S, hS_small, hS_cyc⟩ : SmallRelHomology n (Set.range z)ᶜ 𝒰) = 0 :=
      hsm_bij.1 (by rwa [map_zero])
    rw [Submodule.Quotient.mk_eq_zero] at hS_sm_zero
    obtain ⟨b, a, hb_sm, ha_sm, ha_A, hS_eq⟩ := hS_sm_zero
    dsimp only at hS_eq
    -- Extract coordinate `i`: `part i S = part i (chainMap (inclMap (O i)) (c i).1)`
    rw [← hc_mk i]
    change Submodule.Quotient.mk (c i) = (0 : RelHomology n (O i) {p : O i | p.1 ≠ z i})
    rw [Submodule.Quotient.mk_eq_zero]
    let b_i : Chain (n + 1) (O i) := liftSubspaceChain ⟨part i (n + 1) b, hpart_in_O i (n + 1) b⟩
    -- Show `chainMap (inclMap (O i)) ((c i).1 - bdry b_i) ∈ subspaceChains n (Set.range z)ᶜ`,
    -- hence `(c i).1 - bdry b_i ∈ subspaceChains n {p : O i | p.1 ≠ z i}`!
    have hdiff_i : chainMap (inclMap (O i)) ((c i).1 - bdry b_i) ∈ subspaceChains n (Set.range z)ᶜ := by
      have h1 : chainMap (inclMap (O i)) (bdry b_i) = bdry (part i (n + 1) b) := by
        rw [← bdry_chainMap, chainMap_incl_lift]
      rw [map_sub, h1]
      -- Note `part i n S = part i n (chainMap (inclMap (O i)) (c i).1)` and `part i n a = 0`!
      have hpart_S : part i n S = part i n (chainMap (inclMap (O i)) (c i).1) := by
        simp only [S, map_sum]
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          ext σ
          simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
            Finsupp.zero_apply]
          split_ifs with hh
          · by_contra hne
            have hσO : ∀ t, σ t ∈ O j := chainMap_mem_subspaceChains (A := Set.univ)
              (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _) σ (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨t, _⟩ := hh.2
            exact Set.disjoint_left.mp (hO_disj j i hji) (hσO t) (hh.1 t)
          · rfl
        · intro h; exact absurd (Finset.mem_univ i) h
      have hpart_a : part i n a = 0 := by
        ext σ
        simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
          Finsupp.zero_apply]
        split_ifs with hh
        · by_contra hne
          obtain ⟨t, ht⟩ := hh.2
          exact ha_A σ (Finsupp.mem_support_iff.mpr hne) t ⟨i, ht.symm⟩
        · rfl
      have hci_sub : chainMap (inclMap (O i)) (c i).1 - part i n (chainMap (inclMap (O i)) (c i).1) ∈
          subspaceChains n (Set.range z)ᶜ := by
        intro σ hσ t ⟨j, hj⟩
        have hcoeff := Finsupp.mem_support_iff.mp hσ
        have hσ_supp : σ ∈ (chainMap (inclMap (O i)) (c i).1).support := by
          by_contra hnot
          have h0 := Finsupp.notMem_support_iff.mp hnot
          simp [part, filterChain, Finsupp.filter_apply, h0] at hcoeff
        have hσO : ∀ s, σ s ∈ O i := chainMap_mem_subspaceChains (A := Set.univ)
          (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _) σ hσ_supp
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hO_disj i j (Ne.symm hne)) (hσO t) (hj ▸ hzO j)
        subst hji
        simp [part, filterChain, show hits j n σ from ⟨hσO, t, hj.symm⟩] at hcoeff
      have hpart_eq : part i n S = part i n (bdry b) := by
        rw [hS_eq, map_add, hpart_a, add_zero]
      have hbd := hbdry_part_diff n b hb_sm i
      have hcomb : chainMap (inclMap (O i)) (c i).1 - bdry (part i (n + 1) b) =
          (chainMap (inclMap (O i)) (c i).1 - part i n (chainMap (inclMap (O i)) (c i).1)) -
          (bdry (part i (n + 1) b) - part i n (bdry b)) := by
        rw [← hpart_S, hpart_eq]; abel
      rw [hcomb]
      exact Submodule.sub_mem _ hci_sub hbd
    refine ⟨b_i, (c i).1 - bdry b_i, ?_, by abel⟩
    intro τ hτ t htz
    have hinj : Function.Injective (fun σ : SingSimplex n (O i) => (inclMap (O i)).comp σ) := by
      intro σ₁ σ₂ h; ext s; exact congrArg (fun f : SingSimplex n Y => f s) h
    have hmem_supp : (inclMap (O i)).comp τ ∈ (chainMap (inclMap (O i)) ((c i).1 - bdry b_i)).support := by
      rw [Finsupp.mem_support_iff]
      change Finsupp.mapDomain (fun σ => (inclMap (O i)).comp σ) ((c i).1 - bdry b_i) ((inclMap (O i)).comp τ) ≠ 0
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      exact Finsupp.mem_support_iff.mp hτ
    exact hdiff_i _ hmem_supp t ⟨i, htz.symm⟩
  · -- Surjective
    intro x
    obtain ⟨x_sm, rfl⟩ := hsm_bij.2 x
    induction x_sm using Submodule.Quotient.induction_on with
    | H zc =>
      -- Build the `i`-th component `c_i = liftSubspaceChain (part i zc.1)` in `O i`!
      let ci : ∀ i : Fin k, Chain n (O i) := fun i =>
        liftSubspaceChain ⟨part i n zc.1, hpart_in_O i n zc.1⟩
      have hci_cyc : ∀ i : Fin k, ci i ∈ RelCycles n (O i) {p : O i | p.1 ≠ z i} := by
        intro i
        cases n with
        | zero => trivial
        | succ m =>
          change bdry (ci i) ∈ subspaceChains m {p : O i | p.1 ≠ z i}
          have hbd_in_comp : bdry (part i (m + 1) zc.1) ∈ subspaceChains m (Set.range z)ᶜ := by
            have h1 := hbdry_part_diff m zc.1 zc.2.1 i
            have h2 : part i m (bdry zc.1) = 0 := by
              ext σ
              simp only [part, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
                Finsupp.zero_apply]
              split_ifs with hh
              · by_contra hne
                obtain ⟨t, ht⟩ := hh.2
                exact zc.2.2 σ (Finsupp.mem_support_iff.mpr hne) t ⟨i, ht.symm⟩
              · rfl
            rw [h2, sub_zero] at h1
            exact h1
          intro τ hτ t htz
          have h1 : chainMap (inclMap (O i)) (bdry (ci i)) = bdry (part i (m + 1) zc.1) := by
            rw [← bdry_chainMap, chainMap_incl_lift]
          have hinj : Function.Injective (fun σ : SingSimplex m (O i) => (inclMap (O i)).comp σ) := by
            intro σ₁ σ₂ h; ext s; exact congrArg (fun f : SingSimplex m Y => f s) h
          have hsupp : (inclMap (O i)).comp τ ∈ (bdry (part i (m + 1) zc.1)).support := by
            rw [← h1, Finsupp.mem_support_iff]
            change Finsupp.mapDomain (fun σ => (inclMap (O i)).comp σ) (bdry (ci i)) ((inclMap (O i)).comp τ) ≠ 0
            rw [Finsupp.mapDomain_apply_of_injective hinj]
            exact Finsupp.mem_support_iff.mp hτ
          exact hbd_in_comp _ hsupp t ⟨i, htz.symm⟩
      refine ⟨fun i => Submodule.Quotient.mk ⟨ci i, hci_cyc i⟩, ?_⟩
      simp only [excisionMap, LinearMap.coe_mk, AddHom.coe_mk]
      let term : Fin k → RelCycles n Y (Set.range z)ᶜ := fun i =>
        ⟨chainMap (inclMap (O i)) (ci i), by
          cases n with
          | zero => trivial
          | succ m =>
            change bdry (chainMap (inclMap (O i)) (ci i)) ∈ subspaceChains m (Set.range z)ᶜ
            rw [bdry_chainMap]
            exact chainMap_mem_subspaceChains (inclMap_ne_mem_compl_range z O hzO hO_disj i) (hci_cyc i)⟩
      have hterm : ∀ i : Fin k,
          relMap (A := {p : O i | p.1 ≠ z i}) (B := (Set.range z)ᶜ) (inclMap (O i))
            (inclMap_ne_mem_compl_range z O hzO hO_disj i)
            (Submodule.Quotient.mk ⟨ci i, hci_cyc i⟩) =
          Submodule.mkQ (RelBdrys n Y (Set.range z)ᶜ) (term i) :=
        fun _ => rfl
      simp_rw [hterm, ← map_sum]
      change Submodule.Quotient.mk (∑ i : Fin k, term i) =
        (Submodule.Quotient.mk (⟨zc.1, zc.2.2⟩ : RelCycles n Y (Set.range z)ᶜ) :
          RelHomology n Y (Set.range z)ᶜ)
      rw [Submodule.Quotient.eq]
      refine ⟨0, zc.1 - ∑ i : Fin k, part i n zc.1, hsmall_decomp n zc.1 zc.2.1, ?_⟩
      change (∑ i : Fin k, term i).1 - zc.1 =
        bdry 0 + (zc.1 - ∑ i : Fin k, part i n zc.1)
      have hsum_val : (∑ i : Fin k, term i).1 = ∑ i : Fin k, chainMap (inclMap (O i)) (ci i) :=
        map_sum (Submodule.subtype (RelCycles n Y (Set.range z)ᶜ)) term Finset.univ
      rw [hsum_val]
      have heq_sum : ∑ i : Fin k, chainMap (inclMap (O i)) (ci i) = ∑ i : Fin k, part i n zc.1 :=
        Finset.sum_congr rfl fun i _ => chainMap_incl_lift _
      rw [heq_sum, map_zero, zero_add, sub_eq_add_neg, sub_eq_add_neg, finsupp_zmod2_neg_eq,
        finsupp_zmod2_neg_eq, add_comm (∑ i : Fin k, part i n zc.1)]

/-- Linear equivalence form of Lemma B7 (`excisionEquiv`). -/
noncomputable def excisionEquiv (z : Fin k → Y) (O : Fin k → Set Y)
    (hO_open : ∀ i, IsOpen (O i)) (hzO : ∀ i, z i ∈ O i)
    (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) :
    ((i : Fin k) → RelHomology n (O i) {p : O i | p.1 ≠ z i}) ≃ₗ[ZMod 2]
      RelHomology n Y (Set.range z)ᶜ :=
  LinearEquiv.ofBijective (excisionMap z O hzO hO_disj)
    (excisionMap_bijective z O hO_open hzO hO_disj)

/-- One-point excision isomorphism `H_n(O, O \ {z₀}) ≃ₗ[ZMod 2] H_n(Y, Y \ {z₀})`. -/
noncomputable def excisionOneEquiv (z₀ : Y) (O : Set Y) (hO_open : IsOpen O) (hzO : z₀ ∈ O) :
    RelHomology n O {p : O | p.1 ≠ z₀} ≃ₗ[ZMod 2] RelHomology n Y {y : Y | y ≠ z₀} := by
  let e1 := excisionEquiv (n := n) (k := 1) (fun _ => z₀) (fun _ => O)
    (fun _ => hO_open) (fun _ => hzO) (fun i j h => absurd (Subsingleton.elim i j) h)
  let e0 : RelHomology n O {p : O | p.1 ≠ z₀} ≃ₗ[ZMod 2]
      ((_ : Fin 1) → RelHomology n O {p : O | p.1 ≠ z₀}) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fwd := relMap (n := n) (A := (Set.range (fun _ : Fin 1 => z₀))ᶜ) (B := {y : Y | y ≠ z₀})
    (ContinuousMap.id Y) (fun _ hy h => hy ⟨0, h.symm⟩)
  let bwd := relMap (n := n) (A := {y : Y | y ≠ z₀}) (B := (Set.range (fun _ : Fin 1 => z₀))ᶜ)
    (ContinuousMap.id Y) (fun _ hy ⟨_, h⟩ => hy h.symm)
  let e2 : RelHomology n Y (Set.range (fun _ : Fin 1 => z₀))ᶜ ≃ₗ[ZMod 2]
      RelHomology n Y {y : Y | y ≠ z₀} :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by simp only [fwd, bwd]; rw [← relMap_comp]; exact relMap_id x
      right_inv := fun x => by simp only [fwd, bwd]; rw [← relMap_comp]; exact relMap_id x
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul }
  exact e0.trans (e1.trans e2)

theorem excisionOneEquiv_apply (z₀ : Y) (O : Set Y) (hO_open : IsOpen O) (hzO : z₀ ∈ O)
    (x : RelHomology n O {p : O | p.1 ≠ z₀}) :
    excisionOneEquiv z₀ O hO_open hzO x =
      relMap (inclMap O) (fun _ hp => hp) x := by
  change relMap (A := (Set.range (fun _ : Fin 1 => z₀))ᶜ) (B := {y : Y | y ≠ z₀})
    (ContinuousMap.id Y) (fun _ hy h => hy ⟨0, h.symm⟩)
    (∑ i : Fin 1, relMap (A := {p : O | p.1 ≠ z₀}) (B := (Set.range (fun _ : Fin 1 => z₀))ᶜ)
      (inclMap O) (inclMap_ne_mem_compl_range (fun _ : Fin 1 => z₀) (fun _ : Fin 1 => O)
        (fun _ => hzO) (fun i j h => absurd (Subsingleton.elim i j) h) i) x) = _
  rw [Fin.sum_univ_one, ← relMap_comp]
  rfl

/-- Forgetful compatibility in Lemma B7: forgetting all points except `z i` kills every
summand `j ≠ i` and equals `excisionOneEquiv` on summand `i`. -/
theorem excision_forget_compat (z : Fin k → Y) (O : Fin k → Set Y)
    (hO_open : ∀ i, IsOpen (O i)) (hzO : ∀ i, z i ∈ O i)
    (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (i : Fin k) (v : (j : Fin k) → RelHomology n (O j) {p : O j | p.1 ≠ z j}) :
    relMap (A := (Set.range z)ᶜ) (B := {y : Y | y ≠ z i})
      (ContinuousMap.id Y) (fun _ hy h => hy ⟨i, h.symm⟩)
      (excisionEquiv z O hO_open hzO hO_disj v) =
      excisionOneEquiv (z i) (O i) (hO_open i) (hzO i) (v i) := by
  simp only [excisionEquiv, LinearEquiv.ofBijective_apply, excisionMap, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, excisionOneEquiv_apply]
  rw [Finset.sum_eq_single i]
  · rw [← relMap_comp]; rfl
  · intro j _ hji
    rw [← relMap_comp]
    -- Since `O j ⊆ {y | y ≠ z i}`, every chain from `O j` lands in `subspaceChains {y | y ≠ z i}` → 0!
    set x := v j
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      change Submodule.Quotient.mk _ = (0 : RelHomology n Y {y : Y | y ≠ z i})
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨0, chainMap ((ContinuousMap.id Y).comp (inclMap (O j))) c.1, ?_, by simp⟩
      refine chainMap_mem_subspaceChains (A := Set.univ) ?_ (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
      intro p _ hEq
      have hp_eq : p.1 = z i := hEq
      exact Set.disjoint_left.mp (hO_disj j i hji) p.2 (hp_eq.symm ▸ hzO i)
  · intro h; exact absurd (Finset.mem_univ i) h

end Excision

/-! ### Lemma B8: Connecting Isomorphism, Mayer–Vietoris, and Local Generator -/

private theorem redMap_eq_of_homotopy {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f g : C(Y, Z)) (H : C(I × Y, Z))
    (h0 : ∀ y, H (0, y) = f y) (h1 : ∀ y, H (1, y) = g y) (x : RedHomology n Y) :
    redMap f x = redMap g x := by
  have hf : hmtZero H = f := ContinuousMap.ext h0
  have hg : hmtOne H = g := ContinuousMap.ext h1
  have h := congrArg (fun L => L x) (redMap_homotopy (n := n) H)
  rwa [hf, hg] at h

private theorem relMap_congr {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} {f g : C(Y, Z)} (hfg : f = g)
    (hf : ∀ y ∈ A, f y ∈ B) (hg : ∀ y ∈ A, g y ∈ B) (x : RelHomology n Y A) :
    relMap f hf x = relMap g hg x := by
  subst hfg; rfl

/-- For a contractible space `Y` and nonempty `A ⊆ Y`, the connecting map
`∂_* : H_{n+1}(Y, A) → H̃_n(A)` is an `F₂`-linear equivalence. -/
noncomputable def connectMap_equiv_of_contractible {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} (y₀ : Y) (H : C(I × Y, Y)) (hH0 : ∀ y, H (0, y) = y) (hH1 : ∀ y, H (1, y) = y₀) :
    RelHomology (n + 1) Y A ≃ₗ[ZMod 2] RedHomology n A := by
  refine LinearEquiv.ofBijective (connectMap n Y A) ⟨?_, ?_⟩
  · -- Injective
    intro x₁ x₂ heq
    have hdiff : connectMap n Y A (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
    revert hdiff; generalize x₁ - x₂ = x; intro hdiff
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      change Submodule.Quotient.mk _ = (0 : RedHomology n A) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff ⊢
      obtain ⟨a', ha'⟩ := hdiff
      let a : Chain (n + 1) Y := chainMap (inclMap A) a'
      have ha_sub : a ∈ subspaceChains (n + 1) A :=
        chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
      have hbd_a : bdry a = bdry c.1 := by
        rw [show a = chainMap (inclMap A) a' from rfl, bdry_chainMap, ← ha']
        exact chainMap_incl_lift ⟨bdry c.1, c.2⟩
      have hcyc : c.1 + a ∈ RedCycles (n + 1) Y := by
        change bdry (c.1 + a) = 0
        rw [map_add, hbd_a, finsupp_zmod2_add_self]
      have hzero : (Submodule.Quotient.mk ⟨c.1 + a, hcyc⟩ : RedHomology (n + 1) Y) = 0 :=
        redHomology_eq_zero_of_contractible y₀ H hH0 hH1 _
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      obtain ⟨b, hb⟩ := hzero
      dsimp only at hb
      refine ⟨b, a, ha_sub, ?_⟩
      calc c.1 = (c.1 + a) + a := by rw [add_assoc c.1, finsupp_zmod2_add_self, add_zero]
        _ = bdry b + a := by rw [hb]
  · -- Surjective
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      let zY : Chain n Y := chainMap (inclMap A) z.1
      have hzY_cyc : zY ∈ RedCycles n Y := by
        cases n with
        | zero => change aug zY = 0; simp only [zY, aug_chainMap]; exact z.2
        | succ k =>
          change bdry zY = 0
          have hz0 : bdry z.1 = 0 := z.2
          simp only [zY, bdry_chainMap, hz0, map_zero]
      have hzero : (Submodule.Quotient.mk ⟨zY, hzY_cyc⟩ : RedHomology n Y) = 0 :=
        redHomology_eq_zero_of_contractible y₀ H hH0 hH1 _
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      obtain ⟨c, hc⟩ := hzero
      dsimp only at hc
      have hc_rel : c ∈ RelCycles (n + 1) Y A := by
        change bdry c ∈ subspaceChains n A
        rw [← hc]
        exact chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
      refine ⟨Submodule.Quotient.mk ⟨c, hc_rel⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1; apply Subtype.ext
      change liftSubspaceChain ⟨bdry c, hc_rel⟩ = z.1
      rw [← liftSubspaceChain_chainMap_incl z.1]
      congr 1; apply Subtype.ext; exact hc.symm

/-- Two-set Mayer–Vietoris connecting isomorphism `H̃_{j+1}(W) ≃ₗ[ZMod 2] H̃_j(U' ∩ V')`
when `W = U' ∪ V'` is an open cover by two contractible subspaces `U', V'`. -/
noncomputable def mayerVietoris_connect {j : ℕ} {W : Type*} [TopologicalSpace W]
    {U' V' : Set W} (hU_open : IsOpen U') (hV_open : IsOpen V') (hcov : ∀ w : W, w ∈ U' ∨ w ∈ V')
    (hU_zero_j : ∀ x : RedHomology j U', x = 0)
    (hU_zero_j1 : ∀ x : RedHomology (j + 1) U', x = 0)
    (hV_zero_j : ∀ x : RedHomology j V', x = 0)
    (hV_zero_j1 : ∀ x : RedHomology (j + 1) V', x = 0) :
    RedHomology (j + 1) W ≃ₗ[ZMod 2] RedHomology j (U' ∩ V' : Set W) := by
  classical
  let 𝒰 : Bool → Set W := fun b => if b then U' else V'
  have h𝒰_open : ∀ b, IsOpen (𝒰 b) := fun b => by cases b <;> simpa [𝒰]
  have h𝒰_cov : ∀ w, ∃ b, w ∈ 𝒰 b := fun w => by
    rcases hcov w with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  -- For any `𝒰`-small `(j+1)`-cycle `z`, split `z = zU + zV` via `filterChain (∀ t, σ t ∈ U')`
  let inU : ∀ m, SingSimplex m W → Prop := fun _ σ => ∀ t, σ t ∈ U'
  let splitU : ∀ m, Chain m W →ₗ[ZMod 2] Chain m W := fun m => filterChain (inU m)
  let splitV : ∀ m, Chain m W →ₗ[ZMod 2] Chain m W := fun m => filterChain (fun σ => ¬ inU m σ)
  have hsplitU_mem : ∀ m (c : Chain m W), splitU m c ∈ subspaceChains m U' := by
    intro m c σ hσ
    have hne := Finsupp.mem_support_iff.mp hσ
    simp only [splitU, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  have hsplitV_mem : ∀ m (c : Chain m W), c ∈ SmallChains m 𝒰 → splitV m c ∈ subspaceChains m V' := by
    intro m c hc σ hσ
    have hnot : ¬ inU m σ := by
      intro hin
      have hne := Finsupp.mem_support_iff.mp hσ
      simp [splitV, filterChain, hin] at hne
    have hσ_supp : σ ∈ c.support := by
      have hne := Finsupp.mem_support_iff.mp hσ
      simpa [splitV, filterChain, hnot] using hne
    obtain ⟨b, hb⟩ := hc σ hσ_supp
    cases b with
    | true => exact absurd hb hnot
    | false => exact hb
  have hbdry_inter : ∀ (z : SmallRedCycles (j + 1) 𝒰),
      bdry (splitU (j + 1) z.1) ∈ subspaceChains j (U' ∩ V') := by
    intro z
    have hU := bdry_mem_subspaceChains (hsplitU_mem (j + 1) z.1)
    have heq : bdry (splitU (j + 1) z.1) = bdry (splitV (j + 1) z.1) := by
      have hsum : splitU (j + 1) z.1 + splitV (j + 1) z.1 = z.1 := filterChain_add_compl _ z.1
      have h0 : bdry (splitU (j + 1) z.1) + bdry (splitV (j + 1) z.1) = 0 := by
        rw [← map_add, hsum]; exact z.2.2
      calc bdry (splitU (j + 1) z.1) = bdry (splitU (j + 1) z.1) + 0 := (add_zero _).symm
        _ = bdry (splitU (j + 1) z.1) + (bdry (splitU (j + 1) z.1) + bdry (splitV (j + 1) z.1)) := by rw [h0]
        _ = (bdry (splitU (j + 1) z.1) + bdry (splitU (j + 1) z.1)) + bdry (splitV (j + 1) z.1) := by abel
        _ = bdry (splitV (j + 1) z.1) := by rw [finsupp_zmod2_add_self, zero_add]
    have hV : bdry (splitU (j + 1) z.1) ∈ subspaceChains j V' :=
      heq ▸ bdry_mem_subspaceChains (hsplitV_mem (j + 1) z.1 z.2.1)
    intro σ hσ t; exact ⟨hU σ hσ t, hV σ hσ t⟩
  -- Define linear map on `SmallRedHomology (j + 1) 𝒰`
  let mvSmall : SmallRedHomology (j + 1) 𝒰 →ₗ[ZMod 2] RedHomology j (U' ∩ V' : Set W) :=
    Submodule.mapQ (SmallRedBdrys (j + 1) 𝒰) (RedBdrys j (U' ∩ V' : Set W))
      { toFun := fun z => ⟨liftSubspaceChain ⟨bdry (splitU (j + 1) z.1), hbdry_inter z⟩, by
          cases j with
          | zero =>
            change aug (liftSubspaceChain _) = 0
            rw [aug_liftSubspaceChain, aug_bdry]
          | succ m =>
            change bdry (liftSubspaceChain _) = 0
            rw [bdry_liftSubspaceChain]
            have h0 : bdry (bdry (splitU (m + 2) z.1)) = 0 := bdry_bdry _
            have hsub0 : (⟨bdry (bdry (splitU (m + 2) z.1)),
                bdry_mem_subspaceChains (hbdry_inter z)⟩ : subspaceChains m (U' ∩ V')) = 0 :=
              Subtype.ext h0
            rw [hsub0, map_zero]⟩
        map_add' := fun z₁ z₂ => Subtype.ext (by
          show liftSubspaceChain _ = liftSubspaceChain _ + liftSubspaceChain _
          rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add])
        map_smul' := fun r z => Subtype.ext (by
          show liftSubspaceChain _ = r • liftSubspaceChain _
          rw [← map_smul]; congr 1; apply Subtype.ext; simp [map_smul]) }
      (by
        rintro z ⟨b, hb_sm, hzb⟩
        -- `splitU (j+1) (bdry b) + bdry (splitU (j+2) b) ∈ subspaceChains (j+1) (U' ∩ V')`
        -- and its boundary equals `bdry (splitU (j+1) z.1)`!
        have hdiff_UV : splitU (j + 1) z.1 + bdry (splitU (j + 2) b) ∈ subspaceChains (j + 1) (U' ∩ V') := by
          have hU := Submodule.add_mem _ (hsplitU_mem (j + 1) z.1)
            (bdry_mem_subspaceChains (hsplitU_mem (j + 2) b))
          have hV_eq : splitU (j + 1) z.1 + bdry (splitU (j + 2) b) =
              splitV (j + 1) z.1 + bdry (splitV (j + 2) b) := by
            have h1 : splitU (j + 1) z.1 + splitV (j + 1) z.1 = bdry b := by
              rw [filterChain_add_compl, hzb]
            have h2 : bdry (splitU (j + 2) b) + bdry (splitV (j + 2) b) = bdry b := by
              rw [← map_add, filterChain_add_compl]
            have h3 : (splitU (j + 1) z.1 + splitV (j + 1) z.1) +
                (bdry (splitU (j + 2) b) + bdry (splitV (j + 2) b)) = 0 := by
              rw [h1, h2, finsupp_zmod2_add_self]
            calc splitU (j + 1) z.1 + bdry (splitU (j + 2) b)
                = (splitU (j + 1) z.1 + bdry (splitU (j + 2) b)) +
                  ((splitU (j + 1) z.1 + splitV (j + 1) z.1) +
                    (bdry (splitU (j + 2) b) + bdry (splitV (j + 2) b))) := by rw [h3, add_zero]
              _ = (splitU (j + 1) z.1 + splitU (j + 1) z.1) +
                  (bdry (splitU (j + 2) b) + bdry (splitU (j + 2) b)) +
                  (splitV (j + 1) z.1 + bdry (splitV (j + 2) b)) := by abel
              _ = splitV (j + 1) z.1 + bdry (splitV (j + 2) b) := by
                  rw [finsupp_zmod2_add_self, finsupp_zmod2_add_self, zero_add, zero_add]
          have hV : splitU (j + 1) z.1 + bdry (splitU (j + 2) b) ∈ subspaceChains (j + 1) V' :=
            hV_eq ▸ Submodule.add_mem _ (hsplitV_mem (j + 1) z.1 z.2.1)
              (bdry_mem_subspaceChains (hsplitV_mem (j + 2) b hb_sm))
          intro σ hσ t; exact ⟨hU σ hσ t, hV σ hσ t⟩
        refine ⟨liftSubspaceChain ⟨splitU (j + 1) z.1 + bdry (splitU (j + 2) b), hdiff_UV⟩, ?_⟩
        change liftSubspaceChain ⟨bdry (splitU (j + 1) z.1), hbdry_inter z⟩ =
          bdry (liftSubspaceChain ⟨splitU (j + 1) z.1 + bdry (splitU (j + 2) b), hdiff_UV⟩)
        rw [bdry_liftSubspaceChain]
        congr 1; apply Subtype.ext
        change bdry (splitU (j + 1) z.1) = bdry (splitU (j + 1) z.1 + bdry (splitU (j + 2) b))
        rw [map_add, bdry_bdry, add_zero])
  -- Prove `mvSmall` is bijective!
  have hbij : Function.Bijective mvSmall := by
    constructor
    · -- Injective
      intro x₁ x₂ heq
      have hdiff : mvSmall (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
      suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
      revert hdiff; generalize x₁ - x₂ = x; intro hdiff
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        change Submodule.Quotient.mk _ = (0 : RedHomology j (U' ∩ V' : Set W)) at hdiff
        rw [Submodule.Quotient.mk_eq_zero] at hdiff ⊢
        obtain ⟨cUV, hcUV⟩ := hdiff
        let cW : Chain (j + 1) W := chainMap (inclMap (U' ∩ V')) cUV
        have hcW_U : cW ∈ subspaceChains (j + 1) U' :=
          chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2.1) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
        have hcW_V : cW ∈ subspaceChains (j + 1) V' :=
          chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
        have hbd_cW : bdry cW = bdry (splitU (j + 1) z.1) := by
          rw [show cW = chainMap (inclMap (U' ∩ V')) cUV from rfl, bdry_chainMap, ← hcUV]
          exact chainMap_incl_lift ⟨bdry (splitU (j + 1) z.1), hbdry_inter z⟩
        -- `splitU z.1 + cW` is a `(j+1)`-cycle in `U'`, hence bounds `bU` in `U'`!
        let zU_cyc := liftSubspaceChain ⟨splitU (j + 1) z.1 + cW,
          Submodule.add_mem _ (hsplitU_mem (j + 1) z.1) hcW_U⟩
        have hzU_mem : zU_cyc ∈ RedCycles (j + 1) U' := by
          change bdry zU_cyc = 0
          rw [bdry_liftSubspaceChain]
          have h0 : bdry (splitU (j + 1) z.1 + cW) = 0 := by
            rw [map_add, hbd_cW, finsupp_zmod2_add_self]
          have hsub0 : (⟨bdry (splitU (j + 1) z.1 + cW),
              bdry_mem_subspaceChains (Submodule.add_mem _ (hsplitU_mem (j + 1) z.1) hcW_U)⟩ :
              subspaceChains j U') = 0 := Subtype.ext h0
          rw [hsub0, map_zero]
        have hzU_zero := hU_zero_j1 (Submodule.Quotient.mk ⟨zU_cyc, hzU_mem⟩)
        rw [Submodule.Quotient.mk_eq_zero] at hzU_zero
        obtain ⟨bU, hbU⟩ := hzU_zero
        dsimp only at hbU
        -- `splitV z.1 + cW` is a `(j+1)`-cycle in `V'`, hence bounds `bV` in `V'`!
        let zV_cyc := liftSubspaceChain ⟨splitV (j + 1) z.1 + cW,
          Submodule.add_mem _ (hsplitV_mem (j + 1) z.1 z.2.1) hcW_V⟩
        have hzV_mem : zV_cyc ∈ RedCycles (j + 1) V' := by
          change bdry zV_cyc = 0
          rw [bdry_liftSubspaceChain]
          have hbd_V : bdry (splitV (j + 1) z.1) = bdry (splitU (j + 1) z.1) := by
            have h0 : bdry (splitU (j + 1) z.1) + bdry (splitV (j + 1) z.1) = 0 := by
              rw [← map_add, filterChain_add_compl]; exact z.2.2
            calc bdry (splitV (j + 1) z.1) = bdry (splitU (j + 1) z.1) + (bdry (splitU (j + 1) z.1) + bdry (splitV (j + 1) z.1)) := by
                  rw [← add_assoc (bdry (splitU (j + 1) z.1)), finsupp_zmod2_add_self, zero_add]
              _ = bdry (splitU (j + 1) z.1) := by rw [h0, add_zero]
          have h0 : bdry (splitV (j + 1) z.1 + cW) = 0 := by
            rw [map_add, hbd_V, hbd_cW, finsupp_zmod2_add_self]
          have hsub0 : (⟨bdry (splitV (j + 1) z.1 + cW),
              bdry_mem_subspaceChains (Submodule.add_mem _ (hsplitV_mem (j + 1) z.1 z.2.1) hcW_V)⟩ :
              subspaceChains j V') = 0 := Subtype.ext h0
          rw [hsub0, map_zero]
        have hzV_zero := hV_zero_j1 (Submodule.Quotient.mk ⟨zV_cyc, hzV_mem⟩)
        rw [Submodule.Quotient.mk_eq_zero] at hzV_zero
        obtain ⟨bV, hbV⟩ := hzV_zero
        dsimp only at hbV
        -- `b = chainMap (inclMap U') bU + chainMap (inclMap V') bV` is `𝒰`-small with `bdry b = z.1`!
        let bUW := chainMap (inclMap U') bU
        let bVW := chainMap (inclMap V') bV
        refine ⟨bUW + bVW, Submodule.add_mem _
          (fun σ hσ => ⟨true, chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2)
            (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _) σ hσ⟩)
          (fun σ hσ => ⟨false, chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2)
            (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _) σ hσ⟩), ?_⟩
        rw [map_add]
        have h1 : bdry bUW = splitU (j + 1) z.1 + cW := by
          simp only [bUW, bdry_chainMap, ← hbU, zU_cyc, chainMap_incl_lift]
        have h2 : bdry bVW = splitV (j + 1) z.1 + cW := by
          simp only [bVW, bdry_chainMap, ← hbV, zV_cyc, chainMap_incl_lift]
        rw [h1, h2]
        calc z.1 = splitU (j + 1) z.1 + splitV (j + 1) z.1 := (filterChain_add_compl _ z.1).symm
          _ = (splitU (j + 1) z.1 + splitV (j + 1) z.1) + (cW + cW) := by
              rw [finsupp_zmod2_add_self, add_zero]
          _ = splitU (j + 1) z.1 + cW + (splitV (j + 1) z.1 + cW) := by abel
    · -- Surjective
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        -- Push `w` into `U'` and `V'`; both bound!
        let iU : C((U' ∩ V' : Set W), U') :=
          ⟨fun p => ⟨p.1, p.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩
        let iV : C((U' ∩ V' : Set W), V') :=
          ⟨fun p => ⟨p.1, p.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
        have h0U : (Submodule.Quotient.mk ⟨chainMap iU w.1, by
            cases j with
            | zero => change aug (chainMap iU w.1) = 0; rw [aug_chainMap]; exact w.2
            | succ k =>
              change bdry (chainMap iU w.1) = 0
              have hw0 : bdry w.1 = 0 := w.2
              rw [bdry_chainMap, hw0, map_zero]⟩ : RedHomology j U') = 0 :=
          hU_zero_j (redMap iU (Submodule.Quotient.mk w))
        have h0V : (Submodule.Quotient.mk ⟨chainMap iV w.1, by
            cases j with
            | zero => change aug (chainMap iV w.1) = 0; rw [aug_chainMap]; exact w.2
            | succ k =>
              change bdry (chainMap iV w.1) = 0
              have hw0 : bdry w.1 = 0 := w.2
              rw [bdry_chainMap, hw0, map_zero]⟩ : RedHomology j V') = 0 :=
          hV_zero_j (redMap iV (Submodule.Quotient.mk w))
        rw [Submodule.Quotient.mk_eq_zero] at h0U h0V
        obtain ⟨aU, haU⟩ := h0U
        obtain ⟨aV, haV⟩ := h0V
        dsimp only at haU haV
        let zU := chainMap (inclMap U') aU
        let zV := chainMap (inclMap V') aV
        have hzU_in : zU ∈ subspaceChains (j + 1) U' :=
          chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
        have hzV_in : zV ∈ subspaceChains (j + 1) V' :=
          chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2) (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
        have hbdU : bdry zU = chainMap (inclMap (U' ∩ V')) w.1 := by
          simp only [zU, bdry_chainMap]
          rw [← haU, ← chainMap_comp]; rfl
        have hbdV : bdry zV = chainMap (inclMap (U' ∩ V')) w.1 := by
          simp only [zV, bdry_chainMap]
          rw [← haV, ← chainMap_comp]; rfl
        have hz_sm : zU + zV ∈ SmallChains (j + 1) 𝒰 :=
          Submodule.add_mem _ (fun σ hσ => ⟨true, hzU_in σ hσ⟩) (fun σ hσ => ⟨false, hzV_in σ hσ⟩)
        have hz_cyc : zU + zV ∈ RedCycles (j + 1) W := by
          change bdry (zU + zV) = 0
          rw [map_add, hbdU, hbdV, finsupp_zmod2_add_self]
        refine ⟨Submodule.Quotient.mk ⟨zU + zV, hz_sm, hz_cyc⟩, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq]
        -- `splitU (zU + zV) = zU + splitU zV`, and `splitU zV ∈ subspaceChains (U' ∩ V')`!
        have hsU_zU : splitU (j + 1) zU = zU := by
          ext σ; simp only [splitU, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
          split_ifs with h
          · rfl
          · by_contra hne; exact h (hzU_in σ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
        have hsU_zV_UV : splitU (j + 1) zV ∈ subspaceChains (j + 1) (U' ∩ V') := by
          intro σ hσ t
          have hne := Finsupp.mem_support_iff.mp hσ
          simp only [splitU, filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hne
          split_ifs at hne with hU
          · exact ⟨hU t, hzV_in σ (Finsupp.mem_support_iff.mpr hne) t⟩
          · exact absurd rfl hne
        refine ⟨liftSubspaceChain ⟨splitU (j + 1) zV, hsU_zV_UV⟩, ?_⟩
        change liftSubspaceChain ⟨bdry (splitU (j + 1) (zU + zV)), _⟩ - w.1 =
          bdry (liftSubspaceChain ⟨splitU (j + 1) zV, hsU_zV_UV⟩)
        rw [bdry_liftSubspaceChain, ← liftSubspaceChain_chainMap_incl w.1, ← map_sub]
        congr 1; apply Subtype.ext
        change bdry (splitU (j + 1) (zU + zV)) - chainMap (inclMap (U' ∩ V')) w.1 =
          bdry (splitU (j + 1) zV)
        rw [map_add, hsU_zU, map_add, hbdU, sub_eq_add_neg, finsupp_zmod2_neg_eq]
        calc chainMap (inclMap (U' ∩ V')) w.1 + bdry (splitU (j + 1) zV) + chainMap (inclMap (U' ∩ V')) w.1
            = (chainMap (inclMap (U' ∩ V')) w.1 + chainMap (inclMap (U' ∩ V')) w.1) +
              bdry (splitU (j + 1) zV) := by abel
          _ = bdry (splitU (j + 1) zV) := by rw [finsupp_zmod2_add_self, zero_add]
  exact (smallRedInclEquiv (j + 1) h𝒰_open h𝒰_cov).symm.trans (LinearEquiv.ofBijective mvSmall hbij)

/-- Explicit evaluation of `mayerVietoris_connect` on a cycle `zU + zV` already split into `U'` and `V'`. -/
theorem mayerVietoris_connect_split {j : ℕ} {W : Type*} [TopologicalSpace W]
    {U' V' : Set W} (hU_open : IsOpen U') (hV_open : IsOpen V') (hcov : ∀ w : W, w ∈ U' ∨ w ∈ V')
    (hU_zero_j : ∀ x : RedHomology j U', x = 0)
    (hU_zero_j1 : ∀ x : RedHomology (j + 1) U', x = 0)
    (hV_zero_j : ∀ x : RedHomology j V', x = 0)
    (hV_zero_j1 : ∀ x : RedHomology (j + 1) V', x = 0)
    {zU zV : Chain (j + 1) W} (hzU : zU ∈ subspaceChains (j + 1) U')
    (hzV : zV ∈ subspaceChains (j + 1) V')
    (hcyc : zU + zV ∈ RedCycles (j + 1) W)
    (hbd_inter : bdry zU ∈ subspaceChains j (U' ∩ V'))
    (hbd_cyc : liftSubspaceChain ⟨bdry zU, hbd_inter⟩ ∈ RedCycles j (U' ∩ V' : Set W)) :
    mayerVietoris_connect hU_open hV_open hcov hU_zero_j hU_zero_j1 hV_zero_j hV_zero_j1
      (Submodule.Quotient.mk ⟨zU + zV, hcyc⟩) =
      Submodule.Quotient.mk ⟨liftSubspaceChain ⟨bdry zU, hbd_inter⟩, hbd_cyc⟩ := by
  classical
  -- Unfold `mayerVietoris_connect`: `zU + zV` is already small for `{U', V'}`!
  let 𝒰 : Bool → Set W := fun b => if b then U' else V'
  have h𝒰_open : ∀ b, IsOpen (𝒰 b) := fun b => by cases b <;> simpa [𝒰]
  have h𝒰_cov : ∀ w, ∃ b, w ∈ 𝒰 b := fun w => by rcases hcov w with h | h; exact ⟨true, h⟩; exact ⟨false, h⟩
  have hsm : zU + zV ∈ SmallChains (j + 1) 𝒰 :=
    Submodule.add_mem _ (fun σ hσ => ⟨true, hzU σ hσ⟩) (fun σ hσ => ⟨false, hzV σ hσ⟩)
  have hpre : (smallRedInclEquiv (j + 1) h𝒰_open h𝒰_cov).symm (Submodule.Quotient.mk ⟨zU + zV, hcyc⟩) =
      Submodule.Quotient.mk ⟨zU + zV, hsm, hcyc⟩ := by
    apply (smallRedInclEquiv (j + 1) h𝒰_open h𝒰_cov).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  simp only [mayerVietoris_connect, LinearEquiv.trans_apply, hpre]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  let inU : SingSimplex (j + 1) W → Prop := fun σ => ∀ t, σ t ∈ U'
  have hsU_zU : filterChain inU zU = zU := by
    ext σ; simp only [filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
    split_ifs with h
    · rfl
    · by_contra hne; exact h (hzU σ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hsU_zV : filterChain inU zV ∈ subspaceChains (j + 1) (U' ∩ V') := by
    intro σ hσ t
    have hne := Finsupp.mem_support_iff.mp hσ
    simp only [filterChain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply] at hne
    split_ifs at hne with hU
    · exact ⟨hU t, hzV σ (Finsupp.mem_support_iff.mpr hne) t⟩
    · exact absurd rfl hne
  refine ⟨liftSubspaceChain ⟨filterChain inU zV, hsU_zV⟩, ?_⟩
  change liftSubspaceChain ⟨bdry (filterChain inU (zU + zV)), _⟩ -
    liftSubspaceChain ⟨bdry zU, hbd_inter⟩ = bdry (liftSubspaceChain ⟨filterChain inU zV, hsU_zV⟩)
  rw [bdry_liftSubspaceChain, ← map_sub]
  congr 1; apply Subtype.ext
  change bdry (filterChain inU (zU + zV)) - bdry zU = bdry (filterChain inU zV)
  rw [map_add, hsU_zU, map_add, sub_eq_add_neg, finsupp_zmod2_neg_eq]
  calc bdry zU + bdry (filterChain inU zV) + bdry zU
      = (bdry zU + bdry zU) + bdry (filterChain inU zV) := by abel
    _ = bdry (filterChain inU zV) := by rw [finsupp_zmod2_add_self, zero_add]

/-! ### Boundary and Interior of `Simplex n`, Radial Retraction, and `H̃_{n-1}(∂Δ^n) ≃ ℤ/2` -/

/-- Boundary `∂Δ^n = {t ∈ Simplex n | ∃ i, t i = 0}`. -/
def SimplexBdy (n : ℕ) : Set (Simplex n) :=
  {t : Simplex n | ∃ i : Fin (n + 1), t.1 i = 0}

/-- Open interior `int Δ^n = {t ∈ Simplex n | ∀ i, 0 < t i}`. -/
def SimplexInt (n : ℕ) : Set (Simplex n) :=
  {t : Simplex n | ∀ i : Fin (n + 1), 0 < t.1 i}

theorem simplexInt_isOpen (n : ℕ) : IsOpen (SimplexInt n) := by
  have heq : SimplexInt n = ⋂ i : Fin (n + 1), {t : Simplex n | 0 < t.1 i} := by ext t; simp [SimplexInt]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage ((continuous_apply i).comp continuous_subtype_val)

theorem simplexBdy_eq_compl_int (n : ℕ) : SimplexBdy n = (SimplexInt n)ᶜ := by
  ext t
  simp only [SimplexBdy, SimplexInt, mem_ofPred_eq, mem_compl_iff, not_forall, not_lt]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi.le⟩
  · rintro ⟨i, hi⟩; exact ⟨i, le_antisymm hi (t.2.1 i)⟩

/-- Closed-form radial exit projection from `a ∈ SimplexInt n` sending `Simplex n \ {a}` onto
`SimplexBdy n`, with straight-line deformation retraction! -/
noncomputable def simplexRadialRetract {n : ℕ} (a : Simplex n) (ha : a ∈ SimplexInt n)
    (t : Simplex n) (ht : t ≠ a) : Simplex n :=
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => (a.1 i - t.1 i) / a.1 i)
  ⟨fun i => a.1 i + M⁻¹ * (t.1 i - a.1 i),
    ⟨fun i => by
      have hM_pos : 0 < M := by
        -- Since `∑ a.1 = ∑ t.1 = 1` and `t ≠ a`, some coordinate has `t.1 j < a.1 j`
        have hex : ∃ j, t.1 j < a.1 j := by
          by_contra hall; push Not at hall
          have hsum_eq : ∑ j, (t.1 j - a.1 j) = 0 := by
            rw [Finset.sum_sub_distrib, t.2.2, a.2.2, sub_self]
          have h0 : ∀ j, t.1 j - a.1 j = 0 := fun j =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.mpr (hall r))).mp hsum_eq j (Finset.mem_univ j)
          exact ht (Subtype.ext (funext fun j => sub_eq_zero.mp (h0 j)))
        obtain ⟨j, hj⟩ := hex
        exact lt_of_lt_of_le (div_pos (by linarith) (ha j))
          (Finset.le_sup' (f := fun i : Fin (n + 1) => (a.1 i - t.1 i) / a.1 i) (Finset.mem_univ j))
      have hle : (a.1 i - t.1 i) / a.1 i ≤ M :=
        Finset.le_sup' (f := fun i : Fin (n + 1) => (a.1 i - t.1 i) / a.1 i) (Finset.mem_univ i)
      have hmul : a.1 i - t.1 i ≤ M * a.1 i := (div_le_iff₀ (ha i)).mp hle
      have h1 : M⁻¹ * (a.1 i - t.1 i) ≤ a.1 i := by
        calc M⁻¹ * (a.1 i - t.1 i) ≤ M⁻¹ * (M * a.1 i) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hM_pos.le)
          _ = a.1 i := by field_simp [hM_pos.ne']
      linarith,
     by
       rw [Finset.sum_add_distrib, a.2.2, ← Finset.mul_sum, Finset.sum_sub_distrib, t.2.2, a.2.2,
         sub_self, mul_zero, add_zero]⟩⟩

theorem simplexRadialRetract_mem_bdy {n : ℕ} (a : Simplex n) (ha : a ∈ SimplexInt n)
    (t : Simplex n) (ht : t ≠ a) : simplexRadialRetract a ha t ht ∈ SimplexBdy n := by
  set f : Fin (n + 1) → ℝ := fun i => (a.1 i - t.1 i) / a.1 i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty f
  have hM_pos : 0 < Finset.univ.sup' Finset.univ_nonempty f := by
    have hex : ∃ j, t.1 j < a.1 j := by
      by_contra hall; push Not at hall
      have hsum_eq : ∑ j, (t.1 j - a.1 j) = 0 := by
        rw [Finset.sum_sub_distrib, t.2.2, a.2.2, sub_self]
      have h0 : ∀ j, t.1 j - a.1 j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.mpr (hall r))).mp hsum_eq j (Finset.mem_univ j)
      exact ht (Subtype.ext (funext fun j => sub_eq_zero.mp (h0 j)))
    obtain ⟨j, hj⟩ := hex
    exact lt_of_lt_of_le (div_pos (by linarith) (ha j)) (Finset.le_sup' f (Finset.mem_univ j))
  refine ⟨i₀, ?_⟩
  change a.1 i₀ + (Finset.univ.sup' Finset.univ_nonempty f)⁻¹ * (t.1 i₀ - a.1 i₀) = 0
  rw [hi₀]
  have hpos_i : 0 < a.1 i₀ - t.1 i₀ := by
    have : 0 < f i₀ := hi₀ ▸ hM_pos
    exact (div_pos_iff_of_pos_right (ha i₀)).mp this
  simp only [f]; field_simp [(ha i₀).ne', hpos_i.ne']; ring

theorem simplexRadialRetract_of_mem_bdy {n : ℕ} (a : Simplex n) (ha : a ∈ SimplexInt n)
    (t : Simplex n) (ht_bdy : t ∈ SimplexBdy n) (ht : t ≠ a) :
    simplexRadialRetract a ha t ht = t := by
  set f : Fin (n + 1) → ℝ := fun i => (a.1 i - t.1 i) / a.1 i
  have hM_eq : Finset.univ.sup' Finset.univ_nonempty f = 1 := by
    apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun i _ => by
        rw [div_le_one (ha i)]; linarith [t.2.1 i]
    · obtain ⟨j, hj⟩ := ht_bdy
      have hfj : f j = 1 := by simp only [f, hj, sub_zero, div_self (ha j).ne']
      exact hfj ▸ Finset.le_sup' f (Finset.mem_univ j)
  apply Subtype.ext; ext i
  change a.1 i + (Finset.univ.sup' Finset.univ_nonempty f)⁻¹ * (t.1 i - a.1 i) = t.1 i
  rw [hM_eq]; ring

private theorem continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have heq : (fun x => (insert a ∅ : Finset ι).sup' hs (fun i => f i x)) = f a := by
        funext x
        apply le_antisymm
        · exact (Finset.sup'_le_iff _ _).mpr fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hmem
            · exact le_rfl
            · simp at hmem
        · exact Finset.le_sup' (f := fun i => f i x) (Finset.mem_insert_self a ∅)
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hne (fun i => f i x)) := by
        funext x
        apply le_antisymm
        · exact (Finset.sup'_le_iff _ _).mpr fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact le_max_left _ _
            · exact le_trans (Finset.le_sup' (f := fun i => f i x) his) (le_max_right _ _)
        · refine max_le (Finset.le_sup' (f := fun i => f i x) (Finset.mem_insert_self a s)) ?_
          exact (Finset.sup'_le_iff _ _).mpr fun i hi =>
            Finset.le_sup' (f := fun i => f i x) (Finset.mem_insert_of_mem hi)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuous radial deformation retraction of `Simplex n \ {a}` onto `SimplexBdy n`. -/
noncomputable def simplexRadialHomotopy {n : ℕ} (a : Simplex n) (ha : a ∈ SimplexInt n) :
    C(I × {t : Simplex n | t ≠ a}, {t : Simplex n | t ≠ a}) where
  toFun p :=
    let τ := (p.1 : ℝ)
    let r := simplexRadialRetract a ha p.2.1 p.2.2
    ⟨⟨fun i => (1 - τ) * p.2.1.1 i + τ * r.1 i,
      ⟨fun i => add_nonneg (mul_nonneg (by linarith [p.1.2.2]) (p.2.1.2.1 i))
          (mul_nonneg p.1.2.1 (r.2.1 i)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.2.1.2.2, r.2.2]; ring⟩⟩,
     by
       -- Never hits `a` because `M⁻¹ ≥ 1`, so `(1 - τ) + τ * M⁻¹ ≥ 1 > 0`!
       intro heq
       set f : Fin (n + 1) → ℝ := fun i => (a.1 i - p.2.1.1 i) / a.1 i
       set M := Finset.univ.sup' Finset.univ_nonempty f
       have hM_le1 : M ≤ 1 := (Finset.sup'_le_iff _ _).mpr fun i _ => by
         rw [div_le_one (ha i)]; linarith [p.2.1.2.1 i]
       have hM_pos : 0 < M := by
         have hex : ∃ j, p.2.1.1 j < a.1 j := by
           by_contra hall; push Not at hall
           have hsum_eq : ∑ j, (p.2.1.1 j - a.1 j) = 0 := by
             rw [Finset.sum_sub_distrib, p.2.1.2.2, a.2.2, sub_self]
           have h0 : ∀ j, p.2.1.1 j - a.1 j = 0 := fun j =>
             (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hall k))).mp hsum_eq j (Finset.mem_univ j)
           exact p.2.2 (Subtype.ext (funext fun j => sub_eq_zero.mp (h0 j)))
         obtain ⟨j, hj⟩ := hex
         exact lt_of_lt_of_le (div_pos (by linarith) (ha j)) (Finset.le_sup' f (Finset.mem_univ j))
       have hinv_ge1 : 1 ≤ M⁻¹ := one_le_inv₀ hM_pos |>.mpr hM_le1
       have hcoeff_pos : 0 < (1 - τ) + τ * M⁻¹ := by nlinarith [p.1.2.1, p.1.2.2]
       apply p.2.2
       apply Subtype.ext; ext i
       have hi := congrArg (fun s : Simplex n => s.1 i) heq
       change (1 - τ) * p.2.1.1 i + τ * (a.1 i + M⁻¹ * (p.2.1.1 i - a.1 i)) = a.1 i at hi
       have hfac : ((1 - τ) + τ * M⁻¹) * (p.2.1.1 i - a.1 i) = 0 := by linarith
       exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff_pos.ne')⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hM_cont : Continuous (fun p : I × {t : Simplex n | t ≠ a} =>
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => (a.1 i - p.2.1.1 i) / a.1 i)) := by
      refine continuous_finset_sup' Finset.univ Finset.univ_nonempty
        (fun (i : Fin (n + 1)) (p : I × {t : Simplex n | t ≠ a}) => (a.1 i - p.2.1.1 i) / a.1 i) fun i _ => ?_
      have hnum : Continuous (fun p : I × {t : Simplex n | t ≠ a} => a.1 i - p.2.1.1 i) :=
        continuous_const.sub ((continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd)))
      exact hnum.div_const (a.1 i)
    have hM_ne : ∀ p : I × {t : Simplex n | t ≠ a},
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => (a.1 i - p.2.1.1 i) / a.1 i) ≠ 0 := by
      intro p
      have hex : ∃ j, p.2.1.1 j < a.1 j := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ j, (p.2.1.1 j - a.1 j) = 0 := by
          rw [Finset.sum_sub_distrib, p.2.1.2.2, a.2.2, sub_self]
        have h0 : ∀ j, p.2.1.1 j - a.1 j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hall k))).mp hsum_eq j (Finset.mem_univ j)
        exact p.2.2 (Subtype.ext (funext fun j => sub_eq_zero.mp (h0 j)))
      obtain ⟨j, hj⟩ := hex
      exact (lt_of_lt_of_le (div_pos (by linarith) (ha j))
        (Finset.le_sup' (f := fun i : Fin (n + 1) => (a.1 i - p.2.1.1 i) / a.1 i) (Finset.mem_univ j))).ne'
    refine continuous_pi fun i => ?_
    have hτ : Continuous (fun p : I × {t : Simplex n | t ≠ a} => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hti : Continuous (fun p : I × {t : Simplex n | t ≠ a} => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hτ).mul hti).add
      (hτ.mul (continuous_const.add ((hM_cont.inv₀ hM_ne).mul (hti.sub continuous_const))))

/-- The ordered facet chain `∑ i, faceMap i` in `SimplexBdy (n + 1)`. -/
noncomputable def facetSimpBdy {n : ℕ} (i : Fin (n + 2)) : SingSimplex n (SimplexBdy (n + 1)) :=
  ⟨fun t => ⟨faceMap i t, ⟨i, faceMap_apply_self i t⟩⟩,
    Continuous.subtype_mk (faceMap i).continuous _⟩

noncomputable def facetChain (n : ℕ) : Chain n (SimplexBdy (n + 1)) :=
  ∑ i : Fin (n + 2), Finsupp.single (facetSimpBdy i) 1

theorem facetChain_mem_redCycles (n : ℕ) : facetChain n ∈ RedCycles n (SimplexBdy (n + 1)) := by
  cases n with
  | zero =>
    change aug (facetChain 0) = 0
    simp [facetChain, aug_single, Fin.sum_univ_two, zmod2_add_self]
  | succ k =>
    change bdry (facetChain (k + 1)) = 0
    have hpush : chainMap (inclMap (SimplexBdy (k + 2))) (facetChain (k + 1)) =
        bdry (Finsupp.single (ContinuousMap.id (Simplex (k + 2))) 1) := by
      simp only [facetChain, map_sum, chainMap_single, bdry_single]
      exact Finset.sum_congr rfl fun _ _ => rfl
    have hbd : chainMap (inclMap (SimplexBdy (k + 2))) (bdry (facetChain (k + 1))) = 0 := by
      rw [← bdry_chainMap, hpush, bdry_bdry]
    rw [← liftSubspaceChain_chainMap_incl (bdry (facetChain (k + 1)))]
    have h0 : (⟨chainMap (inclMap (SimplexBdy (k + 2))) (bdry (facetChain (k + 1))),
        chainMap_mem_subspaceChains (A := Set.univ) (fun y _ => y.2)
          (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)⟩ :
        subspaceChains k (SimplexBdy (k + 2))) = 0 := Subtype.ext hbd
    rw [h0, map_zero]

private theorem continuous_of_isClosed_union {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {C1 C2 : Set α} (hC1 : IsClosed C1) (hC2 : IsClosed C2) (hcov : C1 ∪ C2 = Set.univ)
    {f : α → β} (hf1 : Continuous fun x : C1 => f x.1) (hf2 : Continuous fun x : C2 => f x.1) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  obtain ⟨K1, hK1, h1⟩ := isClosed_induced_iff.mp (hs.preimage hf1)
  obtain ⟨K2, hK2, h2⟩ := isClosed_induced_iff.mp (hs.preimage hf2)
  have hpre : f ⁻¹' s = (C1 ∩ K1) ∪ (C2 ∩ K2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hxs
      have hmem : x ∈ C1 ∪ C2 := by rw [hcov]; exact Set.mem_univ x
      rcases hmem with hx1 | hx2
      · exact Or.inl ⟨hx1, (Set.ext_iff.mp h1 ⟨x, hx1⟩).mpr hxs⟩
      · exact Or.inr ⟨hx2, (Set.ext_iff.mp h2 ⟨x, hx2⟩).mpr hxs⟩
    · rintro (⟨hx1, hK⟩ | ⟨hx2, hK⟩)
      · exact (Set.ext_iff.mp h1 ⟨x, hx1⟩).mp hK
      · exact (Set.ext_iff.mp h2 ⟨x, hx2⟩).mp hK
  rw [hpre]
  exact (hC1.inter hK1).union (hC2.inter hK2)

private theorem faceMap_zero_succ {n : ℕ} (t : Simplex n) (j : Fin (n + 1)) :
    (faceMap 0 t).1 j.succ = t.1 j := by
  rw [← Fin.succAbove_of_le_castSucc (0 : Fin (n + 2)) j (Fin.zero_le j.castSucc)]
  exact faceMap_apply_succAbove 0 t j

private theorem redHomology_simplexBdy_zero :
    ∃ e : RedHomology 0 (SimplexBdy 1) ≃ₗ[ZMod 2] ZMod 2,
      e (Submodule.Quotient.mk ⟨facetChain 0, facetChain_mem_redCycles 0⟩) = 1 := by
  let v₀ : SimplexBdy 1 := ⟨simplexVert 0, 1, by simp [simplexVert]⟩
  let v₁ : SimplexBdy 1 := ⟨simplexVert 1, 0, by simp [simplexVert]⟩
  have hv_eq : ∀ p : SimplexBdy 1, p = v₀ ∨ p = v₁ := by
    rintro ⟨t, i, hi⟩
    fin_cases i
    · have hi0 : t.1 0 = 0 := hi
      have hsum := t.2.2; rw [Fin.sum_univ_two, hi0, zero_add] at hsum
      right; apply Subtype.ext; apply Subtype.ext; ext j; fin_cases j
      · simpa [v₁, simplexVert] using hi0
      · simpa [v₁, simplexVert] using hsum
    · have hi1 : t.1 1 = 0 := hi
      have hsum := t.2.2; rw [Fin.sum_univ_two, hi1, add_zero] at hsum
      left; apply Subtype.ext; apply Subtype.ext; ext j; fin_cases j
      · simpa [v₀, simplexVert] using hsum
      · simpa [v₀, simplexVert] using hi1
  have hv_ne : v₀ ≠ v₁ := fun h => by
    have := congrArg (fun p : SimplexBdy 1 => p.1.1 0) h; simp [v₀, v₁, simplexVert] at this
  have hsimp1_conn : PreconnectedSpace (Simplex 1) := by
    let seg : I → Simplex 1 := fun τ =>
      ⟨Fin.cases (τ : ℝ) (fun _ => 1 - (τ : ℝ)),
        ⟨fun j => Fin.cases τ.2.1 (fun _ => by change 0 ≤ 1 - (τ : ℝ); linarith [τ.2.2]) j,
         by rw [Fin.sum_univ_succ, Fin.sum_univ_one]; change (τ : ℝ) + (1 - (τ : ℝ)) = 1; ring⟩⟩
    have hsurj : Set.range seg = Set.univ := by
      ext t; simp only [Set.mem_range, Set.mem_univ, iff_true]
      refine ⟨⟨t.1 0, t.2.1 0, simplex_coord_le_one t 0⟩, ?_⟩
      apply Subtype.ext; ext j
      refine Fin.cases rfl (fun k => ?_) j
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      have hsum := t.2.2; rw [Fin.sum_univ_two] at hsum
      change 1 - t.1 0 = t.1 1; linarith
    have hcont : Continuous seg := by
      refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      refine Fin.cases ?_ (fun _ => ?_) j
      · exact continuous_subtype_val
      · exact continuous_const.sub continuous_subtype_val
    constructor
    rw [← hsurj]
    exact isPreconnected_range hcont
  have hbdry0 : ∀ b : Chain 1 (SimplexBdy 1), bdry b = 0 := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp [h₁, h₂]
    | single σ a =>
      have hopen0 : IsOpen ({v₀} : Set (SimplexBdy 1)) := by
        have heq : ({v₀} : Set (SimplexBdy 1)) = {p : SimplexBdy 1 | 0 < p.1.1 0} := by
          ext p
          rcases hv_eq p with rfl | rfl
          · simp [v₀, simplexVert]
          · simp only [Set.mem_singleton_iff, hv_ne.symm, Set.mem_ofPred_eq, false_iff, not_lt]
            simp [v₁, simplexVert]
        rw [heq]; exact isOpen_Ioi.preimage ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_subtype_val))
      have hopen1 : IsOpen ({v₁} : Set (SimplexBdy 1)) := by
        have heq : ({v₁} : Set (SimplexBdy 1)) = {p : SimplexBdy 1 | 0 < p.1.1 1} := by
          ext p
          rcases hv_eq p with rfl | rfl
          · simp only [Set.mem_singleton_iff, hv_ne, Set.mem_ofPred_eq, false_iff, not_lt]
            simp [v₀, simplexVert]
          · simp [v₁, simplexVert]
        rw [heq]; exact isOpen_Ioi.preimage ((continuous_apply 1).comp
          (continuous_subtype_val.comp continuous_subtype_val))
      have hconst : ∀ s t : Simplex 1, σ s = σ t := by
        intro s t
        by_contra hne
        have hconn : IsPreconnected (Set.univ : Set (Simplex 1)) := hsimp1_conn.isPreconnected_univ
        have hsub : (Set.univ : Set (Simplex 1)) ⊆ σ ⁻¹' {v₀} ∪ σ ⁻¹' {v₁} := fun u _ => by
          rcases hv_eq (σ u) with h | h <;> [exact Or.inl h; exact Or.inr h]
        have hne0 : (Set.univ ∩ σ ⁻¹' {v₀}).Nonempty := by
          rcases hv_eq (σ s) with hs0 | hs1
          · exact ⟨s, Set.mem_univ _, hs0⟩
          · rcases hv_eq (σ t) with ht0 | ht1
            · exact ⟨t, Set.mem_univ _, ht0⟩
            · exact absurd (hs1.trans ht1.symm) hne
        have hne1 : (Set.univ ∩ σ ⁻¹' {v₁}).Nonempty := by
          rcases hv_eq (σ s) with hs0 | hs1
          · rcases hv_eq (σ t) with ht0 | ht1
            · exact absurd (hs0.trans ht0.symm) hne
            · exact ⟨t, Set.mem_univ _, ht1⟩
          · exact ⟨s, Set.mem_univ _, hs1⟩
        obtain ⟨u, -, hu0, hu1⟩ :=
          hconn (σ ⁻¹' {v₀}) (σ ⁻¹' {v₁}) (hopen0.preimage σ.continuous)
            (hopen1.preimage σ.continuous) hsub hne0 hne1
        exact hv_ne (hu0.symm.trans hu1)
      rw [bdry_single, Fin.sum_univ_two]
      have hfeq : σ.comp (faceMap 0) = σ.comp (faceMap 1) :=
        ContinuousMap.ext fun t => hconst _ _
      rw [hfeq, finsupp_zmod2_add_self]
  let s₀ : SingSimplex 0 (SimplexBdy 1) := ContinuousMap.const (Simplex 0) v₀
  let s₁ : SingSimplex 0 (SimplexBdy 1) := ContinuousMap.const (Simplex 0) v₁
  have hs_eq : ∀ σ : SingSimplex 0 (SimplexBdy 1), σ = s₀ ∨ σ = s₁ := fun σ => by
    have ht0 : ∀ t : Simplex 0, t = simplexVert 0 := fun t => by
      apply Subtype.ext; ext j; fin_cases j
      have hsum := t.2.2; simp at hsum; simp [simplexVert, hsum]
    rcases hv_eq (σ (simplexVert 0)) with h | h
    · left; exact ContinuousMap.ext fun t => by rw [ht0 t]; exact h
    · right; exact ContinuousMap.ext fun t => by rw [ht0 t]; exact h
  have hs_ne : s₀ ≠ s₁ := fun h => hv_ne (congrArg (fun f : SingSimplex 0 (SimplexBdy 1) => f (simplexVert 0)) h)
  let eval0 : RedHomology 0 (SimplexBdy 1) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (RedBdrys 0 (SimplexBdy 1))
      { toFun := fun c => c.1 s₀
        map_add' := fun c₁ c₂ => Finsupp.add_apply _ _ _
        map_smul' := fun r c => Finsupp.smul_apply _ _ _ }
      (fun c ⟨b, hb⟩ => by
        change c.1 s₀ = 0; rw [hb, hbdry0 b, Finsupp.zero_apply])
  have heval_facet : eval0 (Submodule.Quotient.mk ⟨facetChain 0, facetChain_mem_redCycles 0⟩) = 1 := by
    have hf0 : facetSimpBdy (n := 0) 0 = s₁ := by
      apply ContinuousMap.ext; intro t; apply Subtype.ext; apply Subtype.ext; ext j
      have ht0 : t.1 0 = 1 := by simpa using t.2.2
      fin_cases j <;> simp [facetSimpBdy, faceMap, affSimp, simplexVert, s₁, v₁, ht0]
    have hf1 : facetSimpBdy (n := 0) 1 = s₀ := by
      apply ContinuousMap.ext; intro t; apply Subtype.ext; apply Subtype.ext; ext j
      have ht0 : t.1 0 = 1 := by simpa using t.2.2
      fin_cases j <;> simp [facetSimpBdy, faceMap, affSimp, simplexVert, s₀, v₀, ht0]
    change (∑ i : Fin 2, Finsupp.single (facetSimpBdy (n := 0) i) (1 : ZMod 2)) s₀ = 1
    rw [Fin.sum_univ_two, Finsupp.add_apply, hf0, hf1,
      Finsupp.single_eq_of_ne hs_ne, Finsupp.single_eq_same, zero_add]
  refine ⟨LinearEquiv.ofBijective eval0 ⟨?_, ?_⟩, heval_facet⟩
  · intro x₁ x₂ heq
    have hdiff : eval0 (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
    revert hdiff; generalize x₁ - x₂ = x; intro hdiff
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      have hc0 : c.1 s₀ = 0 := hdiff
      have haug : aug c.1 = 0 := c.2
      have hsum_c : aug c.1 = c.1 s₀ + c.1 s₁ := by
        have hdecomp : c.1 = Finsupp.single s₀ (c.1 s₀) + Finsupp.single s₁ (c.1 s₁) := by
          ext σ; rcases hs_eq σ with rfl | rfl
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs_ne, add_zero]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hs_ne.symm, Finsupp.single_eq_same, zero_add]
        conv_lhs => rw [hdecomp, map_add, aug_single, aug_single]
      have hc1 : c.1 s₁ = 0 := by rw [hsum_c, hc0, zero_add] at haug; exact haug
      have hc_zero : c.1 = 0 := by
        ext σ; rcases hs_eq σ with rfl | rfl <;> simp [hc0, hc1]
      have : c = 0 := Subtype.ext hc_zero
      rw [this]; rfl
  · intro r
    refine ⟨r • Submodule.Quotient.mk ⟨facetChain 0, facetChain_mem_redCycles 0⟩, ?_⟩
    rw [map_smul, heval_facet, smul_eq_mul, mul_one]

private def bdyTopVert (n : ℕ) : SimplexBdy (n + 2) :=
  ⟨simplexVert 0, ⟨1, by simp [simplexVert]⟩⟩

private noncomputable def bdyFaceCenter (n : ℕ) : Simplex (n + 1) :=
  barycenter simplexVert

private theorem bdyFaceCenter_mem_int (n : ℕ) : bdyFaceCenter n ∈ SimplexInt (n + 1) := fun j => by
  simp only [bdyFaceCenter, barycenter, simplexVert]
  have hsum : ∑ i : Fin (n + 2), (if j = i then (1 : ℝ) else 0) = 1 := by simp
  rw [hsum, mul_one]; positivity

private noncomputable def bdyBaseCenter (n : ℕ) : SimplexBdy (n + 2) :=
  ⟨faceMap 0 (bdyFaceCenter n), ⟨0, faceMap_apply_self 0 (bdyFaceCenter n)⟩⟩

private theorem bdyBaseCenter_ne_topVert (n : ℕ) : bdyBaseCenter n ≠ bdyTopVert n := fun h => by
  have := congrArg (fun p : SimplexBdy (n + 2) => p.1.1 0) h
  simp [bdyBaseCenter, bdyTopVert, faceMap_apply_self, simplexVert] at this

private theorem bdyBaseCenter_succ_pos (n : ℕ) (j : Fin (n + 2)) :
    0 < (bdyBaseCenter n).1.1 j.succ := by
  change 0 < (faceMap 0 (bdyFaceCenter n)).1 j.succ
  rw [faceMap_zero_succ]
  exact bdyFaceCenter_mem_int n j

private def bdyOpenU (n : ℕ) : Set (SimplexBdy (n + 2)) := {p | p ≠ bdyTopVert n}
private def bdyOpenV (n : ℕ) : Set (SimplexBdy (n + 2)) := {p | p ≠ bdyBaseCenter n}
private def bdyCone (n : ℕ) : Set (SimplexBdy (n + 2)) := {p | ∃ j : Fin (n + 2), p.1.1 j.succ = 0}
private def bdyFaceSet (n : ℕ) : Set (SimplexBdy (n + 2)) := {p | p.1.1 0 = 0}

private theorem bdyOpenU_coord0_lt_one (n : ℕ) (p : bdyOpenU n) : p.1.1.1 0 < 1 := by
  rcases p with ⟨⟨t, ht⟩, hpv⟩
  rcases lt_or_eq_of_le (simplex_coord_le_one t 0) with h | h
  · exact h
  · exfalso; apply hpv; apply Subtype.ext; apply Subtype.ext; ext j
    by_cases hj : j = 0
    · subst hj; simpa [bdyTopVert, simplexVert] using h
    · have hsum := t.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h] at hsum
      have h0 : ∑ i ∈ Finset.univ.erase 0, t.1 i = 0 := by linarith
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => t.2.1 i)).mp h0 j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      simp [bdyTopVert, simplexVert, hj, hj0]

private noncomputable def bdyProjF (n : ℕ) : C(bdyOpenU n, SimplexBdy (n + 2)) where
  toFun p :=
    ⟨⟨fun i => if i = 0 then 0 else p.1.1.1 i / (1 - p.1.1.1 0),
      ⟨fun i => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact div_nonneg (p.1.1.2.1 i) (by linarith [bdyOpenU_coord0_lt_one n p]),
       by
         rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
         simp only [↓reduceIte, zero_add]
         have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 3)),
             (if i = 0 then (0 : ℝ) else p.1.1.1 i / (1 - p.1.1.1 0)) =
             (∑ i ∈ Finset.univ.erase (0 : Fin (n + 3)), p.1.1.1 i) / (1 - p.1.1.1 0) := by
           rw [Finset.sum_div]
           refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
         rw [hsum]
         have hrem : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 3)), p.1.1.1 i = 1 - p.1.1.1 0 := by
           have := p.1.1.2.2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at this; linarith
         rw [hrem, div_self (by linarith [bdyOpenU_coord0_lt_one n p])]⟩⟩,
      ⟨0, by simp⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact continuous_const
    · simp only [hi, ↓reduceIte]
      exact ((continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))).div
        (continuous_const.sub ((continuous_apply 0).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))))
        (fun p => by linarith [bdyOpenU_coord0_lt_one n p])

private theorem bdyProjF_apply_zero (n : ℕ) (p : bdyOpenU n) :
    (bdyProjF n p).1.1 0 = 0 := by
  simp [bdyProjF]

private theorem bdyProjF_apply_succ (n : ℕ) (p : bdyOpenU n) (j : Fin (n + 2)) :
    (bdyProjF n p).1.1 j.succ = p.1.1.1 j.succ / (1 - p.1.1.1 0) := by
  simp [bdyProjF]

private theorem redHomology_bdyOpenU_zero (n m : ℕ) (x : RedHomology m (bdyOpenU n)) : x = 0 := by
  let HU1 : I × bdyOpenU n → bdyOpenU n := fun q =>
    let s := min 1 (2 * (q.1 : ℝ))
    have hs0 : 0 ≤ s := le_min zero_le_one (by linarith [q.1.2.1])
    have hs1 : s ≤ 1 := min_le_left _ _
    ⟨⟨⟨fun i => (1 - s) * q.2.1.1.1 i + s * (bdyProjF n q.2).1.1 i,
      ⟨fun i => add_nonneg (mul_nonneg (by linarith) (q.2.1.1.2.1 i))
          (mul_nonneg hs0 ((bdyProjF n q.2).1.2.1 i)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
         q.2.1.1.2.2, (bdyProjF n q.2).1.2.2]; ring⟩⟩,
      by
        obtain ⟨j, hj⟩ := q.2.1.2
        refine Fin.cases (fun hj0 => ⟨0, by simp [bdyProjF_apply_zero, hj0]⟩)
          (fun k hk => ⟨k.succ, by simp [bdyProjF_apply_succ, hk]⟩) j hj⟩,
     by
       intro heq
       have h0 := congrArg (fun p : SimplexBdy (n + 2) => p.1.1 0) heq
       change (1 - s) * q.2.1.1.1 0 + s * (bdyProjF n q.2).1.1 0 = (bdyTopVert n).1.1 0 at h0
       rw [bdyProjF_apply_zero] at h0
       have htop0 : (bdyTopVert n).1.1 0 = 1 := by simp [bdyTopVert, simplexVert]
       rw [htop0, mul_zero, add_zero] at h0
       have hlt := bdyOpenU_coord0_lt_one n q.2
       have : (1 - s) * q.2.1.1.1 0 < 1 := by nlinarith [q.2.1.1.2.1 0]
       linarith⟩
  let HU2 : I × bdyOpenU n → bdyOpenU n := fun q =>
    let s := max 0 (2 * (q.1 : ℝ) - 1)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (by linarith [q.1.2.2])
    ⟨⟨⟨fun i => (1 - s) * (bdyProjF n q.2).1.1 i + s * (bdyBaseCenter n).1.1 i,
      ⟨fun i => add_nonneg (mul_nonneg (by linarith) ((bdyProjF n q.2).1.2.1 i))
          (mul_nonneg hs0 ((bdyBaseCenter n).1.2.1 i)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
         (bdyProjF n q.2).1.2.2, (bdyBaseCenter n).1.2.2]; ring⟩⟩,
      ⟨0, by simp [bdyProjF_apply_zero, bdyBaseCenter, faceMap_apply_self]⟩⟩,
     by
       intro heq
       have h0 := congrArg (fun p : SimplexBdy (n + 2) => p.1.1 0) heq
       change (1 - s) * (bdyProjF n q.2).1.1 0 + s * (bdyBaseCenter n).1.1 0 = (bdyTopVert n).1.1 0 at h0
       simp [bdyProjF_apply_zero, bdyBaseCenter, bdyTopVert, faceMap_apply_self, simplexVert] at h0⟩
  let HU : C(I × bdyOpenU n, bdyOpenU n) :=
    ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then HU1 q else HU2 q,
     by
       refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
       · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _) _
         have hs : Continuous (fun q : I × bdyOpenU n => min (1 : ℝ) (2 * (q.1 : ℝ))) :=
           continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
         have hq2 : Continuous (fun q : I × bdyOpenU n => q.2.1.1.1 i) :=
           (continuous_apply i).comp (continuous_subtype_val.comp
             (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
         have hpf : Continuous (fun q : I × bdyOpenU n => (bdyProjF n q.2).1.1 i) :=
           (continuous_apply i).comp (continuous_subtype_val.comp
             (continuous_subtype_val.comp ((bdyProjF n).continuous.comp continuous_snd)))
         exact ((continuous_const.sub hs).mul hq2).add (hs.mul hpf)
       · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _) _
         have hs : Continuous (fun q : I × bdyOpenU n => max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) :=
           continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
         have hpf : Continuous (fun q : I × bdyOpenU n => (bdyProjF n q.2).1.1 i) :=
           (continuous_apply i).comp (continuous_subtype_val.comp
             (continuous_subtype_val.comp ((bdyProjF n).continuous.comp continuous_snd)))
         exact ((continuous_const.sub hs).mul hpf).add (hs.mul continuous_const)
       · intro q hq
         apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
         have h1 : min (1 : ℝ) (2 * (q.1 : ℝ)) = 1 := by rw [min_eq_left]; linarith
         have h2 : max (0 : ℝ) (2 * (q.1 : ℝ) - 1) = 0 := by rw [max_eq_left]; linarith
         change (1 - min (1 : ℝ) (2 * (q.1 : ℝ))) * q.2.1.1.1 i +
             min (1 : ℝ) (2 * (q.1 : ℝ)) * (bdyProjF n q.2).1.1 i =
           (1 - max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) * (bdyProjF n q.2).1.1 i +
             max (0 : ℝ) (2 * (q.1 : ℝ) - 1) * (bdyBaseCenter n).1.1 i
         rw [h1, h2]; ring⟩
  exact redHomology_eq_zero_of_contractible ⟨bdyBaseCenter n, bdyBaseCenter_ne_topVert n⟩ HU
    (fun p => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
      have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hm : min (1 : ℝ) (2 * (0 : ℝ)) = 0 := by norm_num
      change (if (0 : ℝ) ≤ 1 / 2 then HU1 (0, p) else HU2 (0, p)).1.1.1 i = p.1.1.1 i
      simp only [hle, ↓reduceIte]
      change (1 - min (1 : ℝ) (2 * (0 : ℝ))) * p.1.1.1 i +
        min (1 : ℝ) (2 * (0 : ℝ)) * (bdyProjF n p).1.1 i = p.1.1.1 i
      rw [hm]; ring)
    (fun p => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
      have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      have hm : max (0 : ℝ) (2 * (1 : ℝ) - 1) = 1 := by norm_num
      change (if (1 : ℝ) ≤ 1 / 2 then HU1 (1, p) else HU2 (1, p)).1.1.1 i = (bdyBaseCenter n).1.1 i
      simp only [h1, ↓reduceIte]
      change (1 - max (0 : ℝ) (2 * (1 : ℝ) - 1)) * (bdyProjF n p).1.1 i +
        max (0 : ℝ) (2 * (1 : ℝ) - 1) * (bdyBaseCenter n).1.1 i = (bdyBaseCenter n).1.1 i
      rw [hm]; ring) x

private def bdyDrop0 (n : ℕ) (p : bdyFaceSet n) : Simplex (n + 1) :=
  ⟨fun j => p.1.1.1 j.succ,
    ⟨fun j => p.1.1.2.1 j.succ, by
      have hsum := p.1.1.2.2; rw [Fin.sum_univ_succ, p.2, zero_add] at hsum; exact hsum⟩⟩

private theorem faceMap_zero_bdyDrop0 (n : ℕ) (p : bdyFaceSet n) :
    faceMap 0 (bdyDrop0 n p) = p.1.1 := by
  apply Subtype.ext; ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [faceMap_apply_self]; exact p.2.symm
  · exact faceMap_zero_succ (bdyDrop0 n p) j

private theorem bdyDrop0_ne_center (n : ℕ) (p : bdyOpenV n) (hpF : p.1 ∈ bdyFaceSet n) :
    bdyDrop0 n ⟨p.1, hpF⟩ ≠ bdyFaceCenter n := by
  intro heq
  apply p.2; apply Subtype.ext
  rw [← faceMap_zero_bdyDrop0 n ⟨p.1, hpF⟩, heq]
  rfl

open Classical in
private noncomputable def bdyPushOutFun (n : ℕ) (q : I × bdyOpenV n) : bdyOpenV n :=
  if hF : q.2.1 ∈ bdyFaceSet n then
    let s := simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
      (q.1, ⟨bdyDrop0 n ⟨q.2.1, hF⟩, bdyDrop0_ne_center n q.2 hF⟩)
    ⟨⟨faceMap 0 s.1, ⟨0, faceMap_apply_self 0 s.1⟩⟩,
      fun heq => s.2 (by
        have h1 := congrArg (fun p : SimplexBdy (n + 2) => p.1) heq
        apply Subtype.ext; ext j
        have hj := congrArg (fun x : Simplex (n + 2) => x.1 j.succ) h1
        change (faceMap 0 s.1).1 j.succ = (faceMap 0 (bdyFaceCenter n)).1 j.succ at hj
        rwa [faceMap_zero_succ, faceMap_zero_succ] at hj)⟩
  else q.2

private theorem bdyPushOutFun_eq_of_mem_cone (n : ℕ) (q : I × bdyOpenV n)
    (hC : q.2.1 ∈ bdyCone n) : bdyPushOutFun n q = q.2 := by
  simp only [bdyPushOutFun]
  split_ifs with hF
  · obtain ⟨j, hj⟩ := hC
    have hdbdy : bdyDrop0 n ⟨q.2.1, hF⟩ ∈ SimplexBdy (n + 1) := ⟨j, hj⟩
    have hret : simplexRadialRetract (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (bdyDrop0 n ⟨q.2.1, hF⟩) (bdyDrop0_ne_center n q.2 hF) =
        bdyDrop0 n ⟨q.2.1, hF⟩ :=
      simplexRadialRetract_of_mem_bdy (bdyFaceCenter n) (bdyFaceCenter_mem_int n) _ hdbdy _
    apply Subtype.ext; apply Subtype.ext
    have hs_eq : (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (q.1, ⟨bdyDrop0 n ⟨q.2.1, hF⟩, bdyDrop0_ne_center n q.2 hF⟩)).1 =
        bdyDrop0 n ⟨q.2.1, hF⟩ := by
      apply Subtype.ext; ext i
      change (1 - (q.1 : ℝ)) * (bdyDrop0 n ⟨q.2.1, hF⟩).1 i +
        (q.1 : ℝ) * (simplexRadialRetract (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
          (bdyDrop0 n ⟨q.2.1, hF⟩) (bdyDrop0_ne_center n q.2 hF)).1 i =
        (bdyDrop0 n ⟨q.2.1, hF⟩).1 i
      rw [hret]; ring
    change faceMap 0 (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (q.1, ⟨bdyDrop0 n ⟨q.2.1, hF⟩, bdyDrop0_ne_center n q.2 hF⟩)).1 = q.2.1.1
    rw [hs_eq, faceMap_zero_bdyDrop0]
  · rfl

private theorem continuous_bdyPushOutFun (n : ℕ) : Continuous (bdyPushOutFun n) := by
  let C1 : Set (I × bdyOpenV n) := {q | q.2.1 ∈ bdyFaceSet n}
  let C2 : Set (I × bdyOpenV n) := {q | q.2.1 ∈ bdyCone n}
  have hC1_cl : IsClosed C1 :=
    isClosed_singleton.preimage ((continuous_apply 0).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  have hC2_cl : IsClosed C2 := by
    have heq : C2 = ⋃ j : Fin (n + 2), {q : I × bdyOpenV n | q.2.1.1.1 j.succ = 0} := by
      ext q; simp [C2, bdyCone]
    rw [heq]
    exact isClosed_iUnion_of_finite fun j => isClosed_singleton.preimage
      ((continuous_apply j.succ).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  have hCcov : C1 ∪ C2 = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_univ, iff_true, C1, C2, bdyFaceSet, bdyCone]
    obtain ⟨i, hi⟩ := q.2.1.2
    exact Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi
  refine continuous_of_isClosed_union hC1_cl hC2_cl hCcov ?_ ?_
  · let g1 : C1 → I × {t : Simplex (n + 1) | t ≠ bdyFaceCenter n} := fun q =>
      (q.1.1, ⟨bdyDrop0 n ⟨q.1.2.1, q.2⟩, bdyDrop0_ne_center n q.1.2 q.2⟩)
    have hg1 : Continuous g1 := by
      refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
      change Continuous (fun q : C1 => q.1.2.1.1.1 j.succ)
      exact (continuous_apply j.succ).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
    let g2 : {t : Simplex (n + 1) | t ≠ bdyFaceCenter n} → bdyOpenV n := fun s =>
      ⟨⟨faceMap 0 s.1, ⟨0, faceMap_apply_self 0 s.1⟩⟩,
        fun heq => s.2 (by
          have h1 := congrArg (fun p : SimplexBdy (n + 2) => p.1) heq
          apply Subtype.ext; ext j
          have hj := congrArg (fun x : Simplex (n + 2) => x.1 j.succ) h1
          change (faceMap 0 s.1).1 j.succ = (faceMap 0 (bdyFaceCenter n)).1 j.succ at hj
          rwa [faceMap_zero_succ, faceMap_zero_succ] at hj)⟩
    have hg2 : Continuous g2 :=
      Continuous.subtype_mk (Continuous.subtype_mk ((faceMap 0).continuous.comp continuous_subtype_val) _) _
    have hcomp : (fun q : C1 => bdyPushOutFun n q.1) =
        g2 ∘ (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)) ∘ g1 := by
      funext q
      have hqF : q.1.2.1 ∈ bdyFaceSet n := q.2
      simp only [bdyPushOutFun, hqF, ↓reduceDIte, Function.comp_apply, g1, g2]
    rw [hcomp]
    exact hg2.comp ((simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)).continuous.comp hg1)
  · have hcomp : (fun q : C2 => bdyPushOutFun n q.1) = fun q : C2 => q.1.2 := by
      funext q; exact bdyPushOutFun_eq_of_mem_cone n q.1 q.2
    rw [hcomp]; exact continuous_snd.comp continuous_subtype_val

private noncomputable def bdyPushOut (n : ℕ) : C(I × bdyOpenV n, bdyOpenV n) :=
  ⟨bdyPushOutFun n, continuous_bdyPushOutFun n⟩

private theorem bdyPushOut_zero (n : ℕ) (p : bdyOpenV n) : bdyPushOut n (0, p) = p := by
  change bdyPushOutFun n (0, p) = p
  simp only [bdyPushOutFun]
  split_ifs with hF
  · apply Subtype.ext; apply Subtype.ext
    have hs0 : (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (0, ⟨bdyDrop0 n ⟨p.1, hF⟩, bdyDrop0_ne_center n p hF⟩)).1 =
        bdyDrop0 n ⟨p.1, hF⟩ := by
      apply Subtype.ext; ext i
      change (1 - (0 : ℝ)) * (bdyDrop0 n ⟨p.1, hF⟩).1 i + (0 : ℝ) * _ = _
      ring
    change faceMap 0 (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (0, ⟨bdyDrop0 n ⟨p.1, hF⟩, bdyDrop0_ne_center n p hF⟩)).1 = p.1.1
    rw [hs0, faceMap_zero_bdyDrop0]
  · rfl

private theorem bdyPushOut_one_mem_cone (n : ℕ) (p : bdyOpenV n) :
    (bdyPushOut n (1, p)).1 ∈ bdyCone n := by
  change (bdyPushOutFun n (1, p)).1 ∈ bdyCone n
  simp only [bdyPushOutFun]
  split_ifs with hF
  · have hs1 : (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
        (1, ⟨bdyDrop0 n ⟨p.1, hF⟩, bdyDrop0_ne_center n p hF⟩)).1 =
        simplexRadialRetract (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
          (bdyDrop0 n ⟨p.1, hF⟩) (bdyDrop0_ne_center n p hF) := by
      apply Subtype.ext; ext i
      change (1 - (1 : ℝ)) * _ + (1 : ℝ) * _ = _; ring
    obtain ⟨j, hj⟩ := simplexRadialRetract_mem_bdy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
      (bdyDrop0 n ⟨p.1, hF⟩) (bdyDrop0_ne_center n p hF)
    refine ⟨j, ?_⟩
    change (faceMap 0 (simplexRadialHomotopy (bdyFaceCenter n) (bdyFaceCenter_mem_int n)
      (1, ⟨bdyDrop0 n ⟨p.1, hF⟩, bdyDrop0_ne_center n p hF⟩)).1).1 j.succ = 0
    rw [hs1, faceMap_zero_succ]
    exact hj
  · obtain ⟨i, hi⟩ := p.1.2
    exact Fin.cases (fun h0 => absurd h0 hF) (fun j hj => ⟨j, hj⟩) i hi

private theorem bdyPushOut_ne_topVert (n : ℕ) (τ : I)
    (p : (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) :
    (bdyPushOut n (τ, ⟨p.1, p.2.2⟩)).1 ≠ bdyTopVert n := by
  change (bdyPushOutFun n (τ, ⟨p.1, p.2.2⟩)).1 ≠ bdyTopVert n
  simp only [bdyPushOutFun]
  split_ifs with hF
  · intro heq
    have h0 := congrArg (fun x : SimplexBdy (n + 2) => x.1.1 0) heq
    simp [faceMap_apply_self, bdyTopVert, simplexVert] at h0
  · exact p.2.1

private theorem redHomology_bdyOpenV_zero (n m : ℕ) (x : RedHomology m (bdyOpenV n)) : x = 0 := by
  have hpush1_ne_b : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : bdyOpenV n),
      (⟨fun i => (1 - s) * (bdyPushOut n (1, p)).1.1.1 i + s * (bdyTopVert n).1.1 i,
        ⟨fun i => add_nonneg (mul_nonneg (by linarith) ((bdyPushOut n (1, p)).1.1.2.1 i))
            (mul_nonneg hs0 ((bdyTopVert n).1.2.1 i)),
         by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
           (bdyPushOut n (1, p)).1.1.2.2, (bdyTopVert n).1.2.2]; ring⟩⟩ : Simplex (n + 2)) ≠
        (bdyBaseCenter n).1 := by
    intro s hs0 hs1 p heq
    obtain ⟨j, hj⟩ := bdyPushOut_one_mem_cone n p
    have hcoord := congrArg (fun x : Simplex (n + 2) => x.1 j.succ) heq
    have hvj : (bdyTopVert n).1.1 j.succ = 0 := by simp [bdyTopVert, simplexVert]
    have hbj : 0 < (bdyBaseCenter n).1.1 j.succ := bdyBaseCenter_succ_pos n j
    change (1 - s) * (bdyPushOut n (1, p)).1.1.1 j.succ + s * (bdyTopVert n).1.1 j.succ =
      (bdyBaseCenter n).1.1 j.succ at hcoord
    rw [hj, hvj, mul_zero, mul_zero, add_zero] at hcoord
    linarith
  let HV1 : I × bdyOpenV n → bdyOpenV n := fun q =>
    bdyPushOut n (⟨min 1 (2 * (q.1 : ℝ)), le_min zero_le_one (by linarith [q.1.2.1]), min_le_left _ _⟩, q.2)
  let HV2 : I × bdyOpenV n → bdyOpenV n := fun q =>
    let s := max 0 (2 * (q.1 : ℝ) - 1)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (by linarith [q.1.2.2])
    let p1 := bdyPushOut n (1, q.2)
    ⟨⟨⟨fun i => (1 - s) * p1.1.1.1 i + s * (bdyTopVert n).1.1 i,
      ⟨fun i => add_nonneg (mul_nonneg (by linarith) (p1.1.1.2.1 i))
          (mul_nonneg hs0 ((bdyTopVert n).1.2.1 i)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
         p1.1.1.2.2, (bdyTopVert n).1.2.2]; ring⟩⟩,
      by
        obtain ⟨j, hj⟩ := bdyPushOut_one_mem_cone n q.2
        exact ⟨j.succ, by simp [p1, hj, bdyTopVert, simplexVert]⟩⟩,
     fun heq => hpush1_ne_b s hs0 hs1 q.2 (congrArg Subtype.val heq)⟩
  let HV : C(I × bdyOpenV n, bdyOpenV n) :=
    ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then HV1 q else HV2 q,
     by
       refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
       · exact (bdyPushOut n).continuous.comp (Continuous.prodMk (Continuous.subtype_mk
           (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _)
           continuous_snd)
       · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _) _
         have hs : Continuous (fun q : I × bdyOpenV n => max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) :=
           continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
         have hp1 : Continuous (fun q : I × bdyOpenV n => (bdyPushOut n (1, q.2)).1.1.1 i) :=
           (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
             (continuous_subtype_val.comp ((bdyPushOut n).continuous.comp
               (Continuous.prodMk continuous_const continuous_snd)))))
         exact ((continuous_const.sub hs).mul hp1).add (hs.mul continuous_const)
       · intro q hq
         have h1 : (⟨min (1 : ℝ) (2 * (q.1 : ℝ)), le_min zero_le_one (by linarith [q.1.2.1]), min_le_left _ _⟩ : I) = 1 := by
           apply Subtype.ext; show min (1 : ℝ) (2 * (q.1 : ℝ)) = 1; rw [min_eq_left]; linarith
         have h2 : max (0 : ℝ) (2 * (q.1 : ℝ) - 1) = 0 := by rw [max_eq_left]; linarith
         change bdyPushOut n _ = HV2 q
         rw [h1]
         apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
         change (bdyPushOut n (1, q.2)).1.1.1 i =
           (1 - max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) * (bdyPushOut n (1, q.2)).1.1.1 i +
             max (0 : ℝ) (2 * (q.1 : ℝ) - 1) * (bdyTopVert n).1.1 i
         rw [h2]; ring⟩
  exact redHomology_eq_zero_of_contractible ⟨bdyTopVert n, (bdyBaseCenter_ne_topVert n).symm⟩ HV
    (fun p => by
      have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
      change (if (0 : ℝ) ≤ 1 / 2 then HV1 (0, p) else HV2 (0, p)) = p
      simp only [hle, ↓reduceIte]
      have h0 : (⟨min (1 : ℝ) (2 * (0 : ℝ)),
          le_min zero_le_one (by norm_num), min_le_left _ _⟩ : I) = 0 := by
        apply Subtype.ext; change min (1 : ℝ) (2 * (0 : ℝ)) = 0; norm_num
      change bdyPushOut n (⟨min (1 : ℝ) (2 * (0 : ℝ)),
          le_min zero_le_one (by norm_num), min_le_left _ _⟩, p) = p
      rw [h0]
      exact bdyPushOut_zero n p)
    (fun p => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
      have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      have hm : max (0 : ℝ) (2 * (1 : ℝ) - 1) = 1 := by norm_num
      change (if (1 : ℝ) ≤ 1 / 2 then HV1 (1, p) else HV2 (1, p)).1.1.1 i = (bdyTopVert n).1.1 i
      simp only [h1, ↓reduceIte]
      change (1 - max (0 : ℝ) (2 * (1 : ℝ) - 1)) * (bdyPushOut n (1, p)).1.1.1 i +
        max (0 : ℝ) (2 * (1 : ℝ) - 1) * (bdyTopVert n).1.1 i = (bdyTopVert n).1.1 i
      rw [hm]; ring) x

private noncomputable def bdyPush1UV (n : ℕ)
    (p : (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) : bdyOpenU n :=
  ⟨(bdyPushOut n (1, ⟨p.1, p.2.2⟩)).1, bdyPushOut_ne_topVert n 1 p⟩

private theorem continuous_bdyPush1UV (n : ℕ) : Continuous (bdyPush1UV n) :=
  Continuous.subtype_mk (continuous_subtype_val.comp ((bdyPushOut n).continuous.comp
    (Continuous.prodMk continuous_const (Continuous.subtype_mk continuous_subtype_val _)))) _

private noncomputable def bdyRetractUV (n : ℕ) :
    C((bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))), SimplexBdy (n + 1)) where
  toFun p :=
    let p1 : bdyOpenU n := bdyPush1UV n p
    let pf : SimplexBdy (n + 2) := bdyProjF n p1
    ⟨⟨fun j => pf.1.1 j.succ,
      ⟨fun j => pf.1.2.1 j.succ, by
        have hsum := pf.1.2.2; rw [Fin.sum_univ_succ, bdyProjF_apply_zero, zero_add] at hsum; exact hsum⟩⟩,
     by
       obtain ⟨j, hj⟩ := bdyPushOut_one_mem_cone n ⟨p.1, p.2.2⟩
       have hp1j : p1.1.1.1 j.succ = 0 := hj
       exact ⟨j, by simp [pf, bdyProjF_apply_succ, hp1j]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    exact (continuous_apply j.succ).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp ((bdyProjF n).continuous.comp (continuous_bdyPush1UV n))))

private noncomputable def bdyInclUV (n : ℕ) :
    C(SimplexBdy (n + 1), (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) where
  toFun t :=
    ⟨⟨faceMap 0 t.1, ⟨0, faceMap_apply_self 0 t.1⟩⟩,
      ⟨fun heq => by
        have h0 := congrArg (fun x : SimplexBdy (n + 2) => x.1.1 0) heq
        simp [faceMap_apply_self, bdyTopVert, simplexVert] at h0,
       fun heq => by
        obtain ⟨j, hj⟩ := t.2
        have h1 := congrArg (fun x : SimplexBdy (n + 2) => x.1.1 j.succ) heq
        change (faceMap 0 t.1).1 j.succ = (bdyBaseCenter n).1.1 j.succ at h1
        rw [faceMap_zero_succ, hj] at h1
        linarith [bdyBaseCenter_succ_pos n j]⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk ((faceMap 0).continuous.comp continuous_subtype_val) _) _

private theorem bdyRetractUV_comp_incl (n : ℕ) :
    (bdyRetractUV n).comp (bdyInclUV n) = ContinuousMap.id (SimplexBdy (n + 1)) := by
  apply ContinuousMap.ext; intro t; apply Subtype.ext; apply Subtype.ext; ext j
  have hcone : (bdyInclUV n t).1 ∈ bdyCone n := by
    obtain ⟨k, hk⟩ := t.2
    refine ⟨k, ?_⟩
    change (faceMap 0 t.1).1 k.succ = 0
    rw [faceMap_zero_succ]; exact hk
  have hpush : bdyPushOut n (1, ⟨(bdyInclUV n t).1, (bdyInclUV n t).2.2⟩) =
      ⟨(bdyInclUV n t).1, (bdyInclUV n t).2.2⟩ :=
    bdyPushOutFun_eq_of_mem_cone n (1, ⟨(bdyInclUV n t).1, (bdyInclUV n t).2.2⟩) hcone
  have hp1_eq : bdyPush1UV n (bdyInclUV n t) = ⟨(bdyInclUV n t).1, (bdyInclUV n t).2.1⟩ :=
    Subtype.ext (congrArg (fun p : bdyOpenV n => p.1) hpush)
  have h0 : (bdyInclUV n t).1.1.1 0 = 0 := faceMap_apply_self 0 t.1
  change (bdyProjF n (bdyPush1UV n (bdyInclUV n t))).1.1 j.succ = t.1.1 j
  rw [hp1_eq, bdyProjF_apply_succ]
  change (faceMap 0 t.1).1 j.succ / (1 - (bdyInclUV n t).1.1.1 0) = t.1.1 j
  rw [h0, sub_zero, div_one, faceMap_zero_succ]

private noncomputable def bdyHomotopyUV1 (n : ℕ)
    (q : I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) :
    (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) :=
  let τ : I := ⟨min 1 (2 * (q.1 : ℝ)), le_min zero_le_one (by linarith [q.1.2.1]), min_le_left _ _⟩
  let w := bdyPushOut n (τ, ⟨q.2.1, q.2.2.2⟩)
  ⟨w.1, bdyPushOut_ne_topVert n τ q.2, w.2⟩

private theorem continuous_bdyHomotopyUV1 (n : ℕ) : Continuous (bdyHomotopyUV1 n) :=
  Continuous.subtype_mk (continuous_subtype_val.comp ((bdyPushOut n).continuous.comp
    (Continuous.prodMk (Continuous.subtype_mk
      (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_fst))) _)
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)))) _

private noncomputable def bdyHomotopyUV2 (n : ℕ)
    (q : I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) :
    (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) :=
  let s := max 0 (2 * (q.1 : ℝ) - 1)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le zero_le_one (by linarith [q.1.2.2])
  let p1 : bdyOpenU n := bdyPush1UV n q.2
  let pf : SimplexBdy (n + 2) := bdyProjF n p1
  ⟨⟨⟨fun i => (1 - s) * p1.1.1.1 i + s * pf.1.1 i,
    ⟨fun i => add_nonneg (mul_nonneg (by linarith) (p1.1.1.2.1 i))
        (mul_nonneg hs0 (pf.1.2.1 i)),
     by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p1.1.1.2.2, pf.1.2.2]; ring⟩⟩,
    by
      obtain ⟨j, hj⟩ := bdyPushOut_one_mem_cone n ⟨q.2.1, q.2.2.2⟩
      have hp1j : p1.1.1.1 j.succ = 0 := hj
      exact ⟨j.succ, by simp [pf, bdyProjF_apply_succ, hp1j]⟩⟩,
   ⟨fun heq => by
      have h0 := congrArg (fun x : SimplexBdy (n + 2) => x.1.1 0) heq
      change (1 - s) * p1.1.1.1 0 + s * (bdyProjF n p1).1.1 0 = (bdyTopVert n).1.1 0 at h0
      rw [bdyProjF_apply_zero] at h0
      have htop0 : (bdyTopVert n).1.1 0 = 1 := by simp [bdyTopVert, simplexVert]
      rw [htop0, mul_zero, add_zero] at h0
      have hlt := bdyOpenU_coord0_lt_one n p1
      have : (1 - s) * p1.1.1.1 0 < 1 := by nlinarith [p1.1.1.2.1 0]
      linarith,
    fun heq => by
      obtain ⟨j, hj⟩ := bdyPushOut_one_mem_cone n ⟨q.2.1, q.2.2.2⟩
      have hp1j : p1.1.1.1 j.succ = 0 := hj
      have h1 := congrArg (fun x : SimplexBdy (n + 2) => x.1.1 j.succ) heq
      change (1 - s) * p1.1.1.1 j.succ + s * (bdyProjF n p1).1.1 j.succ =
        (bdyBaseCenter n).1.1 j.succ at h1
      rw [bdyProjF_apply_succ, hp1j, zero_div, mul_zero, mul_zero, add_zero] at h1
      linarith [bdyBaseCenter_succ_pos n j]⟩⟩

private theorem continuous_bdyHomotopyUV2 (n : ℕ) : Continuous (bdyHomotopyUV2 n) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _) _
  have hs : Continuous (fun q : I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) =>
      max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) :=
    continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  have hp1 : Continuous (fun q : I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) =>
      (bdyPush1UV n q.2).1.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp ((continuous_bdyPush1UV n).comp continuous_snd))))
  have hpf : Continuous (fun q : I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) =>
      (bdyProjF n (bdyPush1UV n q.2)).1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (((bdyProjF n).continuous.comp (continuous_bdyPush1UV n)).comp continuous_snd)))
  exact ((continuous_const.sub hs).mul hp1).add (hs.mul hpf)

private noncomputable def bdyHomotopyUV (n : ℕ) :
    C(I × (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))),
      (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) where
  toFun q := if (q.1 : ℝ) ≤ 1 / 2 then bdyHomotopyUV1 n q else bdyHomotopyUV2 n q
  continuous_toFun := by
    refine Continuous.if_le (continuous_bdyHomotopyUV1 n) (continuous_bdyHomotopyUV2 n)
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro q hq
    have h1 : (⟨min (1 : ℝ) (2 * (q.1 : ℝ)), le_min zero_le_one (by linarith [q.1.2.1]), min_le_left _ _⟩ : I) = 1 := by
      apply Subtype.ext; show min (1 : ℝ) (2 * (q.1 : ℝ)) = 1; rw [min_eq_left]; linarith
    have h2 : max (0 : ℝ) (2 * (q.1 : ℝ) - 1) = 0 := by rw [max_eq_left]; linarith
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
    change (bdyPushOut n (⟨min (1 : ℝ) (2 * (q.1 : ℝ)), le_min zero_le_one (by linarith [q.1.2.1]), min_le_left _ _⟩,
        ⟨q.2.1, q.2.2.2⟩)).1.1.1 i =
      (1 - max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) * (bdyPush1UV n q.2).1.1.1 i +
        max (0 : ℝ) (2 * (q.1 : ℝ) - 1) * (bdyProjF n (bdyPush1UV n q.2)).1.1 i
    rw [h1, h2]
    change (bdyPush1UV n q.2).1.1.1 i = (1 - 0) * (bdyPush1UV n q.2).1.1.1 i +
      0 * (bdyProjF n (bdyPush1UV n q.2)).1.1 i
    ring

private theorem bdyHomotopyUV_zero (n : ℕ)
    (p : (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) :
    bdyHomotopyUV n (0, p) = p := by
  have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
  change (if (0 : ℝ) ≤ 1 / 2 then bdyHomotopyUV1 n (0, p) else bdyHomotopyUV2 n (0, p)) = p
  simp only [hle, ↓reduceIte]
  apply Subtype.ext
  have h0 : (⟨min (1 : ℝ) (2 * (0 : ℝ)),
      le_min zero_le_one (by norm_num), min_le_left _ _⟩ : I) = 0 := by
    apply Subtype.ext; change min (1 : ℝ) (2 * (0 : ℝ)) = 0; norm_num
  change (bdyPushOut n (⟨min (1 : ℝ) (2 * (0 : ℝ)),
      le_min zero_le_one (by norm_num), min_le_left _ _⟩, ⟨p.1, p.2.2⟩)).1 = p.1
  rw [h0]
  exact congrArg (fun q : bdyOpenV n => q.1) (bdyPushOut_zero n ⟨p.1, p.2.2⟩)

private theorem bdyHomotopyUV_one (n : ℕ)
    (p : (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) :
    bdyHomotopyUV n (1, p) = bdyInclUV n (bdyRetractUV n p) := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  have hm : max (0 : ℝ) (2 * (1 : ℝ) - 1) = 1 := by norm_num
  change (if (1 : ℝ) ≤ 1 / 2 then bdyHomotopyUV1 n (1, p) else bdyHomotopyUV2 n (1, p)) =
    bdyInclUV n (bdyRetractUV n p)
  simp only [h1, ↓reduceIte]
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i
  change (1 - max (0 : ℝ) (2 * (1 : ℝ) - 1)) * (bdyPush1UV n p).1.1.1 i +
    max (0 : ℝ) (2 * (1 : ℝ) - 1) * (bdyProjF n (bdyPush1UV n p)).1.1 i =
    (faceMap 0 (bdyRetractUV n p).1).1 i
  rw [hm, sub_self, zero_mul, one_mul, zero_add]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [faceMap_apply_self, bdyProjF_apply_zero]
  · rw [faceMap_zero_succ]; rfl

/-- Inductive computation of `H̃_n(∂Δ^{n+1}) ≃ₗ[ZMod 2] ZMod 2` sending `[facetChain n] ↦ 1`
(Lemma B8, core induction). -/
theorem redHomology_simplexBdy_equiv : ∀ n : ℕ,
    ∃ e : RedHomology n (SimplexBdy (n + 1)) ≃ₗ[ZMod 2] ZMod 2,
      e (Submodule.Quotient.mk ⟨facetChain n, facetChain_mem_redCycles n⟩) = 1
  | 0 => redHomology_simplexBdy_zero
  | n + 1 => by
    obtain ⟨ePrev, hePrev⟩ := redHomology_simplexBdy_equiv n
    have hU_open : IsOpen (bdyOpenU n) := isOpen_ne
    have hV_open : IsOpen (bdyOpenV n) := isOpen_ne
    have hcov : ∀ p : SimplexBdy (n + 2), p ∈ bdyOpenU n ∨ p ∈ bdyOpenV n := fun p => by
      by_cases h : p = bdyTopVert n
      · right; change p ≠ bdyBaseCenter n; rw [h]; exact (bdyBaseCenter_ne_topVert n).symm
      · left; exact h
    have hred_ret_inv : ∀ x : RedHomology n (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))),
        redMap (bdyInclUV n) (redMap (bdyRetractUV n) x) = x := fun x => by
      rw [← redMap_comp,
        ← redMap_eq_of_homotopy (ContinuousMap.id _) ((bdyInclUV n).comp (bdyRetractUV n))
          (bdyHomotopyUV n) (bdyHomotopyUV_zero n) (bdyHomotopyUV_one n),
        redMap_id]
    have hred_inv_ret : ∀ y : RedHomology n (SimplexBdy (n + 1)),
        redMap (bdyRetractUV n) (redMap (bdyInclUV n) y) = y := fun y => by
      rw [← redMap_comp, bdyRetractUV_comp_incl n, redMap_id]
    let eUV : RedHomology n (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) ≃ₗ[ZMod 2]
        RedHomology n (SimplexBdy (n + 1)) :=
      { toFun := redMap (bdyRetractUV n)
        invFun := redMap (bdyInclUV n)
        left_inv := hred_ret_inv
        right_inv := hred_inv_ret
        map_add' := (redMap (bdyRetractUV n)).map_add
        map_smul' := (redMap (bdyRetractUV n)).map_smul }
    let eMV := mayerVietoris_connect (j := n) hU_open hV_open hcov
      (redHomology_bdyOpenU_zero n n) (redHomology_bdyOpenU_zero n (n + 1))
      (redHomology_bdyOpenV_zero n n) (redHomology_bdyOpenV_zero n (n + 1))
    refine ⟨(eMV.trans eUV).trans ePrev, ?_⟩
    let zU : Chain (n + 1) (SimplexBdy (n + 2)) := Finsupp.single (facetSimpBdy 0) 1
    let zV : Chain (n + 1) (SimplexBdy (n + 2)) :=
      ∑ j : Fin (n + 2), Finsupp.single (facetSimpBdy j.succ) 1
    have hsplit : zU + zV = facetChain (n + 1) := by
      simp only [facetChain, Fin.sum_univ_succ, zU, zV]
    have hzU_in : zU ∈ subspaceChains (n + 1) (bdyOpenU n) := by
      intro σ hσ t
      have hEq : σ = facetSimpBdy 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hσ)
      subst hEq; intro heq
      have h0 : (faceMap (0 : Fin (n + 3)) t).1 0 = (bdyTopVert n).1.1 0 :=
        congrArg (fun x : SimplexBdy (n + 2) => x.1.1 0) heq
      rw [faceMap_apply_self] at h0
      simp [bdyTopVert, simplexVert] at h0
    have hzV_in : zV ∈ subspaceChains (n + 1) (bdyOpenV n) := by
      refine Submodule.sum_mem _ fun j _ => ?_
      intro σ hσ t
      have hEq : σ = facetSimpBdy j.succ := Finset.mem_singleton.mp (Finsupp.support_single_subset hσ)
      subst hEq; intro heq
      have h1 : (faceMap j.succ t).1 j.succ = (bdyBaseCenter n).1.1 j.succ :=
        congrArg (fun x : SimplexBdy (n + 2) => x.1.1 j.succ) heq
      rw [faceMap_apply_self] at h1
      linarith [bdyBaseCenter_succ_pos n j]
    have hbd_eq : bdry zU =
        chainMap (inclMap (bdyOpenU n ∩ bdyOpenV n)) (chainMap (bdyInclUV n) (facetChain n)) := by
      rw [← chainMap_comp]
      simp only [zU, bdry_single, facetChain, map_sum, chainMap_single]
      exact Finset.sum_congr rfl fun _ _ => rfl
    have hbd_inter : bdry zU ∈ subspaceChains n (bdyOpenU n ∩ bdyOpenV n) := by
      rw [hbd_eq]
      exact chainMap_mem_subspaceChains (A := Set.univ) (fun p _ => p.2)
        (mem_subspaceChains.mpr fun _ _ _ => Set.mem_univ _)
    have hlift_eq : liftSubspaceChain ⟨bdry zU, hbd_inter⟩ = chainMap (bdyInclUV n) (facetChain n) := by
      rw [← liftSubspaceChain_chainMap_incl (chainMap (bdyInclUV n) (facetChain n))]
      congr 1; exact Subtype.ext hbd_eq
    have hbd_cyc : liftSubspaceChain ⟨bdry zU, hbd_inter⟩ ∈
        RedCycles n (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2))) := by
      rw [hlift_eq]
      cases n with
      | zero =>
        change aug (chainMap (bdyInclUV 0) (facetChain 0)) = 0
        rw [aug_chainMap]; exact facetChain_mem_redCycles 0
      | succ k =>
        change bdry (chainMap (bdyInclUV (k + 1)) (facetChain (k + 1))) = 0
        have hfc : bdry (facetChain (k + 1)) = 0 := facetChain_mem_redCycles (k + 1)
        rw [bdry_chainMap, hfc, map_zero]
    have hcyc_split : zU + zV ∈ RedCycles (n + 1) (SimplexBdy (n + 2)) := by
      rw [hsplit]; exact facetChain_mem_redCycles (n + 1)
    have hmv : eMV (Submodule.Quotient.mk ⟨zU + zV, hcyc_split⟩) =
        Submodule.Quotient.mk ⟨liftSubspaceChain ⟨bdry zU, hbd_inter⟩, hbd_cyc⟩ :=
      mayerVietoris_connect_split hU_open hV_open hcov
        (redHomology_bdyOpenU_zero n n) (redHomology_bdyOpenU_zero n (n + 1))
        (redHomology_bdyOpenV_zero n n) (redHomology_bdyOpenV_zero n (n + 1))
        hzU_in hzV_in hcyc_split hbd_inter hbd_cyc
    have hmk_eq : (Submodule.Quotient.mk ⟨facetChain (n + 1), facetChain_mem_redCycles (n + 1)⟩ :
        RedHomology (n + 1) (SimplexBdy (n + 2))) = Submodule.Quotient.mk ⟨zU + zV, hcyc_split⟩ := by
      congr 1; exact Subtype.ext hsplit.symm
    simp only [LinearEquiv.trans_apply, hmk_eq, hmv]
    have hmk2 : (Submodule.Quotient.mk ⟨liftSubspaceChain ⟨bdry zU, hbd_inter⟩, hbd_cyc⟩ :
        RedHomology n (bdyOpenU n ∩ bdyOpenV n : Set (SimplexBdy (n + 2)))) =
        redMap (bdyInclUV n) (Submodule.Quotient.mk ⟨facetChain n, facetChain_mem_redCycles n⟩) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; exact hlift_eq
    rw [hmk2]
    change ePrev (redMap (bdyRetractUV n) (redMap (bdyInclUV n) _)) = 1
    rw [hred_inv_ret, hePrev]

/-! ### Lemma B8: Local homology of a simplex, an embedded simplex, and `ℝ^n` -/

/-- The identity `n`-simplex is a relative `n`-cycle in `(Simplex n, Simplex n \ {a})` for `a ∈ SimplexInt n`. -/
theorem idSimplex_mem_relCycles {n : ℕ} (a : Simplex n) (ha : a ∈ SimplexInt n) :
    Finsupp.single (ContinuousMap.id (Simplex n)) 1 ∈
      RelCycles n (Simplex n) {t : Simplex n | t ≠ a} := by
  cases n with
  | zero => exact trivial
  | succ m =>
    change bdry (Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1) ∈
      subspaceChains m {t : Simplex (m + 1) | t ≠ a}
    rw [bdry_single]
    refine Submodule.sum_mem _ fun i _ => ?_
    intro σ hσ t
    have hEq : σ = faceMap i := Finset.mem_singleton.mp (Finsupp.support_single_subset hσ)
    subst hEq; intro heq
    have hi := congrArg (fun x : Simplex (m + 1) => x.1 i) heq
    rw [faceMap_apply_self] at hi
    linarith [ha i]

/-- For `n = m + 1` and `a ∈ SimplexInt (m + 1)`, `RelHomology (m + 1) (Simplex (m + 1)) {t ≠ a} ≃ ZMod 2`
sending `[id]` to `1`! -/
theorem relHomology_simplex_int_equiv (m : ℕ) (a : Simplex (m + 1)) (ha : a ∈ SimplexInt (m + 1)) :
    ∃ e : RelHomology (m + 1) (Simplex (m + 1)) {t : Simplex (m + 1) | t ≠ a} ≃ₗ[ZMod 2] ZMod 2,
      e (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1,
        idSimplex_mem_relCycles a ha⟩) = 1 := by
  obtain ⟨eBdy, heBdy⟩ := redHomology_simplexBdy_equiv m
  -- `Simplex (m + 1)` is contractible via straight-line homotopy to `a`
  let HSimp : C(I × Simplex (m + 1), Simplex (m + 1)) :=
    ⟨fun q => ⟨fun i => (1 - (q.1 : ℝ)) * q.2.1 i + (q.1 : ℝ) * a.1 i,
      ⟨fun i => add_nonneg (mul_nonneg (by linarith [q.1.2.2]) (q.2.2.1 i))
          (mul_nonneg q.1.2.1 (a.2.1 i)),
       by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q.2.2.2, a.2.2]; ring⟩⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _⟩
  let eConn := connectMap_equiv_of_contractible (n := m) (A := {t : Simplex (m + 1) | t ≠ a})
    a HSimp
    (fun t => by apply Subtype.ext; ext i; simp [HSimp])
    (fun t => by apply Subtype.ext; ext i; simp [HSimp])
  -- Radial deformation retraction `{t ≠ a} → SimplexBdy (m + 1)`!
  let iBdy : C(SimplexBdy (m + 1), {t : Simplex (m + 1) | t ≠ a}) :=
    ⟨fun p => ⟨p.1, fun heq => by
      obtain ⟨i, hi⟩ := p.2; rw [heq] at hi; linarith [ha i]⟩,
     Continuous.subtype_mk continuous_subtype_val _⟩
  let rBdy : C({t : Simplex (m + 1) | t ≠ a}, SimplexBdy (m + 1)) :=
    ⟨fun p => ⟨(simplexRadialHomotopy a ha (1, p)).1, by
      have h1 : (simplexRadialHomotopy a ha (1, p)).1 = simplexRadialRetract a ha p.1 p.2 := by
        apply Subtype.ext; ext i
        change (1 - (1 : ℝ)) * _ + (1 : ℝ) * _ = _; ring
      rw [h1]; exact simplexRadialRetract_mem_bdy a ha p.1 p.2⟩,
     by
       have h1 : Continuous (fun p : {t : Simplex (m + 1) | t ≠ a} => ((1 : I), p)) :=
         Continuous.prodMk continuous_const continuous_id
       exact Continuous.subtype_mk
         (continuous_subtype_val.comp ((simplexRadialHomotopy a ha).continuous.comp h1)) _⟩
  have hr_comp_i : rBdy.comp iBdy = ContinuousMap.id (SimplexBdy (m + 1)) := by
    ext p i
    change (1 - (1 : ℝ)) * p.1.1 i + (1 : ℝ) * (simplexRadialRetract a ha p.1 _).1 i = p.1.1 i
    rw [simplexRadialRetract_of_mem_bdy a ha p.1 p.2]; ring
  have hH_0 : ∀ p, simplexRadialHomotopy a ha (0, p) = p := fun p => by
    apply Subtype.ext; apply Subtype.ext; ext i
    change (1 - (0 : ℝ)) * p.1.1 i + (0 : ℝ) * _ = p.1.1 i; ring
  have hH_1 : ∀ p, simplexRadialHomotopy a ha (1, p) = iBdy (rBdy p) := fun p => rfl
  let eRet : RedHomology m {t : Simplex (m + 1) | t ≠ a} ≃ₗ[ZMod 2] RedHomology m (SimplexBdy (m + 1)) :=
    { toFun := redMap rBdy
      invFun := redMap iBdy
      left_inv := fun x => by
        rw [← redMap_comp,
          ← redMap_eq_of_homotopy (ContinuousMap.id _) (iBdy.comp rBdy)
            (simplexRadialHomotopy a ha) hH_0 hH_1,
          redMap_id]
      right_inv := fun y => by
        rw [← redMap_comp, hr_comp_i, redMap_id]
      map_add' := (redMap rBdy).map_add
      map_smul' := (redMap rBdy).map_smul }
  refine ⟨(eConn.trans eRet).trans eBdy, ?_⟩
  simp only [LinearEquiv.trans_apply]
  have hconn_id : eConn (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1,
      idSimplex_mem_relCycles a ha⟩) =
      redMap iBdy (Submodule.Quotient.mk ⟨facetChain m, facetChain_mem_redCycles m⟩) := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    change liftSubspaceChain ⟨bdry (Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1), _⟩ =
      chainMap iBdy (facetChain m)
    rw [← liftSubspaceChain_chainMap_incl (chainMap iBdy (facetChain m))]
    congr 1; apply Subtype.ext
    change bdry (Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1) =
      chainMap (inclMap {t : Simplex (m + 1) | t ≠ a}) (chainMap iBdy (facetChain m))
    rw [← chainMap_comp]
    simp only [bdry_single, facetChain, map_sum, chainMap_single]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hconn_id]
  change eBdy (redMap rBdy (redMap iBdy _)) = 1
  rw [← redMap_comp, hr_comp_i, redMap_id, heBdy]

/-- Lemma B8 (embedded simplex local generator): if `φ : C(Simplex (m + 1), X)` is injective,
maps `t₀ ∈ SimplexInt (m + 1)` to `a`, and its open interior `V = φ '' SimplexInt (m + 1)` is open in `X`
with `φ` restricting to a homeomorphism `eInt : SimplexInt (m + 1) ≃ₜ V`, then
`relMap φ` is a linear isomorphism `RelHomology (m + 1) (Simplex (m + 1)) {t ≠ t₀} ≃ₗ RelHomology (m + 1) X {x ≠ a}`,
and in particular `RelHomology (m + 1) X {x ≠ a} ≃ₗ ZMod 2` sending `[single φ 1] ↦ 1`! -/
private noncomputable def relHomology_homeo_equiv {n : ℕ} {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (e : Y ≃ₜ Z)
    (he : ∀ y ∈ A, e y ∈ B) (hes : ∀ z ∈ B, e.symm z ∈ A) :
    RelHomology n Y A ≃ₗ[ZMod 2] RelHomology n Z B := by
  let eMap : C(Y, Z) := ⟨e, e.continuous⟩
  let eSymm : C(Z, Y) := ⟨e.symm, e.symm.continuous⟩
  have hleft : ∀ x : RelHomology n Y A,
      relMap (A := B) (B := A) eSymm hes (relMap (A := A) (B := B) eMap he x) = x := fun x => by
    have h1 : relMap (A := A) (B := A) (eSymm.comp eMap) (fun y hy => hes _ (he y hy)) x =
        relMap (A := B) (B := A) eSymm hes (relMap (A := A) (B := B) eMap he x) :=
      relMap_comp eSymm hes eMap he x
    have h2 : eSymm.comp eMap = ContinuousMap.id Y := ContinuousMap.ext fun y => e.symm_apply_apply y
    exact h1.symm.trans ((relMap_congr h2 (fun y hy => hes _ (he y hy)) (fun _ h => h) x).trans (relMap_id x))
  have hright : ∀ z : RelHomology n Z B,
      relMap (A := A) (B := B) eMap he (relMap (A := B) (B := A) eSymm hes z) = z := fun z => by
    have h1 : relMap (A := B) (B := B) (eMap.comp eSymm) (fun y hy => he _ (hes y hy)) z =
        relMap (A := A) (B := B) eMap he (relMap (A := B) (B := A) eSymm hes z) :=
      relMap_comp eMap he eSymm hes z
    have h2 : eMap.comp eSymm = ContinuousMap.id Z := ContinuousMap.ext fun y => e.apply_symm_apply y
    exact h1.symm.trans ((relMap_congr h2 (fun y hy => he _ (hes y hy)) (fun _ h => h) z).trans (relMap_id z))
  exact
    { toFun := relMap (A := A) (B := B) eMap he
      invFun := relMap (A := B) (B := A) eSymm hes
      left_inv := hleft
      right_inv := hright
      map_add' := (relMap (A := A) (B := B) eMap he).map_add
      map_smul' := (relMap (A := A) (B := B) eMap he).map_smul }

private theorem relHomology_excision_factor {n : ℕ} {Y Z : Type*}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {y₀ : Y} {z₀ : Z} {U : Set Y} {V : Set Z}
    (hU : IsOpen U) (hyU : y₀ ∈ U) (hV : IsOpen V) (hzV : z₀ ∈ V)
    (f : C(Y, Z)) (hf : ∀ y, y ≠ y₀ → f y ≠ z₀)
    (e : U ≃ₜ V) (he_val : ∀ u : U, (e u).1 = f u.1)
    (he : ∀ u : U, u.1 ≠ y₀ → (e u).1 ≠ z₀)
    (hes : ∀ v : V, v.1 ≠ z₀ → (e.symm v).1 ≠ y₀) :
    relMap (n := n) (A := {y | y ≠ y₀}) (B := {z | z ≠ z₀}) f hf =
      ((excisionOneEquiv z₀ V hV hzV).toLinearMap.comp
        (relHomology_homeo_equiv e he hes).toLinearMap).comp
        (excisionOneEquiv y₀ U hU hyU).symm.toLinearMap := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let eU := excisionOneEquiv (n := n) y₀ U hU hyU
  let eV := excisionOneEquiv (n := n) z₀ V hV hzV
  have hx : x = eU (eU.symm x) := (eU.apply_symm_apply x).symm
  conv_lhs => rw [hx]
  generalize eU.symm x = y
  change relMap (A := {y | y ≠ y₀}) (B := {z | z ≠ z₀}) f hf (eU y) =
    eV (relMap (A := {u : U | u.1 ≠ y₀}) (B := {v : V | v.1 ≠ z₀}) ⟨e, e.continuous⟩ he y)
  rw [show eU y = relMap (A := {u : U | u.1 ≠ y₀}) (B := {y | y ≠ y₀}) (inclMap U) (fun _ h => h) y from
      excisionOneEquiv_apply y₀ U hU hyU y,
    show eV _ = relMap (A := {v : V | v.1 ≠ z₀}) (B := {z | z ≠ z₀}) (inclMap V) (fun _ h => h) _ from
      excisionOneEquiv_apply z₀ V hV hzV _]
  have hL := relMap_comp (A := {u : U | u.1 ≠ y₀}) (B := {y | y ≠ y₀}) (Cset := {z | z ≠ z₀})
    f hf (inclMap U) (fun _ h => h) y
  have hR := relMap_comp (A := {u : U | u.1 ≠ y₀}) (B := {v : V | v.1 ≠ z₀}) (Cset := {z | z ≠ z₀})
    (inclMap V) (fun _ h => h) ⟨e, e.continuous⟩ he y
  have hcmap : f.comp (inclMap U) = (inclMap V).comp ⟨e, e.continuous⟩ :=
    ContinuousMap.ext fun u => (he_val u).symm
  exact hL.symm.trans ((relMap_congr hcmap (fun u hu => hf u.1 hu) (fun u hu => he u hu) y).trans hR)

theorem relHomology_embedded_simplex_equiv {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : C(Simplex (m + 1), X)) (hφ_inj : Function.Injective φ)
    (t₀ : Simplex (m + 1)) (ht₀ : t₀ ∈ SimplexInt (m + 1))
    (hV_open : IsOpen (φ '' SimplexInt (m + 1))) :
    ∃ e : RelHomology (m + 1) X {x : X | x ≠ φ t₀} ≃ₗ[ZMod 2] ZMod 2,
      e (relMap (A := {t : Simplex (m + 1) | t ≠ t₀}) (B := {x : X | x ≠ φ t₀})
        φ (fun _ ht => fun h => ht (hφ_inj h))
        (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1,
          idSimplex_mem_relCycles t₀ ht₀⟩)) = 1 := by
  let V : Set X := φ '' SimplexInt (m + 1)
  have haV : φ t₀ ∈ V := ⟨t₀, ht₀, rfl⟩
  -- `φ` is a closed map (`Simplex (m + 1)` is compact, `X` is T2), hence `eInt : SimplexInt (m+1) ≃ₜ V`!
  have hcomp_simp : CompactSpace (Simplex (m + 1)) := by
    have hcl : IsClosed {t : Fin (m + 2) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
      have h1 : IsClosed {t : Fin (m + 2) → ℝ | ∀ i, 0 ≤ t i} := by
        have heq : {t : Fin (m + 2) → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t | 0 ≤ t i} := by ext t; simp
        rw [heq]; exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
      have h2 : IsClosed {t : Fin (m + 2) → ℝ | ∑ i, t i = 1} :=
        isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i)
      exact h1.inter h2
    have hsub : {t : Fin (m + 2) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} ⊆
        Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := fun t ⟨hnn, hsum⟩ i _ =>
      ⟨hnn i, by
        have hle : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
        linarith⟩
    exact isCompact_iff_compactSpace.mp ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub)
  have hφ_closed : IsClosedMap φ := φ.continuous.isClosedMap
  -- Restrict `φ` to a homeomorphism `eInt : SimplexInt (m + 1) ≃ₜ V`
  let eIntEquiv : SimplexInt (m + 1) ≃ V :=
    { toFun := fun t => ⟨φ t.1, t.1, t.2, rfl⟩
      invFun := fun y =>
        ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun t => Subtype.ext (hφ_inj (Classical.choose_spec (⟨t.1, t.2, rfl⟩ : φ t.1 ∈ V)).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2 }
  have heInt_cont : Continuous eIntEquiv :=
    Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _
  have heInt_inv_cont : Continuous eIntEquiv.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    -- `s` is closed in `SimplexInt (m+1)`, so `s = Subtype.val ⁻¹' K` for closed `K ⊆ Simplex (m+1)`.
    -- Then `eIntEquiv.symm ⁻¹' s = Subtype.val ⁻¹' (φ '' K)` which is closed in `V`!
    obtain ⟨K, hK_cl, rfl⟩ := isClosed_induced_iff.mp hs
    have hpre : eIntEquiv.symm ⁻¹' (Subtype.val ⁻¹' K) = Subtype.val ⁻¹' (φ '' K) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, eIntEquiv, Equiv.coe_fn_symm_mk]
      constructor
      · intro hK; exact ⟨Classical.choose y.2, hK, (Classical.choose_spec y.2).2⟩
      · rintro ⟨t, htK, hty⟩
        have heq : Classical.choose y.2 = t := hφ_inj ((Classical.choose_spec y.2).2.trans hty.symm)
        exact heq ▸ htK
    rw [hpre]
    exact (hφ_closed K hK_cl).preimage continuous_subtype_val
  let eInt : SimplexInt (m + 1) ≃ₜ V :=
    { toEquiv := eIntEquiv
      continuous_toFun := heInt_cont
      continuous_invFun := heInt_inv_cont }
  -- Excision on both sides + `eInt`!
  let eExc1 := excisionOneEquiv (n := m + 1) t₀ (SimplexInt (m + 1)) (simplexInt_isOpen (m + 1)) ht₀
  let eExc2 := excisionOneEquiv (n := m + 1) (φ t₀) V hV_open haV
  have heInt_ne : ∀ t : SimplexInt (m + 1), t.1 ≠ t₀ → (eInt t).1 ≠ φ t₀ :=
    fun _ ht h => ht (hφ_inj h)
  have heInt_symm_ne : ∀ y : V, y.1 ≠ φ t₀ → (eInt.symm y).1 ≠ t₀ :=
    fun y hy h => hy ((Classical.choose_spec y.2).2.symm.trans (congrArg φ h))
  let eHomeo : RelHomology (m + 1) (SimplexInt (m + 1)) {t : SimplexInt (m + 1) | t.1 ≠ t₀} ≃ₗ[ZMod 2]
      RelHomology (m + 1) V {y : V | y.1 ≠ φ t₀} :=
    relHomology_homeo_equiv (n := m + 1) eInt heInt_ne heInt_symm_ne
  have hfactor : relMap (A := {t : Simplex (m + 1) | t ≠ t₀}) (B := {x : X | x ≠ φ t₀})
      φ (fun t ht h => ht (hφ_inj h)) =
      (eExc2.toLinearMap.comp eHomeo.toLinearMap).comp eExc1.symm.toLinearMap :=
    relHomology_excision_factor (n := m + 1)
      (simplexInt_isOpen (m + 1)) ht₀ hV_open haV φ (fun _ ht h => ht (hφ_inj h))
      eInt (fun _ => rfl) heInt_ne heInt_symm_ne
  obtain ⟨eSimp, heSimp⟩ := relHomology_simplex_int_equiv m t₀ ht₀
  let eFull : RelHomology (m + 1) (Simplex (m + 1)) {t | t ≠ t₀} ≃ₗ[ZMod 2]
      RelHomology (m + 1) X {x | x ≠ φ t₀} :=
    eExc1.symm.trans (eHomeo.trans eExc2)
  refine ⟨eFull.symm.trans eSimp, ?_⟩
  have hmap_eq : relMap (A := {t : Simplex (m + 1) | t ≠ t₀}) (B := {x : X | x ≠ φ t₀})
      φ (fun t ht h => ht (hφ_inj h))
      (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1,
        idSimplex_mem_relCycles t₀ ht₀⟩) =
      eFull (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (m + 1))) 1,
        idSimplex_mem_relCycles t₀ ht₀⟩) := by
    rw [hfactor]; rfl
  rw [hmap_eq, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, heSimp]

/-- Lemma B8 for `E n = EuclideanSpace ℝ (Fin n)` (`n = m + 1 ≥ 1`):
`RelHomology (m + 1) (E (m + 1)) {x ≠ a} ≃ₗ[ZMod 2] ZMod 2`, and the connecting map
`RelHomology (m + 1) (E (m + 1)) {x ≠ a} →ₗ RedHomology m {x ≠ a}` is a linear isomorphism,
and radial retraction gives `RedHomology m (Metric.sphere (0 : E (m + 1)) 1) ≃ₗ ZMod 2`! -/
theorem relHomology_euclid_equiv (m : ℕ) (a : EuclideanSpace ℝ (Fin (m + 1))) :
    Nonempty (RelHomology (m + 1) (EuclideanSpace ℝ (Fin (m + 1))) {x | x ≠ a} ≃ₗ[ZMod 2] ZMod 2) := by
  -- Embed `Simplex (m + 1)` into `ℝ^{m+1}` via `t ↦ a + ∑_{j : Fin (m+1)} (t j.succ - 1/(m+2)) • e_j`!
  let φ : C(Simplex (m + 1), EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun t => WithLp.toLp 2 (fun j : Fin (m + 1) => a.ofLp j + t.1 j.succ - (1 : ℝ) / (m + 2)),
     (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp (continuous_pi fun j =>
       (continuous_const.add ((continuous_apply j.succ).comp continuous_subtype_val)).sub continuous_const)⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    have hsucc : ∀ j : Fin (m + 1), t₁.1 j.succ = t₂.1 j.succ := fun j => by
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x.ofLp j) heq
      simp only [φ, ContinuousMap.coe_mk, WithLp.ofLp_toLp] at hj; linarith
    apply Subtype.ext; ext i
    refine Fin.cases ?_ hsucc i
    have h1 := t₁.2.2; have h2 := t₂.2.2
    rw [Fin.sum_univ_succ] at h1 h2
    have hsum : ∑ j : Fin (m + 1), t₁.1 j.succ = ∑ j : Fin (m + 1), t₂.1 j.succ :=
      Finset.sum_congr rfl fun j _ => hsucc j
    linarith
  let t₀ : Simplex (m + 1) := barycenter simplexVert
  have ht₀ : t₀ ∈ SimplexInt (m + 1) := fun i => by
    simp only [t₀, barycenter, simplexVert]
    have hsum : ∑ j : Fin (m + 2), (if i = j then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum, mul_one]; positivity
  have hφ_t₀ : φ t₀ = a := by
    apply WithLp.ofLp_injective 2; ext j
    simp only [φ, ContinuousMap.coe_mk, WithLp.ofLp_toLp, t₀, barycenter, simplexVert]
    have hsum : ∑ i : Fin (m + 2), (if j.succ = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum, mul_one]; push_cast; ring
  have hV_open : IsOpen (φ '' SimplexInt (m + 1)) := by
    have heq : φ '' SimplexInt (m + 1) =
        {x : EuclideanSpace ℝ (Fin (m + 1)) |
          (∀ j : Fin (m + 1), 0 < x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)) ∧
          ∑ j : Fin (m + 1), (x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)) < 1} := by
      ext x; simp only [Set.mem_image, SimplexInt, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        constructor
        · intro j; simp only [φ, ContinuousMap.coe_mk, WithLp.ofLp_toLp]; linarith [ht j.succ]
        · have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
          have h0 := ht 0
          have heq_sum : ∑ j : Fin (m + 1), ((φ t).ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)) =
              ∑ j : Fin (m + 1), t.1 j.succ := Finset.sum_congr rfl fun j _ => by
            simp only [φ, ContinuousMap.coe_mk, WithLp.ofLp_toLp]; ring
          rw [heq_sum]; linarith
      · rintro ⟨hpos, hlt⟩
        let f : Fin (m + 2) → ℝ := Fin.cases
          (1 - ∑ j : Fin (m + 1), (x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)))
          (fun j => x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2))
        have hf_pos : ∀ i, 0 < f i := fun i =>
          Fin.cases (by simp only [f, Fin.cases_zero]; linarith) hpos i
        have hf_sum : ∑ i, f i = 1 := by rw [Fin.sum_univ_succ]; simp [f]
        refine ⟨⟨f, fun i => (hf_pos i).le, hf_sum⟩, hf_pos, ?_⟩
        apply WithLp.ofLp_injective 2; ext j
        simp only [φ, ContinuousMap.coe_mk, WithLp.ofLp_toLp, f, Fin.cases_succ]; ring
    rw [heq]
    have h1 : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ j : Fin (m + 1), 0 < x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)} := by
      have hi : {x : EuclideanSpace ℝ (Fin (m + 1)) |
          ∀ j : Fin (m + 1), 0 < x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)} =
          ⋂ j, {x | 0 < x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)} := by ext x; simp
      rw [hi]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage
        ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) => ℝ))).sub
          continuous_const).add continuous_const)
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∑ j : Fin (m + 1), (x.ofLp j - a.ofLp j + (1 : ℝ) / (m + 2)) < 1} :=
      isOpen_Iio.preimage (continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) => ℝ))).sub
          continuous_const).add continuous_const)
    exact h1.inter h2
  obtain ⟨e, _⟩ := relHomology_embedded_simplex_equiv φ hφ_inj t₀ ht₀ hV_open
  exact ⟨hφ_t₀ ▸ e⟩

/-- Radial deformation retraction proves `sphereIncl : S^m → ℝ^{m+1} \ {0}` induces a linear isomorphism
on `RedHomology m`, and `connectMap : H_{m+1}(ℝ^{m+1}, ℝ^{m+1} \ {0}) → H̃_m(ℝ^{m+1} \ {0})` is a linear isomorphism! -/
noncomputable def euclidConnectEquiv (m : ℕ) :
    RelHomology (m + 1) (EuclideanSpace ℝ (Fin (m + 1))) {x | x ≠ 0} ≃ₗ[ZMod 2]
      RedHomology m {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} :=
  let H : C(I × EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • q.2,
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd⟩
  connectMap_equiv_of_contractible (n := m) (A := {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0})
    (0 : EuclideanSpace ℝ (Fin (m + 1))) H (fun p => by simp [H]) (fun p => by simp [H])

noncomputable def sphereInclEquiv (m : ℕ) :
    RedHomology m (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₗ[ZMod 2]
      RedHomology m {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} := by
  let iSph : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0}) :=
    ⟨fun p => ⟨p.1, fun h => by
      have hp := Metric.mem_sphere.mp p.2; rw [h, dist_self] at hp; norm_num at hp⟩,
     Continuous.subtype_mk continuous_subtype_val _⟩
  let rSph : C({x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0},
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun p => ⟨‖p.1‖⁻¹ • p.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.2)]⟩,
     by
       have h1 : Continuous (fun p : {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} => ‖p.1‖⁻¹ • p.1) :=
         ((continuous_norm.comp continuous_subtype_val).inv₀
           (fun p => norm_ne_zero_iff.mpr p.2)).smul continuous_subtype_val
       exact Continuous.subtype_mk h1 _⟩
  have hr_i : rSph.comp iSph = ContinuousMap.id _ := by
    apply ContinuousMap.ext; intro p; apply Subtype.ext
    have hn : ‖p.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp p.2
    simp [rSph, iSph, hn]
  let HSph : C(I × {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0},
      {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0}) :=
    ⟨fun q => ⟨((1 - (q.1 : ℝ)) + (q.1 : ℝ) * ‖q.2.1‖⁻¹) • q.2.1, by
      intro h0
      have hpos : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) * ‖q.2.1‖⁻¹ := by
        have hnp : 0 < ‖q.2.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr q.2.2)
        rcases eq_or_lt_of_le q.1.2.1 with hq0 | hq0
        · rw [← hq0]; norm_num
        · linarith [q.1.2.2, mul_pos hq0 hnp]
      exact q.2.2 ((smul_eq_zero.mp h0).resolve_left hpos.ne')⟩,
     by
       have ht : Continuous (fun q : I × {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} => (q.1 : ℝ)) :=
         continuous_subtype_val.comp continuous_fst
       have hx : Continuous (fun q : I × {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} => q.2.1) :=
         continuous_subtype_val.comp continuous_snd
       have hcoeff : Continuous (fun q : I × {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0} =>
           (1 - (q.1 : ℝ)) + (q.1 : ℝ) * ‖q.2.1‖⁻¹) :=
         (continuous_const.sub ht).add (ht.mul (hx.norm.inv₀ fun q => norm_ne_zero_iff.mpr q.2.2))
       exact Continuous.subtype_mk (hcoeff.smul hx) _⟩
  have hH0 : ∀ p : {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0},
      HSph (0, p) = ContinuousMap.id _ p := fun p => by apply Subtype.ext; simp [HSph]
  have hH1 : ∀ p : {x : EuclideanSpace ℝ (Fin (m + 1)) | x ≠ 0},
      HSph (1, p) = (iSph.comp rSph) p := fun p => by apply Subtype.ext; simp [HSph, iSph, rSph]
  exact
    { toFun := redMap iSph
      invFun := redMap rSph
      left_inv := fun y => by rw [← redMap_comp, hr_i, redMap_id]
      right_inv := fun x => by
        rw [← redMap_comp,
          ← redMap_eq_of_homotopy (ContinuousMap.id _) (iSph.comp rSph) HSph hH0 hH1 x,
          redMap_id]
      map_add' := (redMap iSph).map_add
      map_smul' := (redMap iSph).map_smul }

end GrunbaumAffineDiametersConjecture
