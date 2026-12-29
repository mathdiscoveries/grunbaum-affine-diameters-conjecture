/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Spec
public import GrunbaumAffineDiametersConjecture.ConvexGeom
public import GrunbaumAffineDiametersConjecture.TheoremA
public import GrunbaumAffineDiametersConjecture.Persistence
public import GrunbaumAffineDiametersConjecture.Mod2Chains
public import GrunbaumAffineDiametersConjecture.Mod2Excision
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lemmas B9–B10 and Theorem B (`theoremB_local`, `theoremB`, `grunbaumConjecture4`)

Completes Part II of the proof:
* **Lemma B9:** Cross-polytope prism fundamental class `fundClass ∈ H_d(DiskBundle d, ∂DiskBundle d)`
  (`d ≥ 3`) whose connecting image generates `H̃_{d-1}(∂DiskBundle d) ≃ ZMod 2` and whose local
  restriction to `H_d(DiskBundle d, DiskBundle d \ {x})` is nonzero at every interior point `x`
  (proved at one explicit prism interior point `x₀`, then extended across the path-connected
  interior via radial-bump homeomorphisms using `ContractingWith.exists_fixedPoint` and
  `exists_interior_chart`).
* **Lemma B10:** Parity of isolated local homeomorphisms (`parity_of_isolated_local_homeos`):
  for `d ≥ 2`, any continuous `G : DiskBundle d → E d` mapping `∂DiskBundle d` homeomorphically
  to `S^{d-1}` with exactly `m` zeros, which have pairwise disjoint open neighborhoods each mapped
  homeomorphically onto one ball `ball 0 ε` with `ε > 0`, has an odd number of zeros
  (`(m : ZMod 2) = 1`).
* **Theorem B (`theoremB_local`, `theoremB`, `grunbaumConjecture4`):** Combining Lemmas B1–B5
  and B10 rules out `N(q) ≤ 4` on any open ball around a Minkowski center for `d ≥ 3`, settling
  Grünbaum's conjecture in dimension `4`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped Topology RealInnerProductSpace

/-! ### Helper: `ZMod 2` 1-dimensional algebra -/

private theorem zmod2_unique_nonzero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e : V ≃ₗ[ZMod 2] ZMod 2) {x : V} (hx : x ≠ 0) : e x = 1 :=
  zmod2_eq_one_of_ne_zero fun h => hx (e.injective (by simpa using h))

private theorem relMap_congr {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (hfg : f = g)
    (hf : ∀ a ∈ A, f a ∈ B) (hg : ∀ a ∈ A, g a ∈ B) (v : RelHomology n X A) :
    relMap f hf v = relMap g hg v := by
  subst hfg; rfl

private theorem isOpen_subtype_image {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {S : Set U} (hS : IsOpen S) : IsOpen (Subtype.val '' S) := by
  obtain ⟨T, hT, hTS⟩ := isOpen_induced_iff.mp hS
  have heq : Subtype.val '' S = U ∩ T := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨y, hyU⟩, hyS, rfl⟩
      exact ⟨hyU, by have : (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' T := hTS ▸ hyS; exact this⟩
    · rintro ⟨hxU, hxT⟩
      exact ⟨⟨x, hxU⟩, hTS ▸ hxT, rfl⟩
  rw [heq]; exact hU.inter hT

/-! ### Cross-polytope boundary and the fundamental `d`-chain on `DiskBundle d` (Lemma B9) -/

/-- Boundary of the `L¹` cross-polytope `{u ∈ E d | ∑ |u_j| = 1}`. -/
abbrev CrossPolytope (d : ℕ) : Type :=
  {u : E d // ∑ j : Fin d, |u.ofLp j| = 1}

theorem crossPolytope_ne_zero {d : ℕ} (u : CrossPolytope d) : u.1 ≠ 0 := by
  intro h0
  have h1 := u.2
  simp [h0] at h1

theorem crossPolytope_norm_pos {d : ℕ} (u : CrossPolytope d) : 0 < ‖u.1‖ :=
  norm_pos_iff.mpr (crossPolytope_ne_zero u)

/-- The sign `±1` associated with `b : Bool`: `true ↦ 1`, `false ↦ -1`. -/
def signOfBool (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem abs_signOfBool (b : Bool) : |signOfBool b| = 1 := by
  cases b <;> norm_num [signOfBool]

@[simp]
theorem signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> norm_num [signOfBool]

/-- Ordered `(m)`-simplex parametrizing the `σ`-facet of `CrossPolytope (m + 1)`. -/
noncomputable def crossFacet (m : ℕ) (σ : Fin (m + 1) → Bool) :
    C(Simplex m, CrossPolytope (m + 1)) where
  toFun t :=
    ⟨WithLp.toLp 2 (fun j : Fin (m + 1) => signOfBool (σ j) * t.1 j), by
      have h : ∀ j : Fin (m + 1), |signOfBool (σ j) * t.1 j| = t.1 j := fun j => by
        rw [abs_mul, abs_signOfBool, one_mul, abs_of_nonneg (t.2.1 j)]
      simpa only [WithLp.ofLp_toLp, h] using t.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hpi : Continuous (fun t : Simplex m => fun j : Fin (m + 1) => signOfBool (σ j) * t.1 j) :=
      continuous_pi fun j =>
        continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp hpi

/-- The sum of all `2^{m+1}` ordered facets of `CrossPolytope (m + 1)`. -/
noncomputable def crossChain (m : ℕ) : Chain m (CrossPolytope (m + 1)) :=
  ∑ σ : Fin (m + 1) → Bool, Finsupp.single (crossFacet m σ) 1

/-- `crossChain (k + 1)` is a cycle in `CrossPolytope (k + 2)` (adjacent facets cancel mod 2). -/
theorem bdry_crossChain (k : ℕ) : bdry (crossChain (k + 1)) = 0 := by
  simp only [crossChain, map_sum, bdry_single]
  rw [← Finset.sum_product']
  let flip : (Fin (k + 2) → Bool) × Fin (k + 2) → (Fin (k + 2) → Bool) × Fin (k + 2) :=
    fun p => (Function.update p.1 p.2 (!p.1 p.2), p.2)
  refine sum_eq_zero_of_involution finsupp_zmod2_add_self flip ?_ ?_ _ ?_
  · rintro ⟨σ, i⟩
    ext j
    · by_cases hji : j = i
      · subst hji; simp [flip]
      · simp [flip, Function.update_of_ne hji]
    · rfl
  · rintro ⟨σ, i⟩ heq
    have h1 := congrArg (fun p : (Fin (k + 2) → Bool) × Fin (k + 2) => p.1 i) heq
    simp only [flip, Function.update_self] at h1
    cases h : σ i <;> simp [h] at h1
  · rintro ⟨σ, i⟩
    congr 1; ext t j
    simp only [ContinuousMap.comp_apply, crossFacet, ContinuousMap.coe_mk, WithLp.ofLp_toLp, flip]
    by_cases hji : j = i
    · subst hji; simp [faceMap_apply_self]
    · simp [Function.update_of_ne hji]

/-- Continuous unit-sphere normalization of `CrossPolytope (m + 1)`. -/
noncomputable def crossUnit (m : ℕ) :
    C(CrossPolytope (m + 1), sphere (0 : E (m + 1)) 1) where
  toFun u :=
    ⟨‖u.1‖⁻¹ • u.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (crossPolytope_norm_pos u).ne'⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (((continuous_norm.comp continuous_subtype_val).inv₀
        (fun u => (crossPolytope_norm_pos u).ne')).smul continuous_subtype_val) _

theorem crossUnit_val {m : ℕ} (u : CrossPolytope (m + 1)) :
    (crossUnit m u).1 = ‖u.1‖⁻¹ • u.1 := rfl

/-- Continuous map `π : I × CrossPolytope (m + 1) → DiskBundle (m + 1)` sending
`(τ, u) ↦ (ℝ·u, τ • (u / ‖u‖))`. -/
noncomputable def bundleMap (m : ℕ) : C(I × CrossPolytope (m + 1), DiskBundle (m + 1)) where
  toFun q :=
    ⟨(lineOf (mem_sphere_zero_iff_norm.mp (crossUnit m q.2).2),
      (q.1 : ℝ) • (crossUnit m q.2).1),
      ⟨by
        have hu : ‖(crossUnit m q.2).1‖ = 1 := mem_sphere_zero_iff_norm.mp (crossUnit m q.2).2
        simp only [lineProj, lineOf, rankOne_apply, inner_smul_right,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one],
       by
        have hu : ‖(crossUnit m q.2).1‖ = 1 := mem_sphere_zero_iff_norm.mp (crossUnit m q.2).2
        rw [norm_smul, Real.norm_of_nonneg q.1.2.1, hu, mul_one]
        exact q.1.2.2⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prodMk
        (continuousOn_lineOf.comp ((crossUnit m).continuous.comp continuous_snd))
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp ((crossUnit m).continuous.comp continuous_snd)))) _

private theorem bundleMap_apply_snd {m : ℕ} (τ : I) (u : CrossPolytope (m + 1)) :
    (bundleMap m (τ, u)).1.2 = (τ : ℝ) • (‖u.1‖⁻¹ • u.1) := rfl

private theorem bundleMap_apply_fst_val {m : ℕ} (τ : I) (u : CrossPolytope (m + 1)) :
    (bundleMap m (τ, u)).1.1.1 = rankOne (‖u.1‖⁻¹ • u.1) := rfl

/-- Fundamental `(k + 2)`-chain on `DiskBundle (k + 2)` given by the prism over `crossChain (k + 1)`. -/
noncomputable def fundChain (k : ℕ) : Chain (k + 2) (DiskBundle (k + 2)) :=
  prismOp (bundleMap (k + 1)) (crossChain (k + 1))

/-- The bottom (`τ = 0`) face of `fundChain k` cancels mod 2 under antipodal sign flip `σ ↦ !σ`. -/
theorem hmtZero_bundleMap_crossChain (k : ℕ) :
    chainMap (hmtZero (bundleMap (k + 1))) (crossChain (k + 1)) = 0 := by
  simp only [crossChain, map_sum, chainMap_single]
  let negSign : (Fin (k + 2) → Bool) → (Fin (k + 2) → Bool) := fun σ j => !(σ j)
  refine sum_eq_zero_of_involution finsupp_zmod2_add_self negSign
    (fun σ => funext fun j => Bool.not_not (σ j))
    (fun σ heq => by
      have h0 := congrFun heq 0
      simp only [negSign] at h0
      cases h : σ 0 <;> simp [h] at h0) _ ?_
  intro σ
  congr 1; ext1 t; apply Subtype.ext; apply Prod.ext
  · -- Same 1D subspace: `ℝ·(-u) = ℝ·u`!
    apply Subtype.ext
    have hneg : (crossFacet (k + 1) (negSign σ) t).1 = -(crossFacet (k + 1) σ t).1 := by
      apply WithLp.ofLp_injective 2; ext j
      simp [crossFacet, negSign, signOfBool_not]
    have hnorm : ‖(crossFacet (k + 1) (negSign σ) t).1‖ = ‖(crossFacet (k + 1) σ t).1‖ := by
      rw [hneg, norm_neg]
    have hunit : ‖(crossFacet (k + 1) (negSign σ) t).1‖⁻¹ • (crossFacet (k + 1) (negSign σ) t).1 =
        -(‖(crossFacet (k + 1) σ t).1‖⁻¹ • (crossFacet (k + 1) σ t).1) := by
      rw [hnorm, hneg, smul_neg]
    change (bundleMap (k + 1) (0, crossFacet (k + 1) (negSign σ) t)).1.1.1 =
      (bundleMap (k + 1) (0, crossFacet (k + 1) σ t)).1.1.1
    rw [bundleMap_apply_fst_val, bundleMap_apply_fst_val, hunit]
    exact rankOne_neg _
  · -- Both vectors are `0` at `τ = 0`!
    change (bundleMap (k + 1) (0, crossFacet (k + 1) (negSign σ) t)).1.2 =
      (bundleMap (k + 1) (0, crossFacet (k + 1) σ t)).1.2
    simp [bundleMap_apply_snd]

/-- The boundary of `fundChain k` equals the top (`τ = 1`) facet sum on `bundleBoundary (k + 2)`. -/
theorem bdry_fundChain (k : ℕ) :
    bdry (fundChain k) = chainMap (hmtOne (bundleMap (k + 1))) (crossChain (k + 1)) := by
  have h := bdry_prismOp (bundleMap (k + 1)) (crossChain (k + 1))
  rw [bdry_crossChain k, map_zero, add_zero, hmtZero_bundleMap_crossChain k, add_zero] at h
  exact h

theorem fundChain_mem_relCycles (k : ℕ) :
    fundChain k ∈ RelCycles (k + 2) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) := by
  change bdry (fundChain k) ∈ subspaceChains (k + 1) (bundleBoundary (k + 2))
  rw [bdry_fundChain k]
  refine chainMap_mem_subspaceChains (A := Set.univ) (fun u _ => ?_) (fun _ _ _ => Set.mem_univ _)
  show ‖(1 : ℝ) • (crossUnit (k + 1) u).1‖ = 1
  rw [one_smul, crossUnit_val, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (crossPolytope_norm_pos u).ne']

/-- Fundamental relative homology class `μ ∈ H_{k+2}(DiskBundle (k+2), ∂DiskBundle (k+2))`. -/
noncomputable def fundClass (k : ℕ) :
    RelHomology (k + 2) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) :=
  Submodule.Quotient.mk ⟨fundChain k, fundChain_mem_relCycles k⟩

/-! ### Connecting image of `fundClass k` is nonzero in `H̃_{k+1}(∂DiskBundle (k+2))` -/

theorem connectMap_fundClass_ne_zero (k : ℕ) :
    connectMap (k + 1) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) (fundClass k) ≠ 0 := by
  -- Lift the top facet sum to `bundleBoundary (k + 2)` and check local homology at the barycenter
  -- of the all-`true` facet `σ⁺`!
  let σPlus : Fin (k + 2) → Bool := fun _ => true
  have hhmtOne_bdy : ∀ u : CrossPolytope (k + 2),
      hmtOne (bundleMap (k + 1)) u ∈ bundleBoundary (k + 2) := fun u => by
    show ‖(1 : ℝ) • (crossUnit (k + 1) u).1‖ = 1
    rw [one_smul, crossUnit_val, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (crossPolytope_norm_pos u).ne']
  let hmtOneBdy : C(CrossPolytope (k + 2), bundleBoundary (k + 2)) :=
    ⟨fun u => ⟨hmtOne (bundleMap (k + 1)) u, hhmtOne_bdy u⟩,
     Continuous.subtype_mk (hmtOne (bundleMap (k + 1))).continuous hhmtOne_bdy⟩
  let φTop : C(Simplex (k + 1), bundleBoundary (k + 2)) :=
    hmtOneBdy.comp (crossFacet (k + 1) σPlus)
  let t₀ : Simplex (k + 1) := barycenter simplexVert
  have ht₀ : t₀ ∈ SimplexInt (k + 1) := fun j => by
    simp only [t₀, barycenter, simplexVert]
    have hsum : ∑ i : Fin (k + 2), (if j = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum, mul_one]; positivity
  have hφTop_vec : ∀ t : Simplex (k + 1), (φTop t).1.1.2 =
      ‖(crossFacet (k + 1) σPlus t).1‖⁻¹ • (crossFacet (k + 1) σPlus t).1 := fun t => by
    change (bundleMap (k + 1) (1, crossFacet (k + 1) σPlus t)).1.2 = _
    rw [bundleMap_apply_snd]; simp
  have hφTop_coord : ∀ (t : Simplex (k + 1)) (j : Fin (k + 2)),
      (φTop t).1.1.2.ofLp j = ‖(crossFacet (k + 1) σPlus t).1‖⁻¹ * t.1 j := fun t j => by
    rw [hφTop_vec t]; simp [crossFacet, σPlus, signOfBool]
  have hφTop_inj : Function.Injective φTop := by
    intro t₁ t₂ heq
    have hvec : (φTop t₁).1.1.2 = (φTop t₂).1.1.2 :=
      congrArg (fun p : bundleBoundary (k + 2) => p.1.1.2) heq
    set n₁ := ‖(crossFacet (k + 1) σPlus t₁).1‖
    set n₂ := ‖(crossFacet (k + 1) σPlus t₂).1‖
    have hn₁ : 0 < n₁ := crossPolytope_norm_pos _
    have hn₂ : 0 < n₂ := crossPolytope_norm_pos _
    have hcoord : ∀ j, n₁⁻¹ * t₁.1 j = n₂⁻¹ * t₂.1 j := fun j => by
      have := congrArg (fun x : E (k + 2) => x.ofLp j) hvec
      rwa [hφTop_coord t₁ j, hφTop_coord t₂ j] at this
    have hsum : n₁⁻¹ = n₂⁻¹ := by
      calc n₁⁻¹ = n₁⁻¹ * ∑ j, t₁.1 j := by rw [t₁.2.2, mul_one]
        _ = ∑ j, n₁⁻¹ * t₁.1 j := by rw [Finset.mul_sum]
        _ = ∑ j, n₂⁻¹ * t₂.1 j := Finset.sum_congr rfl fun j _ => hcoord j
        _ = n₂⁻¹ * ∑ j, t₂.1 j := by rw [Finset.mul_sum]
        _ = n₂⁻¹ := by rw [t₂.2.2, mul_one]
    apply Subtype.ext; ext j
    have hmul := hcoord j
    rw [hsum] at hmul
    exact mul_left_cancel₀ (inv_ne_zero hn₂.ne') hmul
  have hV_open : IsOpen (φTop '' SimplexInt (k + 1)) := by
    have heq : φTop '' SimplexInt (k + 1) =
        {p : bundleBoundary (k + 2) | ∀ j : Fin (k + 2), 0 < p.1.1.2.ofLp j} := by
      ext p; simp only [Set.mem_image, SimplexInt, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩ j
        rw [hφTop_coord t j]
        exact mul_pos (inv_pos.mpr (crossPolytope_norm_pos _)) (ht j)
      · intro hpos
        set S := ∑ j : Fin (k + 2), p.1.1.2.ofLp j
        have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
        let t : Simplex (k + 1) :=
          ⟨fun j => p.1.1.2.ofLp j / S,
            ⟨fun j => div_nonneg (hpos j).le hS_pos.le,
             by rw [← Finset.sum_div, div_self hS_pos.ne']⟩⟩
        refine ⟨t, fun j => div_pos (hpos j) hS_pos, ?_⟩
        -- Since `p ∈ bundleBoundary`, `‖p.1.1.2‖ = 1`, so `p` is uniquely determined by `p.1.1.2`!
        have hvec_eq : (φTop t).1.1.2 = p.1.1.2 := by
          have hcf : (crossFacet (k + 1) σPlus t).1 = S⁻¹ • p.1.1.2 := by
            apply WithLp.ofLp_injective 2; ext j
            simp [crossFacet, σPlus, signOfBool, t, div_eq_inv_mul]
          have hn : ‖(crossFacet (k + 1) σPlus t).1‖ = S⁻¹ := by
            rw [hcf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), p.2, mul_one]
          rw [hφTop_vec t, hn, inv_inv, hcf, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
        exact (bundlePhi_boundary_homeo (fun _ => 0)).injective (Subtype.ext (by
          show bundlePhi (fun _ => 0) (φTop t).1 = bundlePhi (fun _ => 0) p.1
          simp only [bundlePhi, hvec_eq]))
    rw [heq]
    have hE_open : IsOpen {v : E (k + 2) | ∀ j : Fin (k + 2), 0 < v.ofLp j} := by
      have hi : {v : E (k + 2) | ∀ j : Fin (k + 2), 0 < v.ofLp j} =
          ⋂ j : Fin (k + 2), {v : E (k + 2) | 0 < v.ofLp j} := by ext v; simp
      rw [hi]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_Ioi.preimage ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (k + 2) => ℝ)))
    have hvec_cont : Continuous (fun p : bundleBoundary (k + 2) => p.1.1.2) := by
      have hfun : (fun p : bundleBoundary (k + 2) => p.1.1.2) =
          fun p => (bundlePhi_boundary_homeo (fun _ => 0) p).1 := by
        funext p
        change p.1.1.2 = bundlePhi (fun _ => 0) p.1
        simp [bundlePhi]
      rw [hfun]
      exact continuous_subtype_val.comp (bundlePhi_boundary_homeo (fun _ => 0)).continuous
    exact hE_open.preimage hvec_cont
  obtain ⟨eLoc, heLoc⟩ := relHomology_embedded_simplex_equiv φTop hφTop_inj t₀ ht₀ hV_open
  -- Now assume `connectMap ... (fundClass k) = 0`, so `chainMap hmtOneBdy (crossChain (k + 1)) = bdry b`!
  intro hzero
  change Submodule.Quotient.mk _ = (0 : RedHomology (k + 1) (bundleBoundary (k + 2))) at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  obtain ⟨b, hb⟩ := hzero
  have hlift_eq : liftSubspaceChain ⟨bdry (fundChain k), fundChain_mem_relCycles k⟩ =
      chainMap hmtOneBdy (crossChain (k + 1)) := by
    rw [← liftSubspaceChain_chainMap_incl (chainMap hmtOneBdy (crossChain (k + 1)))]
    congr 1; apply Subtype.ext
    change bdry (fundChain k) =
      chainMap (inclMap (bundleBoundary (k + 2))) (chainMap hmtOneBdy (crossChain (k + 1)))
    rw [bdry_fundChain k, ← chainMap_comp]; rfl
  have htop_bdry : chainMap hmtOneBdy (crossChain (k + 1)) = bdry b := by
    rw [← hlift_eq]; exact hb
  -- Every other facet `σ ≠ σPlus` avoids `φTop t₀`!
  have hother_avoids : ∀ σ : Fin (k + 2) → Bool, σ ≠ σPlus →
      ∀ t : Simplex (k + 1), hmtOneBdy (crossFacet (k + 1) σ t) ≠ φTop t₀ := by
    intro σ hne t heq
    have hex : ∃ j, σ j = false := by
      by_contra hall; push Not at hall
      apply hne; ext j
      cases hj : σ j
      · exact absurd hj (hall j)
      · rfl
    obtain ⟨j, hj⟩ := hex
    have hcoord := congrArg (fun p : bundleBoundary (k + 2) => p.1.1.2.ofLp j) heq
    have hpos : 0 < (φTop t₀).1.1.2.ofLp j := by
      rw [hφTop_coord t₀ j]
      exact mul_pos (inv_pos.mpr (crossPolytope_norm_pos _)) (ht₀ j)
    have hle : (hmtOneBdy (crossFacet (k + 1) σ t)).1.1.2.ofLp j ≤ 0 := by
      have h1 : (hmtOneBdy (crossFacet (k + 1) σ t)).1.1.2.ofLp j =
          ‖(crossFacet (k + 1) σ t).1‖⁻¹ * (signOfBool (σ j) * t.1 j) := by
        change (bundleMap (k + 1) (1, crossFacet (k + 1) σ t)).1.2.ofLp j = _
        rw [bundleMap_apply_snd]; simp [crossFacet]
      rw [h1, hj]; simp only [signOfBool, Bool.false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ ‖(crossFacet (k + 1) σ t).1‖⁻¹ * t.1 j :=
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (t.2.1 j)
      linarith
    linarith
  -- So in `RelHomology (k + 1) (bundleBoundary (k + 2)) {p ≠ φTop t₀}`, `[single φTop 1] = [chainMap hmtOneBdy (crossChain (k+1))] = [bdry b] = 0`!
  have hφTop_ne : ∀ t ∈ ({t : Simplex (k + 1) | t ≠ t₀} : Set _),
      φTop t ∈ ({p : bundleBoundary (k + 2) | p ≠ φTop t₀} : Set _) :=
    fun _ ht h => ht (hφTop_inj h)
  have hrel0 : relMap φTop hφTop_ne
      (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (k + 1))) 1,
        idSimplex_mem_relCycles t₀ ht₀⟩) = 0 := by
    change Submodule.Quotient.mk _ = (0 : RelHomology (k + 1) (bundleBoundary (k + 2)) {p | p ≠ φTop t₀})
    rw [Submodule.Quotient.mk_eq_zero]
    let rest : Chain (k + 1) (bundleBoundary (k + 2)) :=
      ∑ σ ∈ Finset.univ.erase σPlus, Finsupp.single (hmtOneBdy.comp (crossFacet (k + 1) σ)) 1
    have hrest_sub : rest ∈ subspaceChains (k + 1) {p : bundleBoundary (k + 2) | p ≠ φTop t₀} :=
      Submodule.sum_mem _ fun σ hσ =>
        single_mem_subspaceChains (hother_avoids σ (Finset.mem_erase.mp hσ).1)
    refine ⟨b, rest, hrest_sub, ?_⟩
    change chainMap φTop (Finsupp.single (ContinuousMap.id (Simplex (k + 1))) 1) = bdry b + rest
    rw [chainMap_single, ContinuousMap.comp_id, ← htop_bdry]
    have hsum : chainMap hmtOneBdy (crossChain (k + 1)) = Finsupp.single φTop 1 + rest := by
      simp only [crossChain, map_sum, chainMap_single, rest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σPlus)]
    rw [hsum]
    exact ((add_assoc (Finsupp.single φTop 1) rest rest).trans
      ((congrArg (Finsupp.single φTop 1 + ·) (finsupp_zmod2_add_self rest)).trans
        (add_zero _))).symm
  rw [hrel0, map_zero] at heLoc
  exact zero_ne_one heLoc

/-! ### Explicit interior point `x₀` where `fundClass k` restricts to the nonzero local generator -/

/-- Local restriction map `H_{k+2}(T, ∂T) →ₗ H_{k+2}(T, T \ {x})` for `x ∈ bundleInterior (k + 2)`. -/
noncomputable def restrictLocal {k : ℕ} (x : DiskBundle (k + 2)) (hx : x ∈ bundleInterior (k + 2)) :
    RelHomology (k + 2) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) →ₗ[ZMod 2]
      RelHomology (k + 2) (DiskBundle (k + 2)) {p : DiskBundle (k + 2) | p ≠ x} :=
  relMap (ContinuousMap.id (DiskBundle (k + 2))) (fun p hp heq => by
    change p = x at heq
    rw [heq] at hp
    exact ne_of_lt hx hp)

theorem exists_interior_point_restrict_ne_zero (k : ℕ) :
    ∃ (x₀ : DiskBundle (k + 2)) (hx₀ : x₀ ∈ bundleInterior (k + 2)),
      restrictLocal x₀ hx₀ (fundClass k) ≠ 0 := by
  let σPlus : Fin (k + 2) → Bool := fun _ => true
  let φInt : C(Simplex (k + 2), DiskBundle (k + 2)) :=
    (bundleMap (k + 1)).comp
      ((ContinuousMap.prodMap (ContinuousMap.id I) (crossFacet (k + 1) σPlus)).comp (prismSimp 0))
  -- Witness point `t₀ ∈ SimplexInt (k + 2)`: `t₀ 0 = 1/(2(k+2))`, `t₀ 1 = 1/(2(k+2))`, `t₀ (r+2) = 1/(k+2)`
  let t₀ : Simplex (k + 2) :=
    ⟨fun i : Fin (k + 3) => if i.val ≤ 1 then (1 : ℝ) / (2 * (k + 2)) else (1 : ℝ) / (k + 2),
      ⟨fun i => by dsimp only; split_ifs <;> positivity,
       by
         rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
         have h0 : (0 : Fin (k + 3)).val ≤ 1 := by simp
         have h1 : ((0 : Fin (k + 2)).succ : Fin (k + 3)).val ≤ 1 := by simp
         have hrest : ∀ j : Fin (k + 1), ¬ ((j.succ.succ : Fin (k + 3)).val ≤ 1) := fun j => by
           simp only [Fin.val_succ]; omega
         simp only [h0, h1, hrest, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
           nsmul_eq_mul]
         have hpos : (k : ℝ) + 2 ≠ 0 := by positivity
         push_cast; field_simp [hpos]; ring⟩⟩
  have ht₀ : t₀ ∈ SimplexInt (k + 2) := fun i => by
    simp only [t₀]; split_ifs <;> positivity
  -- Explicit formulas for `prismSimp 0 t`!
  have hprism0_tau : ∀ t : Simplex (k + 2), ((prismSimp 0 t).1 : ℝ) = 1 - t.1 0 := fun t => by
    change ∑ j : Fin (k + 3), (if (0 : ℕ) < j.val then t.1 j else 0) = 1 - t.1 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
    have hpos : ∀ j : Fin (k + 2), (0 : ℕ) < j.succ.val := fun j => Nat.succ_pos _
    simp only [hpos, ↓reduceIte]
    have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum; linarith
  have hprism0_s0 : ∀ t : Simplex (k + 2), (prismSimp 0 t).2.1 0 = t.1 0 + t.1 1 := fun t => by
    simp only [prismSimp, ContinuousMap.coe_mk, lt_self_iff_false, ↓reduceIte,
      Fin.castSucc_zero, Fin.succ_zero_eq_one]
  have hprism0_sr : ∀ (t : Simplex (k + 2)) (r : Fin (k + 1)),
      (prismSimp 0 t).2.1 r.succ = t.1 r.succ.succ := fun t r => by
    simp only [prismSimp, ContinuousMap.coe_mk, Fin.not_lt_zero, Fin.succ_ne_zero, ↓reduceIte]
  have hφInt_norm : ∀ t : Simplex (k + 2), ‖(φInt t).1.2‖ = 1 - t.1 0 := fun t => by
    have hτ : ((prismSimp 0 t).1 : ℝ) = 1 - t.1 0 := hprism0_tau t
    have hτ0 : 0 ≤ 1 - t.1 0 := by linarith [simplex_coord_le_one t 0]
    change ‖((prismSimp 0 t).1 : ℝ) •
      (crossUnit (k + 1) (crossFacet (k + 1) σPlus (prismSimp 0 t).2)).1‖ = 1 - t.1 0
    rw [hτ, crossUnit_val, norm_smul, Real.norm_of_nonneg hτ0, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (crossPolytope_norm_pos _).ne', mul_one]
  have hφInt_coord : ∀ (t : Simplex (k + 2)) (j : Fin (k + 2)),
      (φInt t).1.2.ofLp j =
        (1 - t.1 0) * ‖(crossFacet (k + 1) σPlus (prismSimp 0 t).2).1‖⁻¹ * (prismSimp 0 t).2.1 j := fun t j => by
    have hτ := hprism0_tau t
    change (((prismSimp 0 t).1 : ℝ) •
      (crossUnit (k + 1) (crossFacet (k + 1) σPlus (prismSimp 0 t).2)).1).ofLp j = _
    rw [hτ, crossUnit_val]; simp [crossFacet, σPlus, signOfBool, mul_assoc]
  have hx₀_int : φInt t₀ ∈ bundleInterior (k + 2) := by
    show ‖(φInt t₀).1.2‖ < 1
    rw [hφInt_norm t₀]; linarith [ht₀ 0]
  -- Prove `φInt` is injective on `Simplex (k + 2)`!
  have hφInt_inj : Function.Injective φInt := by
    intro t₁ t₂ heq
    have hnorm : 1 - t₁.1 0 = 1 - t₂.1 0 := by
      rw [← hφInt_norm t₁, ← hφInt_norm t₂, heq]
    have ht0 : t₁.1 0 = t₂.1 0 := by linarith
    by_cases h1 : t₁.1 0 = 1
    · -- Both equal `simplexVert 0`!
      have ht20 : t₂.1 0 = 1 := ht0 ▸ h1
      apply Subtype.ext; ext i
      refine Fin.cases (by rw [h1, ht20]) (fun r => ?_) i
      have hsum1 := t₁.2.2; rw [Fin.sum_univ_succ, h1] at hsum1
      have hsum2 := t₂.2.2; rw [Fin.sum_univ_succ, ht20] at hsum2
      have hz1 : t₁.1 r.succ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => t₁.2.1 j.succ)).mp (by linarith) r (Finset.mem_univ r)
      have hz2 : t₂.1 r.succ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => t₂.2.1 j.succ)).mp (by linarith) r (Finset.mem_univ r)
      rw [hz1, hz2]
    · have hτ_pos : 0 < 1 - t₁.1 0 := lt_of_le_of_ne (by linarith [simplex_coord_le_one t₁ 0]) (by
        intro h0; exact h1 (by linarith))
      set c₁ := (1 - t₁.1 0) * ‖(crossFacet (k + 1) σPlus (prismSimp 0 t₁).2).1‖⁻¹
      set c₂ := (1 - t₂.1 0) * ‖(crossFacet (k + 1) σPlus (prismSimp 0 t₂).2).1‖⁻¹
      have hc₁ : 0 < c₁ := mul_pos hτ_pos (inv_pos.mpr (crossPolytope_norm_pos _))
      have hc₂ : 0 < c₂ := mul_pos (ht0 ▸ hτ_pos) (inv_pos.mpr (crossPolytope_norm_pos _))
      have hcoord : ∀ j : Fin (k + 2), c₁ * (prismSimp 0 t₁).2.1 j = c₂ * (prismSimp 0 t₂).2.1 j := fun j => by
        have := congrArg (fun p : DiskBundle (k + 2) => p.1.2.ofLp j) heq
        rwa [hφInt_coord t₁ j, hφInt_coord t₂ j] at this
      have hc_eq : c₁ = c₂ := by
        calc c₁ = c₁ * ∑ j, (prismSimp 0 t₁).2.1 j := by rw [(prismSimp 0 t₁).2.2.2, mul_one]
          _ = ∑ j, c₁ * (prismSimp 0 t₁).2.1 j := by rw [Finset.mul_sum]
          _ = ∑ j, c₂ * (prismSimp 0 t₂).2.1 j := Finset.sum_congr rfl fun j _ => hcoord j
          _ = c₂ * ∑ j, (prismSimp 0 t₂).2.1 j := by rw [Finset.mul_sum]
          _ = c₂ := by rw [(prismSimp 0 t₂).2.2.2, mul_one]
      have hs_eq : ∀ j, (prismSimp 0 t₁).2.1 j = (prismSimp 0 t₂).2.1 j := fun j =>
        mul_left_cancel₀ hc₁.ne' (hc_eq ▸ hcoord j)
      apply Subtype.ext; ext i
      refine Fin.cases ht0 (fun j => ?_) i
      refine Fin.cases ?_ (fun r => ?_) j
      · have h0 := hs_eq 0; rw [hprism0_s0, hprism0_s0, ← Fin.succ_zero_eq_one] at h0; linarith
      · have hr := hs_eq r.succ; rwa [hprism0_sr, hprism0_sr] at hr
  -- Prove `φInt '' SimplexInt (k + 2)` is open in `DiskBundle (k + 2)`!
  have hV_open : IsOpen (φInt '' SimplexInt (k + 2)) := by
    have heq : φInt '' SimplexInt (k + 2) =
        {p : DiskBundle (k + 2) | (∀ j : Fin (k + 2), 0 < p.1.2.ofLp j) ∧ ‖p.1.2‖ < 1 ∧
          (∑ j : Fin (k + 2), p.1.2.ofLp j) - p.1.2.ofLp 0 <
            ‖p.1.2‖ * ∑ j : Fin (k + 2), p.1.2.ofLp j} := by
      ext p; simp only [Set.mem_image, SimplexInt, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hτ_pos : 0 < 1 - t.1 0 := by
          have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
          have : 0 < ∑ j : Fin (k + 2), t.1 j.succ :=
            Finset.sum_pos (fun j _ => ht j.succ) Finset.univ_nonempty
          linarith
        set c := (1 - t.1 0) * ‖(crossFacet (k + 1) σPlus (prismSimp 0 t).2).1‖⁻¹
        have hc : 0 < c := mul_pos hτ_pos (inv_pos.mpr (crossPolytope_norm_pos _))
        have hs_pos : ∀ j : Fin (k + 2), 0 < (prismSimp 0 t).2.1 j := fun j =>
          Fin.cases (by rw [hprism0_s0]; linarith [ht 0, ht 1]) (fun r => by rw [hprism0_sr]; exact ht _) j
        refine ⟨fun j => by rw [hφInt_coord t j]; exact mul_pos hc (hs_pos j),
          by rw [hφInt_norm t]; linarith [ht 0], ?_⟩
        have hsum_y : ∑ j : Fin (k + 2), (φInt t).1.2.ofLp j = c := by
          simp_rw [hφInt_coord t]
          rw [← Finset.mul_sum, (prismSimp 0 t).2.2.2, mul_one]
        rw [hsum_y, hφInt_coord t 0, hprism0_s0 t, hφInt_norm t]
        have h1 : c - c * (t.1 0 + t.1 1) < (1 - t.1 0) * c := by nlinarith [ht 1, hc]
        linarith
      · rintro ⟨hpos, hnorm_lt, hineq⟩
        set S := ∑ j : Fin (k + 2), p.1.2.ofLp j
        have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
        have hp_ne : p.1.2 ≠ 0 := fun h0 => by
          have := hpos 0; rw [h0] at this; simp at this
        have hnorm_pos : 0 < ‖p.1.2‖ := norm_pos_iff.mpr hp_ne
        let f : Fin (k + 3) → ℝ := Fin.cases (1 - ‖p.1.2‖)
          (Fin.cases (p.1.2.ofLp 0 / S - (1 - ‖p.1.2‖))
            (fun r => p.1.2.ofLp r.succ / S))
        have hf_pos : ∀ i, 0 < f i := fun i =>
          Fin.cases (by simp only [f, Fin.cases_zero]; linarith)
            (fun j => Fin.cases (by
              simp only [f, Fin.cases_succ, Fin.cases_zero]
              have : 1 - ‖p.1.2‖ < p.1.2.ofLp 0 / S := by
                rw [lt_div_iff₀ hS_pos]
                linarith [show (1 - ‖p.1.2‖) * S = S - ‖p.1.2‖ * S by ring]
              linarith)
              (fun r => by simp only [f, Fin.cases_succ]; exact div_pos (hpos r.succ) hS_pos) j) i
        have hf_sum : ∑ i, f i = 1 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [f, Fin.cases_zero, Fin.cases_succ]
          have hrest : ∑ r : Fin (k + 1), p.1.2.ofLp r.succ / S = (S - p.1.2.ofLp 0) / S := by
            rw [← Finset.sum_div]
            have hS : S = p.1.2.ofLp 0 + ∑ r : Fin (k + 1), p.1.2.ofLp r.succ := by
              simp only [S, Fin.sum_univ_succ]
            congr 1; linarith
          rw [hrest]; field_simp [hS_pos.ne']; ring
        let t : Simplex (k + 2) := ⟨f, fun i => (hf_pos i).le, hf_sum⟩
        refine ⟨t, hf_pos, ?_⟩
        -- Show `φInt t = p`!
        have hs_eq : ∀ j : Fin (k + 2), (prismSimp 0 t).2.1 j = p.1.2.ofLp j / S := fun j =>
          Fin.cases (by
            rw [hprism0_s0, ← Fin.succ_zero_eq_one]
            simp only [t, f, Fin.cases_zero, Fin.cases_succ]; ring)
            (fun r => by rw [hprism0_sr]; simp only [t, f, Fin.cases_succ]) j
        have hcf : (crossFacet (k + 1) σPlus (prismSimp 0 t).2).1 = S⁻¹ • p.1.2 := by
          apply WithLp.ofLp_injective 2; ext j
          simp [crossFacet, σPlus, signOfBool, hs_eq j, div_eq_inv_mul]
        have hcf_n : ‖(crossFacet (k + 1) σPlus (prismSimp 0 t).2).1‖ = S⁻¹ * ‖p.1.2‖ := by
          rw [hcf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
        have hvec_eq : (φInt t).1.2 = p.1.2 := by
          apply WithLp.ofLp_injective 2; ext j
          rw [hφInt_coord t j, hs_eq j, hcf_n]
          have ht0 : 1 - t.1 0 = ‖p.1.2‖ := by simp only [t, f, Fin.cases_zero]; ring
          rw [ht0]
          calc ‖p.1.2‖ * (S⁻¹ * ‖p.1.2‖)⁻¹ * (p.1.2.ofLp j / S)
              = ‖p.1.2‖ * (S * ‖p.1.2‖⁻¹) * (p.1.2.ofLp j / S) := by rw [mul_inv, inv_inv]
            _ = (‖p.1.2‖ * ‖p.1.2‖⁻¹) * (S * (p.1.2.ofLp j / S)) := by ring
            _ = p.1.2.ofLp j := by
              rw [mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_div_cancel₀ _ hS_pos.ne']
        apply Subtype.ext; apply Prod.ext _ hvec_eq
        -- Since `p.1.2 ≠ 0` and both `φInt t` and `p` have `lineProj L y = y`, their lines agree!
        have hunit_eq : ‖p.1.2‖⁻¹ • p.1.2 =
            ‖(crossFacet (k + 1) σPlus (prismSimp 0 t).2).1‖⁻¹ •
              (crossFacet (k + 1) σPlus (prismSimp 0 t).2).1 := by
          rw [hcf_n, hcf, smul_smul]
          congr 1
          rw [mul_inv, inv_inv, mul_comm S, mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
        have hp_line : p.1.1 = lineOf (show ‖‖p.1.2‖⁻¹ • p.1.2‖ = 1 by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']) := by
          obtain ⟨u, hu, hP⟩ := p.1.1.2
          have hy := p.2.1
          rw [lineProj, hP, rankOne_apply] at hy
          have hnorm_y : ‖p.1.2‖ = |⟪u, p.1.2⟫| := by
            conv_lhs => rw [← hy]
            rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
          apply Subtype.ext; rw [hP]; simp only [lineOf]
          refine (rankOne_eq_iff hu (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'])).mpr ?_
          rcases abs_cases ⟪u, p.1.2⟫ with ⟨ha, _⟩ | ⟨ha, _⟩
          · left
            have hne : ⟪u, p.1.2⟫ ≠ 0 := by linarith
            calc u = (⟪u, p.1.2⟫⁻¹ * ⟪u, p.1.2⟫) • u := by rw [inv_mul_cancel₀ hne, one_smul]
              _ = ‖p.1.2‖⁻¹ • (⟪u, p.1.2⟫ • u) := by rw [smul_smul, hnorm_y, ha]
              _ = ‖p.1.2‖⁻¹ • p.1.2 := by rw [hy]
          · right
            have hne : ⟪u, p.1.2⟫ ≠ 0 := by linarith
            have hneg1 : (-⟪u, p.1.2⟫)⁻¹ * ⟪u, p.1.2⟫ = -1 := by
              rw [inv_neg, neg_mul, inv_mul_cancel₀ hne]
            calc u = -((-1 : ℝ) • u) := by rw [neg_one_smul, neg_neg]
              _ = -(((-⟪u, p.1.2⟫)⁻¹ * ⟪u, p.1.2⟫) • u) := by rw [hneg1]
              _ = -(‖p.1.2‖⁻¹ • (⟪u, p.1.2⟫ • u)) := by rw [smul_smul, hnorm_y, ha]
              _ = -(‖p.1.2‖⁻¹ • p.1.2) := by rw [hy]
        rw [hp_line]; apply Subtype.ext
        change (bundleMap (k + 1) ((prismSimp 0 t).1, crossFacet (k + 1) σPlus (prismSimp 0 t).2)).1.1.1 =
          rankOne (‖p.1.2‖⁻¹ • p.1.2)
        rw [bundleMap_apply_fst_val, ← hunit_eq]
    rw [heq]
    have hvec_cont : Continuous (fun p : DiskBundle (k + 2) => p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hcoord_cont : ∀ j : Fin (k + 2), Continuous (fun p : DiskBundle (k + 2) => p.1.2.ofLp j) :=
      fun j => ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (k + 2) => ℝ))).comp hvec_cont
    have h1 : IsOpen {p : DiskBundle (k + 2) | ∀ j : Fin (k + 2), 0 < p.1.2.ofLp j} := by
      have hi : {p : DiskBundle (k + 2) | ∀ j : Fin (k + 2), 0 < p.1.2.ofLp j} =
          ⋂ j, {p : DiskBundle (k + 2) | 0 < p.1.2.ofLp j} := by ext p; simp
      rw [hi]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (hcoord_cont j)
    have h2 : IsOpen {p : DiskBundle (k + 2) | ‖p.1.2‖ < 1} := bundleInterior_isOpen
    have h3 : IsOpen {p : DiskBundle (k + 2) |
        (∑ j : Fin (k + 2), p.1.2.ofLp j) - p.1.2.ofLp 0 <
          ‖p.1.2‖ * ∑ j : Fin (k + 2), p.1.2.ofLp j} := by
      have hcSum : Continuous (fun p : DiskBundle (k + 2) => ∑ j : Fin (k + 2), p.1.2.ofLp j) :=
        continuous_finsetSum _ fun j _ => hcoord_cont j
      exact isOpen_lt (hcSum.sub (hcoord_cont 0)) (hvec_cont.norm.mul hcSum)
    exact h1.inter (h2.inter h3)
  obtain ⟨eLoc, heLoc⟩ := relHomology_embedded_simplex_equiv φInt hφInt_inj t₀ ht₀ hV_open
  -- Every other prism simplex `(σ, i) ≠ (σPlus, 0)` avoids `φInt t₀`!
  have hother_avoids : ∀ (σ : Fin (k + 2) → Bool) (i : Fin (k + 2)), (σ, i) ≠ (σPlus, 0) →
      ∀ t : Simplex (k + 2),
        bundleMap (k + 1) ((ContinuousMap.prodMap (ContinuousMap.id I) (crossFacet (k + 1) σ))
          (prismSimp i t)) ≠ φInt t₀ := by
    intro σ i hne t heq
    have ht0_lt : t₀.1 0 < 1 := by
      have h0 : t₀.1 0 = 1 / (2 * ((k : ℝ) + 2)) := by simp [t₀]
      rw [h0, div_lt_one (by positivity)]; linarith
    by_cases hσ : σ = σPlus
    · subst hσ
      have hi : i ≠ 0 := fun h0 => hne (Prod.ext rfl h0)
      have hi_pos : 0 < i := Fin.pos_iff_ne_zero.mpr hi
      -- For `i > 0`, `τ = ∑_{j > i} t_j ≤ 1 - t_0 = 1 - s_0`, whereas at `φInt t₀`, `τ > 1 - s_0`!
      set τ := ((prismSimp i t).1 : ℝ)
      set s := (prismSimp i t).2
      have hs0 : s.1 0 = t.1 0 := by
        change (if (0 : Fin (k + 2)) < i then _ else _) = _
        simp only [hi_pos, ↓reduceIte, Fin.castSucc_zero]
      have hτ_le : τ ≤ 1 - s.1 0 := by
        rw [hs0]
        have hsum : τ + t.1 0 ≤ ∑ j : Fin (k + 3), t.1 j := by
          change (∑ j : Fin (k + 3), if i.val < j.val then t.1 j else 0) + t.1 0 ≤
            ∑ j : Fin (k + 3), t.1 j
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          have h0 : ¬ (i.val < (0 : Fin (k + 3)).val) := by simp
          simp only [h0, ↓reduceIte, zero_add]
          rw [add_comm]
          exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact t.2.1 _)
        linarith [t.2.2]
      have hnorm_eq : ‖(φInt t₀).1.2‖ = τ := by
        rw [← heq]
        show ‖τ • (crossUnit (k + 1) (crossFacet (k + 1) σPlus s)).1‖ = τ
        rw [crossUnit_val, norm_smul, Real.norm_of_nonneg (prismSimp i t).1.2.1, norm_smul,
          norm_inv, norm_norm, inv_mul_cancel₀ (crossPolytope_norm_pos _).ne', mul_one]
      have hτ_pos : 0 < τ := by
        rw [← hnorm_eq, hφInt_norm t₀]; linarith
      -- Compare `y_0 / ∑ y_j`: equals `s_0` on LHS and `t₀ 0 + t₀ 1 = 1/(k+2)` on RHS!
      set c := τ * ‖(crossFacet (k + 1) σPlus s).1‖⁻¹
      have hc : 0 < c := mul_pos hτ_pos (inv_pos.mpr (crossPolytope_norm_pos _))
      have hcoord_l : ∀ j : Fin (k + 2), (φInt t₀).1.2.ofLp j = c * s.1 j := fun j => by
        rw [← heq]
        change (bundleMap (k + 1) ((prismSimp i t).1, crossFacet (k + 1) σPlus s)).1.2.ofLp j = _
        rw [bundleMap_apply_snd]; simp [crossFacet, σPlus, signOfBool, c, τ, mul_assoc]
      have hsum_l : ∑ j : Fin (k + 2), (φInt t₀).1.2.ofLp j = c := by
        simp_rw [hcoord_l]; rw [← Finset.mul_sum, s.2.2, mul_one]
      have hsum_r : ∑ j : Fin (k + 2), (φInt t₀).1.2.ofLp j =
          (1 - t₀.1 0) * ‖(crossFacet (k + 1) σPlus (prismSimp 0 t₀).2).1‖⁻¹ := by
        simp_rw [hφInt_coord t₀]; rw [← Finset.mul_sum, (prismSimp 0 t₀).2.2.2, mul_one]
      have hs0_eq : s.1 0 = t₀.1 0 + t₀.1 1 := by
        have h0 := hcoord_l 0
        rw [hφInt_coord t₀ 0, hprism0_s0 t₀, ← hsum_r, hsum_l] at h0
        exact (mul_left_cancel₀ hc.ne' h0).symm
      rw [← hnorm_eq, hφInt_norm t₀, hs0_eq] at hτ_le
      linarith [ht₀ 1]
    · -- `σ ≠ σPlus`: some coordinate is `≤ 0`, while `(φInt t₀).1.2` has all coordinates `> 0`!
      have hex : ∃ j, σ j = false := by
        by_contra hall; push Not at hall
        apply hσ; ext j
        cases hj : σ j
        · exact absurd hj (hall j)
        · rfl
      obtain ⟨j, hj⟩ := hex
      have hcoord := congrArg (fun p : DiskBundle (k + 2) => p.1.2.ofLp j) heq
      have hpos : 0 < (φInt t₀).1.2.ofLp j := by
        rw [hφInt_coord t₀ j]
        have hτ0 : 0 < 1 - t₀.1 0 := by linarith
        have hsj : 0 < (prismSimp 0 t₀).2.1 j :=
          Fin.cases (by rw [hprism0_s0]; linarith [ht₀ 0, ht₀ 1])
            (fun r => by rw [hprism0_sr]; exact ht₀ _) j
        exact mul_pos (mul_pos hτ0 (inv_pos.mpr (crossPolytope_norm_pos _))) hsj
      have hle : (bundleMap (k + 1) ((ContinuousMap.prodMap (ContinuousMap.id I) (crossFacet (k + 1) σ))
          (prismSimp i t))).1.2.ofLp j ≤ 0 := by
        have h1 : (bundleMap (k + 1) ((ContinuousMap.prodMap (ContinuousMap.id I) (crossFacet (k + 1) σ))
            (prismSimp i t))).1.2.ofLp j =
            ((prismSimp i t).1 : ℝ) * ‖(crossFacet (k + 1) σ (prismSimp i t).2).1‖⁻¹ *
              (signOfBool (σ j) * (prismSimp i t).2.1 j) := by
          change (bundleMap (k + 1) ((prismSimp i t).1, crossFacet (k + 1) σ (prismSimp i t).2)).1.2.ofLp j = _
          rw [bundleMap_apply_snd]; simp [crossFacet, mul_assoc]
        rw [h1, hj]; simp only [signOfBool, Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ ((prismSimp i t).1 : ℝ) * ‖(crossFacet (k + 1) σ (prismSimp i t).2).1‖⁻¹ *
            (prismSimp i t).2.1 j :=
          mul_nonneg (mul_nonneg (prismSimp i t).1.2.1 (inv_nonneg.mpr (norm_nonneg _))) ((prismSimp i t).2.2.1 j)
        linarith
      linarith
  -- Show `restrictLocal (φInt t₀) hx₀_int (fundClass k) = relMap φInt [id]`, which maps to `1` under `eLoc`!
  refine ⟨φInt t₀, hx₀_int, ?_⟩
  have hφInt_ne : ∀ t ∈ ({t : Simplex (k + 2) | t ≠ t₀} : Set _),
      φInt t ∈ ({p : DiskBundle (k + 2) | p ≠ φInt t₀} : Set _) :=
    fun _ ht h => ht (hφInt_inj h)
  have heq_cls : restrictLocal (φInt t₀) hx₀_int (fundClass k) =
      relMap φInt hφInt_ne
        (Submodule.Quotient.mk ⟨Finsupp.single (ContinuousMap.id (Simplex (k + 2))) 1,
          idSimplex_mem_relCycles t₀ ht₀⟩) := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    let rest : Chain (k + 2) (DiskBundle (k + 2)) :=
      ∑ p ∈ (Finset.univ : Finset ((Fin (k + 2) → Bool) × Fin (k + 2))).erase (σPlus, 0),
        Finsupp.single ((bundleMap (k + 1)).comp
          ((ContinuousMap.prodMap (ContinuousMap.id I) (crossFacet (k + 1) p.1)).comp (prismSimp p.2))) 1
    have hrest_sub : rest ∈ subspaceChains (k + 2) {p : DiskBundle (k + 2) | p ≠ φInt t₀} :=
      Submodule.sum_mem _ fun p hp =>
        single_mem_subspaceChains (hother_avoids p.1 p.2 (Finset.mem_erase.mp hp).1)
    refine ⟨0, rest, hrest_sub, ?_⟩
    change chainMap (ContinuousMap.id _) (fundChain k) -
      chainMap φInt (Finsupp.single (ContinuousMap.id (Simplex (k + 2))) 1) = bdry 0 + rest
    rw [chainMap_id, chainMap_single, ContinuousMap.comp_id, map_zero, zero_add]
    have hdecomp : fundChain k = Finsupp.single φInt 1 + rest := by
      simp only [fundChain, crossChain, map_sum, prismOp, Finsupp.lsum_single, LinearMap.coe_mk,
        AddHom.coe_mk, rest]
      rw [← Finset.sum_product', Finset.univ_product_univ,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (σPlus, (0 : Fin (k + 2))))]
    rw [hdecomp, sub_eq_add_neg, finsupp_zmod2_neg_eq]
    calc Finsupp.single φInt 1 + rest + Finsupp.single φInt 1
        = (Finsupp.single φInt 1 + Finsupp.single φInt 1) + rest := by abel
      _ = rest := by rw [finsupp_zmod2_add_self, zero_add]
  intro h0
  rw [heq_cls] at h0
  rw [h0, map_zero] at heLoc
  exact zero_ne_one heLoc

/-! ### Radial bump homeomorphism on `E d` and homogeneity of `bundleInterior d` -/

/-- Radial bump map `z ↦ z + τ * max 0 (1 - ‖z‖ / R) • v` on `E d` for `‖v‖ < R / 2` (`0 ≤ τ ≤ 1`).
Fixes `{z | R ≤ ‖z‖}`, is a homeomorphism at `τ = 1` sending `0 ↦ v`, and is homotopic to `id`! -/
theorem exists_radial_bump_isotopy {d : ℕ} {R : ℝ} (hR : 0 < R) {v : E d} (hv : ‖v‖ < R / 2) :
    ∃ (H : C(I × E d, E d)) (h1 : E d ≃ₜ E d),
      (∀ z, H (0, z) = z) ∧
      (∀ z, H (1, z) = h1 z) ∧
      (∀ τ z, R ≤ ‖z‖ → H (τ, z) = z) ∧
      (∀ τ z, ‖z‖ ≤ R → ‖H (τ, z)‖ ≤ R) ∧
      (∀ z, R ≤ ‖z‖ → h1.symm z = z) ∧
      (∀ z, ‖z‖ ≤ R → ‖h1.symm z‖ ≤ R) ∧
      h1 0 = v := by
  let bump : E d → ℝ := fun z => max 0 (1 - ‖z‖ / R)
  have hbump_cont : Continuous bump :=
    continuous_const.max (continuous_const.sub (continuous_norm.div_const R))
  have hbump_lip : ∀ z₁ z₂ : E d, |bump z₁ - bump z₂| ≤ ‖z₁ - z₂‖ / R := fun z₁ z₂ => by
    have h1 : |max (0 : ℝ) (1 - ‖z₁‖ / R) - max (0 : ℝ) (1 - ‖z₂‖ / R)| ≤
        |(1 - ‖z₁‖ / R) - (1 - ‖z₂‖ / R)| := by
      rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(1 - ‖z₁‖ / R) - (1 - ‖z₂‖ / R)| = |‖z₁‖ - ‖z₂‖| / R := by
      have : (1 - ‖z₁‖ / R) - (1 - ‖z₂‖ / R) = (‖z₂‖ - ‖z₁‖) / R := by ring
      rw [this, abs_div, abs_of_pos hR, abs_sub_comm]
    have h3 : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hR.le)
  have hbump_zero : ∀ z : E d, R ≤ ‖z‖ → bump z = 0 := fun z hz => by
    have : 1 ≤ ‖z‖ / R := (one_le_div hR).mpr hz
    exact max_eq_left (by linarith)
  let H : C(I × E d, E d) :=
    ⟨fun q => q.2 + ((q.1 : ℝ) * bump q.2) • v,
     continuous_snd.add (((continuous_subtype_val.comp continuous_fst).mul
       (hbump_cont.comp continuous_snd)).smul continuous_const)⟩
  let f : E d → E d := fun z => z + bump z • v
  have hf_lip_err : ∀ z₁ z₂ : E d, ‖bump z₁ • v - bump z₂ • v‖ ≤ (‖v‖ / R) * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |bump z₁ - bump z₂| * ‖v‖ ≤ (‖z₁ - z₂‖ / R) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hbump_lip z₁ z₂) (norm_nonneg v)
      _ = (‖v‖ / R) * ‖z₁ - z₂‖ := by ring
  set c : ℝ := ‖v‖ / R
  have hc_nn : 0 ≤ c := div_nonneg (norm_nonneg v) hR.le
  have hc_lt : c < 1 := by
    have : ‖v‖ < R := by linarith
    exact (div_lt_one hR).mpr this
  -- Lower distance bound: `(1 - c) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖`!
  have hf_lower : ∀ z₁ z₂ : E d, (1 - c) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := fun z₁ z₂ => by
    have hdiff : f z₁ - f z₂ = (z₁ - z₂) + (bump z₁ • v - bump z₂ • v) := by simp only [f]; abel
    have htri := norm_sub_norm_le (z₁ - z₂) (-(bump z₁ • v - bump z₂ • v))
    rw [sub_neg_eq_add, ← hdiff, norm_neg] at htri
    have herr := hf_lip_err z₁ z₂
    linarith
  have hf_inj : Function.Injective f := fun z₁ z₂ heq => by
    have h := hf_lower z₁ z₂
    rw [heq, sub_self, norm_zero] at h
    have h0 : ‖z₁ - z₂‖ ≤ 0 := nonpos_of_mul_nonpos_right h (by linarith)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  -- Surjectivity via `ContractingWith.exists_fixedPoint` on `T_w(z) = w - bump z • v`!
  have hf_surj : Function.Surjective f := fun w => by
    let T : E d → E d := fun z => w - bump z • v
    let K : NNReal := ⟨c, hc_nn⟩
    have hK_lt : K < 1 := hc_lt
    have hT_contr : ContractingWith K T := by
      refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T z₁ - T z₂ = -(bump z₁ • v - bump z₂ • v) := by simp only [T]; abel
      rw [hsub, norm_neg]
      exact hf_lip_err z₁ z₂
    obtain ⟨z, hz, -, -⟩ := hT_contr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨z, ?_⟩
    show z + bump z • v = w
    exact (sub_eq_iff_eq_add.mp hz).symm
  let eEquiv : E d ≃ E d := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hf_cont : Continuous f := continuous_id.add (hbump_cont.smul continuous_const)
  have hinv_cont : Continuous eEquiv.symm := by
    -- `eEquiv.symm` is Lipschitz with constant `(1 - c)⁻¹`!
    have hlip : LipschitzWith ⟨(1 - c)⁻¹, inv_nonneg.mpr (by linarith)⟩ eEquiv.symm := by
      refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have h := hf_lower (eEquiv.symm w₁) (eEquiv.symm w₂)
      have he1 : f (eEquiv.symm w₁) = w₁ := eEquiv.apply_symm_apply w₁
      have he2 : f (eEquiv.symm w₂) = w₂ := eEquiv.apply_symm_apply w₂
      rw [he1, he2] at h
      have hpos : 0 < 1 - c := by linarith
      calc ‖eEquiv.symm w₁ - eEquiv.symm w₂‖
          = (1 - c)⁻¹ * ((1 - c) * ‖eEquiv.symm w₁ - eEquiv.symm w₂‖) := by field_simp [hpos.ne']
        _ ≤ (1 - c)⁻¹ * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    exact hlip.continuous
  let h1 : E d ≃ₜ E d := { toEquiv := eEquiv, continuous_toFun := hf_cont, continuous_invFun := hinv_cont }
  have hh1_fix : ∀ z, R ≤ ‖z‖ → h1 z = z := fun z hz => by
    change z + bump z • v = z; rw [hbump_zero z hz, zero_smul, add_zero]
  have hh1_symm_fix : ∀ z, R ≤ ‖z‖ → h1.symm z = z := fun z hz => by
    apply h1.injective; rw [h1.apply_symm_apply, hh1_fix z hz]
  refine ⟨H, h1,
    fun z => by simp [H],
    fun z => by change z + ((1 : ℝ) * bump z) • v = z + bump z • v; rw [one_mul],
    fun τ z hz => by simp [H, hbump_zero z hz],
    fun τ z hz => by
      change ‖z + ((τ : ℝ) * bump z) • v‖ ≤ R
      have hb_eq : bump z = 1 - ‖z‖ / R := max_eq_right (by
        have : ‖z‖ / R ≤ 1 := (div_le_one hR).mpr hz; linarith)
      have hb_nn : 0 ≤ 1 - ‖z‖ / R := by have : ‖z‖ / R ≤ 1 := (div_le_one hR).mpr hz; linarith
      calc ‖z + ((τ : ℝ) * bump z) • v‖
          ≤ ‖z‖ + ‖((τ : ℝ) * bump z) • v‖ := norm_add_le _ _
        _ = ‖z‖ + (τ : ℝ) * (1 - ‖z‖ / R) * ‖v‖ := by
            rw [hb_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg τ.2.1 hb_nn)]
        _ ≤ ‖z‖ + 1 * (1 - ‖z‖ / R) * (R / 2) :=
            add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right τ.2.2 hb_nn)
              hv.le (norm_nonneg v) (mul_nonneg zero_le_one hb_nn))
        _ = (R + ‖z‖) / 2 := by field_simp [hR.ne']; ring
        _ ≤ R := by linarith,
    hh1_symm_fix,
    fun z hz => by
      by_contra hgt; push Not at hgt
      have hfix := hh1_fix (h1.symm z) hgt.le
      rw [h1.apply_symm_apply] at hfix
      rw [← hfix] at hgt
      linarith,
    by
      change (0 : E d) + max (0 : ℝ) (1 - ‖(0 : E d)‖ / R) • v = v
      simp⟩

/-- `bundleInterior (k + 2)` is path-connected (hence preconnected). -/
theorem bundleInterior_isPreconnected (k : ℕ) : IsPreconnected (bundleInterior (k + 2)) := by
  -- Every `p = (L, y) ∈ bundleInterior` connects continuously to `p₀ = (lineOf e₀, 0)`!
  let e₀ : E (k + 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let p₀ : DiskBundle (k + 2) := ⟨(lineOf he₀, 0), by simp [lineProj], by simp⟩
  have hp₀ : p₀ ∈ bundleInterior (k + 2) := by show ‖(0 : E (k + 2))‖ < 1; simp
  have hjoin : ∀ p ∈ bundleInterior (k + 2), JoinedIn (bundleInterior (k + 2)) p p₀ := by
    intro p hp
    -- First slide `(L, y)` radially to `(L, 0)` inside `bundleInterior`
    let pMid : DiskBundle (k + 2) := ⟨(p.1.1, 0), by simp [lineProj], by simp⟩
    have hpMid : pMid ∈ bundleInterior (k + 2) := by show ‖(0 : E (k + 2))‖ < 1; simp
    have h1 : JoinedIn (bundleInterior (k + 2)) p pMid := by
      refine ⟨{
        toFun := fun τ => ⟨(p.1.1, (1 - (τ : ℝ)) • p.1.2),
          by rw [lineProj, map_smul]; exact congrArg ((1 - (τ : ℝ)) • ·) p.2.1,
          by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [τ.2.2])]
            nlinarith [norm_nonneg p.1.2, p.2.2, τ.2.1]⟩
        continuous_toFun := Continuous.subtype_mk
          (Continuous.prodMk continuous_const
            ((continuous_const.sub continuous_subtype_val).smul continuous_const)) _
        source' := by apply Subtype.ext; simp
        target' := by apply Subtype.ext; simp [pMid]
      }, fun τ => by
        show ‖(1 - (τ : ℝ)) • p.1.2‖ < 1
        rw [norm_smul, Real.norm_of_nonneg (by linarith [τ.2.2])]
        have hlt : ‖p.1.2‖ < 1 := hp
        nlinarith [norm_nonneg p.1.2, τ.2.1]⟩
    -- Next connect `(L, 0)` to `(lineOf e₀, 0)` by picking `u ∈ L` with `‖u‖ = 1` and `⟪u, e₀⟫ ≥ 0`!
    obtain ⟨u₁, hu₁, hPu⟩ := p.1.1.2
    let u : E (k + 2) := if 0 ≤ ⟪u₁, e₀⟫ then u₁ else -u₁
    have hu : ‖u‖ = 1 := by simp only [u]; split_ifs <;> simp [hu₁]
    have hu_inner : 0 ≤ ⟪u, e₀⟫ := by
      simp only [u]; split_ifs with h
      · exact h
      · rw [inner_neg_left]; linarith
    have hu_line : lineOf hu = p.1.1 := by
      apply Subtype.ext; rw [hPu]; simp only [lineOf, u]
      split_ifs
      · rfl
      · exact rankOne_neg u₁
    have hseg_ne : ∀ τ : I, (1 - (τ : ℝ)) • u + (τ : ℝ) • e₀ ≠ 0 := fun τ h0 => by
      have hsq : ‖(1 - (τ : ℝ)) • u + (τ : ℝ) • e₀‖ ^ 2 =
          (1 - (τ : ℝ)) ^ 2 + (τ : ℝ) ^ 2 + 2 * (1 - (τ : ℝ)) * (τ : ℝ) * ⟪u, e₀⟫ := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hu, he₀, mul_one, mul_one,
          Real.norm_of_nonneg (by linarith [τ.2.2]), Real.norm_of_nonneg τ.2.1,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hprod : 0 ≤ 2 * (1 - (τ : ℝ)) * (τ : ℝ) * ⟪u, e₀⟫ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [τ.2.2])) τ.2.1) hu_inner
      have hpos : (1 : ℝ) / 2 ≤ (1 - (τ : ℝ)) ^ 2 + (τ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((τ : ℝ) - 1 / 2)]
      linarith
    have h2 : JoinedIn (bundleInterior (k + 2)) pMid p₀ := by
      let seg : I → E (k + 2) := fun τ => (1 - (τ : ℝ)) • u + (τ : ℝ) • e₀
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      let segUnit : I → sphere (0 : E (k + 2)) 1 := fun τ =>
        ⟨‖seg τ‖⁻¹ • seg τ, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne τ))]⟩
      have hsegUnit_cont : Continuous segUnit :=
        Continuous.subtype_mk
          ((hseg_cont.norm.inv₀ (fun τ => norm_ne_zero_iff.mpr (hseg_ne τ))).smul hseg_cont) _
      refine ⟨{
        toFun := fun τ => ⟨(lineOf (mem_sphere_zero_iff_norm.mp (segUnit τ).2), 0),
          by simp [lineProj], by simp⟩
        continuous_toFun := Continuous.subtype_mk
          (Continuous.prodMk (continuousOn_lineOf.comp hsegUnit_cont) continuous_const) _
        source' := by
          apply Subtype.ext
          refine congrArg (fun ℓ : LineSpace (k + 2) => (ℓ, (0 : E (k + 2)))) ?_
          have hs0 : (segUnit 0).1 = u := by simp [segUnit, seg, hu]
          rw [← hu_line]; apply Subtype.ext; simp [lineOf, hs0]
        target' := by
          apply Subtype.ext
          refine congrArg (fun ℓ : LineSpace (k + 2) => (ℓ, (0 : E (k + 2)))) ?_
          have hs1 : (segUnit 1).1 = e₀ := by simp [segUnit, seg, he₀]
          apply Subtype.ext; simp [lineOf, hs1]
      }, fun _ => by show ‖(0 : E (k + 2))‖ < 1; simp⟩
    exact h1.trans h2
  -- Any set where every point is joined to `p₀` is path-connected, hence preconnected!
  refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun s t hs ht hsub hdisj => ?_
  have hdisj' : ∀ q, q ∈ bundleInterior (k + 2) → q ∈ s → q ∈ t → False := fun q hq hqs hqt => by
    have : q ∈ (∅ : Set (DiskBundle (k + 2))) := hdisj ▸ ⟨hq, hqs, hqt⟩
    exact this
  have hmem : p₀ ∈ s ∨ p₀ ∈ t := hsub hp₀
  rcases hmem with hp₀s | hp₀t
  · left
    intro p hp
    obtain ⟨γ, hγ⟩ := hjoin p hp
    have hconnI : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
    have hsubI : (Set.univ : Set I) ⊆ γ ⁻¹' s ∪ γ ⁻¹' t := fun τ _ => hsub (hγ τ)
    have hdisjI : (Set.univ : Set I) ∩ (γ ⁻¹' s ∩ γ ⁻¹' t) = ∅ :=
      Set.subset_empty_iff.mp fun τ ⟨_, h1, h2⟩ => hdisj' (γ τ) (hγ τ) h1 h2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconnI
        (γ ⁻¹' s) (γ ⁻¹' t) (hs.preimage γ.continuous) (ht.preimage γ.continuous) hsubI hdisjI with hI | hI
    · exact γ.source ▸ hI (Set.mem_univ 0)
    · exfalso; exact hdisj' p₀ hp₀ hp₀s (γ.target ▸ hI (Set.mem_univ 1))
  · right
    intro p hp
    obtain ⟨γ, hγ⟩ := hjoin p hp
    have hconnI : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
    have hsubI : (Set.univ : Set I) ⊆ γ ⁻¹' s ∪ γ ⁻¹' t := fun τ _ => hsub (hγ τ)
    have hdisjI : (Set.univ : Set I) ∩ (γ ⁻¹' s ∩ γ ⁻¹' t) = ∅ :=
      Set.subset_empty_iff.mp fun τ ⟨_, h1, h2⟩ => hdisj' (γ τ) (hγ τ) h1 h2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconnI
        (γ ⁻¹' s) (γ ⁻¹' t) (hs.preimage γ.continuous) (ht.preimage γ.continuous) hsubI hdisjI with hI | hI
    · exfalso; exact hdisj' p₀ hp₀ (γ.target ▸ hI (Set.mem_univ 1)) hp₀t
    · exact γ.source ▸ hI (Set.mem_univ 0)

/-- **Lemma B9 (interior local nonvanishing):** At EVERY interior point `x ∈ bundleInterior (k + 2)`,
`restrictLocal x hx (fundClass k) ≠ 0`! -/
theorem restrictLocal_fundClass_ne_zero (k : ℕ) (x : DiskBundle (k + 2))
    (hx : x ∈ bundleInterior (k + 2)) :
    restrictLocal x hx (fundClass k) ≠ 0 := by
  classical
  let S : Set (DiskBundle (k + 2)) :=
    {p | ∃ hp : p ∈ bundleInterior (k + 2), restrictLocal p hp (fundClass k) ≠ 0}
  -- Locally constant on `bundleInterior`: around any `y ∈ bundleInterior`, there is an open `W ∋ y`
  -- contained in `bundleInterior` such that `∀ z ∈ W, (z ∈ S ↔ y ∈ S)`!
  have hloc : ∀ y ∈ bundleInterior (k + 2),
      ∃ W : Set (DiskBundle (k + 2)), IsOpen W ∧ y ∈ W ∧ W ⊆ bundleInterior (k + 2) ∧
        ∀ z ∈ W, (z ∈ S ↔ y ∈ S) := by
    intro y hy
    obtain ⟨U, V, hU_open, hU_sub, hyU, hV_open, h0V, φ, hφ0⟩ := exists_interior_chart y hy
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set R' := R / 2 with hR'_def
    have hR'_pos : 0 < R' := by positivity
    have hcb_sub : closedBall (0 : E (k + 2)) R' ⊆ V :=
      (closedBall_subset_ball (by linarith [hR'_def])).trans hR_sub
    let W : Set (DiskBundle (k + 2)) := Subtype.val '' (φ ⁻¹' {v : V | v.1 ∈ ball (0 : E (k + 2)) (R' / 2)})
    have hW_open : IsOpen W := by
      have h1 : IsOpen {v : V | v.1 ∈ ball (0 : E (k + 2)) (R' / 2)} :=
        isOpen_ball.preimage continuous_subtype_val
      exact isOpen_subtype_image hU_open (h1.preimage φ.continuous)
    have hW_subU : W ⊆ U := by rintro _ ⟨p, -, rfl⟩; exact p.2
    have hW_sub : W ⊆ bundleInterior (k + 2) := hW_subU.trans hU_sub
    have hyW : y ∈ W := ⟨⟨y, hyU⟩, by
      show (φ ⟨y, hyU⟩).1 ∈ ball 0 (R' / 2)
      rw [hφ0]; exact mem_ball_self (by positivity), rfl⟩
    refine ⟨W, hW_open, hyW, hW_sub, fun z hzW => ?_⟩
    obtain ⟨⟨z', hz'U⟩, hz'ball, rfl⟩ := hzW
    set v : E (k + 2) := (φ ⟨z', hz'U⟩).1
    have hv_lt : ‖v‖ < R' / 2 := by simpa [mem_ball_zero_iff] using hz'ball
    obtain ⟨H_E, h1_E, hH0, hH1, hHfix, hHcb, hh1_symm_fix, hh1_symm_cb, hh1_0⟩ :=
      exists_radial_bump_isotopy hR'_pos hv_lt
    -- Extend `H_E` from `closedBall 0 R' ⊆ V` to all of `DiskBundle (k + 2)` by the identity outside `O_b`!
    let K_cb : Set (DiskBundle (k + 2)) := Subtype.val '' (φ ⁻¹' {w : V | w.1 ∈ closedBall (0 : E (k + 2)) R'})
    let O_b : Set (DiskBundle (k + 2)) := Subtype.val '' (φ ⁻¹' {w : V | w.1 ∈ ball (0 : E (k + 2)) R'})
    have hK_subU : K_cb ⊆ U := by rintro _ ⟨q, -, rfl⟩; exact q.2
    have hK_cl : IsClosed K_cb := by
      have hcomp : IsCompact {w : V | w.1 ∈ closedBall (0 : E (k + 2)) R'} := by
        let emb : closedBall (0 : E (k + 2)) R' → V := fun w => ⟨w.1, hcb_sub w.2⟩
        have heq : {w : V | w.1 ∈ closedBall (0 : E (k + 2)) R'} = Set.range emb := by
          ext w; constructor
          · intro hw; exact ⟨⟨w.1, hw⟩, Subtype.ext rfl⟩
          · rintro ⟨w', rfl⟩; exact w'.2
        rw [heq]
        exact isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
      exact ((hcomp.image φ.symm.continuous).image continuous_subtype_val).isClosed |> fun h => by
        convert h using 1
        ext p; simp only [K_cb, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨φ.symm (φ q), ⟨φ q, hq, rfl⟩, by simp⟩
        · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨φ.symm w, by simpa using hw, rfl⟩
    have hO_open : IsOpen O_b :=
      isOpen_subtype_image hU_open ((isOpen_ball.preimage continuous_subtype_val).preimage φ.continuous)
    have hO_sub_K : O_b ⊆ K_cb := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨q, ball_subset_closedBall hq, rfl⟩
    -- Pasted homotopy `H_T : I × DiskBundle (k + 2) → DiskBundle (k + 2)` and end-homeomorphism `h1_T`!
    let H_Tfun : I × DiskBundle (k + 2) → DiskBundle (k + 2) := fun q =>
      if hq : q.2 ∈ K_cb then
        have hqU : q.2 ∈ U := hK_subU hq
        have hnorm_le : ‖(φ ⟨q.2, hqU⟩).1‖ ≤ R' := by
          obtain ⟨q', hq', heq⟩ := hq
          have : (⟨q.2, hqU⟩ : U) = q' := Subtype.ext heq.symm
          rw [this]; exact mem_closedBall_zero_iff.mp hq'
        (φ.symm ⟨H_E (q.1, (φ ⟨q.2, hqU⟩).1), hcb_sub (mem_closedBall_zero_iff.mpr (hHcb q.1 _ hnorm_le))⟩).1
      else q.2
    have hH_Tfun_outside : ∀ q : I × DiskBundle (k + 2), q.2 ∉ O_b → H_Tfun q = q.2 := by
      intro q hnot
      simp only [H_Tfun]
      split_ifs with hq
      · have hqU : q.2 ∈ U := hK_subU hq
        have hge : R' ≤ ‖(φ ⟨q.2, hqU⟩).1‖ := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨⟨q.2, hqU⟩, mem_ball_zero_iff.mpr hlt, rfl⟩
        have hfix := hHfix q.1 (φ ⟨q.2, hqU⟩).1 hge
        have hmemV : H_E (q.1, (φ ⟨q.2, hqU⟩).1) ∈ V := hfix.symm ▸ (φ ⟨q.2, hqU⟩).2
        have : (⟨H_E (q.1, (φ ⟨q.2, hqU⟩).1), hmemV⟩ : V) = φ ⟨q.2, hqU⟩ := Subtype.ext hfix
        rw [this, φ.symm_apply_apply]
      · rfl
    have hH_Tcont : Continuous H_Tfun := by
      let C1 : Set (I × DiskBundle (k + 2)) := {q | q.2 ∈ K_cb}
      let C2 : Set (I × DiskBundle (k + 2)) := {q | q.2 ∉ O_b}
      have hC1_cl : IsClosed C1 := hK_cl.preimage continuous_snd
      have hC2_cl : IsClosed C2 := hO_open.isClosed_compl.preimage continuous_snd
      have hCcov : C1 ∪ C2 = Set.univ := by
        ext q; simp only [Set.mem_union, Set.mem_univ, iff_true, C1, C2, Set.mem_ofPred_eq]
        by_cases h : q.2 ∈ O_b
        · exact Or.inl (hO_sub_K h)
        · exact Or.inr h
      have hcont1 : Continuous (C1.domRestrict H_Tfun) := by
        let toV : C1 → V := fun q =>
          ⟨H_E (q.1.1, (φ ⟨q.1.2, hK_subU q.2⟩).1),
            hcb_sub (mem_closedBall_zero_iff.mpr (hHcb q.1.1 _ (by
              obtain ⟨q', hq', heq⟩ := q.2
              have : (⟨q.1.2, hK_subU q.2⟩ : U) = q' := Subtype.ext heq.symm
              rw [this]; exact mem_closedBall_zero_iff.mp hq')))⟩
        have htoV : Continuous toV :=
          Continuous.subtype_mk (H_E.continuous.comp (Continuous.prodMk
            (continuous_fst.comp continuous_subtype_val)
            (continuous_subtype_val.comp (φ.continuous.comp
              (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))))) _
        have hcomp : C1.domRestrict H_Tfun = fun q : C1 => (φ.symm (toV q)).1 := by
          funext q
          have hq : q.1.2 ∈ K_cb := q.2
          simp only [Set.domRestrict_apply, H_Tfun, hq, ↓reduceDIte, toV]
        rw [hcomp]
        exact continuous_subtype_val.comp (φ.symm.continuous.comp htoV)
      have hcont2 : Continuous (C2.domRestrict H_Tfun) := by
        have hcomp : C2.domRestrict H_Tfun = fun q : C2 => q.1.2 := by
          funext q; exact hH_Tfun_outside q.1 q.2
        rw [hcomp]; exact continuous_snd.comp continuous_subtype_val
      rw [continuous_iff_isClosed]; intro s hs
      obtain ⟨K1, hK1, h1⟩ := isClosed_induced_iff.mp (hs.preimage hcont1)
      obtain ⟨K2, hK2, h2⟩ := isClosed_induced_iff.mp (hs.preimage hcont2)
      have hpre : H_Tfun ⁻¹' s = (C1 ∩ K1) ∪ (C2 ∩ K2) := by
        ext q
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hqs
          rcases (hCcov ▸ Set.mem_univ q : q ∈ C1 ∪ C2) with hq1 | hq2
          · left; refine ⟨hq1, ?_⟩
            have : (⟨q, hq1⟩ : C1) ∈ Subtype.val ⁻¹' K1 := h1.symm ▸ hqs
            exact this
          · right; refine ⟨hq2, ?_⟩
            have : (⟨q, hq2⟩ : C2) ∈ Subtype.val ⁻¹' K2 := h2.symm ▸ hqs
            exact this
        · rintro (⟨hq1, hqK1⟩ | ⟨hq2, hqK2⟩)
          · have : (⟨q, hq1⟩ : C1) ∈ C1.domRestrict H_Tfun ⁻¹' s := h1 ▸ hqK1
            exact this
          · have : (⟨q, hq2⟩ : C2) ∈ C2.domRestrict H_Tfun ⁻¹' s := h2 ▸ hqK2
            exact this
      rw [hpre]
      exact (hC1_cl.inter hK1).union (hC2_cl.inter hK2)
    let H_T : C(I × DiskBundle (k + 2), DiskBundle (k + 2)) := ⟨H_Tfun, hH_Tcont⟩
    -- Inverse map `h1_T_inv : DiskBundle (k + 2) → DiskBundle (k + 2)` pasted identically using `h1_E.symm`!
    let h1_T_inv_fun : DiskBundle (k + 2) → DiskBundle (k + 2) := fun p =>
      if hp : p ∈ K_cb then
        have hpU : p ∈ U := hK_subU hp
        have hnorm_le : ‖(φ ⟨p, hpU⟩).1‖ ≤ R' := by
          obtain ⟨q', hq', heq⟩ := hp
          have : (⟨p, hpU⟩ : U) = q' := Subtype.ext heq.symm
          rw [this]; exact mem_closedBall_zero_iff.mp hq'
        (φ.symm ⟨h1_E.symm (φ ⟨p, hpU⟩).1, hcb_sub (mem_closedBall_zero_iff.mpr (hh1_symm_cb _ hnorm_le))⟩).1
      else p
    have hinv_outside : ∀ p, p ∉ O_b → h1_T_inv_fun p = p := by
      intro p hnot
      simp only [h1_T_inv_fun]
      split_ifs with hp
      · have hpU : p ∈ U := hK_subU hp
        have hge : R' ≤ ‖(φ ⟨p, hpU⟩).1‖ := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨⟨p, hpU⟩, mem_ball_zero_iff.mpr hlt, rfl⟩
        have hfix := hh1_symm_fix (φ ⟨p, hpU⟩).1 hge
        have hmemV : h1_E.symm (φ ⟨p, hpU⟩).1 ∈ V := hfix.symm ▸ (φ ⟨p, hpU⟩).2
        have : (⟨h1_E.symm (φ ⟨p, hpU⟩).1, hmemV⟩ : V) = φ ⟨p, hpU⟩ := Subtype.ext hfix
        rw [this, φ.symm_apply_apply]
      · rfl
    have hinv_cont : Continuous h1_T_inv_fun := by
      let C2 : Set (DiskBundle (k + 2)) := O_bᶜ
      have hC2_cl : IsClosed C2 := hO_open.isClosed_compl
      have hcov : K_cb ∪ C2 = Set.univ := by
        ext p; simp only [C2, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
        by_cases h : p ∈ O_b; exact Or.inl (hO_sub_K h); exact Or.inr h
      have hcont1 : Continuous (K_cb.domRestrict h1_T_inv_fun) := by
        let toV : K_cb → V := fun p =>
          ⟨h1_E.symm (φ ⟨p.1, hK_subU p.2⟩).1,
            hcb_sub (mem_closedBall_zero_iff.mpr (hh1_symm_cb _ (by
              obtain ⟨q', hq', heq⟩ := p.2
              have : (⟨p.1, hK_subU p.2⟩ : U) = q' := Subtype.ext heq.symm
              rw [this]; exact mem_closedBall_zero_iff.mp hq')))⟩
        have htoV : Continuous toV :=
          Continuous.subtype_mk (h1_E.symm.continuous.comp (continuous_subtype_val.comp
            (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))) _
        have hcomp : K_cb.domRestrict h1_T_inv_fun = fun p : K_cb => (φ.symm (toV p)).1 := by
          funext p; simp only [Set.domRestrict_apply, h1_T_inv_fun, p.2, ↓reduceDIte, toV]
        rw [hcomp]; exact continuous_subtype_val.comp (φ.symm.continuous.comp htoV)
      have hcont2 : Continuous (C2.domRestrict h1_T_inv_fun) := by
        have hcomp : C2.domRestrict h1_T_inv_fun = Subtype.val := by
          funext p; exact hinv_outside p.1 p.2
        rw [hcomp]; exact continuous_subtype_val
      rw [continuous_iff_isClosed]; intro s hs
      obtain ⟨K1, hK1, h1⟩ := isClosed_induced_iff.mp (hs.preimage hcont1)
      obtain ⟨K2, hK2, h2⟩ := isClosed_induced_iff.mp (hs.preimage hcont2)
      have hpre : h1_T_inv_fun ⁻¹' s = (K_cb ∩ K1) ∪ (C2 ∩ K2) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hps
          rcases (hcov ▸ Set.mem_univ p : p ∈ K_cb ∪ C2) with hp1 | hp2
          · left; refine ⟨hp1, ?_⟩
            have : (⟨p, hp1⟩ : K_cb) ∈ Subtype.val ⁻¹' K1 := h1.symm ▸ hps
            exact this
          · right; refine ⟨hp2, ?_⟩
            have : (⟨p, hp2⟩ : C2) ∈ Subtype.val ⁻¹' K2 := h2.symm ▸ hps
            exact this
        · rintro (⟨hp1, hpK1⟩ | ⟨hp2, hpK2⟩)
          · have : (⟨p, hp1⟩ : K_cb) ∈ K_cb.domRestrict h1_T_inv_fun ⁻¹' s := h1 ▸ hpK1
            exact this
          · have : (⟨p, hp2⟩ : C2) ∈ C2.domRestrict h1_T_inv_fun ⁻¹' s := h2 ▸ hpK2
            exact this
      rw [hpre]
      exact (hK_cl.inter hK1).union (hC2_cl.inter hK2)
    let h1_T_fun : DiskBundle (k + 2) → DiskBundle (k + 2) := fun p => H_T (1, p)
    have hh1_T_left : Function.LeftInverse h1_T_inv_fun h1_T_fun := fun p => by
      by_cases hp : p ∈ K_cb
      · have hpU : p ∈ U := hK_subU hp
        have hnorm_le : ‖(φ ⟨p, hpU⟩).1‖ ≤ R' := by
          obtain ⟨q', hq', heq⟩ := hp
          have : (⟨p, hpU⟩ : U) = q' := Subtype.ext heq.symm
          rw [this]; exact mem_closedBall_zero_iff.mp hq'
        have hfp : h1_T_fun p = (φ.symm ⟨h1_E (φ ⟨p, hpU⟩).1,
            hcb_sub (mem_closedBall_zero_iff.mpr (hH1 _ ▸ hHcb 1 _ hnorm_le))⟩).1 := by
          simp only [h1_T_fun, H_T, ContinuousMap.coe_mk, H_Tfun, hp, ↓reduceDIte, hH1]
        have hfp_K : h1_T_fun p ∈ K_cb := by
          rw [hfp]
          exact ⟨φ.symm ⟨h1_E (φ ⟨p, hpU⟩).1, _⟩, by
            simp only [Set.mem_preimage, φ.apply_symm_apply, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
            exact hH1 _ ▸ hHcb 1 _ hnorm_le, rfl⟩
        simp only [h1_T_inv_fun, hfp_K, ↓reduceDIte]
        have hsub_eq : (⟨h1_T_fun p, hK_subU hfp_K⟩ : U) = φ.symm ⟨h1_E (φ ⟨p, hpU⟩).1, _⟩ :=
          Subtype.ext hfp
        have hφ_fp : (φ ⟨h1_T_fun p, hK_subU hfp_K⟩).1 = h1_E (φ ⟨p, hpU⟩).1 := by
          rw [hsub_eq, φ.apply_symm_apply]
        have hv_val : h1_E.symm (φ ⟨h1_T_fun p, hK_subU hfp_K⟩).1 = (φ ⟨p, hpU⟩).1 := by
          rw [hφ_fp, h1_E.symm_apply_apply]
        have hv_mem : h1_E.symm (φ ⟨h1_T_fun p, hK_subU hfp_K⟩).1 ∈ V := hv_val.symm ▸ (φ ⟨p, hpU⟩).2
        have hv_eq : (⟨h1_E.symm (φ ⟨h1_T_fun p, hK_subU hfp_K⟩).1, hv_mem⟩ : V) = φ ⟨p, hpU⟩ :=
          Subtype.ext hv_val
        rw [hv_eq, φ.symm_apply_apply]
      · have hnotO : p ∉ O_b := fun hO => hp (hO_sub_K hO)
        have hfp : h1_T_fun p = p := hH_Tfun_outside (1, p) hnotO
        rw [hfp, hinv_outside p hnotO]
    have hh1_T_right : Function.RightInverse h1_T_inv_fun h1_T_fun := fun p => by
      by_cases hp : p ∈ K_cb
      · have hpU : p ∈ U := hK_subU hp
        have hnorm_le : ‖(φ ⟨p, hpU⟩).1‖ ≤ R' := by
          obtain ⟨q', hq', heq⟩ := hp
          have : (⟨p, hpU⟩ : U) = q' := Subtype.ext heq.symm
          rw [this]; exact mem_closedBall_zero_iff.mp hq'
        have hgp : h1_T_inv_fun p = (φ.symm ⟨h1_E.symm (φ ⟨p, hpU⟩).1,
            hcb_sub (mem_closedBall_zero_iff.mpr (hh1_symm_cb _ hnorm_le))⟩).1 := by
          simp only [h1_T_inv_fun, hp, ↓reduceDIte]
        have hgp_K : h1_T_inv_fun p ∈ K_cb := by
          rw [hgp]
          exact ⟨φ.symm ⟨h1_E.symm (φ ⟨p, hpU⟩).1, _⟩, by
            simp only [Set.mem_preimage, φ.apply_symm_apply, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
            exact hh1_symm_cb _ hnorm_le, rfl⟩
        simp only [h1_T_fun, H_T, ContinuousMap.coe_mk, H_Tfun, hgp_K, ↓reduceDIte, hH1]
        have hsub_eq : (⟨h1_T_inv_fun p, hK_subU hgp_K⟩ : U) = φ.symm ⟨h1_E.symm (φ ⟨p, hpU⟩).1, _⟩ :=
          Subtype.ext hgp
        have hφ_gp : (φ ⟨h1_T_inv_fun p, hK_subU hgp_K⟩).1 = h1_E.symm (φ ⟨p, hpU⟩).1 := by
          rw [hsub_eq, φ.apply_symm_apply]
        have hv_val : h1_E (φ ⟨h1_T_inv_fun p, hK_subU hgp_K⟩).1 = (φ ⟨p, hpU⟩).1 := by
          rw [hφ_gp, h1_E.apply_symm_apply]
        have hv_mem : h1_E (φ ⟨h1_T_inv_fun p, hK_subU hgp_K⟩).1 ∈ V := hv_val.symm ▸ (φ ⟨p, hpU⟩).2
        have hv_eq : (⟨h1_E (φ ⟨h1_T_inv_fun p, hK_subU hgp_K⟩).1, hv_mem⟩ : V) = φ ⟨p, hpU⟩ :=
          Subtype.ext hv_val
        rw [hv_eq, φ.symm_apply_apply]
      · have hnotO : p ∉ O_b := fun hO => hp (hO_sub_K hO)
        rw [hinv_outside p hnotO]
        exact hH_Tfun_outside (1, p) hnotO
    let h1_T : DiskBundle (k + 2) ≃ₜ DiskBundle (k + 2) :=
      { toFun := h1_T_fun
        invFun := h1_T_inv_fun
        left_inv := hh1_T_left
        right_inv := hh1_T_right
        continuous_toFun := H_T.continuous.comp (Continuous.prodMk continuous_const continuous_id)
        continuous_invFun := hinv_cont }
    -- Properties of `H_T` and `h1_T`: fixes `bundleBoundary`, `H_T(0, ·) = id`, `h1_T y = z'`!
    have hH_T_0 : ∀ p, H_T (0, p) = p := fun p => by
      change H_Tfun (0, p) = p
      simp only [H_Tfun]
      split_ifs with hp
      · have h0 := hH0 (φ ⟨p, hK_subU hp⟩).1
        have hmemV : H_E (0, (φ ⟨p, hK_subU hp⟩).1) ∈ V := h0.symm ▸ (φ ⟨p, hK_subU hp⟩).2
        have : (⟨H_E (0, (φ ⟨p, hK_subU hp⟩).1), hmemV⟩ : V) = φ ⟨p, hK_subU hp⟩ := Subtype.ext h0
        rw [this, φ.symm_apply_apply]
      · rfl
    have hH_T_bdy : ∀ (τ : I) (p : DiskBundle (k + 2)), p ∈ bundleBoundary (k + 2) →
        H_T (τ, p) ∈ bundleBoundary (k + 2) := by
      intro τ p hp
      have hnotO : p ∉ O_b := fun hO => by
        have hpU := hK_subU (hO_sub_K hO)
        have hlt : ‖p.1.2‖ < 1 := hU_sub hpU
        exact ne_of_lt hlt hp
      rw [show H_T (τ, p) = p from hH_Tfun_outside (τ, p) hnotO]; exact hp
    have hh1_T_y : h1_T y = z' := by
      have hyK : y ∈ K_cb := ⟨⟨y, hyU⟩, by
        show (φ ⟨y, hyU⟩).1 ∈ closedBall 0 R'
        rw [hφ0]; exact mem_closedBall_self hR'_pos.le, rfl⟩
      show H_Tfun (1, y) = z'
      simp only [H_Tfun, hyK, ↓reduceDIte, hH1]
      have hval : h1_E (φ ⟨y, hyU⟩).1 = (φ ⟨z', hz'U⟩).1 := by
        have h0 : (φ ⟨y, hyU⟩).1 = 0 := congrArg Subtype.val hφ0
        rw [h0, hh1_0]
      have hmemV : h1_E (φ ⟨y, hyU⟩).1 ∈ V := hval.symm ▸ (φ ⟨z', hz'U⟩).2
      have h1 : (⟨h1_E (φ ⟨y, hyU⟩).1, hmemV⟩ : V) = φ ⟨z', hz'U⟩ := Subtype.ext hval
      rw [h1, φ.symm_apply_apply]
    -- By homotopy invariance (`relMap_homotopy`), `(h1_T)_* (fundClass k) = fundClass k`!
    let h1_T_map : C(DiskBundle (k + 2), DiskBundle (k + 2)) := ⟨h1_T, h1_T.continuous⟩
    let h1_T_symm_map : C(DiskBundle (k + 2), DiskBundle (k + 2)) := ⟨h1_T.symm, h1_T.symm.continuous⟩
    have hh1_fix_fund :
        relMap h1_T_map (fun p hp => hH_T_bdy 1 p hp) (fundClass k) = fundClass k := by
      have hhom := congrArg (fun φ => φ (fundClass k)) (relMap_homotopy (n := k + 2) H_T hH_T_bdy)
      have h0_eq : hmtZero H_T = ContinuousMap.id _ := by ext p; exact hH_T_0 p
      have h1_eq : hmtOne H_T = h1_T_map := rfl
      have h0_rel : relMap (hmtZero H_T) (fun p hp => hH_T_bdy 0 p hp) (fundClass k) = fundClass k := by
        rw [relMap_congr h0_eq (fun p hp => hH_T_bdy 0 p hp) (fun _ hp => hp) (fundClass k), relMap_id]
      have h1_rel : relMap (hmtOne H_T) (fun p hp => hH_T_bdy 1 p hp) (fundClass k) =
          relMap h1_T_map (fun p hp => hH_T_bdy 1 p hp) (fundClass k) :=
        relMap_congr h1_eq (fun p hp => hH_T_bdy 1 p hp) (fun p hp => hH_T_bdy 1 p hp) (fundClass k)
      exact h1_rel.symm.trans (hhom.symm.trans h0_rel)
    -- And `h1_T` induces a linear isomorphism `H_d(T, T \ {y}) ≃ₗ H_d(T, T \ {z'})` commuting with `restrictLocal`!
    have hh1_ne : ∀ p ∈ ({p : DiskBundle (k + 2) | p ≠ y} : Set _),
        h1_T_map p ∈ ({p : DiskBundle (k + 2) | p ≠ z'} : Set _) :=
      fun p hp h => hp (h1_T.injective (h.trans hh1_T_y.symm))
    have hh1_symm_ne : ∀ p ∈ ({p : DiskBundle (k + 2) | p ≠ z'} : Set _),
        h1_T_symm_map p ∈ ({p : DiskBundle (k + 2) | p ≠ y} : Set _) :=
      fun p hp h => hp (by
        have := congrArg h1_T h
        change h1_T (h1_T.symm p) = h1_T y at this
        rw [h1_T.apply_symm_apply, hh1_T_y] at this; exact this)
    have hcomm : restrictLocal z' (hU_sub hz'U) (fundClass k) =
        relMap h1_T_map hh1_ne (restrictLocal y hy (fundClass k)) := by
      conv_lhs => rw [← hh1_fix_fund]
      simp only [restrictLocal]
      rw [← relMap_comp, ← relMap_comp]; rfl
    have heHomeo : Function.Bijective (relMap (n := k + 2) h1_T_map hh1_ne) := by
      let invMap := relMap (n := k + 2) h1_T_symm_map hh1_symm_ne
      refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
      · intro a; simp only [invMap]; rw [← relMap_comp]
        have hid : h1_T_symm_map.comp h1_T_map = ContinuousMap.id _ := by
          ext p; exact h1_T.symm_apply_apply p
        exact (relMap_congr hid _ (fun _ hp => hp) a).trans (relMap_id a)
      · intro b; simp only [invMap]; rw [← relMap_comp]
        have hid : h1_T_map.comp h1_T_symm_map = ContinuousMap.id _ := by
          ext p; exact h1_T.apply_symm_apply p
        exact (relMap_congr hid _ (fun _ hp => hp) b).trans (relMap_id b)
    -- Therefore `z' ∈ S ↔ y ∈ S`!
    have hz'_int : z' ∈ bundleInterior (k + 2) := hU_sub hz'U
    constructor
    · rintro ⟨_, hne⟩
      refine ⟨hy, fun h0 => hne ?_⟩
      rw [hcomm, h0, map_zero]
    · rintro ⟨_, hne⟩
      refine ⟨hz'_int, fun h0 => hne ?_⟩
      rw [hcomm] at h0
      exact heHomeo.1 (h0.trans (map_zero _).symm)
  -- `S` and `bundleInterior \ S` are BOTH open, covering the preconnected set `bundleInterior`!
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hy, hy_ne⟩
    obtain ⟨W, hW_open, hyW, hW_sub, hiff⟩ := hloc y hy
    exact ⟨W, fun z hz => (hiff z hz).mpr ⟨hy, hy_ne⟩, hW_open, hyW⟩
  have hC_open : IsOpen (bundleInterior (k + 2) \ S) := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hy, hy_not⟩
    obtain ⟨W, hW_open, hyW, hW_sub, hiff⟩ := hloc y hy
    exact ⟨W, fun z hz => ⟨hW_sub hz, fun hzS => hy_not ((hiff z hz).mp hzS)⟩, hW_open, hyW⟩
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_interior_point_restrict_ne_zero k
  have hconn := bundleInterior_isPreconnected k
  have hsub : bundleInterior (k + 2) ⊆ S ∪ (bundleInterior (k + 2) \ S) := fun p hp => by
    by_cases h : p ∈ S; exact Or.inl h; exact Or.inr ⟨hp, h⟩
  have hdisj : (bundleInterior (k + 2) ∩ (S ∩ (bundleInterior (k + 2) \ S))).Nonempty → False := by
    rintro ⟨p, -, hpS, -, hpnot⟩; exact hpnot hpS
  by_contra hnot
  have hx_notS : x ∉ S := fun ⟨_, hne⟩ => hne hnot
  have hne1 : (bundleInterior (k + 2) ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, hx₀_ne⟩
  have hne2 : (bundleInterior (k + 2) ∩ (bundleInterior (k + 2) \ S)).Nonempty := ⟨x, hx, hx, hx_notS⟩
  exact hdisj (hconn S (bundleInterior (k + 2) \ S) hS_open hC_open hsub hne1 hne2)

/-! ### Lemma B10: Parity of isolated local homeomorphisms -/

/-- **Lemma B10:** Let `d = k + 2 ≥ 2` and `G : C(DiskBundle (k + 2), E (k + 2))` map
`bundleBoundary (k + 2)` homeomorphically onto `sphere 0 1`. Suppose `G` vanishes at precisely
`m` distinct points `x : Fin m → DiskBundle (k + 2)`, with pairwise disjoint open neighborhoods
`O i ∋ x i` mapped homeomorphically onto `ball 0 ε` (`ε > 0`). Then `(m : ZMod 2) = 1` (odd)! -/
theorem parity_of_isolated_local_homeos {k m : ℕ}
    (G : C(DiskBundle (k + 2), E (k + 2)))
    (hGbdy : ∃ h : bundleBoundary (k + 2) ≃ₜ sphere (0 : E (k + 2)) 1,
      ∀ p : bundleBoundary (k + 2), (h p).1 = G p.1)
    (x : Fin m → DiskBundle (k + 2)) (_hx_inj : Function.Injective x)
    (hGzero : ∀ p : DiskBundle (k + 2), G p = 0 ↔ ∃ i : Fin m, p = x i)
    {ε : ℝ} (hε : 0 < ε) (O : Fin m → Set (DiskBundle (k + 2)))
    (hO_open : ∀ i, IsOpen (O i)) (hO_mem : ∀ i, x i ∈ O i)
    (hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hO_homeo : ∀ i, ∃ h : O i ≃ₜ ball (0 : E (k + 2)) ε, ∀ p : O i, (h p).1 = G p.1) :
    (m : ZMod 2) = 1 := by
  -- 1. Each zero `x i` is in `bundleInterior (k + 2)` (since `G` maps `bundleBoundary` to `sphere 0 1`, never `0`!)
  obtain ⟨hBdy, hhBdy⟩ := hGbdy
  have hG_bdy_ne : ∀ p ∈ bundleBoundary (k + 2), G p ∈ ({v : E (k + 2) | v ≠ 0} : Set _) := by
    intro p hp h0
    have hsp := (hBdy ⟨p, hp⟩).2
    rw [hhBdy ⟨p, hp⟩, h0, mem_sphere_zero_iff_norm, norm_zero] at hsp
    norm_num at hsp
  have hx_int : ∀ i : Fin m, x i ∈ bundleInterior (k + 2) := by
    intro i
    rw [bundleInterior_eq_compl_boundary]
    intro hbdy
    exact hG_bdy_ne (x i) hbdy ((hGzero (x i)).mpr ⟨i, rfl⟩)
  -- 2. `G_* (fundClass k) ≠ 0` in `RelHomology (k + 2) (E (k + 2)) {v ≠ 0}`!
  have hG_fund_ne : relMap G hG_bdy_ne (fundClass k) ≠ 0 := by
    intro h0
    have hconn := congrArg (connectMap (k + 1) (E (k + 2)) {v | v ≠ 0}) h0
    rw [map_zero, connectMap_natural] at hconn
    -- `G|_{∂T}` factors as `sphereIncl ∘ hBdy`, both inducing isomorphisms on `RedHomology (k + 1)`!
    let iSph : C(sphere (0 : E (k + 2)) 1, {v : E (k + 2) | v ≠ 0}) :=
      ⟨fun v => ⟨v.1, fun h => by have hv := v.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv; norm_num at hv⟩,
       Continuous.subtype_mk continuous_subtype_val _⟩
    let hBdy_map : C(bundleBoundary (k + 2), sphere (0 : E (k + 2)) 1) := ⟨hBdy, hBdy.continuous⟩
    let hBdy_symm_map : C(sphere (0 : E (k + 2)) 1, bundleBoundary (k + 2)) :=
      ⟨hBdy.symm, hBdy.symm.continuous⟩
    have hcomp : (⟨fun a : bundleBoundary (k + 2) => ⟨G a.1, hG_bdy_ne a.1 a.2⟩,
        Continuous.subtype_mk (G.continuous.comp continuous_subtype_val) _⟩ :
        C(bundleBoundary (k + 2), {v : E (k + 2) | v ≠ 0})) = iSph.comp hBdy_map := by
      ext1 a; apply Subtype.ext; exact (hhBdy a).symm
    rw [hcomp, redMap_comp] at hconn
    have h1 : redMap hBdy_map
        (connectMap (k + 1) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) (fundClass k)) = 0 :=
      (sphereInclEquiv (k + 1)).injective (by simpa [sphereInclEquiv, iSph] using hconn)
    have h2 : connectMap (k + 1) (DiskBundle (k + 2)) (bundleBoundary (k + 2)) (fundClass k) = 0 := by
      have := congrArg (redMap hBdy_symm_map) h1
      rw [map_zero, ← redMap_comp] at this
      have hid : hBdy_symm_map.comp hBdy_map = ContinuousMap.id _ := by
        ext1 p; exact hBdy.symm_apply_apply p
      rw [hid, redMap_id] at this; exact this
    exact connectMap_fundClass_ne_zero k h2
  -- 3. Obtain the unique linear isomorphism `eE : RelHomology (k + 2) (E (k + 2)) {v ≠ 0} ≃ₗ ZMod 2`!
  obtain ⟨eE⟩ := relHomology_euclid_equiv (k + 1) (0 : E (k + 2))
  have hLHS : eE (relMap G hG_bdy_ne (fundClass k)) = 1 := zmod2_unique_nonzero eE hG_fund_ne
  -- 4. Factor `G : (T, ∂T) → (T, T \ Z) → (E, E \ {0})` and apply `excisionEquiv`!
  have hG_compl_Z : ∀ p ∈ (Set.range x)ᶜ, G p ∈ ({v : E (k + 2) | v ≠ 0} : Set _) := by
    intro p hp h0
    obtain ⟨i, rfl⟩ := (hGzero p).mp h0
    exact hp ⟨i, rfl⟩
  have hbdy_compl_Z : ∀ p ∈ bundleBoundary (k + 2),
      ContinuousMap.id (DiskBundle (k + 2)) p ∈ (Set.range x)ᶜ := by
    rintro p hp ⟨i, rfl⟩; exact hG_bdy_ne (x i) hp ((hGzero (x i)).mpr ⟨i, rfl⟩)
  let μZ : RelHomology (k + 2) (DiskBundle (k + 2)) (Set.range x)ᶜ :=
    relMap (ContinuousMap.id _) hbdy_compl_Z (fundClass k)
  have hG_factor : relMap G hG_bdy_ne (fundClass k) = relMap G hG_compl_Z μZ := by
    simp only [μZ]; rw [← relMap_comp]; rfl
  let eExc := excisionEquiv (n := k + 2) x O hO_open hO_mem hO_disj
  -- Decompose `μZ = eExc c` where `c : Fin m → RelHomology (k + 2) (O i) {p | p.1 ≠ x i}`!
  set c := eExc.symm μZ
  have hμZ_eq : μZ = eExc c := (eExc.apply_symm_apply μZ).symm
  -- Compute `relMap G hG_compl_Z (eExc c) = ∑ i : Fin m, relMap (G ∘ incl O_i) (c i)`!
  have hsum_G : relMap G hG_compl_Z (eExc c) =
      ∑ i : Fin m, relMap (G.comp (inclMap (O i)))
        (fun p hp => hG_compl_Z p.1 (by
          rintro ⟨j, hj⟩
          by_cases hij : j = i
          · exact hp (hij ▸ hj.symm)
          · exact Set.disjoint_left.mp (hO_disj j i hij) (hj ▸ hO_mem j) p.2)) (c i) := by
    change relMap G hG_compl_Z (∑ i : Fin m, relMap (inclMap (O i)) _ (c i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← relMap_comp]
  -- Show each summand `eE (relMap (G ∘ incl O_i) _ (c i)) = 1`!
  have hterm : ∀ i : Fin m,
      eE (relMap (G.comp (inclMap (O i)))
        (fun p hp => hG_compl_Z p.1 (by
          rintro ⟨j, hj⟩
          by_cases hij : j = i
          · exact hp (hij ▸ hj.symm)
          · exact Set.disjoint_left.mp (hO_disj j i hij) (hj ▸ hO_mem j) p.2)) (c i)) = 1 := by
    intro i
    -- First, `c i ≠ 0` by `excision_forget_compat` and `restrictLocal_fundClass_ne_zero`!
    have hci_ne : c i ≠ 0 := by
      intro h0
      have hcompat := excision_forget_compat (n := k + 2) x O hO_open hO_mem hO_disj i c
      rw [← hμZ_eq, h0, map_zero] at hcompat
      -- LHS of `hcompat` is `restrictLocal (x i) (hx_int i) (fundClass k)`!
      have hμZ_ne : ∀ p ∈ (Set.range x)ᶜ,
          ContinuousMap.id (DiskBundle (k + 2)) p ∈ ({q : DiskBundle (k + 2) | q ≠ x i} : Set _) :=
        fun _ hp h => hp ⟨i, h.symm⟩
      have hrest_eq : relMap (ContinuousMap.id _) hμZ_ne μZ =
          restrictLocal (x i) (hx_int i) (fundClass k) := by
        simp only [μZ, restrictLocal]; rw [← relMap_comp]; rfl
      rw [hrest_eq] at hcompat
      exact restrictLocal_fundClass_ne_zero k (x i) (hx_int i) hcompat
    -- Second, `G ∘ incl O_i` factors as `incl (ball 0 ε) ∘ h_i`, both inducing linear isomorphisms!
    obtain ⟨hi, hhi⟩ := hO_homeo i
    have hhi_xi : (hi ⟨x i, hO_mem i⟩).1 = 0 := by
      rw [hhi, (hGzero (x i)).mpr ⟨i, rfl⟩]
    let eBall := excisionOneEquiv (n := k + 2) (0 : E (k + 2)) (ball (0 : E (k + 2)) ε)
      isOpen_ball (mem_ball_self hε)
    let hi_map : C(O i, ball (0 : E (k + 2)) ε) := ⟨hi, hi.continuous⟩
    let hi_symm_map : C(ball (0 : E (k + 2)) ε, O i) := ⟨hi.symm, hi.symm.continuous⟩
    have hhi_ne : ∀ p ∈ ({p : O i | p.1 ≠ x i} : Set _),
        hi_map p ∈ ({v : ball (0 : E (k + 2)) ε | v.1 ≠ 0} : Set _) := fun p hp h0 => by
      have : hi p = hi ⟨x i, hO_mem i⟩ := Subtype.ext (h0.trans hhi_xi.symm)
      exact hp (congrArg Subtype.val (hi.injective this))
    have hhi_symm_ne : ∀ v ∈ ({v : ball (0 : E (k + 2)) ε | v.1 ≠ 0} : Set _),
        hi_symm_map v ∈ ({p : O i | p.1 ≠ x i} : Set _) := fun v hv h => hv (by
      have hsub : hi.symm v = ⟨x i, hO_mem i⟩ := Subtype.ext h
      have := congrArg (fun p : O i => (hi p).1) hsub
      rw [hi.apply_symm_apply] at this; exact this.trans hhi_xi)
    have hhi_bij : Function.Bijective (relMap (n := k + 2) hi_map hhi_ne) := by
      let invHi := relMap (n := k + 2) hi_symm_map hhi_symm_ne
      refine Function.bijective_iff_has_inverse.mpr ⟨invHi, ?_, ?_⟩
      · intro a; simp only [invHi]; rw [← relMap_comp]
        have hid : hi_symm_map.comp hi_map = ContinuousMap.id _ := by
          ext1 p; exact hi.symm_apply_apply p
        exact (relMap_congr hid _ (fun _ hp => hp) a).trans (relMap_id a)
      · intro b; simp only [invHi]; rw [← relMap_comp]
        have hid : hi_map.comp hi_symm_map = ContinuousMap.id _ := by
          ext1 v; exact hi.apply_symm_apply v
        exact (relMap_congr hid _ (fun _ hp => hp) b).trans (relMap_id b)
    have hfac : relMap (G.comp (inclMap (O i)))
        (fun p hp => hG_compl_Z p.1 (by
          rintro ⟨j, hj⟩
          by_cases hij : j = i
          · exact hp (hij ▸ hj.symm)
          · exact Set.disjoint_left.mp (hO_disj j i hij) (hj ▸ hO_mem j) p.2)) (c i) =
        eBall (relMap hi_map hhi_ne (c i)) := by
      have hmap : (inclMap (ball (0 : E (k + 2)) ε)).comp hi_map = G.comp (inclMap (O i)) := by
        ext1 p; exact hhi p
      have h1 : eBall (relMap hi_map hhi_ne (c i)) =
          relMap ((inclMap (ball (0 : E (k + 2)) ε)).comp hi_map)
            (fun p hp => hhi_ne p hp) (c i) := by
        simp only [eBall, excisionOneEquiv_apply]
        exact (relMap_comp (inclMap (ball (0 : E (k + 2)) ε)) (fun v hv => hv) hi_map hhi_ne (c i)).symm
      rw [h1]
      exact relMap_congr hmap.symm _ _ (c i)
    rw [hfac]
    refine zmod2_unique_nonzero eE ?_
    intro h0
    have h1 := eBall.injective (h0.trans (map_zero eBall).symm)
    exact hci_ne (hhi_bij.1 (h1.trans (map_zero _).symm))
  -- Combine: `1 = ∑ i : Fin m, 1 = (m : ZMod 2)`!
  rw [hG_factor, hμZ_eq, hsum_G, map_sum] at hLHS
  have hsum1 : ∑ i : Fin m, (1 : ZMod 2) = (m : ZMod 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, hsum1] at hLHS
  exact hLHS

/-! ### Theorem B and Grünbaum's Conjecture in Dimension 4 (Claims C4, C5, C6) -/

/-- **Theorem B (local, Claim C4, internal implementation):** For `d ≥ 3`, a convex body `K ⊆ E d`,
any Minkowski center `p` of `K`, and any open neighborhood `U ∋ p`, there exists `q ∈ U ∩ interior K`
belonging to at least 5 distinct affine diameters of `K`. -/
theorem theoremB_local_impl (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp_mc : IsMinkowskiCenter K p)
    (U : Set (E d)) (hU_open : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U ∩ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard := by
  have hp_int : p ∈ interior K := minkowskiCenter_mem_interior hK hp_mc
  -- Translate by `-p` (`x ↦ x - p`) so the Minkowski center is at `0`!
  let K' : Set (E d) := (fun x => x - p) '' K
  have hK' : IsConvexBody K' := hK.translate p
  have h0_mc' : IsMinkowskiCenter K' 0 := by
    have h := isMinkowskiCenter_translate (K := K) (p := p) (q := p)
    simpa [K'] using h.mpr hp_mc
  -- Pick `rU > 0` with `ball p rU ⊆ U ∩ interior K`, giving `ball 0 rU ⊆ interior K'`!
  obtain ⟨rU, hrU, hball_sub⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_interior) p ⟨hpU, hp_int⟩
  have hball_int' : ball (0 : E d) rU ⊆ interior K' := by
    intro q' hq'
    have hmem : q' + p ∈ interior K := (hball_sub (by
      simpa [Metric.mem_ball, dist_eq_norm] using hq')).2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem ⊢
    obtain ⟨δ, hδ, hb⟩ := hmem
    refine ⟨δ, hδ, fun z hz => ⟨z + p, hb ?_, add_sub_cancel_right z p⟩⟩
    simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hz
  -- Suppose for contradiction every `q ∈ U ∩ interior K` has `< 5` affine diameters in `K`!
  by_contra hnot
  push Not at hnot
  have hcap : ∀ q' ∈ ball (0 : E d) rU, {S ∈ affineDiameters K' | q' ∈ S}.encard ≤ 4 := by
    intro q' hq'
    have hqp : q' + p ∈ U ∩ interior K := hball_sub (by
      simpa [Metric.mem_ball, dist_eq_norm] using hq')
    have hlt5 : {S ∈ affineDiameters K | (q' + p) ∈ S}.encard < 5 := hnot (q' + p) hqp
    have hcard_eq : {S ∈ affineDiameters K' | q' ∈ S}.encard =
        {S ∈ affineDiameters K | (q' + p) ∈ S}.encard := by
      have h := encard_affineDiameters_translate (K := K) p (q' + p)
      simpa [K'] using h
    rw [hcard_eq]
    cases h : {S ∈ affineDiameters K | (q' + p) ∈ S}.encard with
    | top => rw [h] at hlt5; exact absurd hlt5 (not_lt_of_ge le_top)
    | coe n =>
      rw [h] at hlt5
      have hn : n < 5 := by exact_mod_cast hlt5
      exact_mod_cast (show n ≤ 4 by omega)
  -- Apply Lemma B5 (`bundlePhi_zeros_and_local_homeos`) and Lemma B10 (`parity_of_isolated_local_homeos`)!
  obtain ⟨s, x, ε, O, hs_cont, hx_inj, hPhi_zero, hε_pos, hO_open, hO_mem, hO_disj, _, hO_homeo⟩ :=
    bundlePhi_zeros_and_local_homeos hd hK' h0_mc' hrU hball_int' hcap
  -- Write `d = k + 2` since `3 ≤ d`!
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hodd := parity_of_isolated_local_homeos
    ⟨bundlePhi s, bundlePhi_continuous hs_cont⟩
    ⟨bundlePhi_boundary_homeo s, fun _ => rfl⟩
    x hx_inj hPhi_zero hε_pos O hO_open hO_mem hO_disj hO_homeo
  have h40 : ((4 : ℕ) : ZMod 2) = 0 := by
    change ((2 + 2 : ℕ) : ZMod 2) = 0
    rw [Nat.cast_add]
    exact zmod2_add_self _
  rw [h40] at hodd
  exact zero_ne_one hodd

/-- **Theorem B (Claim C5, internal implementation):** For `d ≥ 3` and any convex body `K ⊆ E d`,
there exists an interior point belonging to at least 5 distinct affine diameters of `K`. -/
theorem theoremB_impl (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ q ∈ interior K, ((5 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard := by
  obtain ⟨p, hp_mc⟩ := exists_minkowskiCenter_impl K hK
  obtain ⟨q, ⟨_, hq_int⟩, h5⟩ :=
    theoremB_local_impl d hd K hK p hp_mc Set.univ isOpen_univ (Set.mem_univ p)
  exact ⟨q, hq_int, h5⟩

/-- **Grünbaum's Conjecture in Dimension 4 (Claim C6, internal implementation):** Every convex body
in `ℝ^4` has an interior point belonging to at least 5 distinct affine diameters. -/
theorem grunbaumConjecture4_impl : GrunbaumConjecture4 :=
  fun K hK => theoremB_impl 4 (by omega) K hK

end GrunbaumAffineDiametersConjecture

