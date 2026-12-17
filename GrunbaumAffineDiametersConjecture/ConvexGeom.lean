/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.Spec
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Part I Convex Geometry: Lemmas A1 and A2

* **Lemma A1 (`ConvexGeom`):** support function `supportFn`, strict separation, boundary
  supporting hyperplanes, support-function containment test, radial exit length `radialLen`,
  joint continuity of `radialLen` on `interior K × S^{d-1}`, difference body `diffBody`,
  chord length `chordLen`, characterization of affine diameters through an interior point,
  bijection with unoriented directions, and closedness of the incidence relation.
* **Lemma A2 (`MinkowskiCenter`):** existence (`exists_minkowskiCenter`) and interiority
  (`minkowskiCenter_mem_interior`) of every Minkowski center, ratio function `ratioFn` and
  odd log-ratio `logRatio`, affine diameters at maximizers, symmetric case (`r = 1`), and
  the contact lower bound `m ≥ r + 1` (hence `m ≥ 3` when `r > 1`).

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

/-! ### Basic facts about `IsConvexBody` and translation -/

theorem IsConvexBody.nonempty {K : Set (E d)} (hK : IsConvexBody K) : K.Nonempty :=
  hK.2.2.mono interior_subset

theorem IsConvexBody.isClosed {K : Set (E d)} (hK : IsConvexBody K) : IsClosed K :=
  hK.1.isClosed

theorem IsConvexBody.isBounded {K : Set (E d)} (hK : IsConvexBody K) : Bornology.IsBounded K :=
  hK.1.isBounded

theorem IsConvexBody.translate {K : Set (E d)} (hK : IsConvexBody K) (p : E d) :
    IsConvexBody ((fun x => x - p) '' K) := by
  refine ⟨hK.1.image (continuous_id.sub continuous_const), ?_, ?_⟩
  · have htr : (fun x => x - p) '' K = (-p + ·) '' K := by
      ext y; simp [sub_eq_add_neg, add_comm]
    rw [htr]
    exact hK.2.1.translate (-p)
  · obtain ⟨q, hq⟩ := hK.2.2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    refine ⟨q - p, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩)⟩
    intro z hz
    refine ⟨z + p, hball ?_, by abel_nf⟩
    simpa [dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc] using hz

theorem isAffineDiameter_translate {K : Set (E d)} {p a b : E d} :
    IsAffineDiameter ((fun x => x - p) '' K) (a - p) (b - p) ↔ IsAffineDiameter K a b := by
  constructor
  · rintro ⟨⟨a', ha', haeq⟩, ⟨b', hb', hbeq⟩, f, hlt, hbound⟩
    have ha : a' = a := by
      have := congrArg (· + p) haeq; simpa using this
    have hb : b' = b := by
      have := congrArg (· + p) hbeq; simpa using this
    subst ha; subst hb
    refine ⟨ha', hb', f, ?_, fun x hx => ?_⟩
    · simp only [map_sub] at hlt; linarith
    · have := hbound (x - p) ⟨x, hx, rfl⟩
      simp only [map_sub] at this
      constructor <;> linarith
  · rintro ⟨ha, hb, f, hlt, hbound⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, f, ?_, ?_⟩
    · simp only [map_sub]; linarith
    · rintro _ ⟨x, hx, rfl⟩
      have := hbound x hx
      simp only [map_sub]
      constructor <;> linarith

theorem encard_affineDiameters_translate {K : Set (E d)} (p q : E d) :
    {S ∈ affineDiameters ((fun x => x - p) '' K) | (q - p) ∈ S}.encard =
      {S ∈ affineDiameters K | q ∈ S}.encard := by
  let e : Set (E d) ≃ Set (E d) :=
    { toFun := fun S => (fun x => x - p) '' S
      invFun := fun S => (fun x => x + p) '' S
      left_inv := fun S => by
        ext x; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
          have : y = x := by rw [← hxy]; abel
          exact this ▸ hy
        · intro hx; exact ⟨x - p, ⟨x, hx, rfl⟩, by abel⟩
      right_inv := fun S => by
        ext x; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
          have : y = x := by rw [← hxy]; abel
          exact this ▸ hy
        · intro hx; exact ⟨x + p, ⟨x, hx, rfl⟩, by abel⟩ }
  have hmem : ∀ S, S ∈ {S ∈ affineDiameters K | q ∈ S} ↔
      e S ∈ {S ∈ affineDiameters ((fun x => x - p) '' K) | (q - p) ∈ S} := by
    intro S
    constructor
    · rintro ⟨⟨a, b, hab, rfl⟩, hqS⟩
      refine ⟨⟨a - p, b - p, isAffineDiameter_translate.mpr hab, ?_⟩, ⟨q, hqS, rfl⟩⟩
      ext z
      simp only [e, Equiv.coe_fn_mk, mem_image, segment_eq_image']
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp [smul_sub]; abel⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨a + t • (b - a), ⟨t, ht, rfl⟩, by simp [smul_sub]; abel⟩
    · rintro ⟨⟨a', b', hab', hSeq⟩, hqS⟩
      have hS : S = e.symm (e S) := (e.symm_apply_apply S).symm
      rw [hSeq] at hS
      have ha' := hab'.1; have hb' := hab'.2.1
      rcases ha' with ⟨a, ha, rfl⟩
      rcases hb' with ⟨b, hb, rfl⟩
      have hab : IsAffineDiameter K a b := isAffineDiameter_translate.mp hab'
      have hS' : S = segment ℝ a b := by
        rw [hS]; ext z
        simp only [e, Equiv.coe_fn_symm_mk, mem_image, segment_eq_image']
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t, ht, by simp [smul_sub]; abel⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(a - p) + t • ((b - p) - (a - p)), ⟨t, ht, rfl⟩, by simp [smul_sub]; abel⟩
      refine ⟨⟨a, b, hab, hS'⟩, ?_⟩
      rcases hqS with ⟨q', hq', hqq'⟩
      have : q' = q := by
        have := congrArg (· + p) hqq'; simpa using this
      exact this ▸ hq'
  have himg : e '' {S ∈ affineDiameters K | q ∈ S} =
      {S ∈ affineDiameters ((fun x => x - p) '' K) | (q - p) ∈ S} := by
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩; exact (hmem S).mp hS
    · intro hT; exact ⟨e.symm T, (hmem (e.symm T)).mpr (by simpa using hT), e.apply_symm_apply T⟩
  rw [← himg, e.injective.encard_image]

/-! ### Lemma A1: Support function, separation, boundary supports -/

/-- Support function `h_K(n) = sup_{x ∈ K} ⟨n, x⟩`. -/
noncomputable def supportFn (K : Set (E d)) (n : E d) : ℝ :=
  sSup ((fun x => ⟪n, x⟫) '' K)

theorem exists_mem_supportFn {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty) (n : E d) :
    ∃ x ∈ K, ⟪n, x⟫ = supportFn K n ∧ ∀ y ∈ K, ⟪n, y⟫ ≤ ⟪n, x⟫ := by
  have hcont : ContinuousOn (fun x => ⟪n, x⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne hcont
  have hge : IsGreatest ((fun x => ⟪n, x⟫) '' K) ⟪n, x⟫ := by
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨y, hyK, rfl⟩
    exact hmax hyK
  exact ⟨x, hxK, hge.csSup_eq.symm, fun y hy => hmax hy⟩

theorem inner_le_supportFn {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    {n x : E d} (hx : x ∈ K) : ⟪n, x⟫ ≤ supportFn K n := by
  obtain ⟨x₀, _, heq, hmax⟩ := exists_mem_supportFn hK hne n
  rw [← heq]
  exact hmax x hx

theorem supportFn_le_iff {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    {n : E d} {c : ℝ} : supportFn K n ≤ c ↔ ∀ x ∈ K, ⟪n, x⟫ ≤ c := by
  constructor
  · intro h x hx; exact (inner_le_supportFn hK hne hx).trans h
  · intro h
    obtain ⟨x₀, hx₀, heq, _⟩ := exists_mem_supportFn hK hne n
    rw [← heq]
    exact h x₀ hx₀

theorem supportFn_lipschitz {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n₁ n₂ : E d, |supportFn K n₁ - supportFn K n₂| ≤ M * ‖n₁ - n₂‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set M := max R 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMx : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => by
    have := mem_closedBall_zero_iff.mp (hR hx)
    exact this.trans (le_max_left _ _)
  refine ⟨M, hM0, fun n₁ n₂ => ?_⟩
  rw [abs_le]
  have h12 : ∀ a b : E d, supportFn K a - supportFn K b ≤ M * ‖a - b‖ := by
    intro a b
    obtain ⟨x, hx, heq, _⟩ := exists_mem_supportFn hK hne a
    have hb := inner_le_supportFn hK hne (n := b) hx
    have hdiff : ⟪a, x⟫ - ⟪b, x⟫ = ⟪a - b, x⟫ := (inner_sub_left a b x).symm
    have hcs : ⟪a - b, x⟫ ≤ ‖a - b‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hmul : ‖a - b‖ * ‖x‖ ≤ M * ‖a - b‖ := by
      rw [mul_comm (‖a - b‖)]; exact mul_le_mul_of_nonneg_right (hMx x hx) (norm_nonneg (a - b))
    linarith
  have hrev : ‖n₂ - n₁‖ = ‖n₁ - n₂‖ := norm_sub_rev n₂ n₁
  have h21 := h12 n₂ n₁
  rw [hrev] at h21
  exact ⟨by linarith, h12 n₁ n₂⟩

theorem supportFn_continuous {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (supportFn K) := by
  obtain ⟨M, hM0, hlip⟩ := supportFn_lipschitz hK hne
  rw [Metric.continuous_iff]
  intro n ε hε
  refine ⟨ε / (M + 1), by positivity, fun n' hn' => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hn'
  calc |supportFn K n' - supportFn K n|
      ≤ M * ‖n' - n‖ := hlip n' n
    _ ≤ (M + 1) * ‖n' - n‖ := by nlinarith [norm_nonneg (n' - n)]
    _ < (M + 1) * (ε / (M + 1)) := by
        exact mul_lt_mul_of_pos_left hn' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem supportFn_smul {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (n : E d) : supportFn K (c • n) = c * supportFn K n := by
  apply le_antisymm
  · rw [supportFn_le_iff hK hne]
    intro x hx
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hK hne hx) hc
  · obtain ⟨x, hx, heq, _⟩ := exists_mem_supportFn hK hne n
    rw [← heq]
    have := inner_le_supportFn hK hne (n := c • n) hx
    rw [inner_smul_left] at this
    simpa using this

theorem supportFn_translate {K : Set (E d)} (hK : IsCompact K) (hne : K.Nonempty)
    (p n : E d) : supportFn ((fun x => x - p) '' K) n = supportFn K n - ⟪n, p⟫ := by
  have hK' : IsCompact ((fun x => x - p) '' K) :=
    hK.image (continuous_id.sub continuous_const)
  have hne' : ((fun x => x - p) '' K).Nonempty := hne.image _
  apply le_antisymm
  · rw [supportFn_le_iff hK' hne']
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_sub_right]
    linarith [inner_le_supportFn hK hne (n := n) hx]
  · obtain ⟨x, hx, heq, _⟩ := exists_mem_supportFn hK hne n
    have := inner_le_supportFn hK' hne' (n := n) ⟨x, hx, rfl⟩
    rw [inner_sub_right, heq] at this
    exact this

/-- Strict separation of a point outside a compact convex nonempty set `K` via nearest point. -/
theorem exists_unit_strict_sep {K : Set (E d)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {y : E d} (hy : y ∉ K) :
    ∃ n : E d, ‖n‖ = 1 ∧ supportFn K n < ⟪n, y⟫ := by
  obtain ⟨x, hxK, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_const.sub continuous_id).norm.continuousOn
  have hne_yx : y - x ≠ 0 := sub_ne_zero.mpr (fun h => hy (h ▸ hxK))
  have hle_dist : ∀ w ∈ K, ‖y - x‖ ≤ ‖y - w‖ := fun w hw => hmin hw
  have hsep : ∀ v ∈ K, ⟪y - x, v - x⟫ ≤ 0 := by
    intro v hvK
    by_contra hpos
    push Not at hpos
    set t := min (1 : ℝ) (⟪y - x, v - x⟫ / (‖v - x‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ⟪y - x, v - x⟫ / (‖v - x‖ ^ 2 + 1) := min_le_right _ _
    have hwK : (1 - t) • x + t • v ∈ K := hconv hxK hvK (by linarith) ht_pos.le (by ring)
    have hdiff : y - ((1 - t) • x + t • v) = (y - x) - t • (v - x) := by
      simp [sub_smul, smul_sub]; abel
    have hsq : ‖y - x‖ ^ 2 ≤ ‖(y - x) - t • (v - x)‖ ^ 2 := by
      rw [← hdiff]
      exact sq_le_sq' (by linarith [norm_nonneg (y - x), norm_nonneg (y - ((1 - t) • x + t • v))])
        (hle_dist _ hwK)
    have hsq_rhs : ‖(y - x) - t • (v - x)‖ ^ 2 =
        ‖y - x‖ ^ 2 - 2 * ⟪y - x, t • (v - x)⟫ + ‖t • (v - x)‖ ^ 2 :=
      norm_sub_sq_real (y - x) (t • (v - x))
    rw [hsq_rhs, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right] at hsq
    have hmul : t * (‖v - x‖ ^ 2 + 1) ≤ ⟪y - x, v - x⟫ :=
      (le_div_iff₀ (by positivity)).mp ht_le_div
    have hbad : t * (t * ‖v - x‖ ^ 2 - 2 * ⟪y - x, v - x⟫) < 0 := by
      apply mul_neg_of_pos_of_neg ht_pos
      nlinarith
    nlinarith
  set n := ‖y - x‖⁻¹ • (y - x)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_yx)]
  refine ⟨n, hn_norm, ?_⟩
  have hle_sup : supportFn K n ≤ ⟪n, x⟫ := by
    rw [supportFn_le_iff hK hne]
    intro v hvK
    have hv := hsep v hvK
    have : ⟪y - x, v⟫ ≤ ⟪y - x, x⟫ := by
      rw [inner_sub_right] at hv; linarith
    simp only [n, inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (norm_nonneg _))
  have hlt_xy : ⟪n, x⟫ < ⟪n, y⟫ := by
    have : ⟪n, y - x⟫ = ‖y - x‖ := by
      simp only [n, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hne_yx]
    rw [inner_sub_right] at this
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne_yx
    linarith
  exact lt_of_le_of_lt hle_sup hlt_xy

/-- Containment of compact convex nonempty bodies is equivalent to support-function inequality
on the unit sphere. -/
theorem subset_iff_supportFn_le {C₁ C₂ : Set (E d)}
    (hC₁ : IsCompact C₁) (hne₁ : C₁.Nonempty)
    (hC₂ : IsCompact C₂) (hconv₂ : Convex ℝ C₂) (hne₂ : C₂.Nonempty) :
    C₁ ⊆ C₂ ↔ ∀ n : E d, ‖n‖ = 1 → supportFn C₁ n ≤ supportFn C₂ n := by
  constructor
  · intro hsub n _
    rw [supportFn_le_iff hC₁ hne₁]
    intro x hx
    exact inner_le_supportFn hC₂ hne₂ (hsub hx)
  · intro hle x hx
    by_contra hx2
    obtain ⟨n, hn, hsep⟩ := exists_unit_strict_sep hC₂ hconv₂ hne₂ hx2
    have h1 := inner_le_supportFn hC₁ hne₁ (n := n) hx
    have h2 := hle n hn
    linarith

/-- Every boundary point of a compact convex nonempty set has a unit supporting normal. -/
theorem exists_unit_support_of_mem_frontier {K : Set (E d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) {z : E d} (hz : z ∈ frontier K) :
    ∃ n : E d, ‖n‖ = 1 ∧ ⟪n, z⟫ = supportFn K n := by
  have hzK : z ∈ K := by
    rw [hK.isClosed.frontier_eq] at hz; exact hz.1
  have hz_not_int : z ∉ interior K := by
    rw [hK.isClosed.frontier_eq] at hz; exact hz.2
  have hex : ∀ k : ℕ, ∃ y : E d, y ∈ ball z (1 / ((k : ℝ) + 1)) ∧ y ∉ K := by
    intro k
    by_contra hall
    push Not at hall
    exact hz_not_int (mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / ((k : ℝ) + 1), by positivity, hall⟩))
  choose y hy_ball hy_notK using hex
  have hsep_seq : ∀ k : ℕ, ∃ n : E d, ‖n‖ = 1 ∧ supportFn K n < ⟪n, y k⟫ :=
    fun k => exists_unit_strict_sep hK hconv hne (hy_notK k)
  choose n hn_norm hn_lt using hsep_seq
  have hn_mem : ∀ k, n k ∈ sphere (0 : E d) 1 := fun k => by simp [hn_norm k]
  obtain ⟨n₀, hn₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E d) 1).tendsto_subseq hn_mem
  have hn₀_norm : ‖n₀‖ = 1 := by simpa using hn₀_mem
  have hy_lim : Tendsto (fun k => y (φ k)) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have hφk : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have h1 : dist (y (φ k)) z < 1 / ((φ k : ℝ) + 1) := hy_ball (φ k)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφk 1)
    linarith
  have hsup_lim : Tendsto (fun k => supportFn K (n (φ k))) atTop (𝓝 (supportFn K n₀)) :=
    (supportFn_continuous hK hne).continuousAt.tendsto.comp hφ_lim
  have hinn_lim : Tendsto (fun k => ⟪n (φ k), y (φ k)⟫) atTop (𝓝 ⟪n₀, z⟫) :=
    hφ_lim.inner hy_lim
  have hle : supportFn K n₀ ≤ ⟪n₀, z⟫ :=
    le_of_tendsto_of_tendsto hsup_lim hinn_lim (Eventually.of_forall fun k => (hn_lt (φ k)).le)
  exact ⟨n₀, hn₀_norm, le_antisymm (inner_le_supportFn hK hne hzK) hle⟩

/-- If `q ∈ interior K` and `‖n‖ = 1`, then `⟪n, q⟫ < supportFn K n`. -/
theorem inner_lt_supportFn_of_mem_interior {K : Set (E d)} (hK : IsConvexBody K)
    {q n : E d} (hq : q ∈ interior K) (hn : ‖n‖ = 1) : ⟪n, q⟫ < supportFn K n := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  obtain ⟨ε, hε, hball⟩ := hq
  have hmem : q + (ε / 2) • n ∈ K := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      hn, mul_one]
    linarith
  have hle := inner_le_supportFn hK.1 hK.nonempty (n := n) hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hle
  linarith

/-! ### Radial exit length `radialLen` and joint continuity -/

/-- Radial exit length from `q` in direction `u`: `sup {t ≥ 0 | q + t • u ∈ K}`. -/
noncomputable def radialLen (K : Set (E d)) (q u : E d) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ q + t • u ∈ K}

theorem radialLen_bddAbove {K : Set (E d)} (hK : IsCompact K) (q : E d)
    {u : E d} (hu : ‖u‖ = 1) : BddAbove {t : ℝ | 0 ≤ t ∧ q + t • u ∈ K} := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall q
  refine ⟨max R 0, ?_⟩
  rintro t ⟨ht0, htK⟩
  have h1 : ‖(q + t • u) - q‖ ≤ R := by
    simpa [dist_eq_norm] using mem_closedBall.mp (hR htK)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hu, mul_one] at h1
  exact h1.trans (le_max_left _ _)

theorem radialLen_pos {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) : 0 < radialLen K q u := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  obtain ⟨ε, hε, hball⟩ := hq
  have hmem : ε / 2 ∈ {t : ℝ | 0 ≤ t ∧ q + t • u ∈ K} := by
    refine ⟨by positivity, hball ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      hu, mul_one]
    linarith
  exact lt_of_lt_of_le (by positivity) (le_csSup (radialLen_bddAbove hK.1 q hu) hmem)

theorem radialLen_mem {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) :
    q + radialLen K q u • u ∈ K := by
  set S := {t : ℝ | 0 ≤ t ∧ q + t • u ∈ K}
  have hne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hq⟩
  have hbdd : BddAbove S := radialLen_bddAbove hK.1 q hu
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hmem : sSup S ∈ S := hclosed.csSup_mem hne hbdd
  exact hmem.2

theorem le_radialLen_of_mem {K : Set (E d)} (hK : IsCompact K)
    {q u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (htK : q + t • u ∈ K) :
    t ≤ radialLen K q u :=
  le_csSup (radialLen_bddAbove hK q hu) ⟨ht0, htK⟩

theorem notMem_of_gt_radialLen {K : Set (E d)} (hK : IsCompact K)
    {q u : E d} (hu : ‖u‖ = 1) {t : ℝ} (ht : radialLen K q u < t) :
    q + t • u ∉ K := by
  intro hmem
  have ht0 : 0 ≤ t := by
    by_contra hlt; push Not at hlt
    have h0 : 0 ≤ radialLen K q u := by
      by_cases hqK : q ∈ K
      · exact le_radialLen_of_mem hK hu le_rfl (by simpa using hqK)
      · exact Real.sSup_nonneg (fun _ hx => hx.1)
    linarith
  exact not_le_of_gt ht (le_radialLen_of_mem hK hu ht0 hmem)

theorem radialLen_mem_frontier {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) :
    q + radialLen K q u • u ∈ frontier K := by
  rw [hK.isClosed.frontier_eq]
  refine ⟨radialLen_mem hK hq hu, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  have hmem : q + (radialLen K q u + ε / 2) • u ∈ K := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    have : q + (radialLen K q u + ε / 2) • u - (q + radialLen K q u • u) = (ε / 2) • u := by
      rw [add_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    linarith
  exact notMem_of_gt_radialLen hK.1 hu (by linarith) hmem

/-- Every point on the ray strictly before the exit point lies in `interior K`. -/
theorem ray_mem_interior_of_lt_radialLen {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < radialLen K q u) :
    q + s • u ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  set r := radialLen K q u
  have hr : 0 < r := lt_of_le_of_lt hs0 hs
  set θ := s / r
  have hθ0 : 0 ≤ θ := div_nonneg hs0 hr.le
  have hθ1 : θ < 1 := (div_lt_one hr).mpr hs
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨(1 - θ) * ε, mul_pos h1θ hε, fun z hz => ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  set w := q + (1 - θ)⁻¹ • (z - (q + s • u))
  have hwK : w ∈ K := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h1θ.le)]
    calc (1 - θ)⁻¹ * ‖z - (q + s • u)‖
        < (1 - θ)⁻¹ * ((1 - θ) * ε) := mul_lt_mul_of_pos_left hz (inv_pos.mpr h1θ)
      _ = ε := by field_simp [h1θ.ne']
  have hrK : q + r • u ∈ K := radialLen_mem hK hq hu
  have hcomb : (1 - θ) • w + θ • (q + r • u) = z := by
    have hθr : θ * r = s := div_mul_cancel₀ s hr.ne'
    calc (1 - θ) • (q + (1 - θ)⁻¹ • (z - (q + s • u))) + θ • (q + r • u)
        = (1 - θ) • q + ((1 - θ) * (1 - θ)⁻¹) • (z - (q + s • u)) + (θ • q + (θ * r) • u) := by
            simp only [smul_add, smul_smul]
      _ = ((1 - θ) + θ) • q + (1 : ℝ) • (z - (q + s • u)) + s • u := by
            rw [mul_inv_cancel₀ h1θ.ne', hθr, add_smul]; abel
      _ = z := by simp only [sub_add_cancel, one_smul]; abel
  rw [← hcomb]
  exact hK.2.1 hwK hrK h1θ.le hθ0 (by ring)

/-- Joint continuity of `radialLen K` on `interior K × sphere 0 1`. -/
theorem radialLen_continuousOn {K : Set (E d)} (hK : IsConvexBody K) :
    ContinuousOn (fun p : E d × E d => radialLen K p.1 p.2) (interior K ×ˢ sphere (0 : E d) 1) := by
  intro ⟨q, u⟩ ⟨hq, hu⟩
  have hu1 : ‖u‖ = 1 := by simpa using hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Lower semicontinuity via interiority of `q + s • u`
  set s := max 0 (radialLen K q u - ε / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs_lt : s < radialLen K q u :=
    max_lt (radialLen_pos hK hq hu1) (by linarith)
  have hqs_int : q + s • u ∈ interior K :=
    ray_mem_interior_of_lt_radialLen hK hq hu1 hs0 hs_lt
  have hcont_s : Continuous (fun p : E d × E d => p.1 + s • p.2) :=
    continuous_fst.add (continuous_snd.const_smul s)
  have hopen_lo : IsOpen {p : E d × E d | p.1 + s • p.2 ∈ interior K} :=
    isOpen_interior.preimage hcont_s
  obtain ⟨δ₁, hδ₁, hball_lo⟩ := Metric.isOpen_iff.mp hopen_lo (q, u) hqs_int
  -- Upper semicontinuity via closedness of `K` and convexity
  set t := radialLen K q u + ε / 2
  have ht_gt : radialLen K q u < t := by simp only [t]; linarith
  have hqt_notK : q + t • u ∉ K := notMem_of_gt_radialLen hK.1 hu1 ht_gt
  have hcont_t : Continuous (fun p : E d × E d => p.1 + t • p.2) :=
    continuous_fst.add (continuous_snd.const_smul t)
  have hopen_hi : IsOpen {p : E d × E d | p.1 + t • p.2 ∈ Kᶜ} :=
    hK.isClosed.isOpen_compl.preimage hcont_t
  obtain ⟨δ₂, hδ₂, hball_hi⟩ := Metric.isOpen_iff.mp hopen_hi (q, u) hqt_notK
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨q', u'⟩ ⟨hq', hu'⟩ hdist
  have hu'1 : ‖u'‖ = 1 := by simpa using hu'
  have h1 : (q', u') ∈ ball (q, u) δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : (q', u') ∈ ball (q, u) δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hlo : radialLen K q u - ε / 2 ≤ radialLen K q' u' := by
    have hmem : q' + s • u' ∈ K := interior_subset (hball_lo h1)
    exact (le_max_right _ _).trans (le_radialLen_of_mem hK.1 hu'1 hs0 hmem)
  have hhi : radialLen K q' u' ≤ t := by
    by_contra hgt
    push Not at hgt
    have hnot : q' + t • u' ∉ K := hball_hi h2
    have hq'K : q' ∈ K := interior_subset hq'
    have hfar : q' + radialLen K q' u' • u' ∈ K := radialLen_mem hK hq' hu'1
    have ht0 : 0 ≤ t := by simp only [t]; linarith [radialLen_pos hK hq hu1]
    have hr' : 0 < radialLen K q' u' := lt_of_le_of_lt ht0 hgt
    set θ := t / radialLen K q' u'
    have hθ0 : 0 ≤ θ := div_nonneg ht0 hr'.le
    have hθ1 : θ ≤ 1 := (div_le_one hr').mpr hgt.le
    have hcomb : (1 - θ) • q' + θ • (q' + radialLen K q' u' • u') = q' + t • u' := by
      have hθr : θ * radialLen K q' u' = t := div_mul_cancel₀ t hr'.ne'
      calc (1 - θ) • q' + θ • (q' + radialLen K q' u' • u')
          = ((1 - θ) + θ) • q' + (θ * radialLen K q' u') • u' := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = q' + t • u' := by rw [hθr]; simp
    exact hnot (hcomb ▸ hK.2.1 hq'K hfar (by linarith) hθ0 (by ring))
  change dist (radialLen K q' u') (radialLen K q u) < ε
  rw [Real.dist_eq, abs_lt]
  simp only [t] at hhi
  constructor <;> linarith

theorem radialLen_translate {K : Set (E d)} (p q u : E d) :
    radialLen ((fun x => x - p) '' K) (q - p) u = radialLen K q u := by
  unfold radialLen
  congr 1; ext t
  constructor
  · rintro ⟨ht0, ⟨x, hx, hxeq⟩⟩
    refine ⟨ht0, ?_⟩
    have : q + t • u = x := by
      have := congrArg (· + p) hxeq
      simpa [sub_add_cancel, add_assoc] using this.symm
    exact this ▸ hx
  · rintro ⟨ht0, hx⟩
    exact ⟨ht0, ⟨q + t • u, hx, by abel_nf⟩⟩

/-! ### Difference body `K - K`, `chordLen`, and affine diameter characterization -/

/-- Difference body `K - K = {x - w | x ∈ K, w ∈ K}`. -/
def diffBody (K : Set (E d)) : Set (E d) :=
  {z | ∃ x ∈ K, ∃ w ∈ K, z = x - w}

theorem isConvexBody_diffBody {K : Set (E d)} (hK : IsConvexBody K) :
    IsConvexBody (diffBody K) ∧ (0 : E d) ∈ interior (diffBody K) := by
  have himg : diffBody K = (fun p : E d × E d => p.1 - p.2) '' (K ×ˢ K) := by
    ext z
    simp only [diffBody, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨x, hx, w, hw, rfl⟩; exact ⟨x, w, ⟨hx, hw⟩, rfl⟩
    · rintro ⟨x, w, ⟨hx, hw⟩, rfl⟩; exact ⟨x, hx, w, hw, rfl⟩
  have hcomp : IsCompact (diffBody K) := by
    rw [himg]
    exact (hK.1.prod hK.1).image (continuous_fst.sub continuous_snd)
  have hconv : Convex ℝ (diffBody K) := by
    rintro _ ⟨x₁, hx₁, w₁, hw₁, rfl⟩ _ ⟨x₂, hx₂, w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hK.2.1 hx₁ hx₂ ha hb hab,
      a • w₁ + b • w₂, hK.2.1 hw₁ hw₂ ha hb hab, ?_⟩
    simp only [smul_sub]; abel
  have h0int : (0 : E d) ∈ interior (diffBody K) := by
    obtain ⟨q, hq⟩ := hK.2.2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε, hε, fun z hz => ?_⟩
    have hqz : q + z ∈ K := by
      apply hball
      simpa [mem_ball, dist_eq_norm] using hz
    exact ⟨q + z, hqz, q, hball (mem_ball_self hε), by abel⟩
  exact ⟨⟨hcomp, hconv, ⟨0, h0int⟩⟩, h0int⟩

theorem neg_mem_diffBody {K : Set (E d)} {z : E d} (hz : z ∈ diffBody K) :
    -z ∈ diffBody K := by
  rcases hz with ⟨x, hx, w, hw, rfl⟩
  exact ⟨w, hw, x, hx, by abel⟩

theorem supportFn_diffBody {K : Set (E d)} (hK : IsConvexBody K) (n : E d) :
    supportFn (diffBody K) n = supportFn K n + supportFn K (-n) := by
  have hD := (isConvexBody_diffBody hK).1
  apply le_antisymm
  · rw [supportFn_le_iff hD.1 hD.nonempty]
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have h1 := inner_le_supportFn hK.1 hK.nonempty (n := n) hx
    have h2 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hw
    rw [inner_sub_right]
    rw [inner_neg_left] at h2
    linarith
  · obtain ⟨x, hx, hxe, _⟩ := exists_mem_supportFn hK.1 hK.nonempty n
    obtain ⟨w, hw, hwe, _⟩ := exists_mem_supportFn hK.1 hK.nonempty (-n)
    have hle := inner_le_supportFn hD.1 hD.nonempty (n := n) ⟨x, hx, w, hw, rfl⟩
    rw [inner_sub_right] at hle
    rw [inner_neg_left] at hwe
    linarith

/-- Length `L(u)` of the longest chord of `K` in direction `u` (radial length of `K - K`). -/
noncomputable def chordLen (K : Set (E d)) (u : E d) : ℝ :=
  radialLen (diffBody K) 0 u

theorem chordLen_pos {K : Set (E d)} (hK : IsConvexBody K) {u : E d} (hu : ‖u‖ = 1) :
    0 < chordLen K u :=
  radialLen_pos (isConvexBody_diffBody hK).1 (isConvexBody_diffBody hK).2 hu

theorem chordLen_neg {K : Set (E d)} (u : E d) : chordLen K (-u) = chordLen K u := by
  unfold chordLen radialLen
  congr 1; ext t
  constructor
  · rintro ⟨ht0, hmem⟩
    refine ⟨ht0, ?_⟩
    have h := neg_mem_diffBody hmem
    simpa [smul_neg] using h
  · rintro ⟨ht0, hmem⟩
    refine ⟨ht0, ?_⟩
    have h := neg_mem_diffBody hmem
    simpa [smul_neg] using h

theorem chordLen_mem_diffBody {K : Set (E d)} (hK : IsConvexBody K) {u : E d} (hu : ‖u‖ = 1) :
    chordLen K u • u ∈ diffBody K := by
  have h := radialLen_mem (isConvexBody_diffBody hK).1 (isConvexBody_diffBody hK).2 hu
  rwa [zero_add] at h

theorem chordLen_continuousOn {K : Set (E d)} (hK : IsConvexBody K) :
    ContinuousOn (chordLen K) (sphere (0 : E d) 1) := by
  have hD := isConvexBody_diffBody hK
  have hcont : ContinuousOn (fun p : E d × E d => radialLen (diffBody K) p.1 p.2)
      (interior (diffBody K) ×ˢ sphere (0 : E d) 1) := radialLen_continuousOn hD.1
  have hpair : ContinuousOn (fun u : E d => ((0 : E d), u)) (sphere (0 : E d) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hfun : chordLen K = (fun p : E d × E d => radialLen (diffBody K) p.1 p.2) ∘
      (fun u : E d => ((0 : E d), u)) := rfl
  rw [hfun]
  exact hcont.comp hpair (fun u hu => ⟨hD.2, hu⟩)

theorem chordLen_translate {K : Set (E d)} (p u : E d) :
    chordLen ((fun x => x - p) '' K) u = chordLen K u := by
  unfold chordLen
  have hD : diffBody ((fun x => x - p) '' K) = diffBody K := by
    ext z; simp only [diffBody, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨x, hx, w, hw, by show (x - p) - (w - p) = x - w; abel⟩
    · rintro ⟨x, hx, w, hw, rfl⟩
      exact ⟨x - p, ⟨x, hx, rfl⟩, w - p, ⟨w, hw, rfl⟩, by show x - w = (x - p) - (w - p); abel⟩
  rw [hD]

theorem inner_le_chordLen_le {K : Set (E d)} (hK : IsConvexBody K)
    {x w u : E d} (hx : x ∈ K) (hw : w ∈ K) (hu : ‖u‖ = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hdiff : x - w = c • u) : c ≤ chordLen K u := by
  have hD := (isConvexBody_diffBody hK).1
  apply le_radialLen_of_mem hD.1 hu hc0
  rw [zero_add, ← hdiff]
  exact ⟨x, hx, w, hw, rfl⟩

/-- Lemma A1 characterization: a chord `[x, w]` with `x - w = c • u` (`‖u‖ = 1`, `c > 0`) is
an affine diameter iff `c = chordLen K u`. -/
theorem isAffineDiameter_iff_chordLen {K : Set (E d)} (hK : IsConvexBody K)
    {x w u : E d} (hx : x ∈ K) (hw : w ∈ K) (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdiff : x - w = c • u) :
    IsAffineDiameter K x w ↔ c = chordLen K u := by
  have hD := isConvexBody_diffBody hK
  constructor
  · rintro ⟨-, -, f, hlt, hbound⟩
    -- Riesz representation: `f = innerSL ℝ m`
    set m : E d := (InnerProductSpace.toDual ℝ (E d)).symm f
    have hf : ∀ v, f v = ⟪m, v⟫ := fun v => by
      simp [m]
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [hf, hf, h0, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl _ hlt
    set n := ‖m‖⁻¹ • m
    have hn : ‖n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm_ne)]
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    have hnx : ⟪n, x⟫ = supportFn K n := by
      apply le_antisymm (inner_le_supportFn hK.1 hK.nonempty hx)
      rw [supportFn_le_iff hK.1 hK.nonempty]
      intro v hv
      have hfv := (hbound v hv).2
      rw [hf, hf] at hfv
      simp only [n, inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left hfv (inv_nonneg.mpr hm_pos.le)
    have hnw : ⟪-n, w⟫ = supportFn K (-n) := by
      apply le_antisymm (inner_le_supportFn hK.1 hK.nonempty hw)
      rw [supportFn_le_iff hK.1 hK.nonempty]
      intro v hv
      have hfv := (hbound v hv).1
      rw [hf, hf] at hfv
      simp only [n, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      linarith [mul_le_mul_of_nonneg_left hfv (inv_nonneg.mpr hm_pos.le)]
    have hnu_pos : 0 < ⟪n, u⟫ := by
      have h1 : ⟪n, x - w⟫ = c * ⟪n, u⟫ := by rw [hdiff, inner_smul_right]
      have h2 : 0 < ⟪n, x - w⟫ := by
        rw [inner_sub_right]
        have : ⟪m, w⟫ < ⟪m, x⟫ := by rwa [← hf, ← hf]
        simp only [n, inner_smul_left, RCLike.conj_to_real]
        have := mul_lt_mul_of_pos_left this (inv_pos.mpr hm_pos)
        linarith
      nlinarith
    have hL_le : chordLen K u ≤ c := by
      have hmem := chordLen_mem_diffBody hK hu
      have hle := inner_le_supportFn hD.1.1 hD.1.nonempty (n := n) hmem
      rw [inner_smul_right, supportFn_diffBody hK, ← hnx, ← hnw, inner_neg_left] at hle
      have : ⟪n, x⟫ - ⟪n, w⟫ = c * ⟪n, u⟫ := by rw [← inner_sub_right, hdiff, inner_smul_right]
      nlinarith
    exact le_antisymm (inner_le_chordLen_le hK hx hw hu hc.le hdiff) hL_le
  · intro hcL
    have hfront : c • u ∈ frontier (diffBody K) := by
      rw [hcL]
      have h := radialLen_mem_frontier hD.1 hD.2 hu
      rwa [zero_add] at h
    obtain ⟨n, hn, hnsup⟩ := exists_unit_support_of_mem_frontier hD.1.1 hD.1.2.1 hD.1.nonempty hfront
    have hpos : 0 < supportFn (diffBody K) n := by
      have := inner_lt_supportFn_of_mem_interior hD.1 hD.2 hn
      simpa using this
    rw [← hdiff, inner_sub_right, supportFn_diffBody hK] at hnsup
    have hx_le := inner_le_supportFn hK.1 hK.nonempty (n := n) hx
    have hw_le := inner_le_supportFn hK.1 hK.nonempty (n := -n) hw
    rw [inner_neg_left] at hw_le
    have hnx : ⟪n, x⟫ = supportFn K n := by linarith
    have hnw : ⟪n, w⟫ = -supportFn K (-n) := by linarith
    refine ⟨hx, hw, innerSL ℝ n, ?_, fun v hv => ?_⟩
    · simp only [innerSL_apply_apply]
      rw [supportFn_diffBody hK] at hpos
      linarith
    · simp only [innerSL_apply_apply]
      have hv1 := inner_le_supportFn hK.1 hK.nonempty (n := n) hv
      have hv2 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hv
      rw [inner_neg_left] at hv2
      exact ⟨by linarith, by linarith⟩

/-- A unit direction `u` gives an affine diameter through `q ∈ interior K`. -/
def IsDiamDir (K : Set (E d)) (q u : E d) : Prop :=
  ‖u‖ = 1 ∧ radialLen K q u + radialLen K q (-u) = chordLen K u

/-- The chord of `K` through `q` in direction `u`. -/
noncomputable def diamSeg (K : Set (E d)) (q u : E d) : Set (E d) :=
  segment ℝ (q + radialLen K q u • u) (q + radialLen K q (-u) • (-u))

theorem isDiamDir_neg {K : Set (E d)} {q u : E d} :
    IsDiamDir K q (-u) ↔ IsDiamDir K q u := by
  simp only [IsDiamDir, norm_neg, neg_neg, chordLen_neg, add_comm]

theorem diamSeg_neg (K : Set (E d)) (q u : E d) :
    diamSeg K q (-u) = diamSeg K q u := by
  simp only [diamSeg, neg_neg, segment_symm]

theorem radialLen_add_neg_le_chordLen {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) :
    radialLen K q u + radialLen K q (-u) ≤ chordLen K u := by
  have hu' : ‖-u‖ = 1 := by simpa using hu
  have hx := radialLen_mem hK hq hu
  have hw := radialLen_mem hK hq hu'
  have hdiff : (q + radialLen K q u • u) - (q + radialLen K q (-u) • (-u)) =
      (radialLen K q u + radialLen K q (-u)) • u := by
    rw [smul_neg, add_smul]; abel
  exact inner_le_chordLen_le hK hx hw hu
    (add_nonneg (radialLen_pos hK hq hu).le (radialLen_pos hK hq hu').le) hdiff

theorem diamSeg_mem_affineDiameters_through {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hdir : IsDiamDir K q u) :
    diamSeg K q u ∈ {S ∈ affineDiameters K | q ∈ S} := by
  obtain ⟨hu, hsum⟩ := hdir
  have hu' : ‖-u‖ = 1 := by simpa using hu
  have r1 := radialLen_pos hK hq hu
  have r2 := radialLen_pos hK hq hu'
  set a := q + radialLen K q u • u
  set b := q + radialLen K q (-u) • (-u)
  have hdiff : a - b = (radialLen K q u + radialLen K q (-u)) • u := by
    simp only [a, b, smul_neg, add_smul]; abel
  have had : IsAffineDiameter K a b :=
    (isAffineDiameter_iff_chordLen hK (radialLen_mem hK hq hu) (radialLen_mem hK hq hu')
      hu (add_pos r1 r2) hdiff).mpr hsum
  refine ⟨⟨a, b, had, rfl⟩, ?_⟩
  set s := radialLen K q u + radialLen K q (-u)
  have hs : 0 < s := add_pos r1 r2
  refine ⟨radialLen K q (-u) / s, radialLen K q u / s,
    div_nonneg r2.le hs.le, div_nonneg r1.le hs.le, ?_, ?_⟩
  · field_simp [hs.ne']; ring
  · simp only [smul_add, smul_neg, smul_smul]
    have hcoeff : radialLen K q (-u) / s + radialLen K q u / s = 1 := by
      field_simp [hs.ne']; ring
    have hzero : (radialLen K q (-u) / s * radialLen K q u) • u +
        -((radialLen K q u / s * radialLen K q (-u)) • u) = 0 := by
      have : radialLen K q (-u) / s * radialLen K q u =
          radialLen K q u / s * radialLen K q (-u) := by ring
      rw [this, add_neg_cancel]
    calc (radialLen K q (-u) / s) • q + (radialLen K q (-u) / s * radialLen K q u) • u +
          ((radialLen K q u / s) • q + -((radialLen K q u / s * radialLen K q (-u)) • u))
        = (radialLen K q (-u) / s + radialLen K q u / s) • q +
          ((radialLen K q (-u) / s * radialLen K q u) • u +
            -((radialLen K q u / s * radialLen K q (-u)) • u)) := by
            rw [add_smul]; abel
      _ = q := by rw [hcoeff, hzero, one_smul, add_zero]

/-- Two unit directions give the same chord through `q ∈ interior K` iff they are equal or
antipodal. -/
theorem diamSeg_eq_iff {K : Set (E d)} (hK : IsConvexBody K)
    {q u₁ u₂ : E d} (hq : q ∈ interior K) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    diamSeg K q u₁ = diamSeg K q u₂ ↔ u₁ = u₂ ∨ u₁ = -u₂ := by
  constructor
  · intro heq
    have hmem : q + radialLen K q u₁ • u₁ ∈ diamSeg K q u₂ := by
      rw [← heq]; exact left_mem_segment _ _ _
    rcases hmem with ⟨α, β, -, -, hαβ, hcomb⟩
    set c := α * radialLen K q u₂ - β * radialLen K q (-u₂)
    have hlin : radialLen K q u₁ • u₁ = c • u₂ := by
      have h1 : α • (q + radialLen K q u₂ • u₂) + β • (q + radialLen K q (-u₂) • (-u₂)) =
          q + c • u₂ := by
        simp only [smul_add, smul_neg, smul_smul, c, sub_smul]
        calc α • q + (α * radialLen K q u₂) • u₂ + (β • q + -((β * radialLen K q (-u₂)) • u₂))
            = (α + β) • q + ((α * radialLen K q u₂) • u₂ - (β * radialLen K q (-u₂)) • u₂) := by
                rw [add_smul, sub_eq_add_neg]; abel
          _ = q + ((α * radialLen K q u₂) • u₂ - (β * radialLen K q (-u₂)) • u₂) := by
                rw [hαβ, one_smul]
      rw [h1] at hcomb
      exact add_left_cancel hcomb.symm
    have hnorm := congrArg norm hlin
    rw [norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
      Real.norm_of_nonneg (radialLen_pos hK hq hu₁).le, Real.norm_eq_abs] at hnorm
    have hr1_pos : 0 < radialLen K q u₁ := radialLen_pos hK hq hu₁
    rcases abs_cases c with ⟨hc_abs, _⟩ | ⟨hc_abs, _⟩
    · left
      have hc : c = radialLen K q u₁ := by linarith
      rw [hc] at hlin
      exact smul_right_injective (E d) hr1_pos.ne' hlin
    · right
      have hc : c = -radialLen K q u₁ := by linarith
      rw [hc, neg_smul, ← smul_neg] at hlin
      exact smul_right_injective (E d) hr1_pos.ne' hlin
  · rintro (rfl | rfl)
    · rfl
    · exact diamSeg_neg K q u₂

/-- Every affine diameter through `q ∈ interior K` is `diamSeg K q u` for some `IsDiamDir K q u`. -/
theorem exists_isDiamDir_of_mem_affineDiameters {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) {S : Set (E d)}
    (hS : S ∈ {S ∈ affineDiameters K | q ∈ S}) :
    ∃ u : E d, IsDiamDir K q u ∧ S = diamSeg K q u := by
  rcases hS with ⟨⟨a, b, hab, rfl⟩, hqS⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    obtain ⟨-, -, f, hlt, -⟩ := hab
    exact lt_irrefl _ hlt)
  set L := ‖a - b‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hne
  set u := L⁻¹ • (a - b)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL_pos.ne']
  have hu' : ‖-u‖ = 1 := by simpa using hu
  have hab_diff : a - b = L • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hL_pos.ne']
  have hL_eq : L = chordLen K u :=
    (isAffineDiameter_iff_chordLen hK hab.1 hab.2.1 hu hL_pos hab_diff).mp hab
  rcases hqS with ⟨α, β, hα, hβ, hαβ, hq_eq⟩
  have ha_eq : a = q + (β * L) • u := by
    have : a - q = β • (a - b) := by
      calc a - q = (α + β) • a - (α • a + β • b) := by rw [hαβ, one_smul, hq_eq]
        _ = β • (a - b) := by rw [add_smul, smul_sub]; abel
    have h2 : a = q + β • (a - b) := eq_add_of_sub_eq' this
    rw [h2, hab_diff, smul_smul]
  have hb_eq : b = q + (α * L) • (-u) := by
    have : b - q = α • (b - a) := by
      calc b - q = (α + β) • b - (α • a + β • b) := by rw [hαβ, one_smul, hq_eq]
        _ = α • (b - a) := by rw [add_smul, smul_sub]; abel
    have h2 : b = q + α • (b - a) := eq_add_of_sub_eq' this
    have hba : b - a = L • (-u) := by rw [smul_neg, ← hab_diff]; abel
    rw [h2, hba, smul_smul]
  have hβL : β * L ≤ radialLen K q u :=
    le_radialLen_of_mem hK.1 hu (mul_nonneg hβ hL_pos.le) (ha_eq ▸ hab.1)
  have hαL : α * L ≤ radialLen K q (-u) :=
    le_radialLen_of_mem hK.1 hu' (mul_nonneg hα hL_pos.le) (hb_eq ▸ hab.2.1)
  have hsum_le : radialLen K q u + radialLen K q (-u) ≤ chordLen K u :=
    radialLen_add_neg_le_chordLen hK hq hu
  have hsum_eq : β * L + α * L = L := by nlinarith
  have h1 : radialLen K q u = β * L := by linarith
  have h2 : radialLen K q (-u) = α * L := by linarith
  refine ⟨u, ⟨hu, by linarith⟩, ?_⟩
  simp only [diamSeg, h1, h2, ← ha_eq, ← hb_eq]

/-- Helper to lower-bound `{S ∈ affineDiameters K | q ∈ S}.encard` from a finite set of
pairwise non-antipodal affine diameter directions. -/
theorem encard_ge_of_diamDirs {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) (F : Finset (E d))
    (hF_dir : ∀ u ∈ F, IsDiamDir K q u)
    (hF_no_anti : ∀ u ∈ F, ∀ v ∈ F, u ≠ -v) :
    (F.card : ℕ∞) ≤ {S ∈ affineDiameters K | q ∈ S}.encard := by
  have hinj : Set.InjOn (diamSeg K q) (F : Set (E d)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (hF_dir u₁ hu₁).1
    have h2 := (hF_dir u₂ hu₂).1
    rcases (diamSeg_eq_iff hK hq h1 h2).mp heq with h | h
    · exact h
    · exact absurd h (hF_no_anti u₁ hu₁ u₂ hu₂)
  have hsub : diamSeg K q '' (F : Set (E d)) ⊆ {S ∈ affineDiameters K | q ∈ S} := by
    rintro _ ⟨u, hu, rfl⟩
    exact diamSeg_mem_affineDiameters_through hK hq (hF_dir u hu)
  calc (F.card : ℕ∞) = (F : Set (E d)).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
    _ = (diamSeg K q '' (F : Set (E d))).encard := (hinj.encard_image).symm
    _ ≤ {S ∈ affineDiameters K | q ∈ S}.encard := Set.encard_le_encard hsub

/-- If infinitely many pairwise non-antipodal unit directions give affine diameters through `q`,
then the count is `⊤`. -/
theorem encard_eq_top_of_infinite_diamDirs {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) {D : Set (E d)}
    (hD_inf : D.Infinite) (hD_dir : ∀ u ∈ D, IsDiamDir K q u)
    (hD_no_anti : ∀ u ∈ D, ∀ v ∈ D, u ≠ -v) :
    {S ∈ affineDiameters K | q ∈ S}.encard = ⊤ := by
  have hinj : Set.InjOn (diamSeg K q) D := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases (diamSeg_eq_iff hK hq (hD_dir u₁ hu₁).1 (hD_dir u₂ hu₂).1).mp heq with h | h
    · exact h
    · exact absurd h (hD_no_anti u₁ hu₁ u₂ hu₂)
  have himg_inf : (diamSeg K q '' D).Infinite := hD_inf.image hinj
  have hsub : diamSeg K q '' D ⊆ {S ∈ affineDiameters K | q ∈ S} := by
    rintro _ ⟨u, hu, rfl⟩
    exact diamSeg_mem_affineDiameters_through hK hq (hD_dir u hu)
  exact (himg_inf.mono hsub).encard_eq

/-! ### Lemma A2: Minkowski centers and contact count -/

/-- Convenience rewriting of `IsMinkowskiRatio`. -/
theorem isMinkowskiRatio_iff_contraction {K : Set (E d)} {p : E d} {r : ℝ} :
    IsMinkowskiRatio K p r ↔ p ∈ K ∧ 1 ≤ r ∧ ∀ x ∈ K, p - r⁻¹ • (x - p) ∈ K := by
  constructor
  · rintro ⟨hp, hr, h⟩
    refine ⟨hp, hr, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    have hr0 : r ≠ 0 := by linarith
    have hy_eq : y = p - r⁻¹ • (x - p) := by
      have h1 : (-r)⁻¹ • (x - p) = y - p := by
        rw [hxy, inv_smul_smul₀ (neg_ne_zero.mpr hr0)]
      rw [inv_neg, neg_smul] at h1
      have h2 := congrArg (· + p) h1
      simp only [sub_add_cancel] at h2
      rw [← h2]; abel
    exact hy_eq ▸ hy
  · rintro ⟨hp, hr, h⟩
    refine ⟨hp, hr, fun x hx => ⟨p - r⁻¹ • (x - p), h x hx, ?_⟩⟩
    have hr0 : r ≠ 0 := by linarith
    simp [smul_smul, mul_inv_cancel₀ hr0]

theorem isMinkowskiRatio_translate {K : Set (E d)} {p q : E d} {r : ℝ} :
    IsMinkowskiRatio ((fun x => x - p) '' K) (q - p) r ↔ IsMinkowskiRatio K q r := by
  constructor
  · rintro ⟨⟨q', hq', hqeq⟩, hr, h⟩
    have hq : q' = q := by
      have := congrArg (· + p) hqeq; simpa using this
    subst hq
    refine ⟨hq', hr, fun x hx => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := h (x - p) ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    have h1 : (x - p) - (q' - p) = x - q' := by abel
    have h2 : (y - p) - (q' - p) = y - q' := by abel
    rwa [h1, h2] at hxy
  · rintro ⟨hq, hr, h⟩
    refine ⟨⟨q, hq, rfl⟩, hr, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    refine ⟨y - p, ⟨y, hy, rfl⟩, ?_⟩
    have h1 : (x - p) - (q - p) = x - q := by abel
    have h2 : (y - p) - (q - p) = y - q := by abel
    rw [h1, h2]; exact hxy

theorem isMinkowskiCenter_translate {K : Set (E d)} {p q : E d} :
    IsMinkowskiCenter ((fun x => x - p) '' K) (q - p) ↔ IsMinkowskiCenter K q := by
  constructor
  · rintro ⟨r, hr, hmin⟩
    refine ⟨r, isMinkowskiRatio_translate.mp hr, fun q' s hs => ?_⟩
    exact hmin (q' - p) s (isMinkowskiRatio_translate.mpr hs)
  · rintro ⟨r, hr, hmin⟩
    refine ⟨r, isMinkowskiRatio_translate.mpr hr, fun q' s hs => ?_⟩
    have hq' := hs.1
    rcases hq' with ⟨q₀, hq₀, rfl⟩
    exact hmin q₀ s (isMinkowskiRatio_translate.mp hs)

/-- **Existence of a Minkowski center** (Lemma A2, part 1, internal implementation). -/
theorem exists_minkowskiCenter_impl {d : ℕ} (K : Set (E d)) (hK : IsConvexBody K) :
    ∃ p : E d, IsMinkowskiCenter K p := by
  -- Build one feasible `(q₀, r₀)` from a concentric ball inside `K` and a ball containing `K`.
  obtain ⟨q₀, hq₀⟩ := hK.2.2
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq₀
  obtain ⟨a, ha, hball_in⟩ := hq₀
  obtain ⟨b, hb_sub⟩ := hK.1.isBounded.subset_closedBall q₀
  set b' := max b a
  have hb'_pos : 0 < b' := lt_of_lt_of_le ha (le_max_right _ _)
  set r₀ := 2 * b' / a
  have hr₀_ge1 : 1 ≤ r₀ := by
    rw [one_le_div ha]
    linarith [le_max_right b a]
  have hfeas : IsMinkowskiRatio K q₀ r₀ := by
    rw [isMinkowskiRatio_iff_contraction]
    refine ⟨hball_in (mem_ball_self ha), hr₀_ge1, fun x hx => ?_⟩
    apply hball_in
    rw [mem_ball, dist_eq_norm]
    have h1 : q₀ - r₀⁻¹ • (x - q₀) - q₀ = -(r₀⁻¹ • (x - q₀)) := by abel
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hx_dist : ‖x - q₀‖ ≤ b' := by
      have := mem_closedBall.mp (hb_sub hx)
      rw [dist_eq_norm] at this
      exact this.trans (le_max_left _ _)
    calc r₀⁻¹ * ‖x - q₀‖ ≤ r₀⁻¹ * b' := mul_le_mul_of_nonneg_left hx_dist (inv_nonneg.mpr (by linarith))
      _ = a / 2 := by simp only [r₀]; field_simp [ha.ne', hb'_pos.ne']
      _ < a := by linarith
  set S : Set ℝ := {r : ℝ | ∃ q : E d, IsMinkowskiRatio K q r}
  have hS_ne : S.Nonempty := ⟨r₀, q₀, hfeas⟩
  have hS_bdd : BddBelow S := ⟨1, fun r ⟨_, hr⟩ => hr.2.1⟩
  set rstar := sInf S
  have hrstar_ge1 : 1 ≤ rstar := le_csInf hS_ne (fun r ⟨_, hr⟩ => hr.2.1)
  have hseq : ∀ k : ℕ, ∃ qr : E d × ℝ, IsMinkowskiRatio K qr.1 qr.2 ∧
      qr.2 < rstar + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨r, ⟨q, hqr⟩, hr_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right rstar (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨(q, r), hqr, hr_lt⟩
  choose qr hqr_rat hqr_lt using hseq
  have hq_mem : ∀ k, (qr k).1 ∈ K := fun k => (hqr_rat k).1
  obtain ⟨p, hpK, φ, hφ_mono, hφ_lim⟩ := hK.1.tendsto_subseq hq_mem
  have hr_lim : Tendsto (fun k => (qr (φ k)).2) atTop (𝓝 rstar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k : ℕ => rstar + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 rstar) by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.add h1)
      (fun k => csInf_le hS_bdd ⟨(qr (φ k)).1, hqr_rat (φ k)⟩)
      (fun k => (hqr_lt (φ k)).le)
  have hp_rat : IsMinkowskiRatio K p rstar := by
    rw [isMinkowskiRatio_iff_contraction]
    refine ⟨hpK, hrstar_ge1, fun x hx => ?_⟩
    have hmem_k : ∀ k, (qr (φ k)).1 - ((qr (φ k)).2)⁻¹ • (x - (qr (φ k)).1) ∈ K :=
      fun k => (isMinkowskiRatio_iff_contraction.mp (hqr_rat (φ k))).2.2 x hx
    have hlim_k : Tendsto (fun k => (qr (φ k)).1 - ((qr (φ k)).2)⁻¹ • (x - (qr (φ k)).1))
        atTop (𝓝 (p - rstar⁻¹ • (x - p))) := by
      refine hφ_lim.sub ?_
      refine (hr_lim.inv₀ (by linarith)).smul (tendsto_const_nhds.sub hφ_lim)
    exact hK.isClosed.mem_of_tendsto hlim_k (Eventually.of_forall hmem_k)
  exact ⟨p, rstar, hp_rat, fun q s hs => csInf_le hS_bdd ⟨q, hs⟩⟩

/-- Every Minkowski center of a convex body lies in `interior K` (Lemma A2, part 2). -/
theorem minkowskiCenter_mem_interior {K : Set (E d)} (hK : IsConvexBody K)
    {p : E d} (hp : IsMinkowskiCenter K p) : p ∈ interior K := by
  obtain ⟨r, hrat, _⟩ := hp
  by_contra hp_not_int
  have hp_front : p ∈ frontier K := by
    rw [hK.isClosed.frontier_eq]; exact ⟨hrat.1, hp_not_int⟩
  obtain ⟨n, hn, hnsup⟩ := exists_unit_support_of_mem_frontier hK.1 hK.2.1 hK.nonempty hp_front
  obtain ⟨q, hq⟩ := hK.2.2
  have hlt : ⟪n, q⟫ < ⟪n, p⟫ := by
    rw [hnsup]; exact inner_lt_supportFn_of_mem_interior hK hq hn
  obtain ⟨y, hyK, hqy⟩ := hrat.2.2 q (interior_subset hq)
  have hiny : ⟪n, y⟫ ≤ ⟪n, p⟫ := by
    rw [hnsup]; exact inner_le_supportFn hK.1 hK.nonempty hyK
  have h1 : ⟪n, q - p⟫ = -r * ⟪n, y - p⟫ := by
    rw [hqy, inner_smul_right]
  rw [inner_sub_right, inner_sub_right] at h1
  have hr1 : 1 ≤ r := hrat.2.1
  nlinarith

/-- Radial asymmetry ratio `R_q(u) = ρ_q(u) / ρ_q(-u)`. -/
noncomputable def ratioFn (K : Set (E d)) (q u : E d) : ℝ :=
  radialLen K q u / radialLen K q (-u)

/-- Odd log-ratio `f_q(u) = log(R_q(u))`. -/
noncomputable def logRatio (K : Set (E d)) (q u : E d) : ℝ :=
  Real.log (ratioFn K q u)

theorem ratioFn_pos {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) : 0 < ratioFn K q u :=
  div_pos (radialLen_pos hK hq hu) (radialLen_pos hK hq (by simpa using hu))

theorem ratioFn_neg (K : Set (E d)) (q u : E d) :
    ratioFn K q (-u) = (ratioFn K q u)⁻¹ := by
  simp [ratioFn, inv_div]

theorem logRatio_neg {K : Set (E d)} (_hK : IsConvexBody K)
    {q u : E d} (_hq : q ∈ interior K) (_hu : ‖u‖ = 1) :
    logRatio K q (-u) = -logRatio K q u := by
  simp [logRatio, ratioFn_neg, Real.log_inv]

theorem logRatio_continuousOn {K : Set (E d)} (hK : IsConvexBody K) :
    ContinuousOn (fun p : E d × E d => logRatio K p.1 p.2) (interior K ×ˢ sphere (0 : E d) 1) := by
  have h1 := radialLen_continuousOn hK
  have hneg : ContinuousOn (fun p : E d × E d => (p.1, -p.2)) (interior K ×ˢ sphere (0 : E d) 1) :=
    (continuous_fst.prodMk continuous_snd.neg).continuousOn
  have h2 := h1.comp hneg (fun ⟨q, u⟩ ⟨hq, hu⟩ => ⟨hq, by
      rw [mem_sphere_zero_iff_norm] at hu ⊢; rw [norm_neg]; exact hu⟩)
  have hrat := h1.div h2 (fun ⟨q, u⟩ ⟨hq, hu⟩ =>
      (radialLen_pos hK hq (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp hu)).ne')
  have hlog := ContinuousOn.log hrat (fun ⟨q, u⟩ ⟨hq, hu⟩ =>
    (ratioFn_pos hK hq (mem_sphere_zero_iff_norm.mp hu)).ne')
  have hfun : (fun p : E d × E d => logRatio K p.1 p.2) =
      fun p => Real.log (radialLen K p.1 p.2 /
        ((fun q : E d × E d => radialLen K q.1 q.2) ∘ (fun q : E d × E d => (q.1, -q.2))) p) := rfl
  rw [hfun]
  exact hlog

theorem logRatio_translate {K : Set (E d)} (p q u : E d) :
    logRatio ((fun x => x - p) '' K) (q - p) u = logRatio K q u := by
  simp [logRatio, ratioFn, radialLen_translate]

/-- Ray characterization of `IsMinkowskiRatio` at an interior point. -/
theorem isMinkowskiRatio_iff_ratioFn_le {K : Set (E d)} (hK : IsConvexBody K)
    {p : E d} (hp : p ∈ interior K) {r : ℝ} (hr : 1 ≤ r) :
    IsMinkowskiRatio K p r ↔ ∀ u : E d, ‖u‖ = 1 → ratioFn K p u ≤ r := by
  rw [isMinkowskiRatio_iff_contraction]
  constructor
  · rintro ⟨-, -, hcont⟩ u hu
    have hu' : ‖-u‖ = 1 := by simpa using hu
    have hmem := hcont (p + radialLen K p u • u) (radialLen_mem hK hp hu)
    have hrew : p - r⁻¹ • (p + radialLen K p u • u - p) =
        p + (r⁻¹ * radialLen K p u) • (-u) := by
      simp [smul_smul, smul_neg, sub_eq_add_neg]
    rw [hrew] at hmem
    have hle := le_radialLen_of_mem hK.1 hu'
      (mul_nonneg (inv_nonneg.mpr (by linarith)) (radialLen_pos hK hp hu).le) hmem
    have hr2 := radialLen_pos hK hp hu'
    rw [ratioFn, div_le_iff₀ hr2]
    have hr0 : 0 < r := by linarith
    calc radialLen K p u = r * (r⁻¹ * radialLen K p u) := by field_simp [hr0.ne']
      _ ≤ r * radialLen K p (-u) := mul_le_mul_of_nonneg_left hle hr0.le
  · intro hle
    refine ⟨interior_subset hp, hr, fun x hx => ?_⟩
    by_cases hxp : x = p
    · subst hxp; simpa using interior_subset hp
    · set L := ‖x - p‖
      have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
      set u := L⁻¹ • (x - p)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
      have hu' : ‖-u‖ = 1 := by simpa using hu
      have hx_eq : x = p + L • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hL.ne']
      have hL_le : L ≤ radialLen K p u :=
        le_radialLen_of_mem hK.1 hu hL.le (hx_eq ▸ hx)
      have hru := hle u hu
      have hr2 := radialLen_pos hK hp hu'
      rw [ratioFn, div_le_iff₀ hr2] at hru
      have hr0 : 0 < r := by linarith
      have ht_le : r⁻¹ * L ≤ radialLen K p (-u) := by
        have : L ≤ r * radialLen K p (-u) := by linarith
        calc r⁻¹ * L ≤ r⁻¹ * (r * radialLen K p (-u)) :=
              mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hr0.le)
          _ = radialLen K p (-u) := by field_simp [hr0.ne']
      have hrew : p - r⁻¹ • (x - p) = p + (r⁻¹ * L) • (-u) := by
        rw [hx_eq, add_sub_cancel_left, smul_smul, smul_neg, sub_eq_add_neg]
      rw [hrew]
      -- Convex combination of `p` and `p + radialLen K p (-u) • (-u)`
      set θ := (r⁻¹ * L) / radialLen K p (-u)
      have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg (inv_nonneg.mpr hr0.le) hL.le) hr2.le
      have hθ1 : θ ≤ 1 := (div_le_one hr2).mpr ht_le
      have hcomb : (1 - θ) • p + θ • (p + radialLen K p (-u) • (-u)) =
          p + (r⁻¹ * L) • (-u) := by
        have hθr : θ * radialLen K p (-u) = r⁻¹ * L := div_mul_cancel₀ _ hr2.ne'
        calc (1 - θ) • p + θ • (p + radialLen K p (-u) • (-u))
            = ((1 - θ) + θ) • p + (θ * radialLen K p (-u)) • (-u) := by
                simp only [smul_add, smul_smul, add_smul]; abel
          _ = p + (r⁻¹ * L) • (-u) := by rw [hθr]; simp
      rw [← hcomb]
      exact hK.2.1 (interior_subset hp) (radialLen_mem hK hp hu') (by linarith) hθ0 (by ring)

/-- Support-function characterization of `IsMinkowskiRatio` at `0 ∈ interior K`. -/
theorem isMinkowskiRatio_zero_iff_supportFn {K : Set (E d)} (hK : IsConvexBody K)
    (h0 : (0 : E d) ∈ interior K) {r : ℝ} (hr : 1 ≤ r) :
    IsMinkowskiRatio K 0 r ↔ ∀ n : E d, ‖n‖ = 1 → supportFn K n ≤ r * supportFn K (-n) := by
  have hr0 : 0 < r := by linarith
  set C₂ : Set (E d) := (fun x => (-r) • x) '' K
  have hC₂_comp : IsCompact C₂ :=
    hK.1.image (continuous_id.const_smul (-r))
  have hC₂_conv : Convex ℝ C₂ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.2.1 hx hy ha hb hab, ?_⟩
    dsimp only; rw [smul_add, smul_comm (-r) a x, smul_comm (-r) b y]
  have hC₂_ne : C₂.Nonempty := hK.nonempty.image _
  have hsup_C₂ : ∀ n : E d, supportFn C₂ n = r * supportFn K (-n) := by
    intro n
    apply le_antisymm
    · rw [supportFn_le_iff hC₂_comp hC₂_ne]
      rintro _ ⟨y, hy, rfl⟩
      have h1 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hy
      rw [inner_smul_right]
      rw [inner_neg_left] at h1
      nlinarith
    · obtain ⟨y, hy, hye, _⟩ := exists_mem_supportFn hK.1 hK.nonempty (-n)
      have h1 := inner_le_supportFn hC₂_comp hC₂_ne (n := n) ⟨y, hy, rfl⟩
      rw [inner_smul_right] at h1
      rw [inner_neg_left] at hye
      nlinarith
  have hsub_iff : IsMinkowskiRatio K 0 r ↔ K ⊆ C₂ := by
    constructor
    · rintro ⟨-, -, h⟩ x hx
      obtain ⟨y, hy, hxy⟩ := h x hx
      refine ⟨y, hy, ?_⟩
      simpa using hxy.symm
    · intro hsub
      refine ⟨interior_subset h0, hr, fun x hx => ?_⟩
      rcases hsub hx with ⟨y, hy, hxy⟩
      exact ⟨y, hy, by simpa using hxy.symm⟩
  rw [hsub_iff, subset_iff_supportFn_le hK.1 hK.nonempty hC₂_comp hC₂_conv hC₂_ne]
  simp only [hsup_C₂]

/-- Every direction attaining the Minkowski ratio `r` at a center gives an affine diameter. -/
theorem isDiamDir_of_ratioFn_eq {K : Set (E d)} (hK : IsConvexBody K)
    {p : E d} (hp : p ∈ interior K) {r : ℝ} (hrat : IsMinkowskiRatio K p r)
    {u : E d} (hu : ‖u‖ = 1) (heq : ratioFn K p u = r) : IsDiamDir K p u := by
  have hu' : ‖-u‖ = 1 := by simpa using hu
  have hr1 : 1 ≤ r := hrat.2.1
  have hr0 : 0 < r := by linarith
  have rpos1 := radialLen_pos hK hp hu
  have rpos2 := radialLen_pos hK hp hu'
  have hreq : radialLen K p u = r * radialLen K p (-u) := by
    rw [ratioFn, div_eq_iff rpos2.ne'] at heq; linarith
  set x := p + radialLen K p u • u
  set y := p + radialLen K p (-u) • (-u)
  have hxK : x ∈ K := radialLen_mem hK hp hu
  have hyK : y ∈ K := radialLen_mem hK hp hu'
  have hy_front : y ∈ frontier K := radialLen_mem_frontier hK hp hu'
  obtain ⟨n, hn, hnsup⟩ := exists_unit_support_of_mem_frontier hK.1 hK.2.1 hK.nonempty hy_front
  have hxy_rel : x - p = (-r) • (y - p) := by
    simp only [x, y, add_sub_cancel_left, hreq, smul_neg, smul_smul]
    rw [neg_mul, neg_smul, neg_neg]
  have hmin_x : ∀ v ∈ K, ⟪n, x⟫ ≤ ⟪n, v⟫ := by
    intro v hv
    have hwK : p - r⁻¹ • (v - p) ∈ K :=
      (isMinkowskiRatio_iff_contraction.mp hrat).2.2 v hv
    have hle : ⟪n, p - r⁻¹ • (v - p)⟫ ≤ ⟪n, y⟫ := by
      rw [hnsup]; exact inner_le_supportFn hK.1 hK.nonempty hwK
    have hnx : ⟪n, x - p⟫ = -r * ⟪n, y - p⟫ := by rw [hxy_rel, inner_smul_right]
    rw [inner_sub_right, inner_smul_right, inner_sub_right] at hle
    rw [inner_sub_right, inner_sub_right] at hnx
    have h1 : -r⁻¹ * (⟪n, v⟫ - ⟪n, p⟫) ≤ ⟪n, y⟫ - ⟪n, p⟫ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h3 : r * (-r⁻¹ * (⟪n, v⟫ - ⟪n, p⟫)) = -(⟪n, v⟫ - ⟪n, p⟫) := by
      field_simp [hr0.ne']
    rw [h3] at h2
    linarith
  have hlt : ⟪n, x⟫ < ⟪n, y⟫ := by
    have hp_lt : ⟪n, p⟫ < ⟪n, y⟫ := by
      rw [hnsup]; exact inner_lt_supportFn_of_mem_interior hK hp hn
    have hnx : ⟪n, x - p⟫ = -r * ⟪n, y - p⟫ := by rw [hxy_rel, inner_smul_right]
    rw [inner_sub_right, inner_sub_right] at hnx
    nlinarith
  have had : IsAffineDiameter K y x := by
    refine ⟨hyK, hxK, innerSL ℝ n, by simpa using hlt, fun v hv => ?_⟩
    simp only [innerSL_apply_apply]
    exact ⟨hmin_x v hv, by rw [hnsup]; exact inner_le_supportFn hK.1 hK.nonempty hv⟩
  have had' : IsAffineDiameter K x y := by
    obtain ⟨hy, hx, f, hlt', hbd⟩ := had
    refine ⟨hx, hy, -f, by simpa using hlt', fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hbd v hv
    exact ⟨by simpa using h2, by simpa using h1⟩
  have hdiff : x - y = (radialLen K p u + radialLen K p (-u)) • u := by
    simp only [x, y, smul_neg, add_smul]; abel
  have hL := (isAffineDiameter_iff_chordLen hK hxK hyK hu (add_pos rpos1 rpos2) hdiff).mp had'
  exact ⟨hu, hL⟩

/-- In dimension `d ≥ 2`, the unit sphere contains infinitely many pairwise non-antipodal
unit vectors. -/
theorem exists_infinite_nonantipodal_sphere {d : ℕ} (hd : 2 ≤ d) :
    ∃ D : Set (E d), D.Infinite ∧ (∀ u ∈ D, ‖u‖ = 1) ∧ (∀ u ∈ D, ∀ v ∈ D, u ≠ -v) := by
  let e₀ : E d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : E d := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by
    simp only [e₀, e₁, EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp at h
    simp [hne]
  let f : ℝ → E d := fun θ => Real.cos θ • e₀ + Real.sin θ • e₁
  have hfnorm : ∀ θ, ‖f θ‖ = 1 := fun θ => by
    have hsq : ‖f θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
        inner_smul_left, inner_smul_right, horth]
      simp only [RCLike.conj_to_real, mul_zero, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (f θ)]
  have hcoord0 : ∀ θ, (f θ) ⟨0, by omega⟩ = Real.cos θ := fun θ => by
    simp [f, e₀, e₁]
  have hcoord1 : ∀ θ, (f θ) ⟨1, by omega⟩ = Real.sin θ := fun θ => by
    have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    simp [f, e₀, e₁, hne]
  let I := Set.Ioo (0 : ℝ) (Real.pi / 2)
  have hI_inf : I.Infinite := Set.Ioo_infinite (by positivity)
  have hinj : Set.InjOn f I := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have := congrArg (fun v : E d => v ⟨0, by omega⟩) heq
      rwa [hcoord0, hcoord0] at this
    exact Real.injOn_cos ⟨h₁.1.le, by linarith [h₁.2, Real.pi_pos]⟩
      ⟨h₂.1.le, by linarith [h₂.2, Real.pi_pos]⟩ hcos
  refine ⟨f '' I, hI_inf.image hinj, ?_, ?_⟩
  · rintro _ ⟨θ, _, rfl⟩; exact hfnorm θ
  · rintro _ ⟨θ₁, h₁, rfl⟩ _ ⟨θ₂, h₂, rfl⟩ heq
    have hsin : Real.sin θ₁ = -Real.sin θ₂ := by
      have := congrArg (fun v : E d => v ⟨1, by omega⟩) heq
      simpa [hcoord1] using this
    have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1 (by linarith [h₁.2, Real.pi_pos])
    have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h₂.1 (by linarith [h₂.2, Real.pi_pos])
    linarith

/-- Symmetric case (`r = 1`): in dimension `d ≥ 2`, `N(p) = ∞`. -/
theorem encard_eq_top_of_ratio_one {K : Set (E d)} (hd : 2 ≤ d) (hK : IsConvexBody K)
    {p : E d} (hp : p ∈ interior K) (hrat : IsMinkowskiRatio K p 1) :
    {S ∈ affineDiameters K | p ∈ S}.encard = ⊤ := by
  obtain ⟨D, hD_inf, hD_norm, hD_no_anti⟩ := exists_infinite_nonantipodal_sphere (d := d) hd
  refine encard_eq_top_of_infinite_diamDirs hK hp hD_inf (fun u hu => ?_) hD_no_anti
  have hu1 := hD_norm u hu
  have h1 := (isMinkowskiRatio_iff_ratioFn_le hK hp le_rfl).mp hrat u hu1
  have h2 := (isMinkowskiRatio_iff_ratioFn_le hK hp le_rfl).mp hrat (-u) (by simpa using hu1)
  rw [ratioFn_neg] at h2
  have hpos := ratioFn_pos hK hp hu1
  have hge : 1 ≤ ratioFn K p u := by
    have := (inv_le_iff_one_le_mul₀ hpos).mp h2
    linarith
  exact isDiamDir_of_ratioFn_eq hK hp hrat hu1 (le_antisymm h1 hge)

/-- Lemma A2 contact bound: if `p` is a Minkowski center with optimal ratio `r > 1` and the
maximizing directions `M = {u | ‖u‖ = 1 ∧ ratioFn K p u = r}` are finite, then
`r + 1 ≤ M.ncard` (hence `3 ≤ M.ncard`). -/
theorem minkowskiCenter_max_card_ge {K : Set (E d)} (hK : IsConvexBody K)
    {p : E d} {r : ℝ} (hrat : IsMinkowskiRatio K p r)
    (hmin : ∀ q s, IsMinkowskiRatio K q s → r ≤ s) (hr_gt : 1 < r)
    (F : Finset (E d))
    (hF : ∀ u : E d, u ∈ F ↔ ‖u‖ = 1 ∧ ratioFn K p u = r) :
    r + 1 ≤ (F.card : ℝ) := by
  -- Translate `p` to `0` so the support-function algebra is clean.
  have hp_int : p ∈ interior K := minkowskiCenter_mem_interior hK ⟨r, hrat, hmin⟩
  set K₀ := (fun x => x - p) '' K
  have hK₀ : IsConvexBody K₀ := hK.translate p
  have h0_int : (0 : E d) ∈ interior K₀ := by
    have : p - p ∈ interior K₀ := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int ⊢
      obtain ⟨ε, hε, hball⟩ := hp_int
      refine ⟨ε, hε, fun z hz => ⟨z + p, hball ?_, by abel_nf⟩⟩
      simpa [mem_ball, dist_eq_norm, sub_self] using hz
    simpa using this
  have hrat₀ : IsMinkowskiRatio K₀ 0 r := by
    simpa [K₀] using (isMinkowskiRatio_translate (K := K) (p := p) (q := p) (r := r)).mpr hrat
  have hmin₀ : ∀ q s, IsMinkowskiRatio K₀ q s → r ≤ s := by
    intro q s hs
    have : IsMinkowskiRatio K (q + p) s := by
      have h1 : (q + p) - p = q := by abel
      exact isMinkowskiRatio_translate.mp (h1.symm ▸ hs)
    exact hmin (q + p) s this
  have hF₀ : ∀ u : E d, u ∈ F ↔ ‖u‖ = 1 ∧ ratioFn K₀ 0 u = r := by
    intro u
    rw [hF u]
    have : ratioFn K₀ 0 u = ratioFn K p u := by
      have h1 := radialLen_translate (K := K) p p u
      have h2 := radialLen_translate (K := K) p p (-u)
      simp only [sub_self] at h1 h2
      simp [ratioFn, K₀, h1, h2]
    rw [this]
  have hr0 : 0 < r := by linarith
  by_contra hlt
  push Not at hlt
  -- Maximizing endpoints `x_u = ρ_0(u) u` and shift vector `v = ∑_{u ∈ F} x_u`
  set v : E d := ∑ u ∈ F, radialLen K₀ 0 u • u
  -- Support-function gap `g(n) = h_{K₀}(n) - r * h_{K₀}(-n) ≤ 0` on `S^{d-1}`
  let g : E d → ℝ := fun n => supportFn K₀ n - r * supportFn K₀ (-n)
  have hg_le : ∀ n : E d, ‖n‖ = 1 → g n ≤ 0 := fun n hn => by
    have := (isMinkowskiRatio_zero_iff_supportFn hK₀ h0_int hr_gt.le).mp hrat₀ n hn
    linarith
  -- Key Lemma A2 estimate: whenever `g(n) = 0`, we have `⟪n, v⟫ > 0`!
  have hv_pos_on_eq : ∀ n : E d, ‖n‖ = 1 → g n = 0 → 0 < ⟪n, v⟫ := by
    intro n hn hgn
    have hhn_pos : 0 < supportFn K₀ n := by
      have := inner_lt_supportFn_of_mem_interior hK₀ h0_int hn
      simpa using this
    obtain ⟨x, hxK₀, hnx, _⟩ := exists_mem_supportFn hK₀.1 hK₀.nonempty n
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hnx; linarith
    set Lx := ‖x‖
    have hLx : 0 < Lx := norm_pos_iff.mpr hx_ne
    set u₀ := Lx⁻¹ • x
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLx.ne']
    have hu₀' : ‖-u₀‖ = 1 := by simpa using hu₀
    have hx_eq : x = Lx • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hLx.ne']
    -- Show `u₀ ∈ F` and `radialLen K₀ 0 u₀ = Lx`
    have hLx_le : Lx ≤ radialLen K₀ 0 u₀ :=
      le_radialLen_of_mem hK₀.1 hu₀ hLx.le (by simpa [← hx_eq] using hxK₀)
    have hneg_mem : (-r⁻¹ • x) ∈ K₀ := by
      have := (isMinkowskiRatio_iff_contraction.mp hrat₀).2.2 x hxK₀
      simpa using this
    -- `-r⁻¹ • x` attains `supportFn K₀ (-n)`!
    have hneg_att : ⟪-n, -r⁻¹ • x⟫ = supportFn K₀ (-n) := by
      rw [inner_neg_left, inner_smul_right, neg_mul, neg_neg, hnx]
      have : supportFn K₀ n = r * supportFn K₀ (-n) := by linarith [hgn]
      rw [this]; field_simp [hr0.ne']
    -- Hence `radialLen K₀ 0 (-u₀) = r⁻¹ * Lx`
    have hneg_len_ge : r⁻¹ * Lx ≤ radialLen K₀ 0 (-u₀) := by
      apply le_radialLen_of_mem hK₀.1 hu₀' (mul_nonneg (inv_nonneg.mpr hr0.le) hLx.le)
      have : 0 + (r⁻¹ * Lx) • (-u₀) = -r⁻¹ • x := by
        rw [zero_add, smul_neg, ← neg_smul, show u₀ = Lx⁻¹ • x from rfl, smul_smul]
        congr 1; field_simp [hLx.ne']
      rw [this]; exact hneg_mem
    have hneg_len_le : radialLen K₀ 0 (-u₀) ≤ r⁻¹ * Lx := by
      by_contra hbig
      push Not at hbig
      have hfar := radialLen_mem hK₀ h0_int hu₀'
      have hle_sup := inner_le_supportFn hK₀.1 hK₀.nonempty (n := -n) hfar
      rw [zero_add, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg] at hle_sup
      have hnu₀ : ⟪n, u₀⟫ = supportFn K₀ n / Lx := by
        have hx1 : ⟪n, x⟫ = ⟪n, Lx • u₀⟫ := congrArg (⟪n, ·⟫) hx_eq
        rw [hnx, inner_smul_right] at hx1
        field_simp [hLx.ne']; linarith
      have hnu₀_pos : 0 < ⟪n, u₀⟫ := by rw [hnu₀]; exact div_pos hhn_pos hLx
      have h1 : (r⁻¹ * Lx) * ⟪n, u₀⟫ = supportFn K₀ (-n) := by
        rw [hnu₀]
        have : supportFn K₀ n = r * supportFn K₀ (-n) := by linarith [hgn]
        rw [this]; field_simp [hr0.ne', hLx.ne']
      nlinarith
    have hneg_len : radialLen K₀ 0 (-u₀) = r⁻¹ * Lx := le_antisymm hneg_len_le hneg_len_ge
    have hrat_le := (isMinkowskiRatio_iff_ratioFn_le hK₀ h0_int hr_gt.le).mp hrat₀ u₀ hu₀
    rw [ratioFn, hneg_len, div_le_iff₀ (mul_pos (inv_pos.mpr hr0) hLx)] at hrat_le
    have hpos_len_le : radialLen K₀ 0 u₀ ≤ Lx := by
      have : r⁻¹ * Lx * r = Lx := by field_simp [hr0.ne']
      linarith
    have hpos_len : radialLen K₀ 0 u₀ = Lx := le_antisymm hpos_len_le hLx_le
    have hu₀_in_F : u₀ ∈ F := by
      rw [hF₀]
      refine ⟨hu₀, ?_⟩
      rw [ratioFn, hpos_len, hneg_len]
      field_simp [hr0.ne', hLx.ne']
    -- Now bound `⟪n, v⟫` from below
    have hv_inner : ⟪n, v⟫ = ∑ u ∈ F, ⟪n, radialLen K₀ 0 u • u⟫ := by
      simp only [v, inner_sum]
    rw [hv_inner, ← Finset.add_sum_erase _ _ hu₀_in_F]
    have hterm0 : ⟪n, radialLen K₀ 0 u₀ • u₀⟫ = supportFn K₀ n := by
      rw [hpos_len, ← hx_eq, hnx]
    have hother : ∀ u ∈ F.erase u₀, -(supportFn K₀ n / r) ≤ ⟪n, radialLen K₀ 0 u • u⟫ := by
      intro u hu
      have hu1 : ‖u‖ = 1 := ((hF₀ u).mp (Finset.mem_of_mem_erase hu)).1
      have hmem : radialLen K₀ 0 u • u ∈ K₀ := by simpa using radialLen_mem hK₀ h0_int hu1
      have hle := inner_le_supportFn hK₀.1 hK₀.nonempty (n := -n) hmem
      rw [inner_neg_left] at hle
      have hsup_neg : supportFn K₀ (-n) = supportFn K₀ n / r := by
        have : supportFn K₀ n = r * supportFn K₀ (-n) := by linarith [hgn]
        rw [this]; field_simp [hr0.ne']
      linarith
    have hsum_other : -(((F.erase u₀).card : ℝ) * (supportFn K₀ n / r)) ≤
        ∑ u ∈ F.erase u₀, ⟪n, radialLen K₀ 0 u • u⟫ := by
      have := Finset.sum_le_sum hother
      simp only [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have hcard_erase : ((F.erase u₀).card : ℝ) = (F.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu₀_in_F]
      have hpos_card : 1 ≤ F.card := Finset.one_le_card.mpr ⟨u₀, hu₀_in_F⟩
      rw [Nat.cast_sub hpos_card, Nat.cast_one]
    rw [hterm0]
    rw [hcard_erase] at hsum_other
    have hfac : 0 < 1 - ((F.card : ℝ) - 1) / r := by
      rw [sub_pos, div_lt_one hr0]; linarith
    have hbound : supportFn K₀ n * (1 - ((F.card : ℝ) - 1) / r) ≤
        supportFn K₀ n + ∑ u ∈ F.erase u₀, ⟪n, radialLen K₀ 0 u • u⟫ := by
      have : supportFn K₀ n * (1 - ((F.card : ℝ) - 1) / r) =
          supportFn K₀ n - ((F.card : ℝ) - 1) * (supportFn K₀ n / r) := by ring
      linarith
    exact lt_of_lt_of_le (mul_pos hhn_pos hfac) hbound
  -- Compact complement `C = {n ∈ S^{d-1} | ⟪n, v⟫ ≤ 0}` has uniform negative slack for `g`
  set C : Set (E d) := sphere (0 : E d) 1 ∩ {n | ⟪n, v⟫ ≤ 0}
  have hC_comp : IsCompact C := by
    have hcl : IsClosed {n : E d | ⟪n, v⟫ ≤ 0} :=
      (isClosed_Iic (a := (0 : ℝ))).preimage
        (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const : Continuous fun _ : E d => v))
    exact (isCompact_sphere (0 : E d) 1).inter_right hcl
  have hg_cont : Continuous g :=
    (supportFn_continuous hK₀.1 hK₀.nonempty).sub
      (continuous_const.mul ((supportFn_continuous hK₀.1 hK₀.nonempty).comp continuous_neg))
  have hex_slack : ∃ η : ℝ, 0 < η ∧ ∀ n ∈ C, g n ≤ -η := by
    by_cases hC_ne : C.Nonempty
    · obtain ⟨n₀, hn₀C, hmax⟩ := hC_comp.exists_isMaxOn hC_ne hg_cont.continuousOn
      have hn₀_norm : ‖n₀‖ = 1 := by simpa using hn₀C.1
      have hgn₀_lt : g n₀ < 0 := by
        rcases lt_or_eq_of_le (hg_le n₀ hn₀_norm) with h | h
        · exact h
        · exact absurd (hv_pos_on_eq n₀ hn₀_norm h) (not_lt.mpr hn₀C.2)
      refine ⟨-g n₀, by linarith, fun n hnC => ?_⟩
      have hle : g n ≤ g n₀ := hmax hnC
      linarith
    · rw [not_nonempty_iff_eq_empty] at hC_ne
      exact ⟨1, one_pos, fun n hn => by rw [hC_ne] at hn; exact False.elim hn⟩
  obtain ⟨η, hη_pos, hη_bound⟩ := hex_slack
  -- Choose `t > 0` small enough that `t • v ∈ interior K₀` and `(1 + r) * t * ‖v‖ < η / 2`
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  set t := min (ε₀ / (2 * (‖v‖ + 1))) (η / (2 * (1 + r) * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htv_int : t • v ∈ interior K₀ := by
    have hball_sub : ball (0 : E d) ε₀ ⊆ interior K₀ :=
      interior_maximal hball₀ isOpen_ball
    apply hball_sub
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht1 : t ≤ ε₀ / (2 * (‖v‖ + 1)) := min_le_left _ _
    have hmul : t * (‖v‖ + 1) ≤ ε₀ / 2 := by
      have := mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ ‖v‖ + 1)
      have hrew : ε₀ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) = ε₀ / 2 := by
        field_simp [(by positivity : (‖v‖ + 1 : ℝ) ≠ 0)]
      linarith
    nlinarith [norm_nonneg v]
  -- Shifted body `K₁ = K₀ - t • v` has `g_t(n) < 0` everywhere on `S^{d-1}`
  set K₁ := (fun x => x - t • v) '' K₀
  have hK₁ : IsConvexBody K₁ := hK₀.translate (t • v)
  have h0_int₁ : (0 : E d) ∈ interior K₁ := by
    have htv_int' := htv_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htv_int' ⊢
    obtain ⟨δ, hδ, hb⟩ := htv_int'
    refine ⟨δ, hδ, fun z hz => ⟨z + t • v, hb ?_, by abel_nf⟩⟩
    simpa [mem_ball, dist_eq_norm] using hz
  let gt : E d → ℝ := fun n => supportFn K₁ n - r * supportFn K₁ (-n)
  have hgt_eq : ∀ n : E d, gt n = g n - (1 + r) * t * ⟪n, v⟫ := fun n => by
    simp only [gt, g, K₁, supportFn_translate hK₀.1 hK₀.nonempty,
      inner_neg_left, inner_smul_right]
    ring
  have hgt_neg : ∀ n ∈ sphere (0 : E d) 1, gt n < 0 := by
    intro n hn
    have hn1 : ‖n‖ = 1 := by simpa using hn
    rw [hgt_eq n]
    by_cases hnv : 0 < ⟪n, v⟫
    · have h1 := hg_le n hn1
      have h2 : 0 < (1 + r) * t * ⟪n, v⟫ := by positivity
      linarith
    · push Not at hnv
      have h1 := hη_bound n ⟨hn, hnv⟩
      have hcs : -(‖v‖) ≤ ⟪n, v⟫ := by
        have h := abs_real_inner_le_norm n v
        rw [hn1, one_mul] at h
        linarith [(abs_le.mp h).1]
      have ht2 : t ≤ η / (2 * (1 + r) * (‖v‖ + 1)) := min_le_right _ _
      have hmul : (1 + r) * t * ‖v‖ ≤ η / 2 := by
        have hpos1 : 0 < 1 + r := by linarith
        have hpos2 : 0 < ‖v‖ + 1 := by positivity
        have hstep : (1 + r) * t * (‖v‖ + 1) ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ (1 + r) * (‖v‖ + 1))
          have hrew : (1 + r) * (‖v‖ + 1) * (η / (2 * (1 + r) * (‖v‖ + 1))) = η / 2 := by
            field_simp [hpos1.ne', hpos2.ne']
          nlinarith
        nlinarith [norm_nonneg v]
      have hneg : -((1 + r) * t * ⟪n, v⟫) ≤ (1 + r) * t * ‖v‖ := by
        have hpos : 0 < (1 + r) * t := by positivity
        nlinarith
      linarith
  -- Compactness of `S^{d-1}` lowers `r` to `r' < r`, contradicting minimality of `r`
  have hgt_cont : Continuous gt :=
    (supportFn_continuous hK₁.1 hK₁.nonempty).sub
      (continuous_const.mul ((supportFn_continuous hK₁.1 hK₁.nonempty).comp continuous_neg))
  have hs_ne : (sphere (0 : E d) 1).Nonempty := by
    by_cases hd0 : d = 0
    · subst hd0
      have hr1 : IsMinkowskiRatio K₀ 0 1 :=
        ⟨interior_subset (by simpa using h0_int), le_rfl, fun x hx =>
          ⟨0, interior_subset (by simpa using h0_int), Subsingleton.elim _ _⟩⟩
      exact absurd (hmin₀ 0 1 hr1) (not_le_of_gt hr_gt)
    · exact ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1, by simp⟩
  obtain ⟨n₁, hn₁, hmax_gt⟩ := (isCompact_sphere (0 : E d) 1).exists_isMaxOn hs_ne hgt_cont.continuousOn
  set γ := -gt n₁
  have hγ_pos : 0 < γ := by linarith [hgt_neg n₁ hn₁]
  obtain ⟨n₂, hn₂, hmax_sup⟩ := (isCompact_sphere (0 : E d) 1).exists_isMaxOn hs_ne
    ((supportFn_continuous hK₁.1 hK₁.nonempty).comp continuous_neg).continuousOn
  set B := max (supportFn K₁ (-n₂)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r' := max 1 (r - γ / (2 * B))
  have hr'_ge1 : 1 ≤ r' := le_max_left _ _
  have hr'_lt : r' < r := max_lt hr_gt (by linarith [div_pos hγ_pos (by positivity : (0 : ℝ) < 2 * B)])
  have hrat₁ : IsMinkowskiRatio K₁ 0 r' := by
    rw [isMinkowskiRatio_zero_iff_supportFn hK₁ h0_int₁ hr'_ge1]
    intro n hn
    have hn_mem : n ∈ sphere (0 : E d) 1 := by simpa using hn
    have h1 : gt n ≤ -γ := by have hle : gt n ≤ gt n₁ := hmax_gt hn_mem; linarith
    have h2 : supportFn K₁ (-n) ≤ B :=
      (show supportFn K₁ (-n) ≤ supportFn K₁ (-n₂) from hmax_sup hn_mem).trans (le_max_left _ _)
    have h3 : 0 ≤ supportFn K₁ (-n) := by
      have hn' : ‖-n‖ = 1 := by simpa using hn
      have := inner_lt_supportFn_of_mem_interior hK₁ h0_int₁ hn'
      simpa using this.le
    have hrr' : r - r' ≤ γ / (2 * B) := by linarith [le_max_right (1 : ℝ) (r - γ / (2 * B))]
    have hprod : (r - r') * supportFn K₁ (-n) ≤ γ / 2 := by
      calc (r - r') * supportFn K₁ (-n) ≤ (γ / (2 * B)) * B :=
            mul_le_mul hrr' h2 h3 (by positivity)
        _ = γ / 2 := by field_simp [hB_pos.ne']
    simp only [gt] at h1
    nlinarith
  have hrat_shift : IsMinkowskiRatio K₀ (t • v) r' := by
    have : IsMinkowskiRatio K₁ (t • v - t • v) r' := by simpa using hrat₁
    exact isMinkowskiRatio_translate.mp this
  exact not_le_of_gt hr'_lt (hmin₀ (t • v) r' hrat_shift)

end GrunbaumAffineDiametersConjecture
