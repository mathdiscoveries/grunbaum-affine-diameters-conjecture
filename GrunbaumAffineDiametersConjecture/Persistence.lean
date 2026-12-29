/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.TheoremA
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Part II Geometric Setup: Lemmas B1 through B5

* `LineSpace d`: space of unoriented lines through `0` in `ℝ^d`, realized as the compact
  metric subspace of rank-one orthogonal projections `π_ℓ = u uᵀ ∈ E d →L[ℝ] E d`.
* **Lemma B1 (`four_persistent_directions`):** let `d ≥ 3`, let `0` be a Minkowski center of
  the convex body `K`, and let `N(q) ≤ 4` for all `q` in a ball `ball 0 rU ⊆ interior K` with
  `rU > 0`. This bound is called (1) below, and the setup stays in force for B3–B5. Then there
  are exactly four roots at `0`, and for any pairwise disjoint open neighborhoods of them there
  is `δ > 0` such that each `q ∈ closedBall 0 δ` has exactly one root in each neighborhood and
  no others.
* **Lemma B2 (`midpointSet`, `continuum_alternative`):** affine-diameter midpoint
  correspondence `D(ℓ)`, its compactness, convexity, closed graph, eq. (2), and the
  continuum alternative.
* **Lemma B3 (`single_valued_neighborhoods`):** disjoint open neighborhoods `V_i` of the
  four roots on which `D(ℓ) = {a(ℓ)}` is single-valued and continuous.
* **Lemma B4 (`exists_perp_field`):** continuous perpendicular field `s : LineSpace d → E d`
  whose zero set is precisely the four roots and which agrees with `Q_ℓ a(ℓ)` near them.
* **Lemma B5 (`DiskBundle`, `bundlePhi`, `exists_interior_chart`,
  `bundlePhi_zeros_and_local_homeos`):** tautological unit disk bundle `T`, explicit interior
  Euclidean charts, boundary homeomorphism `∂T ≃ₜ S^{d-1}`, and, under the hypotheses of B1, a
  continuous `s : LineSpace d → E d` for which `bundlePhi s` has exactly four zeros and maps
  pairwise disjoint open neighborhoods of them homeomorphically onto `ball 0 ε` for some `ε > 0`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped RealInnerProductSpace Topology unitInterval

variable {d : ℕ}

/-! ### Space of unoriented lines `LineSpace d` -/

/-- Rank-one orthogonal projection `v ↦ ⟨u, v⟩ • u`. -/
noncomputable def rankOne (u : E d) : E d →L[ℝ] E d :=
  (innerSL ℝ u).smulRight u

theorem rankOne_apply (u v : E d) : rankOne u v = ⟪u, v⟫ • u := rfl

theorem rankOne_neg (u : E d) : rankOne (-u) = rankOne u := by
  ext v
  simp [rankOne_apply, inner_neg_left, smul_neg]

theorem rankOne_eq_iff {u₁ u₂ : E d} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) :
    rankOne u₁ = rankOne u₂ ↔ u₁ = u₂ ∨ u₁ = -u₂ := by
  constructor
  · intro heq
    have hv := congrArg (fun f : E d →L[ℝ] E d => f u₁) heq
    simp only [rankOne_apply, real_inner_self_eq_norm_sq, h₁, one_pow, one_smul] at hv
    have hnorm := congrArg norm hv
    rw [h₁, norm_smul, Real.norm_eq_abs, h₂, mul_one] at hnorm
    rcases abs_cases ⟪u₂, u₁⟫ with ⟨ha, _⟩ | ⟨ha, _⟩
    · left; have hc : ⟪u₂, u₁⟫ = 1 := by linarith
      simpa [hc] using hv
    · right; have hc : ⟪u₂, u₁⟫ = -1 := by linarith
      simpa [hc] using hv
  · rintro (rfl | rfl)
    · rfl
    · exact rankOne_neg u₂

theorem continuous_rankOne : Continuous (rankOne (d := d)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set M := 2 * ‖u‖ + 2
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun u' hu' => ?_⟩
  rw [dist_eq_norm] at hu' ⊢
  have hu'1 : ‖u' - u‖ < 1 := lt_of_lt_of_le hu' (min_le_left _ _)
  have hu'2 : ‖u' - u‖ < ε / M := lt_of_lt_of_le hu' (min_le_right _ _)
  have hu'_bound : ‖u'‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_norm_le u' u; linarith
  have hop : ‖rankOne u' - rankOne u‖ ≤ (‖u'‖ + ‖u‖) * ‖u' - u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hdiff : (rankOne u' - rankOne u) v =
        ⟪u' - u, v⟫ • u' + ⟪u, v⟫ • (u' - u) := by
      simp only [sub_apply, rankOne_apply, inner_sub_left,
        sub_smul, smul_sub]
      abel
    rw [hdiff]
    have h1 : ‖⟪u' - u, v⟫ • u'‖ ≤ ‖u' - u‖ * ‖v‖ * ‖u'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    have h2 : ‖⟪u, v⟫ • (u' - u)‖ ≤ ‖u‖ * ‖v‖ * ‖u' - u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    calc ‖⟪u' - u, v⟫ • u' + ⟪u, v⟫ • (u' - u)‖
        ≤ ‖⟪u' - u, v⟫ • u'‖ + ‖⟪u, v⟫ • (u' - u)‖ := norm_add_le _ _
      _ ≤ ‖u' - u‖ * ‖v‖ * ‖u'‖ + ‖u‖ * ‖v‖ * ‖u' - u‖ := add_le_add h1 h2
      _ = (‖u'‖ + ‖u‖) * ‖u' - u‖ * ‖v‖ := by ring
  calc ‖rankOne u' - rankOne u‖
      ≤ (‖u'‖ + ‖u‖) * ‖u' - u‖ := hop
    _ ≤ M * ‖u' - u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simp only [M]; linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hu'2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Space `X` of unoriented lines through `0` in `ℝ^d`, realized as rank-one projections. -/
def LineSpace (d : ℕ) : Type :=
  {P : E d →L[ℝ] E d // ∃ u : E d, ‖u‖ = 1 ∧ P = rankOne u}

noncomputable instance : MetricSpace (LineSpace d) := Subtype.metricSpace

theorem isCompact_lineSpace_set :
    IsCompact {P : E d →L[ℝ] E d | ∃ u : E d, ‖u‖ = 1 ∧ P = rankOne u} := by
  have heq : {P : E d →L[ℝ] E d | ∃ u : E d, ‖u‖ = 1 ∧ P = rankOne u} =
      rankOne '' sphere (0 : E d) 1 := by
    ext P; simp [eq_comm]
  rw [heq]
  exact (isCompact_sphere (0 : E d) 1).image continuous_rankOne

instance : CompactSpace (LineSpace d) :=
  isCompact_iff_compactSpace.mp isCompact_lineSpace_set

/-- Map a unit vector to its unoriented line in `LineSpace d`. -/
noncomputable def lineOf {u : E d} (hu : ‖u‖ = 1) : LineSpace d :=
  ⟨rankOne u, u, hu, rfl⟩

theorem lineOf_eq_iff {u₁ u₂ : E d} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) :
    lineOf h₁ = lineOf h₂ ↔ u₁ = u₂ ∨ u₁ = -u₂ := by
  constructor
  · intro h; exact (rankOne_eq_iff h₁ h₂).mp (congrArg Subtype.val h)
  · intro h; exact Subtype.ext ((rankOne_eq_iff h₁ h₂).mpr h)

theorem lineOf_neg {u : E d} (hu : ‖u‖ = 1) :
    lineOf (by simpa using hu : ‖-u‖ = 1) = lineOf hu :=
  (lineOf_eq_iff _ _).mpr (Or.inr rfl)

theorem continuousOn_lineOf :
    Continuous (fun u : sphere (0 : E d) 1 => lineOf (mem_sphere_zero_iff_norm.mp u.2)) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_rankOne.comp continuous_subtype_val

/-- Orthogonal projection `π_ℓ v` onto the line `ℓ`. -/
noncomputable def lineProj (ℓ : LineSpace d) (v : E d) : E d := ℓ.1 v

/-- Orthogonal projection `Q_ℓ v = v - π_ℓ v` onto `ℓ^⊥`. -/
noncomputable def perpProj (ℓ : LineSpace d) (v : E d) : E d := v - ℓ.1 v

theorem continuous_lineProj : Continuous (fun p : LineSpace d × E d => lineProj p.1 p.2) :=
  isBoundedBilinearMap_apply.continuous.comp (continuous_subtype_val.prodMap continuous_id)

theorem continuous_perpProj : Continuous (fun p : LineSpace d × E d => perpProj p.1 p.2) :=
  continuous_snd.sub continuous_lineProj

theorem lineProj_idem (ℓ : LineSpace d) (v : E d) : lineProj ℓ (lineProj ℓ v) = lineProj ℓ v := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  simp only [lineProj, hP, rankOne_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one]

theorem lineProj_perpProj (ℓ : LineSpace d) (v : E d) : lineProj ℓ (perpProj ℓ v) = 0 := by
  simp only [perpProj, lineProj, map_sub, sub_eq_zero]
  exact (lineProj_idem ℓ v).symm

theorem lineProj_self_of_unit (ℓ : LineSpace d) {u : E d} (hu : ‖u‖ = 1) (hℓ : ℓ = lineOf hu) :
    lineProj ℓ u = u := by
  subst hℓ
  simp [lineProj, lineOf, rankOne_apply, hu]

theorem inner_lineProj_perpProj (ℓ : LineSpace d) (v w : E d) :
    ⟪lineProj ℓ v, perpProj ℓ w⟫ = 0 := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  simp only [lineProj, perpProj, hP, rankOne_apply, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow]
  ring

theorem norm_sq_add_of_line_perp {ℓ : LineSpace d} {y z : E d}
    (hy : lineProj ℓ y = y) (hz : lineProj ℓ z = 0) :
    ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have horth : ⟪y, z⟫ = 0 := by
    have h1 : perpProj ℓ z = z := by rw [perpProj, show ℓ.1 z = 0 from hz, sub_zero]
    rw [← hy, ← h1]
    exact inner_lineProj_perpProj ℓ y z
  rw [norm_add_sq_real, horth]; ring

theorem norm_lineProj_le (ℓ : LineSpace d) (v : E d) : ‖lineProj ℓ v‖ ≤ ‖v‖ := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  simp only [lineProj, hP, rankOne_apply, norm_smul, Real.norm_eq_abs, hu, mul_one]
  calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = ‖v‖ := by rw [hu, one_mul]

/-- Local continuous unit representative `u(ℓ) = π_ℓ u₀ / |π_ℓ u₀|` on `{ℓ | π_ℓ u₀ ≠ 0}`. -/
noncomputable def localUnit (u₀ : E d) (ℓ : LineSpace d) : E d :=
  ‖lineProj ℓ u₀‖⁻¹ • lineProj ℓ u₀

theorem localUnit_norm {u₀ : E d} {ℓ : LineSpace d} (hne : lineProj ℓ u₀ ≠ 0) :
    ‖localUnit u₀ ℓ‖ = 1 := by
  simp only [localUnit, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)

theorem lineOf_localUnit {u₀ : E d} {ℓ : LineSpace d} (hne : lineProj ℓ u₀ ≠ 0) :
    lineOf (localUnit_norm hne) = ℓ := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  have hproj : lineProj ℓ u₀ = ⟪u, u₀⟫ • u := by simp [lineProj, hP, rankOne_apply]
  have hinner_ne : ⟪u, u₀⟫ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hproj; exact hne hproj
  have hnorm_p : ‖lineProj ℓ u₀‖ = |⟪u, u₀⟫| := by
    rw [hproj, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hlu : localUnit u₀ ℓ = u ∨ localUnit u₀ ℓ = -u := by
    simp only [localUnit]
    rw [hnorm_p, hproj, smul_smul]
    rcases lt_or_gt_of_ne hinner_ne with hneg | hpos
    · right
      rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hinner_ne, neg_one_smul]
    · left
      rw [abs_of_pos hpos, inv_mul_cancel₀ hinner_ne, one_smul]
  apply Subtype.ext
  rw [hP]
  simp only [lineOf]
  rcases hlu with h | h <;> simp [h, rankOne_neg]

theorem localUnit_continuousOn (u₀ : E d) :
    ContinuousOn (localUnit u₀) {ℓ : LineSpace d | lineProj ℓ u₀ ≠ 0} := by
  intro ℓ hℓ
  have hproj : Continuous (fun l : LineSpace d => lineProj l u₀) :=
    continuous_lineProj.comp (continuous_id.prodMk continuous_const)
  exact ((hproj.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hℓ)).smul hproj.continuousAt).continuousWithinAt

theorem isOpen_lineProj_ne_zero (u₀ : E d) :
    IsOpen {ℓ : LineSpace d | lineProj ℓ u₀ ≠ 0} :=
  isOpen_ne.preimage (continuous_lineProj.comp (continuous_id.prodMk continuous_const))

/-! ### Roots (affine diameter directions as elements of `LineSpace d`) -/

/-- `ℓ ∈ LineSpace d` is an affine-diameter direction through `q ∈ interior K`. -/
def IsRoot (K : Set (E d)) (q : E d) (ℓ : LineSpace d) : Prop :=
  ∃ (u : E d) (hu : ‖u‖ = 1), lineOf hu = ℓ ∧ IsDiamDir K q u

theorem isRoot_iff_of_unit {K : Set (E d)} {q u : E d} (hu : ‖u‖ = 1) :
    IsRoot K q (lineOf hu) ↔ IsDiamDir K q u := by
  constructor
  · rintro ⟨v, hv, heq, hdir⟩
    rcases (lineOf_eq_iff hv hu).mp heq with rfl | rfl
    · exact hdir
    · exact isDiamDir_neg.mp hdir
  · intro hdir
    exact ⟨u, hu, rfl, hdir⟩

theorem isRoot_closed {K : Set (E d)} (hK : IsConvexBody K) :
    IsClosed {p : (interior K) × LineSpace d | IsRoot K p.1.1 p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨⟨q, hq⟩, ℓ⟩ hnot
  obtain ⟨u₀, hu₀, hP⟩ := ℓ.2
  have hℓ_eq : ℓ = lineOf hu₀ := Subtype.ext hP
  have hproj_ne : lineProj ℓ u₀ ≠ 0 := by
    rw [lineProj_self_of_unit ℓ hu₀ hℓ_eq]
    intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  set U := {l : LineSpace d | lineProj l u₀ ≠ 0}
  have hU_open : IsOpen U := isOpen_lineProj_ne_zero u₀
  have hℓU : ℓ ∈ U := hproj_ne
  -- Define continuous gap `G(p, l) = L(u(l)) - ρ_p(u(l)) - ρ_p(-u(l))` on `interior K × U`
  let G : (interior K) × LineSpace d → ℝ := fun p =>
    chordLen K (localUnit u₀ p.2) -
      radialLen K p.1.1 (localUnit u₀ p.2) -
      radialLen K p.1.1 (-localUnit u₀ p.2)
  have hG_cont : ContinuousOn G (Set.univ ×ˢ U) := by
    have hlu : ContinuousOn (fun p : (interior K) × LineSpace d => localUnit u₀ p.2)
        (Set.univ ×ˢ U) :=
      (localUnit_continuousOn u₀).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have h1 : ContinuousOn (fun p : (interior K) × LineSpace d => chordLen K (localUnit u₀ p.2))
        (Set.univ ×ˢ U) :=
      ((chordLen_continuousOn hK).comp hlu (fun p hp => by simp [localUnit_norm hp.2])).congr
        fun _ _ => rfl
    have h2 : ContinuousOn (fun p : (interior K) × LineSpace d =>
        radialLen K p.1.1 (localUnit u₀ p.2)) (Set.univ ×ˢ U) :=
      ((radialLen_continuousOn hK).comp
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk hlu)
        (fun p hp => ⟨p.1.2, by simp [localUnit_norm hp.2]⟩)).congr fun _ _ => rfl
    have h3 : ContinuousOn (fun p : (interior K) × LineSpace d =>
        radialLen K p.1.1 (-localUnit u₀ p.2)) (Set.univ ×ˢ U) :=
      ((radialLen_continuousOn hK).comp
        ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk hlu.neg)
        (fun p hp => ⟨p.1.2, by simp [localUnit_norm hp.2]⟩)).congr fun _ _ => rfl
    exact (h1.sub h2).sub h3
  have hG_pos : 0 < G (⟨q, hq⟩, ℓ) := by
    have hlu_n : ‖localUnit u₀ ℓ‖ = 1 := localUnit_norm hproj_ne
    have hle := radialLen_add_neg_le_chordLen hK hq hlu_n
    rcases lt_or_eq_of_le hle with hlt | heq
    · simp only [G]; linarith
    · exfalso; apply hnot
      exact ⟨localUnit u₀ ℓ, hlu_n, lineOf_localUnit hproj_ne, ⟨hlu_n, heq⟩⟩
  have hopen_set : IsOpen ((Set.univ ×ˢ U) ∩ G ⁻¹' Set.Ioi 0) :=
    hG_cont.isOpen_inter_preimage (isOpen_univ.prod hU_open) isOpen_Ioi
  refine ⟨(Set.univ ×ˢ U) ∩ G ⁻¹' Set.Ioi 0, ?_, hopen_set, ⟨⟨Set.mem_univ _, hℓU⟩, hG_pos⟩⟩
  rintro ⟨⟨q', hq'⟩, ℓ'⟩ ⟨⟨-, hℓ'U⟩, hpos⟩ hroot
  have hlu_n : ‖localUnit u₀ ℓ'‖ = 1 := localUnit_norm hℓ'U
  have hdir : IsDiamDir K q' (localUnit u₀ ℓ') :=
    (isRoot_iff_of_unit hlu_n).mp ((lineOf_localUnit hℓ'U).symm ▸ hroot)
  simp only [G, mem_preimage, mem_Ioi] at hpos
  linarith [hdir.2]

/-- For a convex body `K` and `q ∈ interior K`, the sets `{ℓ : LineSpace d | IsRoot K q ℓ}` and
`{S ∈ affineDiameters K | q ∈ S}` have the same `encard`. -/
theorem encard_isRoot_eq {K : Set (E d)} (hK : IsConvexBody K) {q : E d} (hq : q ∈ interior K) :
    {ℓ : LineSpace d | IsRoot K q ℓ}.encard = {S ∈ affineDiameters K | q ∈ S}.encard := by
  let f : LineSpace d → Set (E d) := fun ℓ => diamSeg K q ℓ.2.choose
  have hf_eq : ∀ {u : E d} (hu : ‖u‖ = 1), f (lineOf hu) = diamSeg K q u := fun {u} hu => by
    have hspec := (lineOf hu).2.choose_spec
    have heq : lineOf hspec.1 = lineOf hu := Subtype.ext hspec.2.symm
    rcases (lineOf_eq_iff hspec.1 hu).mp heq with h | h
    · simp only [f, h]
    · simp only [f, h, diamSeg_neg]
  have hinj : Set.InjOn f {ℓ : LineSpace d | IsRoot K q ℓ} := by
    rintro ℓ₁ ⟨u₁, hu₁, rfl, _⟩ ℓ₂ ⟨u₂, hu₂, rfl, _⟩ heq
    rw [hf_eq hu₁, hf_eq hu₂] at heq
    exact (lineOf_eq_iff hu₁ hu₂).mpr ((diamSeg_eq_iff hK hq hu₁ hu₂).mp heq)
  have himg : f '' {ℓ : LineSpace d | IsRoot K q ℓ} = {S ∈ affineDiameters K | q ∈ S} := by
    ext S
    constructor
    · rintro ⟨ℓ, ⟨u, hu, rfl, hdir⟩, rfl⟩
      rw [hf_eq hu]
      exact diamSeg_mem_affineDiameters_through hK hq hdir
    · intro hS
      obtain ⟨u, hdir, rfl⟩ := exists_isDiamDir_of_mem_affineDiameters hK hq hS
      exact ⟨lineOf hdir.1, ⟨u, hdir.1, rfl, hdir⟩, hf_eq hdir.1⟩
  rw [← himg, hinj.encard_image]

/-! ### Lemma B1: Four separate directions persist -/

private theorem tendsto_isDiamDir_of_tendsto {K : Set (E d)} (hK : IsConvexBody K)
    {qk vk : ℕ → E d} {q₀ v₀ : E d}
    (hq_int : ∀ k, qk k ∈ interior K) (hq₀ : q₀ ∈ interior K)
    (hv_dir : ∀ k, IsDiamDir K (qk k) (vk k)) (hv₀ : ‖v₀‖ = 1)
    (hq_lim : Tendsto qk atTop (𝓝 q₀)) (hv_lim : Tendsto vk atTop (𝓝 v₀)) :
    IsDiamDir K q₀ v₀ := by
  have hv_mem : ∀ k, vk k ∈ sphere (0 : E d) 1 := fun k => mem_sphere_zero_iff_norm.mpr (hv_dir k).1
  have hv₀_S : v₀ ∈ sphere (0 : E d) 1 := mem_sphere_zero_iff_norm.mpr hv₀
  have h1_raw := (radialLen_continuousOn hK (q₀, v₀) ⟨hq₀, hv₀_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hq_lim.prodMk_nhds hv_lim)
      (Eventually.of_forall fun k => ⟨hq_int k, hv_mem k⟩))
  have h1 : Tendsto (fun k => radialLen K (qk k) (vk k)) atTop (𝓝 (radialLen K q₀ v₀)) :=
    h1_raw.congr fun _ => rfl
  have h2_raw := (radialLen_continuousOn hK (q₀, -v₀) ⟨hq₀, by simpa using hv₀_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hq_lim.prodMk_nhds hv_lim.neg)
      (Eventually.of_forall fun k => ⟨hq_int k, by simpa using hv_mem k⟩))
  have h2 : Tendsto (fun k => radialLen K (qk k) (-vk k)) atTop (𝓝 (radialLen K q₀ (-v₀))) :=
    h2_raw.congr fun _ => rfl
  have h3_raw := (chordLen_continuousOn hK v₀ hv₀_S).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
      (Eventually.of_forall hv_mem))
  have h3 : Tendsto (fun k => chordLen K (vk k)) atTop (𝓝 (chordLen K v₀)) :=
    h3_raw.congr fun _ => rfl
  exact ⟨hv₀, tendsto_nhds_unique ((h1.add h2).congr fun k => (hv_dir k).2) h3⟩

private theorem tendsto_logRatio_of_tendsto {K : Set (E d)} (hK : IsConvexBody K)
    {qk vk : ℕ → E d} {q₀ v₀ : E d}
    (hq_int : ∀ k, qk k ∈ interior K) (hq₀ : q₀ ∈ interior K)
    (hv_n : ∀ k, ‖vk k‖ = 1) (hv₀ : ‖v₀‖ = 1)
    (hq_lim : Tendsto qk atTop (𝓝 q₀)) (hv_lim : Tendsto vk atTop (𝓝 v₀)) :
    Tendsto (fun k => logRatio K (qk k) (vk k)) atTop (𝓝 (logRatio K q₀ v₀)) := by
  have hv_mem : ∀ k, vk k ∈ sphere (0 : E d) 1 := fun k => mem_sphere_zero_iff_norm.mpr (hv_n k)
  have hv₀_S : v₀ ∈ sphere (0 : E d) 1 := mem_sphere_zero_iff_norm.mpr hv₀
  have hraw := (logRatio_continuousOn hK (q₀, v₀) ⟨hq₀, hv₀_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hq_lim.prodMk_nhds hv_lim)
      (Eventually.of_forall fun k => ⟨hq_int k, hv_mem k⟩))
  exact hraw.congr fun _ => rfl

private theorem tendsto_lineOf_of_tendsto {vk : ℕ → E d} {v₀ : E d}
    (hv_n : ∀ k, ‖vk k‖ = 1) (hv₀ : ‖v₀‖ = 1)
    (hv_lim : Tendsto vk atTop (𝓝 v₀)) :
    Tendsto (fun k => lineOf (hv_n k)) atTop (𝓝 (lineOf hv₀)) := by
  have h1 : Tendsto (fun k => (⟨vk k, mem_sphere_zero_iff_norm.mpr (hv_n k)⟩ : sphere (0 : E d) 1))
      atTop (𝓝 ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩) :=
    tendsto_subtype_rng.mpr hv_lim
  have hraw := (continuousOn_lineOf.continuousAt (x := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩)).tendsto.comp h1
  exact hraw.congr fun _ => rfl

/-- **Lemma B1 (Four persistent directions):** Suppose `d ≥ 3`, `0` is a Minkowski center of `K`,
and `N(q) ≤ 4` on an open ball `ball 0 rU ⊆ interior K`. Then there are exactly four roots
`ℓ : Fin 4 → LineSpace d` at `0`, and for any pairwise disjoint open neighborhoods `W i ∋ ℓ i`,
there is `δ > 0` with `closedBall 0 δ ⊆ ball 0 rU` such that every `q ∈ closedBall 0 δ` has
a unique root in each `W i` and no roots outside `⋃ i, W i`. -/
theorem four_persistent_directions {d : ℕ} (hd : 3 ≤ d) {K : Set (E d)} (hK : IsConvexBody K)
    (h0_mc : IsMinkowskiCenter K 0) {rU : ℝ} (hrU : 0 < rU)
    (hU_sub : ball (0 : E d) rU ⊆ interior K)
    (hcap : ∀ q ∈ ball (0 : E d) rU, {S ∈ affineDiameters K | q ∈ S}.encard ≤ 4) :
    ∃ (roots : Fin 4 → LineSpace d),
      Function.Injective roots ∧
      (∀ ℓ : LineSpace d, IsRoot K 0 ℓ ↔ ∃ i : Fin 4, ℓ = roots i) ∧
      ∀ (W : Fin 4 → Set (LineSpace d)),
        (∀ i, IsOpen (W i)) → (∀ i, roots i ∈ W i) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        ∃ δ : ℝ, 0 < δ ∧ closedBall (0 : E d) δ ⊆ ball (0 : E d) rU ∧
          ∀ q ∈ closedBall (0 : E d) δ,
            (∀ i : Fin 4, ∃! ℓ, ℓ ∈ W i ∧ IsRoot K q ℓ) ∧
            (∀ ℓ : LineSpace d, IsRoot K q ℓ → ∃ i : Fin 4, ℓ ∈ W i) := by
  have h0_int : (0 : E d) ∈ interior K := minkowskiCenter_mem_interior hK h0_mc
  have hcap0 : {S ∈ affineDiameters K | (0 : E d) ∈ S}.encard ≤ 4 :=
    hcap 0 (mem_ball_self hrU)
  obtain ⟨r, hrat, hmin⟩ := h0_mc
  have hr_gt : 1 < r := by
    rcases eq_or_lt_of_le hrat.2.1 with rfl | hgt
    · have htop := encard_eq_top_of_ratio_one (by omega) hK h0_int hrat
      rw [htop] at hcap0
      exact absurd hcap0 (by decide)
    · exact hgt
  set M := Real.log r
  have hM_pos : 0 < M := Real.log_pos hr_gt
  set Mset : Set (E d) := {u : E d | ‖u‖ = 1 ∧ ratioFn K 0 u = r}
  have hM_dir : ∀ u ∈ Mset, IsDiamDir K 0 u := fun u ⟨hu1, hueq⟩ =>
    isDiamDir_of_ratioFn_eq hK h0_int hrat hu1 hueq
  have hM_no_anti : ∀ u ∈ Mset, ∀ v ∈ Mset, u ≠ -v := by
    rintro u ⟨-, hueq⟩ v ⟨-, hveq⟩ rfl
    rw [ratioFn_neg, hveq] at hueq
    have hr0 : 0 < r := by linarith
    have hrr : r * r = 1 := by
      have h1 := congrArg (r * ·) hueq
      rw [mul_inv_cancel₀ hr0.ne'] at h1
      exact h1.symm
    nlinarith
  have hM_fin : Mset.Finite := by
    by_contra hinf
    have htop := encard_eq_top_of_infinite_diamDirs hK h0_int hinf hM_dir hM_no_anti
    rw [htop] at hcap0
    exact absurd hcap0 (by decide)
  set F : Finset (E d) := hM_fin.toFinset
  have hF_iff : ∀ u, u ∈ F ↔ ‖u‖ = 1 ∧ ratioFn K 0 u = r := fun u => by simp [F, Mset]
  have hF_ge3 : 3 ≤ F.card := by
    have := minkowskiCenter_max_card_ge hK hrat hmin hr_gt F hF_iff
    have h2 : (2 : ℝ) < (F.card : ℝ) := by linarith
    have h2' : 2 < F.card := by exact_mod_cast h2
    omega
  -- Helper: logRatio bounds at 0
  have hf0_le : ∀ u : E d, ‖u‖ = 1 → logRatio K 0 u ≤ M := fun u hu1 =>
    Real.log_le_log (ratioFn_pos hK h0_int hu1)
      ((isMinkowskiRatio_iff_ratioFn_le hK h0_int hr_gt.le).mp hrat u hu1)
  have hf0_ge : ∀ u : E d, ‖u‖ = 1 → -M ≤ logRatio K 0 u := fun u hu1 => by
    have := hf0_le (-u) (by simpa using hu1)
    rw [logRatio_neg hK h0_int hu1] at this; linarith
  -- Construct a fourth root at level `c0 = pathLevel K 0 u1 u2` and deduce `F.card = 3`
  obtain ⟨u1, hu1F, u2, hu2F, hu12⟩ : ∃ u1 ∈ F, ∃ u2 ∈ F, u1 ≠ u2 :=
    Finset.one_lt_card.mp (by omega)
  have hu1_n : ‖u1‖ = 1 := ((hF_iff u1).mp hu1F).1
  have hu2_n : ‖u2‖ = 1 := ((hF_iff u2).mp hu2F).1
  have hf0_u1 : logRatio K 0 u1 = M := by simp [logRatio, M, ((hF_iff u1).mp hu1F).2]
  have hf0_u2 : logRatio K 0 u2 = M := by simp [logRatio, M, ((hF_iff u2).mp hu2F).2]
  -- Same detour + cap argument as Theorem A gives `-M < pathLevel K 0 u1 u2 < M`
  set Fneg : Finset (E d) := F.image Neg.neg
  have hu1_nneg : u1 ∉ Fneg := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨v, hvF, hveq⟩
    exact hM_no_anti u1 ((hF_iff u1).mp hu1F) v ((hF_iff v).mp hvF) hveq.symm
  have hu2_nneg : u2 ∉ Fneg := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨v, hvF, hveq⟩
    exact hM_no_anti u2 ((hF_iff u2).mp hu2F) v ((hF_iff v).mp hvF) hveq.symm
  obtain ⟨γ₀, hγ₀, hγ₀_av⟩ := exists_spherePath_avoiding hd hu1_n hu2_n Fneg hu1_nneg hu2_nneg
  set c0 := pathLevel K 0 u1 u2
  have hc0_gt : -M < c0 := by
    have hcont : Continuous (fun t : I => logRatio K 0 (γ₀ t)) :=
      (logRatio_continuousOn_sphere hK h0_int).comp_continuous hγ₀.1 (fun t => by simp [hγ₀.2.1 t])
    obtain ⟨t₀, _, hmin_γ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hgt : -M < logRatio K 0 (γ₀ t₀) := by
      rcases lt_or_eq_of_le (hf0_ge (γ₀ t₀) (hγ₀.2.1 t₀)) with h | h
      · exact h
      · exfalso
        have hneg_eq : logRatio K 0 (-(γ₀ t₀)) = M := by
          rw [logRatio_neg hK h0_int (hγ₀.2.1 t₀)]; linarith
        have hrat_n : ratioFn K 0 (-(γ₀ t₀)) = r :=
          Real.log_injOn_pos (ratioFn_pos hK h0_int (by simpa using hγ₀.2.1 t₀))
            (by linarith : (0 : ℝ) < r) hneg_eq
        exact hγ₀_av t₀ (Finset.mem_image.mpr
          ⟨-(γ₀ t₀), (hF_iff _).mpr ⟨by simpa using hγ₀.2.1 t₀, hrat_n⟩, neg_neg _⟩)
    exact lt_of_lt_of_le hgt (le_pathLevel_of_path hγ₀ (fun t => hmin_γ (Set.mem_univ t)))
  have hc0_lt : c0 < M := by
    set Frest := F.erase u1
    have hne : Frest.Nonempty := ⟨u2, Finset.mem_erase.mpr ⟨hu12.symm, hu2F⟩⟩
    set dm := Frest.inf' hne (fun u => dist u u1)
    have hdm : 0 < dm := (Finset.lt_inf'_iff hne).mpr fun u hu => dist_pos.mpr (Finset.mem_erase.mp hu).1
    set CapBdy : Set (E d) := {u ∈ sphere (0 : E d) 1 | dist u u1 = dm / 2}
    have hCap_comp : IsCompact CapBdy := by
      have : CompactSpace (sphere (0 : E d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
      have hcl : IsClosed {u : sphere (0 : E d) 1 | dist u.1 u1 = dm / 2} :=
        isClosed_singleton.preimage (continuous_subtype_val.dist continuous_const)
      have hsub : CapBdy = Subtype.val '' {u : sphere (0 : E d) 1 | dist u.1 u1 = dm / 2} := by
        ext u; simp [CapBdy, and_comm]
      rw [hsub]; exact hcl.isCompact.image continuous_subtype_val
    have hcross : ∀ γ : I → E d, IsSpherePath u1 u2 γ → ∃ t : I, γ t ∈ CapBdy := fun γ hγ => by
      have hg : Continuous (fun t : I => dist (γ t) u1) := hγ.1.dist continuous_const
      have h0 : dist (γ 0) u1 = 0 := by simp [hγ.2.2.1]
      have h1 : dm ≤ dist (γ 1) u1 := by
        rw [hγ.2.2.2]; exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hu12.symm, hu2F⟩)
      have hmem : dm / 2 ∈ Set.Icc (dist (γ 0) u1) (dist (γ 1) u1) := ⟨by linarith, by linarith⟩
      obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I)) hg.continuousOn hmem
      exact ⟨t, by simp [hγ.2.1 t], ht⟩
    obtain ⟨t_cap, ht_cap⟩ := hcross γ₀ hγ₀
    obtain ⟨u_c, hu_c, hmax_c⟩ := hCap_comp.exists_isMaxOn ⟨γ₀ t_cap, ht_cap⟩
      ((logRatio_continuousOn_sphere hK h0_int).mono (fun u hu => hu.1))
    have hle_c : c0 ≤ logRatio K 0 u_c := by
      refine csSup_le (pathLevel_set_nonempty hK h0_int ⟨γ₀, hγ₀⟩) ?_
      rintro m ⟨γ, hγ, hm⟩; obtain ⟨t, ht⟩ := hcross γ hγ
      exact (hm t).trans (hmax_c ht)
    have hlt_c : logRatio K 0 u_c < M := by
      have huc1 : ‖u_c‖ = 1 := by simpa using hu_c.1
      rcases lt_or_eq_of_le (hf0_le u_c huc1) with h | h
      · exact h
      · exfalso
        have hu_in : u_c ∈ F := (hF_iff u_c).mpr ⟨huc1,
          Real.log_injOn_pos (ratioFn_pos hK h0_int huc1) (by linarith : (0 : ℝ) < r) h⟩
        have hu_ne : u_c ≠ u1 := fun heq => by have := hu_c.2; rw [heq, dist_self] at this; linarith
        have := Finset.inf'_le (f := fun u => dist u u1) (Finset.mem_erase.mpr ⟨hu_ne, hu_in⟩)
        linarith [hu_c.2]
    exact lt_of_le_of_lt hle_c hlt_c
  obtain ⟨u4, hu4_dir, hu4_lvl⟩ := exists_diamDir_at_pathLevel hK h0_int hu1_n hu2_n ⟨γ₀, hγ₀⟩
    (by rw [hf0_u1, hf0_u2, min_self]; exact hc0_lt)
  have hu4_nF : u4 ∉ F := fun h => by
    have : logRatio K 0 u4 = M := by simp [logRatio, M, ((hF_iff u4).mp h).2]
    linarith
  have hu4_nnegF : ∀ v ∈ F, u4 ≠ -v := fun v hv heq => by
    have : logRatio K 0 u4 = -M := by
      rw [heq, logRatio_neg hK h0_int ((hF_iff v).mp hv).1]
      simp [logRatio, M, ((hF_iff v).mp hv).2]
    linarith
  have hu4_ne_neg_self : u4 ≠ -u4 := by
    intro heq
    have h0 : u4 = 0 := by
      have h2 : (2 : ℝ) • u4 = 0 := by
        rw [two_smul]
        calc u4 + u4 = -u4 + u4 := by nth_rw 1 [heq]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 := hu4_dir.1; rw [h0, norm_zero] at h1; norm_num at h1
  -- Deduce `F.card = 3` from `F.card + 1 ≤ 4`
  have hF_card3 : F.card = 3 := by
    have hF4_le : ((insert u4 F).card : ℕ∞) ≤ 4 := by
      refine (encard_ge_of_diamDirs hK h0_int (insert u4 F) ?_ ?_).trans hcap0
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | huF
        · exact hu4_dir
        · exact hM_dir u ((hF_iff u).mp huF)
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | huF <;>
        rcases Finset.mem_insert.mp hv with rfl | hvF
        · exact hu4_ne_neg_self
        · exact hu4_nnegF v hvF
        · intro heq; exact hu4_nnegF u huF (neg_eq_iff_eq_neg.mp heq.symm)
        · exact hM_no_anti u ((hF_iff u).mp huF) v ((hF_iff v).mp hvF)
    rw [Finset.card_insert_of_notMem hu4_nF] at hF4_le
    have hle4 : F.card + 1 ≤ 4 := by exact_mod_cast hF4_le
    omega
  -- Extract the third maximizer `u3 ∈ F`
  have hF_er : (F.erase u1 |>.erase u2).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2F⟩),
      Finset.card_erase_of_mem hu1F, hF_card3]
  obtain ⟨u3, hu3_eq⟩ := Finset.card_eq_one.mp hF_er
  have hu3_mem : u3 ∈ (F.erase u1).erase u2 := hu3_eq ▸ Finset.mem_singleton_self u3
  have hu32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3_mem).1
  have hu31 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_mem).2).1
  have hu3F : u3 ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_mem).2).2
  have hu3_n : ‖u3‖ = 1 := ((hF_iff u3).mp hu3F).1
  have hF_eq : F = {u1, u2, u3} := by
    ext x
    constructor
    · intro hx
      by_cases h1 : x = u1
      · simp [h1]
      by_cases h2 : x = u2
      · simp [h2]
      have hx' : x ∈ (F.erase u1).erase u2 :=
        Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
      rw [hu3_eq, Finset.mem_singleton] at hx'
      simp [hx']
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu1F
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu2F
        · rw [Finset.mem_singleton.mp hx]; exact hu3F
  -- Build the four unit vectors and four roots `roots : Fin 4 → LineSpace d`
  let uvec : Fin 4 → E d := ![u1, u2, u3, u4]
  have huvec_n : ∀ i : Fin 4, ‖uvec i‖ = 1 := by
    intro i; fin_cases i <;> simp [uvec, hu1_n, hu2_n, hu3_n, hu4_dir.1]
  let roots : Fin 4 → LineSpace d := fun i => lineOf (huvec_n i)
  have hroots_dir : ∀ i : Fin 4, IsRoot K 0 (roots i) := by
    intro i
    refine (isRoot_iff_of_unit (huvec_n i)).mpr ?_
    fin_cases i
    · exact hM_dir u1 ((hF_iff u1).mp hu1F)
    · exact hM_dir u2 ((hF_iff u2).mp hu2F)
    · exact hM_dir u3 ((hF_iff u3).mp hu3F)
    · exact hu4_dir
  have hroots_inj : Function.Injective roots := by
    intro i j hij
    have hneq : ∀ a b : Fin 4, a ≠ b → uvec a ≠ uvec b ∧ uvec a ≠ -uvec b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [uvec] at hab ⊢
      · exact ⟨hu12, hM_no_anti u1 ((hF_iff u1).mp hu1F) u2 ((hF_iff u2).mp hu2F)⟩
      · exact ⟨hu31.symm, hM_no_anti u1 ((hF_iff u1).mp hu1F) u3 ((hF_iff u3).mp hu3F)⟩
      · exact ⟨fun h => hu4_nF (h ▸ hu1F), fun h => hu4_nnegF u1 hu1F (neg_eq_iff_eq_neg.mp h.symm)⟩
      · exact ⟨hu12.symm, hM_no_anti u2 ((hF_iff u2).mp hu2F) u1 ((hF_iff u1).mp hu1F)⟩
      · exact ⟨hu32.symm, hM_no_anti u2 ((hF_iff u2).mp hu2F) u3 ((hF_iff u3).mp hu3F)⟩
      · exact ⟨fun h => hu4_nF (h ▸ hu2F), fun h => hu4_nnegF u2 hu2F (neg_eq_iff_eq_neg.mp h.symm)⟩
      · exact ⟨hu31, hM_no_anti u3 ((hF_iff u3).mp hu3F) u1 ((hF_iff u1).mp hu1F)⟩
      · exact ⟨hu32, hM_no_anti u3 ((hF_iff u3).mp hu3F) u2 ((hF_iff u2).mp hu2F)⟩
      · exact ⟨fun h => hu4_nF (h ▸ hu3F), fun h => hu4_nnegF u3 hu3F (neg_eq_iff_eq_neg.mp h.symm)⟩
      · exact ⟨fun h => hu4_nF (h.symm ▸ hu1F), hu4_nnegF u1 hu1F⟩
      · exact ⟨fun h => hu4_nF (h.symm ▸ hu2F), hu4_nnegF u2 hu2F⟩
      · exact ⟨fun h => hu4_nF (h.symm ▸ hu3F), hu4_nnegF u3 hu3F⟩
    by_contra hab
    rcases (lineOf_eq_iff (huvec_n i) (huvec_n j)).mp hij with h | h
    · exact (hneq i j hab).1 h
    · exact (hneq i j hab).2 h
  -- Exhaustion at 0: since `{roots i}` has 4 elements and `encard ≤ 4`, no other root exists
  have hroots_exhaust : ∀ ℓ : LineSpace d, IsRoot K 0 ℓ ↔ ∃ i : Fin 4, ℓ = roots i := by
    intro ℓ
    constructor
    · intro hℓ
      by_contra hnot
      push Not at hnot
      have hsub : insert ℓ (Set.range roots) ⊆ {l : LineSpace d | IsRoot K 0 l} := by
        rintro l (rfl | ⟨i, rfl⟩)
        · exact hℓ
        · exact hroots_dir i
      have hcard : (5 : ℕ∞) ≤ {l : LineSpace d | IsRoot K 0 l}.encard := by
        have hnot_mem : ℓ ∉ Set.range roots := by
          rintro ⟨i, hi⟩; exact hnot i hi.symm
        have h4 : (Set.range roots).encard = 4 := by
          rw [hroots_inj.encard_range]; simp
        calc (5 : ℕ∞) = (Set.range roots).encard + 1 := by rw [h4]; norm_num
          _ = (insert ℓ (Set.range roots)).encard := (Set.encard_insert_of_notMem hnot_mem).symm
          _ ≤ {l : LineSpace d | IsRoot K 0 l}.encard := Set.encard_le_encard hsub
      rw [encard_isRoot_eq hK h0_int] at hcard
      have := hcard.trans hcap0
      exact absurd this (by decide)
    · rintro ⟨i, rfl⟩; exact hroots_dir i
  refine ⟨roots, hroots_inj, hroots_exhaust, ?_⟩
  -- Persistence in disjoint open neighborhoods `W : Fin 4 → Set (LineSpace d)`
  intro W hW_open hW_mem hW_disj
  -- Choose a single small cap radius `ρcap > 0` for the three maximizers `i = 0, 1, 2`
  have hcap_rad : ∃ ρcap : ℝ, 0 < ρcap ∧
      (∀ i : Fin 3, ∀ u ∈ closedBall (uvec i.castSucc) ρcap ∩ sphere (0 : E d) 1,
        ∀ (hu : ‖u‖ = 1), lineOf hu ∈ W i.castSucc) ∧
      (∀ i j : Fin 3, i ≠ j →
        Disjoint (closedBall (uvec i.castSucc) ρcap) (closedBall (uvec j.castSucc) ρcap)) ∧
      (∀ i j : Fin 3,
        Disjoint (closedBall (uvec i.castSucc) ρcap) (closedBall (-uvec j.castSucc) ρcap)) := by
    -- Continuity of `rankOne` puts `lineOf u ∈ W i` for `u` near `uvec i`
    have hpre : ∀ i : Fin 3, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ u ∈ closedBall (uvec i.castSucc) ρ ∩ sphere (0 : E d) 1,
          ∀ (hu : ‖u‖ = 1), lineOf hu ∈ W i.castSucc := by
      intro i
      have hopen_s : IsOpen {u : sphere (0 : E d) 1 |
          lineOf (mem_sphere_zero_iff_norm.mp u.2) ∈ W i.castSucc} :=
        (hW_open i.castSucc).preimage continuousOn_lineOf
      have hmem_s : (⟨uvec i.castSucc, by simp [huvec_n]⟩ : sphere (0 : E d) 1) ∈
          {u : sphere (0 : E d) 1 | lineOf (mem_sphere_zero_iff_norm.mp u.2) ∈ W i.castSucc} :=
        hW_mem i.castSucc
      obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.mp hopen_s _ hmem_s
      refine ⟨r₀ / 2, by positivity, fun u ⟨huB, huS⟩ hu1 => ?_⟩
      have hmem_ball : (⟨u, huS⟩ : sphere (0 : E d) 1) ∈
          ball (⟨uvec i.castSucc, by simp [huvec_n]⟩ : sphere (0 : E d) 1) r₀ := by
        change dist u (uvec i.castSucc) < r₀
        exact lt_of_le_of_lt (mem_closedBall.mp huB) (by linarith)
      exact hb hmem_ball
    choose ρW hρW_pos hρW using hpre
    -- Minimum separation among `{u1, u2, u3, -u1, -u2, -u3}`
    let S6 : Finset (E d) := {u1, u2, u3, -u1, -u2, -u3}
    have hsep_pos : ∀ i j : Fin 3,
        (i ≠ j → 0 < dist (uvec i.castSucc) (uvec j.castSucc)) ∧
        0 < dist (uvec i.castSucc) (-uvec j.castSucc) := by
      intro i j
      constructor
      · intro hij
        refine dist_pos.mpr fun heq => hij ?_
        have h1 : roots i.castSucc = roots j.castSucc :=
          (lineOf_eq_iff _ _).mpr (Or.inl heq)
        exact Fin.castSucc_injective 3 (hroots_inj h1)
      · refine dist_pos.mpr fun heq => ?_
        have h1 : roots i.castSucc = roots j.castSucc :=
          (lineOf_eq_iff _ _).mpr (Or.inr heq)
        have hij : i = j := Fin.castSucc_injective 3 (hroots_inj h1)
        subst hij
        have h0 : uvec i.castSucc = 0 := by
          have h2 : (2 : ℝ) • uvec i.castSucc = 0 := by
            rw [two_smul]
            calc uvec i.castSucc + uvec i.castSucc
                = -uvec i.castSucc + uvec i.castSucc := by nth_rw 1 [heq]
              _ = 0 := neg_add_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have := huvec_n i.castSucc; rw [h0, norm_zero] at this; norm_num at this
    -- Pick `ρcap` below all `ρW i` and `dist / 3`
    let ρ1 := min (ρW 0) (min (ρW 1) (ρW 2))
    have hρ1 : 0 < ρ1 := lt_min (hρW_pos 0) (lt_min (hρW_pos 1) (hρW_pos 2))
    let pairs_ne := (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≠ p.2)
    have hne_ne : pairs_ne.Nonempty := ⟨(0, 1), by decide⟩
    set d_ne := pairs_ne.inf' hne_ne (fun p => dist (uvec p.1.castSucc) (uvec p.2.castSucc))
    have hd_ne : 0 < d_ne := (Finset.lt_inf'_iff hne_ne).mpr fun p hp =>
      (hsep_pos p.1 p.2).1 (Finset.mem_filter.mp hp).2
    set d_anti := (Finset.univ : Finset (Fin 3 × Fin 3)).inf' ⟨(0, 0), Finset.mem_univ _⟩
      (fun p => dist (uvec p.1.castSucc) (-uvec p.2.castSucc))
    have hd_anti : 0 < d_anti := (Finset.lt_inf'_iff _).mpr fun p _ => (hsep_pos p.1 p.2).2
    set ρcap := min ρ1 (min (d_ne / 3) (d_anti / 3))
    have hρcap : 0 < ρcap := lt_min hρ1 (lt_min (by positivity) (by positivity))
    refine ⟨ρcap, hρcap, ?_, ?_, ?_⟩
    · intro i u ⟨huB, huS⟩ hu1
      have hle_i : ρcap ≤ ρW i := by
        have h1 : ρcap ≤ ρ1 := min_le_left _ _
        fin_cases i
        · exact h1.trans (min_le_left _ _)
        · exact h1.trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact h1.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact hρW i u ⟨closedBall_subset_closedBall hle_i huB, huS⟩ hu1
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := mem_closedBall.mp hx1
      have h2 := mem_closedBall.mp hx2
      have htri := dist_triangle_left (uvec i.castSucc) (uvec j.castSucc) x
      have hmem_ij : (i, j) ∈ pairs_ne :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
      have hle_d : d_ne ≤ dist (uvec i.castSucc) (uvec j.castSucc) :=
        Finset.inf'_le (fun p : Fin 3 × Fin 3 => dist (uvec p.1.castSucc) (uvec p.2.castSucc)) hmem_ij
      have hρ_le : ρcap ≤ d_ne / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · intro i j
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := mem_closedBall.mp hx1
      have h2 := mem_closedBall.mp hx2
      have htri := dist_triangle_left (uvec i.castSucc) (-uvec j.castSucc) x
      have hle_d : d_anti ≤ dist (uvec i.castSucc) (-uvec j.castSucc) :=
        Finset.inf'_le (fun p : Fin 3 × Fin 3 => dist (uvec p.1.castSucc) (-uvec p.2.castSucc))
          (Finset.mem_univ (i, j))
      have hρ_le : ρcap ≤ d_anti / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  obtain ⟨ρcap, hρcap, hcap_in_W, hcap_disj, hcap_anti⟩ := hcap_rad
  -- Upper bound `D < M` on the union of the three cap boundaries `{u ∈ S^{d-1} | dist u u_i = ρcap}`
  set CapBdys : Set (E d) :=
    ⋃ i : Fin 3, {u ∈ sphere (0 : E d) 1 | dist u (uvec i.castSucc) = ρcap}
  have hCapBdys_comp : IsCompact CapBdys := by
    refine isCompact_iUnion fun i => ?_
    have : CompactSpace (sphere (0 : E d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
    have hcl : IsClosed {u : sphere (0 : E d) 1 | dist u.1 (uvec i.castSucc) = ρcap} :=
      isClosed_singleton.preimage (continuous_subtype_val.dist continuous_const)
    have hsub : {u ∈ sphere (0 : E d) 1 | dist u (uvec i.castSucc) = ρcap} =
        Subtype.val '' {u : sphere (0 : E d) 1 | dist u.1 (uvec i.castSucc) = ρcap} := by
      ext u; simp [and_comm]
    rw [hsub]; exact hcl.isCompact.image continuous_subtype_val
  have hCapBdys_lt : ∀ u ∈ CapBdys, logRatio K 0 u < M := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨i, huS, hdist⟩
    have hu1 : ‖u‖ = 1 := by simpa using huS
    rcases lt_or_eq_of_le (hf0_le u hu1) with hlt | heq
    · exact hlt
    · exfalso
      have huF : u ∈ F := (hF_iff u).mpr ⟨hu1,
        Real.log_injOn_pos (ratioFn_pos hK h0_int hu1) (by linarith : (0 : ℝ) < r) heq⟩
      rw [hF_eq] at huF
      have hcases : ∃ j : Fin 3, u = uvec j.castSucc := by
        rcases Finset.mem_insert.mp huF with rfl | huF
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_insert.mp huF with rfl | huF
          · exact ⟨1, rfl⟩
          · rw [Finset.mem_singleton.mp huF]; exact ⟨2, rfl⟩
      obtain ⟨j, rfl⟩ := hcases
      by_cases hij : i = j
      · subst hij; rw [dist_self] at hdist; linarith
      · have := Set.disjoint_left.mp (hcap_disj i j hij)
          (mem_closedBall.mpr hdist.le) (mem_closedBall_self hρcap.le)
        exact this
  have hD_exists : ∃ D : ℝ, D < M ∧ ∀ u ∈ CapBdys, logRatio K 0 u ≤ D := by
    by_cases hne : CapBdys.Nonempty
    · obtain ⟨u_d, hu_d, hmax_d⟩ := hCapBdys_comp.exists_isMaxOn hne
        ((logRatio_continuousOn_sphere hK h0_int).mono (fun u hu => by
          rcases Set.mem_iUnion.mp hu with ⟨_, huS, _⟩; exact huS))
      exact ⟨logRatio K 0 u_d, hCapBdys_lt u_d hu_d, fun u hu => hmax_d hu⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, hM_pos, fun u hu => by rw [hne] at hu; exact False.elim hu⟩
  obtain ⟨D, hD_lt, hD_bound⟩ := hD_exists
  have hc0_abs : |c0| < M := abs_lt.mpr ⟨hc0_gt, hc0_lt⟩
  set η := (M - max D |c0|) / 4 with hη_def
  have hη_pos : 0 < η := by
    have : max D |c0| < M := max_lt hD_lt hc0_abs
    linarith [hη_def]
  -- Uniform continuity of `logRatio K` on `closedBall 0 (rU / 2) × sphere 0 1`
  have hcb_sub : closedBall (0 : E d) (rU / 2) ⊆ interior K :=
    (closedBall_subset_ball (by linarith)).trans hU_sub
  have huc : UniformContinuousOn (fun p : E d × E d => logRatio K p.1 p.2)
      (closedBall (0 : E d) (rU / 2) ×ˢ sphere (0 : E d) 1) :=
    ((isCompact_closedBall (0 : E d) (rU / 2)).prod (isCompact_sphere (0 : E d) 1)).uniformContinuousOn_of_continuous
      ((logRatio_continuousOn hK).mono (Set.prod_mono hcb_sub Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_uc⟩ := huc η hη_pos
  set δ₂ := min (rU / 2) (δ₁ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hlog_close : ∀ q ∈ closedBall (0 : E d) δ₂, ∀ u : E d, ‖u‖ = 1 →
      |logRatio K q u - logRatio K 0 u| < η := by
    intro q hq u hu1
    have hq_mem : q ∈ closedBall (0 : E d) (rU / 2) :=
      closedBall_subset_closedBall (min_le_left _ _) hq
    have h0_mem : (0 : E d) ∈ closedBall (0 : E d) (rU / 2) := mem_closedBall_self (by positivity)
    have hdist : dist (q, u) ((0 : E d), u) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      have h1 : dist q 0 ≤ δ₂ := mem_closedBall.mp hq
      have h2 : δ₂ ≤ δ₁ / 2 := min_le_right _ _
      linarith
    simpa [Real.dist_eq] using hδ₁_uc (q, u) ⟨hq_mem, by simp [hu1]⟩ (0, u) ⟨h0_mem, by simp [hu1]⟩ hdist
  -- Show that for `q` sufficiently close to `0`, every affine diameter at level `c(q)` lies in `W 3`
  have hex_δ3 : ∃ δ₃ : ℝ, 0 < δ₃ ∧ δ₃ ≤ δ₂ ∧
      ∀ q ∈ closedBall (0 : E d) δ₃, ∀ (v : E d) (hv : IsDiamDir K q v),
        logRatio K q v = pathLevel K q u1 u2 → lineOf hv.1 ∈ W 3 := by
    by_contra hno
    push Not at hno
    have hseq : ∀ k : ℕ, ∃ (q v : E d),
        q ∈ closedBall (0 : E d) (min δ₂ (1 / ((k : ℝ) + 1))) ∧
        ∃ (hv : IsDiamDir K q v),
          logRatio K q v = pathLevel K q u1 u2 ∧ lineOf hv.1 ∉ W 3 := by
      intro k
      set d_k := min δ₂ (1 / ((k : ℝ) + 1))
      have hd_k : 0 < d_k := lt_min hδ₂_pos (by positivity)
      obtain ⟨q, hq, v, hv, hlvl, hnotW⟩ := hno d_k hd_k (min_le_left _ _)
      exact ⟨q, v, hq, hv, hlvl, hnotW⟩
    choose qk vk hqv_ball hqv_dir hqv_lvl hqv_notW using hseq
    have hv_mem : ∀ k, vk k ∈ sphere (0 : E d) 1 := fun k => by simp [(hqv_dir k).1]
    obtain ⟨vstar, hvstar_S, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : E d) 1).tendsto_subseq hv_mem
    have hvstar1 : ‖vstar‖ = 1 := by simpa using hvstar_S
    have hq_lim : Tendsto (fun k => qk (φ k)) atTop (𝓝 (0 : E d)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk => ?_⟩
      have h1 : dist (qk (φ k)) 0 ≤ min δ₂ (1 / ((φ k : ℝ) + 1)) :=
        mem_closedBall.mp (hqv_ball (φ k))
      have h2 : min δ₂ (1 / ((φ k : ℝ) + 1)) ≤ 1 / ((φ k : ℝ) + 1) := min_le_right _ _
      have h3 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1)
      linarith
    have hq_int : ∀ k, qk (φ k) ∈ interior K := fun k =>
      hcb_sub (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) (hqv_ball (φ k)))
    -- Pass `IsDiamDir` and `logRatio = pathLevel` to the limit `(0, vstar)`
    have hdir_star : IsDiamDir K 0 vstar :=
      tendsto_isDiamDir_of_tendsto hK hq_int h0_int (fun k => hqv_dir (φ k)) hvstar1 hq_lim hφ_lim
    have hlvl_star : logRatio K 0 vstar = c0 := by
      have hf_lim := tendsto_logRatio_of_tendsto hK hq_int h0_int
        (fun k => (hqv_dir (φ k)).1) hvstar1 hq_lim hφ_lim
      have hc_lim : Tendsto (fun k => pathLevel K (qk (φ k)) u1 u2) atTop (𝓝 c0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ_e, hδ_e, huc_e⟩ := huc (ε / 2) (by positivity)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_lim δ_e hδ_e
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have hbound : |pathLevel K (qk (φ k)) u1 u2 - pathLevel K 0 u1 u2| ≤ ε / 2 := by
          refine abs_pathLevel_sub_le hK (hq_int k) h0_int ⟨γ₀, hγ₀⟩ (fun u hu1 => ?_)
          have hq_cb : qk (φ k) ∈ closedBall (0 : E d) (rU / 2) :=
            closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) (hqv_ball (φ k))
          have hd_lt : dist (qk (φ k), u) ((0 : E d), u) < δ_e := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hN k hk
          rw [← Real.dist_eq]
          exact (huc_e (qk (φ k), u) ⟨hq_cb, by simp [hu1]⟩ (0, u)
            ⟨mem_closedBall_self (by positivity), by simp [hu1]⟩ hd_lt).le
        linarith
      exact tendsto_nhds_unique (hf_lim.congr fun k => hqv_lvl (φ k)) hc_lim
    -- `lineOf hvstar1` is a root at 0 with `logRatio = c0 ∈ (-M, M)`, so it MUST be `roots 3 ∈ W 3`!
    have hroot_star : IsRoot K 0 (lineOf hvstar1) := (isRoot_iff_of_unit hvstar1).mpr hdir_star
    obtain ⟨i, hi⟩ := (hroots_exhaust _).mp hroot_star
    have hi3 : i = 3 := by
      by_contra hne3
      have hi_lt : i.val < 3 := by omega
      have hlog_eq : |logRatio K 0 vstar| = M := by
        rcases (lineOf_eq_iff hvstar1 (huvec_n i)).mp hi with heq | heq
        · rw [heq]
          have hval : logRatio K 0 (uvec i) = M := by
            fin_cases i <;> simp [uvec, logRatio, M] at hne3 ⊢
            · exact congrArg Real.log ((hF_iff u1).mp hu1F).2
            · exact congrArg Real.log ((hF_iff u2).mp hu2F).2
            · exact congrArg Real.log ((hF_iff u3).mp hu3F).2
          rw [hval, abs_of_pos hM_pos]
        · rw [heq, logRatio_neg hK h0_int (huvec_n i), abs_neg]
          have hval : logRatio K 0 (uvec i) = M := by
            fin_cases i <;> simp [uvec, logRatio, M] at hne3 ⊢
            · exact congrArg Real.log ((hF_iff u1).mp hu1F).2
            · exact congrArg Real.log ((hF_iff u2).mp hu2F).2
            · exact congrArg Real.log ((hF_iff u3).mp hu3F).2
          rw [hval, abs_of_pos hM_pos]
      rw [hlvl_star] at hlog_eq
      linarith [hc0_abs]
    have hmem_W3 : lineOf hvstar1 ∈ W 3 := by rw [hi, hi3]; exact hW_mem 3
    -- By continuity of `lineOf`, `lineOf (vk (φ k)) ∈ W 3` for large `k`, contradiction!
    have hlim_line : Tendsto (fun k => lineOf (hqv_dir (φ k)).1) atTop (𝓝 (lineOf hvstar1)) :=
      tendsto_lineOf_of_tendsto (fun k => (hqv_dir (φ k)).1) hvstar1 hφ_lim
    have hev := (hW_open 3).mem_nhds hmem_W3
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim_line hev)
    exact hqv_notW (φ k₀) (hk₀ k₀ le_rfl)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_W3⟩ := hex_δ3
  refine ⟨δ, hδ_pos, (closedBall_subset_closedBall (hδ_le.trans (min_le_left _ _))).trans
    (closedBall_subset_ball (by linarith)), ?_⟩
  intro q hq
  have hq_ball : q ∈ ball (0 : E d) rU :=
    closedBall_subset_ball (by linarith : rU / 2 < rU)
      (closedBall_subset_closedBall (hδ_le.trans (min_le_left _ _)) hq)
  have hq_int : q ∈ interior K := hU_sub hq_ball
  have hq_δ₂ : q ∈ closedBall (0 : E d) δ₂ := closedBall_subset_closedBall hδ_le hq
  -- Produce one root `r_q i ∈ W i` for each `i : Fin 4`
  have hex_in_W : ∀ i : Fin 4, ∃ ℓ ∈ W i, IsRoot K q ℓ := by
    intro i
    by_cases hi3 : i = 3
    · subst hi3
      -- Fourth root from Lemma A4 at level `c(q)`
      have hc_close : |pathLevel K q u1 u2 - c0| ≤ η :=
        abs_pathLevel_sub_le hK hq_int h0_int ⟨γ₀, hγ₀⟩
          (fun u hu1 => (hlog_close q hq_δ₂ u hu1).le)
      have hfq_u1 : M - η < logRatio K q u1 := by
        have := (abs_lt.mp (hlog_close q hq_δ₂ u1 hu1_n)).1; linarith
      have hfq_u2 : M - η < logRatio K q u2 := by
        have := (abs_lt.mp (hlog_close q hq_δ₂ u2 hu2_n)).1; linarith
      have hcq_lt : pathLevel K q u1 u2 < min (logRatio K q u1) (logRatio K q u2) := by
        have h1 : pathLevel K q u1 u2 ≤ |c0| + η := by
          linarith [(abs_le.mp hc_close).2, le_abs_self c0]
        have h2 : |c0| + η < M - η := by
          have : |c0| ≤ max D |c0| := le_max_right _ _
          linarith [hη_def]
        exact lt_min (by linarith) (by linarith)
      obtain ⟨v4, hv4_dir, hv4_lvl⟩ :=
        exists_diamDir_at_pathLevel hK hq_int hu1_n hu2_n ⟨γ₀, hγ₀⟩ hcq_lt
      exact ⟨lineOf hv4_dir.1, hδ_W3 q hq v4 hv4_dir hv4_lvl,
        (isRoot_iff_of_unit hv4_dir.1).mpr hv4_dir⟩
    · -- One of the three maximizer caps `j : Fin 3`
      let j : Fin 3 := ⟨i.val, by omega⟩
      have hj_eq : j.castSucc = i := Fin.ext rfl
      rw [← hj_eq]
      set Cap : Set (E d) := closedBall (uvec j.castSucc) ρcap ∩ sphere (0 : E d) 1
      have hCap_comp : IsCompact Cap :=
        (isCompact_closedBall _ _).inter_right (isClosed_sphere)
      have hCap_ne : Cap.Nonempty := ⟨uvec j.castSucc, mem_closedBall_self hρcap.le, by simp [huvec_n]⟩
      obtain ⟨v, hvCap, hvMax⟩ := hCap_comp.exists_isMaxOn hCap_ne
        ((logRatio_continuousOn_sphere hK hq_int).mono (fun u hu => hu.2))
      have hv1 : ‖v‖ = 1 := by simpa using hvCap.2
      -- `v` is strictly interior to the cap (`dist v u_j < ρcap`) since `f_q(u_j) > M - η > D + η`
      have hv_strict : dist v (uvec j.castSucc) < ρcap := by
        rcases lt_or_eq_of_le (mem_closedBall.mp hvCap.1) with hlt | heq
        · exact hlt
        · exfalso
          have hvBdy : v ∈ CapBdys := Set.mem_iUnion.mpr ⟨j, hvCap.2, heq⟩
          have hf0_v : logRatio K 0 v ≤ D := hD_bound v hvBdy
          have hfq_v : logRatio K q v < D + η := by
            have := (abs_lt.mp (hlog_close q hq_δ₂ v hv1)).2; linarith
          have hcast : ∀ k : Fin 3, logRatio K 0 (uvec k.castSucc) = M := by
            intro k
            fin_cases k <;> simp [uvec, logRatio, M]
            · exact congrArg Real.log ((hF_iff u1).mp hu1F).2
            · exact congrArg Real.log ((hF_iff u2).mp hu2F).2
            · exact congrArg Real.log ((hF_iff u3).mp hu3F).2
          have hf0_uj : logRatio K 0 (uvec j.castSucc) = M := hcast j
          have hfq_uj : M - η < logRatio K q (uvec j.castSucc) := by
            have := (abs_lt.mp (hlog_close q hq_δ₂ (uvec j.castSucc) (huvec_n _))).1; linarith
          have hle_max : logRatio K q (uvec j.castSucc) ≤ logRatio K q v :=
            hvMax ⟨mem_closedBall_self hρcap.le, by simp [huvec_n]⟩
          have hD_le : D ≤ max D |c0| := le_max_left _ _
          linarith [hη_def]
      -- Local maximum on `S^{d-1}` → affine diameter by Lemma A3!
      have hv_dir : IsDiamDir K q v := by
        refine isDiamDir_of_isLocalMax_logRatio hK hq_int hv1 (r := ρcap - dist v (uvec j.castSucc))
          (by linarith) (fun y ⟨hyB, hyS⟩ => ?_)
        apply hvMax
        refine ⟨mem_closedBall.mpr ?_, hyS⟩
        have htri := dist_triangle y v (uvec j.castSucc)
        have h1 : dist y v < ρcap - dist v (uvec j.castSucc) := mem_ball.mp hyB
        linarith
      exact ⟨lineOf hv1, hcap_in_W j v hvCap hv1, (isRoot_iff_of_unit hv1).mpr hv_dir⟩
  choose rq hrq_W hrq_root using hex_in_W
  have hrq_inj : Function.Injective rq := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hW_disj i j hne) (hrq_W i) (hij ▸ hrq_W j)
  have hcap_q : {l : LineSpace d | IsRoot K q l}.encard ≤ 4 := by
    rw [encard_isRoot_eq hK hq_int]; exact hcap q hq_ball
  -- Any root at `q` must equal some `rq i` (otherwise 5 distinct roots contradict `encard ≤ 4`)
  have hroot_eq : ∀ ℓ : LineSpace d, IsRoot K q ℓ → ∃ i : Fin 4, ℓ = rq i := by
    intro ℓ hℓ
    by_contra hnot
    push Not at hnot
    have hnot_mem : ℓ ∉ Set.range rq := by rintro ⟨i, hi⟩; exact hnot i hi.symm
    have hsub : insert ℓ (Set.range rq) ⊆ {l : LineSpace d | IsRoot K q l} := by
      rintro l (rfl | ⟨i, rfl⟩)
      · exact hℓ
      · exact hrq_root i
    have h4 : (Set.range rq).encard = 4 := by rw [hrq_inj.encard_range]; simp
    have h5 : (5 : ℕ∞) ≤ {l : LineSpace d | IsRoot K q l}.encard := by
      calc (5 : ℕ∞) = (Set.range rq).encard + 1 := by rw [h4]; norm_num
        _ = (insert ℓ (Set.range rq)).encard := (Set.encard_insert_of_notMem hnot_mem).symm
        _ ≤ {l : LineSpace d | IsRoot K q l}.encard := Set.encard_le_encard hsub
    exact absurd (h5.trans hcap_q) (by decide)
  refine ⟨fun i => ⟨rq i, ⟨hrq_W i, hrq_root i⟩, fun ℓ ⟨hℓW, hℓr⟩ => ?_⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := hroot_eq ℓ hℓr
    by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim (Set.disjoint_left.mp (hW_disj i j hij) hℓW (hrq_W j))
  · intro ℓ hℓ
    obtain ⟨i, rfl⟩ := hroot_eq ℓ hℓ
    exact ⟨i, hrq_W i⟩

/-! ### Lemma B2: Midpoint set `D(ℓ)` and the continuum alternative -/

/-- Midpoint set `D(ℓ) = {a | a ± z/2 ∈ K}` of affine diameters of `K` parallel to `ℓ`. -/
def midpointSet (K : Set (E d)) (ℓ : LineSpace d) : Set (E d) :=
  {a : E d | ∃ (u : E d) (hu : ‖u‖ = 1), lineOf hu = ℓ ∧
    a + ((1 / 2 : ℝ) * chordLen K u) • u ∈ K ∧
    a - ((1 / 2 : ℝ) * chordLen K u) • u ∈ K}

theorem mem_midpointSet_iff_of_unit {K : Set (E d)} {u : E d} (hu : ‖u‖ = 1) {a : E d} :
    a ∈ midpointSet K (lineOf hu) ↔
      a + ((1 / 2 : ℝ) * chordLen K u) • u ∈ K ∧
      a - ((1 / 2 : ℝ) * chordLen K u) • u ∈ K := by
  constructor
  · rintro ⟨v, hv, heq, h1, h2⟩
    rcases (lineOf_eq_iff hv hu).mp heq with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [chordLen_neg, smul_neg] at h1 h2
      exact ⟨by simpa [sub_eq_add_neg] using h2, by simpa [sub_eq_add_neg] using h1⟩
  · intro ⟨h1, h2⟩
    exact ⟨u, hu, rfl, h1, h2⟩

theorem midpointSet_nonempty {K : Set (E d)} (hK : IsConvexBody K) (ℓ : LineSpace d) :
    (midpointSet K ℓ).Nonempty := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  have hℓ : lineOf hu = ℓ := Subtype.ext hP.symm
  obtain ⟨x, hxK, w, hwK, hxw⟩ := chordLen_mem_diffBody hK hu
  refine ⟨(1 / 2 : ℝ) • (x + w), ?_⟩
  rw [← hℓ, mem_midpointSet_iff_of_unit hu]
  have h1 : (1 / 2 : ℝ) • (x + w) + ((1 / 2 : ℝ) * chordLen K u) • u = x := by
    rw [mul_smul, hxw, smul_add, smul_sub]
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x := by rw [add_smul]; abel
      _ = x := by norm_num
  have h2 : (1 / 2 : ℝ) • (x + w) - ((1 / 2 : ℝ) * chordLen K u) • u = w := by
    rw [mul_smul, hxw, smul_add, smul_sub]
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w - ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • w := by rw [add_smul]; abel
      _ = w := by norm_num
  exact ⟨by rw [h1]; exact hxK, by rw [h2]; exact hwK⟩

theorem midpointSet_subset {K : Set (E d)} (hK : IsConvexBody K) (ℓ : LineSpace d) :
    midpointSet K ℓ ⊆ K := by
  rintro a ⟨u, hu, -, h1, h2⟩
  have hmid : (1 / 2 : ℝ) • (a + ((1 / 2 : ℝ) * chordLen K u) • u) +
      (1 / 2 : ℝ) • (a - ((1 / 2 : ℝ) * chordLen K u) • u) = a := by
    rw [smul_add, smul_sub]
    calc (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (((1 / 2 : ℝ) * chordLen K u) • u) +
          ((1 / 2 : ℝ) • a - (1 / 2 : ℝ) • (((1 / 2 : ℝ) * chordLen K u) • u))
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • a := by rw [add_smul]; abel
      _ = a := by norm_num
  rw [← hmid]
  exact hK.2.1 h1 h2 (by norm_num) (by norm_num) (by norm_num)

theorem midpointSet_convex {K : Set (E d)} (hK : IsConvexBody K) (ℓ : LineSpace d) :
    Convex ℝ (midpointSet K ℓ) := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  have hℓ : lineOf hu = ℓ := Subtype.ext hP.symm
  rw [← hℓ]
  intro a₁ h₁ a₂ h₂ α β hα hβ hαβ
  rw [mem_midpointSet_iff_of_unit hu] at h₁ h₂ ⊢
  set v := ((1 / 2 : ℝ) * chordLen K u) • u
  have hcomb1 : α • a₁ + β • a₂ + v = α • (a₁ + v) + β • (a₂ + v) := by
    simp only [smul_add]
    calc α • a₁ + β • a₂ + v = α • a₁ + β • a₂ + (α + β) • v := by rw [hαβ, one_smul]
      _ = α • a₁ + α • v + (β • a₂ + β • v) := by rw [add_smul]; abel
  have hcomb2 : α • a₁ + β • a₂ - v = α • (a₁ - v) + β • (a₂ - v) := by
    simp only [smul_sub]
    calc α • a₁ + β • a₂ - v = α • a₁ + β • a₂ - (α + β) • v := by rw [hαβ, one_smul]
      _ = α • a₁ - α • v + (β • a₂ - β • v) := by rw [add_smul]; abel
  exact ⟨hcomb1 ▸ hK.2.1 h₁.1 h₂.1 hα hβ hαβ, hcomb2 ▸ hK.2.1 h₁.2 h₂.2 hα hβ hαβ⟩

theorem midpointSet_closed_graph {K : Set (E d)} (hK : IsConvexBody K) :
    IsClosed {p : LineSpace d × E d | p.2 ∈ midpointSet K p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨ℓ, a⟩ hnot
  obtain ⟨u₀, hu₀, hP⟩ := ℓ.2
  have hℓ_eq : ℓ = lineOf hu₀ := Subtype.ext hP
  have hproj_ne : lineProj ℓ u₀ ≠ 0 := by
    rw [lineProj_self_of_unit ℓ hu₀ hℓ_eq]
    intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  set U := {l : LineSpace d | lineProj l u₀ ≠ 0}
  have hU_open : IsOpen U := isOpen_lineProj_ne_zero u₀
  let f1 : LineSpace d × E d → E d := fun p =>
    p.2 + ((1 / 2 : ℝ) * chordLen K (localUnit u₀ p.1)) • localUnit u₀ p.1
  let f2 : LineSpace d × E d → E d := fun p =>
    p.2 - ((1 / 2 : ℝ) * chordLen K (localUnit u₀ p.1)) • localUnit u₀ p.1
  have hlu : ContinuousOn (fun p : LineSpace d × E d => localUnit u₀ p.1) (U ×ˢ Set.univ) :=
    (localUnit_continuousOn u₀).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hL : ContinuousOn (fun p : LineSpace d × E d => chordLen K (localUnit u₀ p.1))
      (U ×ˢ Set.univ) :=
    (chordLen_continuousOn hK).comp hlu (fun p hp => by simp [localUnit_norm hp.1])
  have hf1 : ContinuousOn f1 (U ×ˢ Set.univ) :=
    continuous_snd.continuousOn.add ((continuousOn_const.mul hL).smul hlu)
  have hf2 : ContinuousOn f2 (U ×ˢ Set.univ) :=
    continuous_snd.continuousOn.sub ((continuousOn_const.mul hL).smul hlu)
  have hopen1 : IsOpen ((U ×ˢ Set.univ) ∩ f1 ⁻¹' Kᶜ) :=
    hf1.isOpen_inter_preimage (hU_open.prod isOpen_univ) hK.isClosed.isOpen_compl
  have hopen2 : IsOpen ((U ×ˢ Set.univ) ∩ f2 ⁻¹' Kᶜ) :=
    hf2.isOpen_inter_preimage (hU_open.prod isOpen_univ) hK.isClosed.isOpen_compl
  have hnot_both : f1 (ℓ, a) ∉ K ∨ f2 (ℓ, a) ∉ K := by
    by_contra hboth; push Not at hboth
    apply hnot
    exact ⟨localUnit u₀ ℓ, localUnit_norm hproj_ne, lineOf_localUnit hproj_ne, hboth.1, hboth.2⟩
  refine ⟨((U ×ˢ Set.univ) ∩ f1 ⁻¹' Kᶜ) ∪ ((U ×ˢ Set.univ) ∩ f2 ⁻¹' Kᶜ), ?_,
    hopen1.union hopen2, ?_⟩
  · rintro ⟨ℓ', a'⟩ (⟨⟨hℓ'U, _⟩, h1⟩ | ⟨⟨hℓ'U, _⟩, h2⟩) hmem
    · have hlu_n := localUnit_norm hℓ'U
      have hmem' : a' ∈ midpointSet K (lineOf hlu_n) := by rw [lineOf_localUnit hℓ'U]; exact hmem
      have hm := (mem_midpointSet_iff_of_unit hlu_n).mp hmem'
      exact h1 hm.1
    · have hlu_n := localUnit_norm hℓ'U
      have hmem' : a' ∈ midpointSet K (lineOf hlu_n) := by rw [lineOf_localUnit hℓ'U]; exact hmem
      have hm := (mem_midpointSet_iff_of_unit hlu_n).mp hmem'
      exact h2 hm.2
  · rcases hnot_both with h1 | h2
    · exact Or.inl ⟨⟨hproj_ne, Set.mem_univ _⟩, h1⟩
    · exact Or.inr ⟨⟨hproj_ne, Set.mem_univ _⟩, h2⟩

theorem midpointSet_isCompact {K : Set (E d)} (hK : IsConvexBody K) (ℓ : LineSpace d) :
    IsCompact (midpointSet K ℓ) := by
  have hcl : IsClosed (midpointSet K ℓ) :=
    (midpointSet_closed_graph hK).preimage (continuous_const.prodMk continuous_id)
  exact hK.1.of_isClosed_subset hcl (midpointSet_subset hK ℓ)

/-- Equation (2) of Lemma B2: for `a ∈ D(ℓ)` and `q ∈ interior K`, `q` lies on the diameter
centered at `a` iff `Q_ℓ a = Q_ℓ q`. -/
theorem mem_diam_iff_perpProj_eq {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) {u : E d} (hu : ‖u‖ = 1)
    {a : E d} (ha : a ∈ midpointSet K (lineOf hu)) :
    q ∈ segment ℝ (a + ((1 / 2 : ℝ) * chordLen K u) • u) (a - ((1 / 2 : ℝ) * chordLen K u) • u) ↔
      perpProj (lineOf hu) a = perpProj (lineOf hu) q := by
  obtain ⟨hxK, hwK⟩ := (mem_midpointSet_iff_of_unit hu).mp ha
  set L := chordLen K u
  set x := a + ((1 / 2 : ℝ) * L) • u
  set w := a - ((1 / 2 : ℝ) * L) • u
  have hL_pos : 0 < L := chordLen_pos hK hu
  have hxw : x - w = L • u := by
    simp only [x, w]
    calc a + ((1 / 2 : ℝ) * L) • u - (a - ((1 / 2 : ℝ) * L) • u)
        = ((1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L) • u := by rw [add_smul]; abel
      _ = L • u := by congr 1; ring
  constructor
  · rintro ⟨α, β, -, -, hαβ, hq_eq⟩
    have hdiff : q - a = ((α - β) * ((1 / 2 : ℝ) * L)) • u := by
      rw [← hq_eq]
      simp only [x, w, smul_add, smul_sub, smul_smul]
      calc α • a + (α * (1 / 2 * L)) • u + (β • a - (β * (1 / 2 * L)) • u) - a
          = (α + β) • a - a + ((α - β) * (1 / 2 * L)) • u := by
              rw [add_smul, sub_mul, sub_smul]; abel
        _ = ((α - β) * (1 / 2 * L)) • u := by rw [hαβ, one_smul, sub_self, zero_add]
    have hperp : perpProj (lineOf hu) (q - a) = 0 := by
      rw [hdiff]
      simp only [perpProj, lineOf, rankOne_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, sub_self]
    have : perpProj (lineOf hu) q - perpProj (lineOf hu) a = 0 := by
      simp only [perpProj, map_sub] at hperp ⊢
      rw [← hperp]; abel
    exact (sub_eq_zero.mp this).symm
  · intro hperp_eq
    have hqa_on_line : a - q = lineProj (lineOf hu) (a - q) := by
      have h1 : perpProj (lineOf hu) (a - q) = 0 := by
        simp only [perpProj, map_sub] at hperp_eq ⊢
        have : (a - (lineOf hu).1 a) - (q - (lineOf hu).1 q) = 0 := sub_eq_zero.mpr hperp_eq
        simpa [sub_sub_sub_comm] using this
      exact sub_eq_zero.mp h1
    set s := ⟪u, a - q⟫
    have haq : a = q + s • u := by
      have h2 : a - q = s • u := by
        simpa [lineProj, lineOf, rankOne_apply, s] using hqa_on_line
      exact eq_add_of_sub_eq' h2
    -- `x = q + (s + L/2) • u` and `w = q + (s - L/2) • u` both lie in `K`
    have hx_q : x = q + (s + (1 / 2 : ℝ) * L) • u := by
      simp only [x, haq, add_smul, add_assoc]
    have hw_q : w = q + ((1 / 2 : ℝ) * L - s) • (-u) := by
      simp only [w, haq, smul_neg, sub_smul]
      abel
    have hsum_le := radialLen_add_neg_le_chordLen hK hq hu
    -- Show `0 ≤ s + L/2` and `0 ≤ L/2 - s`, hence `q ∈ segment ℝ x w`
    have hs1 : 0 ≤ s + (1 / 2 : ℝ) * L := by
      by_contra hneg; push Not at hneg
      have hgt : L < (1 / 2 : ℝ) * L - s := by linarith
      have hle := le_radialLen_of_mem hK.1 (by simpa using hu : ‖-u‖ = 1) (by linarith) (hw_q ▸ hwK)
      have hr1 := radialLen_pos hK hq hu
      linarith
    have hs2 : 0 ≤ (1 / 2 : ℝ) * L - s := by
      by_contra hneg; push Not at hneg
      have hgt : L < s + (1 / 2 : ℝ) * L := by linarith
      have hle := le_radialLen_of_mem hK.1 hu (by linarith) (hx_q ▸ hxK)
      have hr2 := radialLen_pos hK hq (by simpa using hu : ‖-u‖ = 1)
      linarith
    refine ⟨((1 / 2 : ℝ) * L - s) / L, (s + (1 / 2 : ℝ) * L) / L,
      div_nonneg hs2 hL_pos.le, div_nonneg hs1 hL_pos.le, ?_, ?_⟩
    · field_simp [hL_pos.ne']; ring
    · rw [hx_q, hw_q]
      simp only [smul_add, smul_neg, smul_smul]
      have hcoeff : ((1 / 2 : ℝ) * L - s) / L + (s + (1 / 2 : ℝ) * L) / L = 1 := by
        field_simp [hL_pos.ne']; ring
      have hzero : (((1 / 2 : ℝ) * L - s) / L * (s + (1 / 2 : ℝ) * L)) • u +
          -(((s + (1 / 2 : ℝ) * L) / L * ((1 / 2 : ℝ) * L - s)) • u) = 0 := by
        have : ((1 / 2 : ℝ) * L - s) / L * (s + (1 / 2 : ℝ) * L) =
            (s + (1 / 2 : ℝ) * L) / L * ((1 / 2 : ℝ) * L - s) := by ring
        rw [this, add_neg_cancel]
      calc (((1 / 2 : ℝ) * L - s) / L) • q + (((1 / 2 : ℝ) * L - s) / L * (s + (1 / 2 : ℝ) * L)) • u +
            (((s + (1 / 2 : ℝ) * L) / L) • q + -(((s + (1 / 2 : ℝ) * L) / L * ((1 / 2 : ℝ) * L - s)) • u))
          = (((1 / 2 : ℝ) * L - s) / L + (s + (1 / 2 : ℝ) * L) / L) • q +
            ((((1 / 2 : ℝ) * L - s) / L * (s + (1 / 2 : ℝ) * L)) • u +
              -(((s + (1 / 2 : ℝ) * L) / L * ((1 / 2 : ℝ) * L - s)) • u)) := by
              rw [add_smul]; abel
        _ = q := by rw [hcoeff, hzero, one_smul, add_zero]

/-- Characterization of `IsRoot K q ℓ` via `midpointSet K ℓ` and `perpProj ℓ`. -/
theorem isRoot_iff_exists_midpoint_perpProj {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) (ℓ : LineSpace d) :
    IsRoot K q ℓ ↔ ∃ a ∈ midpointSet K ℓ, perpProj ℓ a = perpProj ℓ q := by
  obtain ⟨u, hu, hP⟩ := ℓ.2
  have hℓ : lineOf hu = ℓ := Subtype.ext hP.symm
  rw [← hℓ, isRoot_iff_of_unit hu]
  set L := chordLen K u
  have hL_pos : 0 < L := chordLen_pos hK hu
  constructor
  · rintro ⟨-, hsum⟩
    have hu' : ‖-u‖ = 1 := by simpa using hu
    set x := q + radialLen K q u • u
    set w := q + radialLen K q (-u) • (-u)
    set a := (1 / 2 : ℝ) • (x + w)
    have hxw : x - w = L • u := by
      calc x - w = radialLen K q u • u + radialLen K q (-u) • u := by
            simp only [x, w, smul_neg]; abel
        _ = (radialLen K q u + radialLen K q (-u)) • u := (add_smul _ _ _).symm
        _ = L • u := by rw [hsum]
    have ha_mem : a ∈ midpointSet K (lineOf hu) := by
      rw [mem_midpointSet_iff_of_unit hu]
      have h1 : a + ((1 / 2 : ℝ) * L) • u = x := by
        simp only [a, mul_smul, ← hxw, smul_add, smul_sub]
        calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
            = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x := by rw [add_smul]; abel
          _ = x := by norm_num
      have h2 : a - ((1 / 2 : ℝ) * L) • u = w := by
        simp only [a, mul_smul, ← hxw, smul_add, smul_sub]
        calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w - ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
            = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • w := by rw [add_smul]; abel
          _ = w := by norm_num
      exact ⟨h1 ▸ radialLen_mem hK hq hu, h2 ▸ radialLen_mem hK hq hu'⟩
    refine ⟨a, ha_mem, (mem_diam_iff_perpProj_eq hK hq hu ha_mem).mp ?_⟩
    have h1 : a + ((1 / 2 : ℝ) * L) • u = x := by
      simp only [a, mul_smul, ← hxw, smul_add, smul_sub]
      calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x := by rw [add_smul]; abel
        _ = x := by norm_num
    have h2 : a - ((1 / 2 : ℝ) * L) • u = w := by
      simp only [a, mul_smul, ← hxw, smul_add, smul_sub]
      calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w - ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • w)
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • w := by rw [add_smul]; abel
        _ = w := by norm_num
    rw [h1, h2]
    exact (diamSeg_mem_affineDiameters_through hK hq ⟨hu, hsum⟩).2
  · rintro ⟨a, ha, hperp⟩
    have hq_seg := (mem_diam_iff_perpProj_eq hK hq hu ha).mpr hperp
    obtain ⟨hxK, hwK⟩ := (mem_midpointSet_iff_of_unit hu).mp ha
    set x := a + ((1 / 2 : ℝ) * L) • u
    set w := a - ((1 / 2 : ℝ) * L) • u
    have hxw : x - w = L • u := by
      simp only [x, w]
      calc a + ((1 / 2 : ℝ) * L) • u - (a - ((1 / 2 : ℝ) * L) • u)
          = ((1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L) • u := by rw [add_smul]; abel
        _ = L • u := by congr 1; ring
    have had : IsAffineDiameter K x w :=
      (isAffineDiameter_iff_chordLen hK hxK hwK hu hL_pos hxw).mpr rfl
    have hS : segment ℝ x w ∈ {S ∈ affineDiameters K | q ∈ S} := ⟨⟨x, w, had, rfl⟩, hq_seg⟩
    obtain ⟨v, hv_dir, hseg_eq⟩ := exists_isDiamDir_of_mem_affineDiameters hK hq hS
    -- Show `v = ±u`, hence `IsDiamDir K q u`
    have hx_in : x ∈ diamSeg K q v := hseg_eq ▸ left_mem_segment _ _ _
    have hw_in : w ∈ diamSeg K q v := hseg_eq ▸ right_mem_segment _ _ _
    rcases hx_in with ⟨α₁, β₁, -, -, h1, hx_e⟩
    rcases hw_in with ⟨α₂, β₂, -, -, h2, hw_e⟩
    have hlin : L • u = ((α₁ - α₂) * radialLen K q v - (β₁ - β₂) * radialLen K q (-v)) • v := by
      rw [← hxw, ← hx_e, ← hw_e]
      simp only [smul_add, smul_neg, smul_smul]
      have hq1 : (α₁ + β₁) • q = q := by rw [h1, one_smul]
      have hq2 : (α₂ + β₂) • q = q := by rw [h2, one_smul]
      calc α₁ • q + (α₁ * radialLen K q v) • v + (β₁ • q + -((β₁ * radialLen K q (-v)) • v)) -
            (α₂ • q + (α₂ * radialLen K q v) • v + (β₂ • q + -((β₂ * radialLen K q (-v)) • v)))
          = ((α₁ + β₁) • q - (α₂ + β₂) • q) +
            ((α₁ - α₂) * radialLen K q v - (β₁ - β₂) * radialLen K q (-v)) • v := by
              simp only [add_smul, sub_smul, sub_mul]; abel
        _ = ((α₁ - α₂) * radialLen K q v - (β₁ - β₂) * radialLen K q (-v)) • v := by
              rw [hq1, hq2, sub_self, zero_add]
    set c := (α₁ - α₂) * radialLen K q v - (β₁ - β₂) * radialLen K q (-v)
    have hnorm := congrArg norm hlin
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hL_pos.le, Real.norm_eq_abs, hu, hv_dir.1,
      mul_one, mul_one] at hnorm
    rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩
    · have hcL : c = L := by linarith
      rw [hcL] at hlin
      have huv : u = v := smul_right_injective (E d) hL_pos.ne' hlin
      exact huv ▸ hv_dir
    · have hcL : c = -L := by linarith
      rw [hcL, neg_smul, ← smul_neg] at hlin
      have huv : u = -v := smul_right_injective (E d) hL_pos.ne' hlin
      exact huv ▸ isDiamDir_neg.mpr hv_dir

/-- **Lemma B2 continuum alternative:** if `D(ℓ)` has two distinct midpoints and one of its
diameters meets an open set `U ⊆ interior K`, then some point of `U` lies on infinitely many
affine diameters. -/
theorem continuum_alternative {K : Set (E d)} (hK : IsConvexBody K)
    {U : Set (E d)} (hU_open : IsOpen U) (hU_sub : U ⊆ interior K)
    {u : E d} (hu : ‖u‖ = 1) {a₁ a₂ : E d}
    (ha₁ : a₁ ∈ midpointSet K (lineOf hu)) (ha₂ : a₂ ∈ midpointSet K (lineOf hu)) (hne : a₁ ≠ a₂)
    {q₀ : E d} (hq₀U : q₀ ∈ U)
    (hq₀_seg : q₀ ∈ segment ℝ (a₁ + ((1 / 2 : ℝ) * chordLen K u) • u)
      (a₁ - ((1 / 2 : ℝ) * chordLen K u) • u)) :
    ∃ q ∈ U, {S ∈ affineDiameters K | q ∈ S}.encard = ⊤ := by
  set L := chordLen K u
  have hL_pos : 0 < L := chordLen_pos hK hu
  set z := L • u
  set x := a₁ + ((1 / 2 : ℝ) * L) • u
  set w := a₁ - ((1 / 2 : ℝ) * L) • u
  set h := a₂ - a₁
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨hxK, hwK⟩ := (mem_midpointSet_iff_of_unit hu).mp ha₁
  obtain ⟨hxhK, hwhK⟩ := (mem_midpointSet_iff_of_unit hu).mp ha₂
  have hxh_eq : x + h = a₂ + ((1 / 2 : ℝ) * L) • u := by simp only [x, h]; abel
  have hwh_eq : w + h = a₂ - ((1 / 2 : ℝ) * L) • u := by simp only [w, h]; abel
  rw [← hxh_eq] at hxhK; rw [← hwh_eq] at hwhK
  -- Supporting normal `n` of `K - K` at `z = L • u`
  have hD := isConvexBody_diffBody hK
  have hz_front : z ∈ frontier (diffBody K) := by
    simpa [z, L, chordLen] using radialLen_mem_frontier hD.1 hD.2 hu
  obtain ⟨n, hn, hnsup⟩ := exists_unit_support_of_mem_frontier hD.1.1 hD.1.2.1 hD.1.nonempty hz_front
  have hnz_pos : 0 < ⟪n, z⟫ := by
    rw [hnsup]; simpa using inner_lt_supportFn_of_mem_interior hD.1 hD.2 hn
  have hxw : x - w = z := by
    simp only [x, w, z]
    calc a₁ + ((1 / 2 : ℝ) * L) • u - (a₁ - ((1 / 2 : ℝ) * L) • u)
        = ((1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L) • u := by rw [add_smul]; abel
      _ = L • u := by congr 1; ring
  have hnx : ⟪n, x⟫ = supportFn K n := by
    have h1 := inner_le_supportFn hK.1 hK.nonempty (n := n) hxK
    have h2 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hwK
    rw [inner_neg_left] at h2
    have h3 : ⟪n, x⟫ - ⟪n, w⟫ = supportFn K n + supportFn K (-n) := by
      rw [← inner_sub_right, hxw, hnsup, supportFn_diffBody hK]
    linarith
  have hnw : ⟪n, w⟫ = -supportFn K (-n) := by
    have h3 : ⟪n, x⟫ - ⟪n, w⟫ = supportFn K n + supportFn K (-n) := by
      rw [← inner_sub_right, hxw, hnsup, supportFn_diffBody hK]
    linarith
  have hnxh : ⟪n, x + h⟫ = supportFn K n := by
    have hxw2 : (x + h) - (w + h) = z := by simpa using hxw
    have h1 := inner_le_supportFn hK.1 hK.nonempty (n := n) hxhK
    have h2 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hwhK
    rw [inner_neg_left] at h2
    have h3 : ⟪n, x + h⟫ - ⟪n, w + h⟫ = supportFn K n + supportFn K (-n) := by
      rw [← inner_sub_right, hxw2, hnsup, supportFn_diffBody hK]
    linarith
  have hnh : ⟪n, h⟫ = 0 := by
    rw [inner_add_right] at hnxh; linarith
  -- `q₀ = λ • x + (1 - λ) • w` with `0 < λ < 1`
  rcases hq₀_seg with ⟨lam, μ, hlam0, hμ0, hlamμ, hq₀_eq⟩
  have hμ_eq : μ = 1 - lam := by linarith
  subst hμ_eq
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam0 with rfl | hpos
    · exfalso
      have hq₀w : q₀ = w := by simpa using hq₀_eq.symm
      have hlt := inner_lt_supportFn_of_mem_interior hK (hU_sub hq₀U) (by simpa using hn : ‖-n‖ = 1)
      rw [hq₀w, inner_neg_left, hnw] at hlt; linarith
    · exact hpos
  have hlam_lt1 : lam < 1 := by
    rcases eq_or_lt_of_le hμ0 with h0 | hpos
    · exfalso
      have hlam1 : lam = 1 := by linarith
      have hq₀x : q₀ = x := by simpa [hlam1] using hq₀_eq.symm
      have hlt := inner_lt_supportFn_of_mem_interior hK (hU_sub hq₀U) hn
      rw [hq₀x, hnx] at hlt; linarith
    · linarith
  -- Pick `t ∈ (0, 1)` so that `q₀ + t • h ∈ U`
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.mp hU_open q₀ hq₀U
  set t := min (1 / 2 : ℝ) (r₀ / (2 * (‖h‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set q := q₀ + t • h
  have hqU : q ∈ U := by
    apply hballU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht2 : t ≤ r₀ / (2 * (‖h‖ + 1)) := min_le_right _ _
    have hstep : t * (‖h‖ + 1) ≤ r₀ / 2 := by
      have := mul_le_mul_of_nonneg_right ht2 (by positivity : (0 : ℝ) ≤ ‖h‖ + 1)
      have hrew : r₀ / (2 * (‖h‖ + 1)) * (‖h‖ + 1) = r₀ / 2 := by
        field_simp [(by positivity : (‖h‖ + 1 : ℝ) ≠ 0)]
      linarith
    nlinarith [norm_nonneg h]
  refine ⟨q, hqU, ?_⟩
  -- For `|s| < min t (1 - t)`, produce a continuum of pairwise non-antipodal affine diameters
  set δs := min t (1 - t)
  have hδs : 0 < δs := lt_min ht_pos (by linarith)
  let I_s : Set ℝ := Set.Ioo (-δs) δs
  have hIs_inf : I_s.Infinite := Set.Ioo_infinite (by linarith)
  let dir : ℝ → E d := fun s => ‖z + s • h‖⁻¹ • (z + s • h)
  have hzh_ne : ∀ s : ℝ, z + s • h ≠ 0 := fun s h0 => by
    have := congrArg (fun v => ⟪n, v⟫) h0
    simp only [inner_add_right, inner_smul_right, hnh, mul_zero, add_zero, inner_zero_right] at this
    linarith
  have hdir_norm : ∀ s : ℝ, ‖dir s‖ = 1 := fun s => by
    simp only [dir, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzh_ne s))
  have hdir_inj : Set.InjOn dir I_s := by
    intro s₁ _ s₂ _ heq
    have hsc : z + s₁ • h = (‖z + s₁ • h‖ / ‖z + s₂ • h‖) • (z + s₂ • h) := by
      have h1 := congrArg (‖z + s₁ • h‖ • ·) heq
      simp only [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzh_ne s₁)), one_smul] at h1
      simpa only [div_eq_mul_inv] using h1
    have hdot := congrArg (fun v => ⟪n, v⟫) hsc
    simp only [inner_add_right, inner_smul_right, hnh, mul_zero, add_zero] at hdot
    have hratio : ‖z + s₁ • h‖ / ‖z + s₂ • h‖ = 1 := by nlinarith
    rw [hratio, one_smul] at hsc
    have hsh : (s₁ - s₂) • h = 0 := by
      have : s₁ • h = s₂ • h := add_left_cancel hsc
      rw [sub_smul, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsh).resolve_right hh_ne)
  have hdir_no_anti : ∀ u₁ ∈ dir '' I_s, ∀ u₂ ∈ dir '' I_s, u₁ ≠ -u₂ := by
    rintro _ ⟨s₁, _, rfl⟩ _ ⟨s₂, _, rfl⟩ heq
    have hdot := congrArg (fun v => ⟪n, v⟫) heq
    simp only [dir, inner_neg_right, inner_smul_right, inner_add_right, hnh, mul_zero, add_zero] at hdot
    have hp1 : 0 < ‖z + s₁ • h‖⁻¹ * ⟪n, z⟫ :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hzh_ne s₁))) hnz_pos
    have hp2 : 0 < ‖z + s₂ • h‖⁻¹ * ⟪n, z⟫ :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hzh_ne s₂))) hnz_pos
    linarith
  refine encard_eq_top_of_infinite_diamDirs hK (hU_sub hqU) (hIs_inf.image hdir_inj) ?_ hdir_no_anti
  rintro _ ⟨s, hs, rfl⟩
  have hs_lo : -δs < s := hs.1
  have hs_hi : s < δs := hs.2
  have hδs_t : δs ≤ t := min_le_left _ _
  have hδs_1t : δs ≤ 1 - t := min_le_right _ _
  set αs := t + (1 - lam) * s
  set βs := t - lam * s
  have hαs_0 : 0 ≤ αs := by nlinarith
  have hαs_1 : αs ≤ 1 := by nlinarith
  have hβs_0 : 0 ≤ βs := by nlinarith
  have hβs_1 : βs ≤ 1 := by nlinarith
  set xs := x + αs • h
  set ws := w + βs • h
  have hxsK : xs ∈ K := by
    have : (1 - αs) • x + αs • (x + h) = xs := by
      simp only [xs, sub_smul, one_smul, smul_add]; abel
    rw [← this]
    exact hK.2.1 hxK hxhK (by linarith) hαs_0 (by ring)
  have hwsK : ws ∈ K := by
    have : (1 - βs) • w + βs • (w + h) = ws := by
      simp only [ws, sub_smul, one_smul, smul_add]; abel
    rw [← this]
    exact hK.2.1 hwK hwhK (by linarith) hβs_0 (by ring)
  have hxs_n : ⟪n, xs⟫ = supportFn K n := by
    simp only [xs, inner_add_right, inner_smul_right, hnh, mul_zero, add_zero, hnx]
  have hws_n : ⟪n, ws⟫ = -supportFn K (-n) := by
    simp only [ws, inner_add_right, inner_smul_right, hnh, mul_zero, add_zero, hnw]
  have had : IsAffineDiameter K xs ws := by
    refine ⟨hxsK, hwsK, innerSL ℝ n, ?_, fun v hv => ?_⟩
    · simp only [innerSL_apply_apply, hxs_n, hws_n]
      have hpos : 0 < supportFn K n + supportFn K (-n) := by
        rw [← supportFn_diffBody hK, ← hnsup]; exact hnz_pos
      linarith
    · simp only [innerSL_apply_apply, hxs_n, hws_n]
      have h1 := inner_le_supportFn hK.1 hK.nonempty (n := n) hv
      have h2 := inner_le_supportFn hK.1 hK.nonempty (n := -n) hv
      rw [inner_neg_left] at h2
      exact ⟨by linarith, h1⟩
  have hxs_ws : xs - ws = ‖z + s • h‖ • dir s := by
    have hdiff : xs - ws = z + s • h := by
      simp only [xs, ws, αs, βs]
      have h1 : (t + (1 - lam) * s) - (t - lam * s) = s := by ring
      calc x + (t + (1 - lam) * s) • h - (w + (t - lam * s) • h)
          = (x - w) + ((t + (1 - lam) * s) - (t - lam * s)) • h := by
              simp only [add_smul, sub_smul]; abel
        _ = z + s • h := by rw [hxw, h1]
    rw [hdiff]
    simp only [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzh_ne s)), one_smul]
  have hL_eq : ‖z + s • h‖ = chordLen K (dir s) :=
    (isAffineDiameter_iff_chordLen hK hxsK hwsK (hdir_norm s)
      (norm_pos_iff.mpr (hzh_ne s)) hxs_ws).mp had
  have hq_comb : lam • xs + (1 - lam) • ws = q := by
    simp only [xs, ws, αs, βs, q, ← hq₀_eq, smul_add, smul_smul]
    have h1 : lam * (t + (1 - lam) * s) + (1 - lam) * (t - lam * s) = t := by ring
    calc lam • x + (lam * (t + (1 - lam) * s)) • h +
          ((1 - lam) • w + ((1 - lam) * (t - lam * s)) • h)
        = (lam • x + (1 - lam) • w) +
          (lam * (t + (1 - lam) * s) + (1 - lam) * (t - lam * s)) • h := by rw [add_smul]; abel
      _ = lam • x + (1 - lam) • w + t • h := by rw [h1]
  -- Extract `IsDiamDir K q (dir s)` from `had` and `q ∈ segment ℝ xs ws`
  have hq_seg : q ∈ segment ℝ xs ws :=
    ⟨lam, 1 - lam, hlam_pos.le, by linarith, by ring, hq_comb⟩
  have hS : segment ℝ xs ws ∈ {S ∈ affineDiameters K | q ∈ S} := ⟨⟨xs, ws, had, rfl⟩, hq_seg⟩
  obtain ⟨v, hv_dir, hseg_eq⟩ := exists_isDiamDir_of_mem_affineDiameters hK (hU_sub hqU) hS
  -- Show `v = ± dir s`
  have hxs_in : xs ∈ diamSeg K q v := hseg_eq ▸ left_mem_segment _ _ _
  have hws_in : ws ∈ diamSeg K q v := hseg_eq ▸ right_mem_segment _ _ _
  rcases hxs_in with ⟨a1, b1, -, -, hab1, h1⟩
  rcases hws_in with ⟨a2, b2, -, -, hab2, h2⟩
  set c := (a1 - a2) * radialLen K q v - (b1 - b2) * radialLen K q (-v)
  have hlin : ‖z + s • h‖ • dir s = c • v := by
    rw [← hxs_ws, ← h1, ← h2]
    simp only [smul_add, smul_neg, smul_smul, c]
    have hq1 : (a1 + b1) • q = q := by rw [hab1, one_smul]
    have hq2 : (a2 + b2) • q = q := by rw [hab2, one_smul]
    calc a1 • q + (a1 * radialLen K q v) • v + (b1 • q + -((b1 * radialLen K q (-v)) • v)) -
          (a2 • q + (a2 * radialLen K q v) • v + (b2 • q + -((b2 * radialLen K q (-v)) • v)))
        = ((a1 + b1) • q - (a2 + b2) • q) +
          ((a1 - a2) * radialLen K q v - (b1 - b2) * radialLen K q (-v)) • v := by
            simp only [add_smul, sub_smul, sub_mul]; abel
      _ = ((a1 - a2) * radialLen K q v - (b1 - b2) * radialLen K q (-v)) • v := by
            rw [hq1, hq2, sub_self, zero_add]
  have hn_eq := congrArg norm hlin
  rw [norm_smul, hdir_norm s, mul_one, norm_smul, hv_dir.1, mul_one, norm_norm, Real.norm_eq_abs] at hn_eq
  rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩
  · have hc_eq : c = ‖z + s • h‖ := by linarith
    rw [hc_eq] at hlin
    exact (smul_right_injective (E d) (norm_ne_zero_iff.mpr (hzh_ne s)) hlin) ▸ hv_dir
  · have hc_eq : c = -‖z + s • h‖ := by linarith
    rw [hc_eq, neg_smul, ← smul_neg] at hlin
    exact (smul_right_injective (E d) (norm_ne_zero_iff.mpr (hzh_ne s)) hlin) ▸ isDiamDir_neg.mpr hv_dir

/-! ### Lemma B3: Single-valued continuous midpoint neighborhoods -/

/-- Upper semicontinuity of `midpointSet K` from closed graph and compactness of `K`. -/
theorem midpointSet_usc {K : Set (E d)} (hK : IsConvexBody K) (ℓ₀ : LineSpace d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ ∈ ball ℓ₀ δ, ∀ a ∈ midpointSet K ℓ,
      ∃ a₀ ∈ midpointSet K ℓ₀, dist a a₀ < ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ la : LineSpace d × E d,
      dist la.1 ℓ₀ < 1 / ((k : ℝ) + 1) ∧ la.2 ∈ midpointSet K la.1 ∧
      ∀ a₀ ∈ midpointSet K ℓ₀, ε ≤ dist la.2 a₀ := by
    intro k
    obtain ⟨ℓ, hℓ, a, ha, hfar⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(ℓ, a), mem_ball.mp hℓ, ha, hfar⟩
  choose la hla_dist hla_mem hla_far using hseq
  have haK : ∀ k, (la k).2 ∈ K := fun k => midpointSet_subset hK _ (hla_mem k)
  obtain ⟨a₀, -, φ, hφ_mono, hφ_lim⟩ := hK.1.tendsto_subseq haK
  have hℓ_lim : Tendsto (fun k => (la (φ k)).1) atTop (𝓝 ℓ₀) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hla_dist (φ k)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1)
    linarith
  have ha₀_mem : a₀ ∈ midpointSet K ℓ₀ :=
    (midpointSet_closed_graph hK).mem_of_tendsto (hℓ_lim.prodMk_nhds hφ_lim)
      (Eventually.of_forall fun k => hla_mem (φ k))
  have hdist_lim : Tendsto (fun k => dist (la (φ k)).2 a₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hge : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hla_far (φ k) a₀ ha₀_mem)
  linarith

/-- **Lemma B3 (Single-valued neighborhoods):** Under (1), there exist pairwise disjoint open
neighborhoods `V i` of the four roots and a map `a : LineSpace d → E d` continuous on `⋃ i, V i`
such that `midpointSet K ℓ = {a ℓ}` for all `ℓ ∈ ⋃ i, V i`. -/
theorem single_valued_neighborhoods {K : Set (E d)} (hK : IsConvexBody K)
    {rU : ℝ} (hrU : 0 < rU) (hU_sub : ball (0 : E d) rU ⊆ interior K)
    (hcap : ∀ q ∈ ball (0 : E d) rU, {S ∈ affineDiameters K | q ∈ S}.encard ≤ 4)
    {roots : Fin 4 → LineSpace d} (hroots_inj : Function.Injective roots)
    (hroots_root : ∀ i : Fin 4, IsRoot K 0 (roots i)) :
    ∃ (V : Fin 4 → Set (LineSpace d)) (a : LineSpace d → E d),
      (∀ i, IsOpen (V i)) ∧ (∀ i, roots i ∈ V i) ∧
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i, ∀ ℓ ∈ V i, midpointSet K ℓ = {a ℓ}) ∧
      ContinuousOn a (⋃ i, V i) := by
  have h0_int : (0 : E d) ∈ interior K := hU_sub (mem_ball_self hrU)
  -- Helper: any `ℓ` whose diameter meets `ball 0 rU` has singleton `midpointSet K ℓ`
  have hsingleton_of_hits : ∀ (u : E d) (hu : ‖u‖ = 1) (a : E d),
      a ∈ midpointSet K (lineOf hu) →
      (∃ q ∈ ball (0 : E d) rU,
        q ∈ segment ℝ (a + ((1 / 2 : ℝ) * chordLen K u) • u)
          (a - ((1 / 2 : ℝ) * chordLen K u) • u)) →
      midpointSet K (lineOf hu) = {a} := by
    intro u hu a ha ⟨q₀, hq₀U, hq₀_seg⟩
    ext b
    simp only [mem_singleton_iff]
    constructor
    · intro hb
      by_contra hba
      obtain ⟨q, hqU, htop⟩ :=
        continuum_alternative hK isOpen_ball hU_sub hu ha hb (Ne.symm hba) hq₀U hq₀_seg
      have h4 := hcap q hqU
      rw [htop] at h4
      exact absurd h4 (by decide)
    · rintro rfl; exact ha
  -- At each root `roots i`, find an open neighborhood where every diameter meets `ball 0 rU`
  have hnear : ∀ i : Fin 4, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ℓ ∈ ball (roots i) ρ, ∃ a₀, midpointSet K ℓ = {a₀} := by
    intro i
    obtain ⟨u₀, hu₀, hℓ_eq, hdir₀⟩ := hroots_root i
    obtain ⟨a₀, ha₀, hperp₀⟩ := (isRoot_iff_exists_midpoint_perpProj hK h0_int (roots i)).mp (hroots_root i)
    have h0_seg : (0 : E d) ∈ segment ℝ (a₀ + ((1 / 2 : ℝ) * chordLen K u₀) • u₀)
        (a₀ - ((1 / 2 : ℝ) * chordLen K u₀) • u₀) :=
      (mem_diam_iff_perpProj_eq hK h0_int hu₀ (hℓ_eq.symm ▸ ha₀)).mpr (by simpa [hℓ_eq] using hperp₀)
    have hsing₀ : midpointSet K (roots i) = {a₀} :=
      hℓ_eq ▸ hsingleton_of_hits u₀ hu₀ a₀ (hℓ_eq.symm ▸ ha₀) ⟨0, mem_ball_self hrU, h0_seg⟩
    rcases h0_seg with ⟨lam, μ, hlam0, hμ0, hlamμ, h0_comb⟩
    -- For `ℓ` near `roots i`, `localUnit u₀ ℓ` is continuous and `a ∈ D(ℓ)` is close to `a₀`,
    -- so `lam • (a + (L/2) u) + μ • (a - (L/2) u) = a + ((lam - μ) L / 2) u` is close to `0 ∈ ball 0 rU`!
    have hproj_ne : lineProj (roots i) u₀ ≠ 0 := by
      rw [lineProj_self_of_unit (roots i) hu₀ hℓ_eq.symm]
      intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
    set U₀ := {l : LineSpace d | lineProj l u₀ ≠ 0}
    obtain ⟨ρ₁, hρ₁, hballU₀⟩ := Metric.isOpen_iff.mp (isOpen_lineProj_ne_zero u₀) (roots i) hproj_ne
    let shift : LineSpace d → E d := fun l =>
      ((lam - μ) * ((1 / 2 : ℝ) * chordLen K (localUnit u₀ l))) • localUnit u₀ l
    have hL_cont : ContinuousOn (fun l : LineSpace d => chordLen K (localUnit u₀ l)) U₀ := by
      have hc := (chordLen_continuousOn hK).comp (localUnit_continuousOn u₀)
        (fun l hl => by simp [localUnit_norm hl])
      have hf : (chordLen K ∘ localUnit u₀) = fun l => chordLen K (localUnit u₀ l) := rfl
      rwa [hf] at hc
    have hshift_cont : ContinuousOn shift U₀ :=
      (continuousOn_const.mul (continuousOn_const.mul hL_cont)).smul (localUnit_continuousOn u₀)
    have hlu_self : localUnit u₀ (roots i) = u₀ := by
      simp [localUnit, lineProj_self_of_unit (roots i) hu₀ hℓ_eq.symm, hu₀]
    have hshift_zero : a₀ + shift (roots i) = 0 := by
      simp only [shift, hlu_self]
      rw [← h0_comb]
      simp only [smul_add, smul_sub, smul_smul]
      calc a₀ + ((lam - μ) * (1 / 2 * chordLen K u₀)) • u₀
          = (lam + μ) • a₀ + ((lam * (1 / 2 * chordLen K u₀)) • u₀ -
              (μ * (1 / 2 * chordLen K u₀)) • u₀) := by rw [hlamμ, one_smul, sub_mul, sub_smul]
        _ = lam • a₀ + (lam * (1 / 2 * chordLen K u₀)) • u₀ +
              (μ • a₀ - (μ * (1 / 2 * chordLen K u₀)) • u₀) := by rw [add_smul]; abel
    obtain ⟨ρ₂, hρ₂, hshift_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hshift_cont (roots i) hproj_ne) (rU / 2) (by positivity)
    obtain ⟨ρ₃, hρ₃, husc⟩ := midpointSet_usc hK (roots i) (ε := rU / 2) (by positivity)
    set ρ := min ρ₁ (min ρ₂ ρ₃)
    refine ⟨ρ, lt_min hρ₁ (lt_min hρ₂ hρ₃), fun ℓ hℓ => ?_⟩
    have hℓU₀ : ℓ ∈ U₀ := hballU₀ (ball_subset_ball (min_le_left _ _) hℓ)
    obtain ⟨a, ha⟩ := midpointSet_nonempty hK ℓ
    obtain ⟨a', ha', hadist⟩ := husc ℓ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hℓ) a ha
    rw [hsing₀, mem_singleton_iff] at ha'
    rw [ha'] at hadist
    have hsdist : dist (shift ℓ) (shift (roots i)) < rU / 2 :=
      hshift_ball hℓU₀ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hℓ)
    set u := localUnit u₀ ℓ
    have hu : ‖u‖ = 1 := localUnit_norm hℓU₀
    have hℓ_u : lineOf hu = ℓ := lineOf_localUnit hℓU₀
    set q := a + shift ℓ
    have hq_ball : q ∈ ball (0 : E d) rU := by
      rw [mem_ball_zero_iff]
      have hrew : q = (a - a₀) + (shift ℓ - shift (roots i)) := by
        calc q = a + shift ℓ - (a₀ + shift (roots i)) := by rw [hshift_zero, sub_zero]
          _ = (a - a₀) + (shift ℓ - shift (roots i)) := by abel
      rw [hrew]
      have h1 : ‖a - a₀‖ < rU / 2 := by simpa [dist_eq_norm] using hadist
      have h2 : ‖shift ℓ - shift (roots i)‖ < rU / 2 := by simpa [dist_eq_norm] using hsdist
      linarith [norm_add_le (a - a₀) (shift ℓ - shift (roots i))]
    have hq_seg : q ∈ segment ℝ (a + ((1 / 2 : ℝ) * chordLen K u) • u)
        (a - ((1 / 2 : ℝ) * chordLen K u) • u) := by
      refine ⟨lam, μ, hlam0, hμ0, hlamμ, ?_⟩
      simp only [q, shift, u, smul_add, smul_sub, smul_smul]
      calc lam • a + (lam * (1 / 2 * chordLen K (localUnit u₀ ℓ))) • localUnit u₀ ℓ +
            (μ • a - (μ * (1 / 2 * chordLen K (localUnit u₀ ℓ))) • localUnit u₀ ℓ)
          = (lam + μ) • a + ((lam - μ) * (1 / 2 * chordLen K (localUnit u₀ ℓ))) • localUnit u₀ ℓ := by
              rw [add_smul, sub_mul, sub_smul]; abel
        _ = a + ((lam - μ) * (1 / 2 * chordLen K (localUnit u₀ ℓ))) • localUnit u₀ ℓ := by
              rw [hlamμ, one_smul]
    exact ⟨a, hℓ_u ▸ hsingleton_of_hits u hu a (hℓ_u.symm ▸ ha) ⟨q, hq_ball, hq_seg⟩⟩
  choose ρ hρ_pos hρ_sing using hnear
  -- Shrink balls to be pairwise disjoint
  let pairs_ne := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)
  have hne_ne : pairs_ne.Nonempty := ⟨(0, 1), by decide⟩
  set dsep := pairs_ne.inf' hne_ne (fun p => dist (roots p.1) (roots p.2))
  have hdsep : 0 < dsep := (Finset.lt_inf'_iff hne_ne).mpr fun p hp =>
    dist_pos.mpr fun h => (Finset.mem_filter.mp hp).2 (hroots_inj h)
  let rV : Fin 4 → ℝ := fun i => min (ρ i) (dsep / 3)
  let V : Fin 4 → Set (LineSpace d) := fun i => ball (roots i) (rV i)
  have hrV_pos : ∀ i, 0 < rV i := fun i => lt_min (hρ_pos i) (by positivity)
  have hV_disj : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ℓ h1 h2
    have hd1 : dist ℓ (roots i) < dsep / 3 := lt_of_lt_of_le (mem_ball.mp h1) (min_le_right _ _)
    have hd2 : dist ℓ (roots j) < dsep / 3 := lt_of_lt_of_le (mem_ball.mp h2) (min_le_right _ _)
    have htri := dist_triangle_left (roots i) (roots j) ℓ
    have hmem_ij : (i, j) ∈ pairs_ne :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
    have hle : dsep ≤ dist (roots i) (roots j) :=
      Finset.inf'_le (fun p : Fin 4 × Fin 4 => dist (roots p.1) (roots p.2)) hmem_ij
    linarith
  -- Define `a(ℓ)` via `Classical.choose (midpointSet_nonempty hK ℓ)`
  let a : LineSpace d → E d := fun ℓ => (midpointSet_nonempty hK ℓ).choose
  have ha_mem : ∀ ℓ, a ℓ ∈ midpointSet K ℓ := fun ℓ => (midpointSet_nonempty hK ℓ).choose_spec
  have ha_sing : ∀ i, ∀ ℓ ∈ V i, midpointSet K ℓ = {a ℓ} := by
    intro i ℓ hℓ
    obtain ⟨a₀, ha₀⟩ := hρ_sing i ℓ (ball_subset_ball (min_le_left _ _) hℓ)
    have h1 : a ℓ = a₀ := by
      have := ha_mem ℓ; rw [ha₀, mem_singleton_iff] at this; exact this
    rw [h1, ha₀]
  refine ⟨V, a, fun _ => isOpen_ball, fun i => mem_ball_self (hrV_pos i), hV_disj, ha_sing, ?_⟩
  -- Continuity of `a` on `⋃ i, V i` follows directly from `midpointSet_usc` + singleton values!
  intro ℓ hℓ
  rcases Set.mem_iUnion.mp hℓ with ⟨i, hℓi⟩
  have hsing := ha_sing i ℓ hℓi
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, husc⟩ := midpointSet_usc hK ℓ hε
  refine ⟨δ, hδ, fun ℓ' _ hdist => ?_⟩
  obtain ⟨a₀, ha₀, hd_lt⟩ := husc ℓ' (mem_ball.mpr hdist) (a ℓ') (ha_mem ℓ')
  rw [hsing, mem_singleton_iff] at ha₀
  exact ha₀ ▸ hd_lt

/-! ### Lemma B4: Continuous perpendicular field with only the four roots -/

/-- **Lemma B4:** Under (1), there exist disjoint open neighborhoods `W i` of `roots i`
(`closure (W i) ⊆ V i`) and a continuous perpendicular field `s : LineSpace d → E d` whose
zero set is precisely `{roots i}` and which equals `perpProj ℓ (a ℓ)` on every `W i`. -/
theorem exists_perp_field {K : Set (E d)} (hK : IsConvexBody K)
    {rU : ℝ} (hrU : 0 < rU) (hU_sub : ball (0 : E d) rU ⊆ interior K)
    {roots : Fin 4 → LineSpace d}
    (hroots_exhaust : ∀ ℓ : LineSpace d, IsRoot K 0 ℓ ↔ ∃ i : Fin 4, ℓ = roots i)
    {V : Fin 4 → Set (LineSpace d)} {a : LineSpace d → E d}
    (hV_open : ∀ i, IsOpen (V i)) (hV_mem : ∀ i, roots i ∈ V i)
    (hV_disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hV_sing : ∀ i, ∀ ℓ ∈ V i, midpointSet K ℓ = {a ℓ})
    (ha_cont : ContinuousOn a (⋃ i, V i)) :
    ∃ (W : Fin 4 → Set (LineSpace d)) (s : LineSpace d → E d),
      (∀ i, IsOpen (W i)) ∧ (∀ i, roots i ∈ W i) ∧
      (∀ i, closure (W i) ⊆ V i) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      Continuous s ∧
      (∀ ℓ, lineProj ℓ (s ℓ) = 0) ∧
      (∀ ℓ, s ℓ = 0 ↔ ∃ i : Fin 4, ℓ = roots i) ∧
      (∀ i, ∀ ℓ ∈ W i, s ℓ = perpProj ℓ (a ℓ)) := by
  have h0_int : (0 : E d) ∈ interior K := hU_sub (mem_ball_self hrU)
  -- Concentric balls inside `V i`: `W i = ball (roots i) (r_i / 3)` and cutoff `η` supported in `ball (roots i) (2 * r_i / 3)`
  have hballs : ∀ i : Fin 4, ∃ r : ℝ, 0 < r ∧ closedBall (roots i) r ⊆ V i := fun i => by
    obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.mp (hV_open i) (roots i) (hV_mem i)
    exact ⟨r₀ / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose rB hrB_pos hrB_sub using hballs
  let W : Fin 4 → Set (LineSpace d) := fun i => ball (roots i) (rB i / 3)
  have hW_cl : ∀ i, closure (W i) ⊆ V i := fun i =>
    (closure_ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hrB_pos i]))).trans (hrB_sub i)
  have hW_disj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := fun i j hij =>
    (hV_disj i j hij).mono (subset_closure.trans (hW_cl i)) (subset_closure.trans (hW_cl j))
  -- Cutoff `η_i(ℓ) = max 0 (min 1 (2 - 3 * dist ℓ (roots i) / rB i))`:
  -- `= 1` on `closedBall (roots i) (rB i / 3)`, `= 0` outside `ball (roots i) (2 * rB i / 3) ⊆ V i`
  let ηi : Fin 4 → LineSpace d → ℝ := fun i ℓ =>
    max 0 (min 1 (2 - 3 * dist ℓ (roots i) / rB i))
  have hηi_cont : ∀ i, Continuous (ηi i) := fun i =>
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _)))
  have hηi_01 : ∀ i ℓ, 0 ≤ ηi i ℓ ∧ ηi i ℓ ≤ 1 := fun i ℓ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hηi_supp : ∀ i ℓ, ℓ ∉ ball (roots i) (2 * rB i / 3) → ηi i ℓ = 0 := by
    intro i ℓ hnot
    rw [mem_ball, not_lt] at hnot
    have hdiv : 2 ≤ 3 * dist ℓ (roots i) / rB i := by
      rw [le_div_iff₀ (hrB_pos i)]; linarith
    simp only [ηi]
    have : min 1 (2 - 3 * dist ℓ (roots i) / rB i) ≤ 0 := (min_le_right _ _).trans (by linarith)
    exact max_eq_left this
  have hηi_one : ∀ i ℓ, ℓ ∈ W i → ηi i ℓ = 1 := by
    intro i ℓ hℓ
    have hlt : dist ℓ (roots i) < rB i / 3 := mem_ball.mp hℓ
    have hdiv : 3 * dist ℓ (roots i) / rB i < 1 := by
      rw [div_lt_one (hrB_pos i)]; linarith
    simp only [ηi]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- Pairwise disjoint supports of `ηi i`!
  have hηi_disj : ∀ i j, i ≠ j → ∀ ℓ, ηi i ℓ = 0 ∨ ηi j ℓ = 0 := by
    intro i j hij ℓ
    by_cases h1 : ℓ ∈ ball (roots i) (2 * rB i / 3)
    · right
      apply hηi_supp j ℓ
      intro h2
      have hv1 : ℓ ∈ V i := hrB_sub i (closedBall_subset_closedBall (by linarith [hrB_pos i])
        (ball_subset_closedBall h1))
      have hv2 : ℓ ∈ V j := hrB_sub j (closedBall_subset_closedBall (by linarith [hrB_pos j])
        (ball_subset_closedBall h2))
      exact Set.disjoint_left.mp (hV_disj i j hij) hv1 hv2
    · exact Or.inl (hηi_supp i ℓ h1)
  let η : LineSpace d → ℝ := fun ℓ => ∑ i : Fin 4, ηi i ℓ
  have hη_cont : Continuous η := continuous_finsetSum _ (fun i _ => hηi_cont i)
  have hη_01 : ∀ ℓ, 0 ≤ η ℓ ∧ η ℓ ≤ 1 := by
    intro ℓ
    refine ⟨Finset.sum_nonneg (fun i _ => (hηi_01 i ℓ).1), ?_⟩
    by_cases hex : ∃ i : Fin 4, ηi i ℓ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : η ℓ = ηi i₀ ℓ := by
        simp only [η]
        rw [Finset.sum_eq_single i₀]
        · intro j _ hji
          rcases hηi_disj i₀ j hji.symm ℓ with h | h
          · exact absurd h hi₀
          · exact h
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum]; exact (hηi_01 i₀ ℓ).2
    · push Not at hex
      have : η ℓ = 0 := Finset.sum_eq_zero (fun i _ => hex i)
      linarith
  have hη_one_W : ∀ i, ∀ ℓ ∈ W i, η ℓ = 1 := by
    intro i ℓ hℓ
    have h1 : ηi i ℓ = 1 := hηi_one i ℓ hℓ
    simp only [η]
    rw [Finset.sum_eq_single i, h1]
    · intro j _ hji
      rcases hηi_disj i j hji.symm ℓ with h | h
      · linarith
      · exact h
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Continuous glued term `ηa(ℓ) = ∑ i, ηi i ℓ • a ℓ`
  let ηa : LineSpace d → E d := fun ℓ => ∑ i : Fin 4, ηi i ℓ • a ℓ
  have hηa_cont : Continuous ηa := by
    refine continuous_finsetSum _ fun i _ => ?_
    rw [continuous_iff_continuousAt]
    intro ℓ
    by_cases hℓV : ℓ ∈ V i
    · have hcont_a : ContinuousAt a ℓ :=
        (ha_cont ℓ (Set.mem_iUnion.mpr ⟨i, hℓV⟩)).continuousAt
          ((isOpen_iUnion hV_open).mem_nhds (Set.mem_iUnion.mpr ⟨i, hℓV⟩))
      exact (hηi_cont i).continuousAt.smul hcont_a
    · -- Outside `closedBall (roots i) (2 * rB i / 3)`, `ηi i` is identically 0 on an open neighborhood
      have hnot_cb : ℓ ∉ closedBall (roots i) (2 * rB i / 3) := fun h =>
        hℓV (hrB_sub i (closedBall_subset_closedBall (by linarith [hrB_pos i]) h))
      have hopen : IsOpen (closedBall (roots i) (2 * rB i / 3))ᶜ := isClosed_closedBall.isOpen_compl
      have hev : (fun l => ηi i l • a l) =ᶠ[𝓝 ℓ] 0 := by
        filter_upwards [hopen.mem_nhds hnot_cb] with l hl
        have hnot_b : l ∉ ball (roots i) (2 * rB i / 3) := fun hb => hl (ball_subset_closedBall hb)
        simp [hηi_supp i l hnot_b]
      exact continuousAt_const.congr hev.symm
  have hηa_eq_W : ∀ i, ∀ ℓ ∈ W i, ηa ℓ = a ℓ := by
    intro i ℓ hℓ
    simp only [ηa]
    rw [Finset.sum_eq_single i, hηi_one i ℓ hℓ, one_smul]
    · intro j _ hji
      rcases hηi_disj i j hji.symm ℓ with h | h
      · linarith [hηi_one i ℓ hℓ]
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hηa_eq_smul : ∀ ℓ, ηa ℓ = η ℓ • a ℓ := fun ℓ => by
    simp only [ηa, η, Finset.sum_smul]
  -- For each `k : ℕ`, build a Cellina partition-of-unity approximation `A_k`
  have hcellina : ∀ k : ℕ, ∃ (A : LineSpace d → E d),
      Continuous A ∧
      (∀ i, ∀ ℓ ∈ W i, A ℓ = a ℓ) ∧
      (∀ ℓ, A ℓ ∈ K) ∧
      (∀ ℓ, ∀ (C : Set (E d)), Convex ℝ C →
        (∀ ℓ' ∈ ball ℓ (1 / ((k : ℝ) + 1)), midpointSet K ℓ' ⊆ C) → A ℓ ∈ C) := by
    intro k
    set rk : ℝ := 1 / ((k : ℝ) + 1)
    have hrk : 0 < rk := by positivity
    have hcov : (Set.univ : Set (LineSpace d)) ⊆ ⋃ e : LineSpace d, ball e rk :=
      fun ℓ _ => Set.mem_iUnion.mpr ⟨ℓ, mem_ball_self hrk⟩
    obtain ⟨Efin, hEcov⟩ := isCompact_univ.elim_finite_subcover (fun e : LineSpace d => ball e rk)
      (fun _ => isOpen_ball) hcov
    let w : LineSpace d → LineSpace d → ℝ := fun e ℓ => max 0 (rk - dist ℓ e)
    let wsum : LineSpace d → ℝ := fun ℓ => ∑ e ∈ Efin, w e ℓ
    have hwsum_pos : ∀ ℓ, 0 < wsum ℓ := by
      intro ℓ
      have hmem := hEcov (Set.mem_univ ℓ)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨e₀, he₀, hdist⟩ := hmem
      have hpos : 0 < w e₀ ℓ := lt_max_of_lt_right (by linarith [mem_ball.mp hdist])
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun e => w e ℓ) (fun e _ => le_max_left 0 _) he₀)
    let ae : LineSpace d → E d := fun e => (midpointSet_nonempty hK e).choose
    have hae_mem : ∀ e, ae e ∈ midpointSet K e := fun e => (midpointSet_nonempty hK e).choose_spec
    let B : LineSpace d → E d := fun ℓ => ∑ e ∈ Efin, (w e ℓ / wsum ℓ) • ae e
    have hB_cont : Continuous B := by
      refine continuous_finsetSum _ fun e _ => ?_
      have hw_c : Continuous (w e) :=
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      have hws_c : Continuous wsum := continuous_finsetSum _ fun e' _ =>
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      exact (hw_c.div hws_c (fun ℓ => (hwsum_pos ℓ).ne')).smul continuous_const
    let A : LineSpace d → E d := fun ℓ => ηa ℓ + (1 - η ℓ) • B ℓ
    have hA_cont : Continuous A :=
      hηa_cont.add ((continuous_const.sub hη_cont).smul hB_cont)
    have hB_in_conv : ∀ ℓ (C : Set (E d)), Convex ℝ C →
        (∀ ℓ' ∈ ball ℓ rk, midpointSet K ℓ' ⊆ C) → B ℓ ∈ C := by
      intro ℓ C hC hsub
      let Epos := Efin.filter (fun e => 0 < w e ℓ)
      have hsum_w : ∑ e ∈ Epos, w e ℓ = wsum ℓ := by
        simp only [wsum, Epos]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h
        · rfl
        · exact (le_antisymm (not_lt.mp h) (le_max_left 0 _)).symm
      have hsum_B : B ℓ = ∑ e ∈ Epos, (w e ℓ / wsum ℓ) • ae e := by
        simp only [B, Epos]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h
        · rfl
        · have hw0 : w e ℓ = 0 := le_antisymm (not_lt.mp h) (le_max_left 0 _)
          simp [hw0]
      rw [hsum_B]
      refine hC.sum_mem (fun e _ => div_nonneg (le_max_left _ _) (hwsum_pos ℓ).le) ?_ ?_
      · rw [← Finset.sum_div, hsum_w, div_self (hwsum_pos ℓ).ne']
      · intro e he
        have hwpos : 0 < w e ℓ := (Finset.mem_filter.mp he).2
        have hlt : dist ℓ e < rk := by
          by_contra hge; push Not at hge
          have : w e ℓ = 0 := max_eq_left (by linarith)
          linarith
        exact hsub e (mem_ball.mpr (by rwa [dist_comm])) (hae_mem e)
    have hA_in_conv : ∀ ℓ (C : Set (E d)), Convex ℝ C →
        (∀ ℓ' ∈ ball ℓ rk, midpointSet K ℓ' ⊆ C) → A ℓ ∈ C := by
      intro ℓ C hC hsub
      have hB_mem : B ℓ ∈ C := hB_in_conv ℓ C hC hsub
      by_cases hη0 : η ℓ = 0
      · simp only [A, hηa_eq_smul, hη0, zero_smul, zero_add, sub_zero, one_smul]
        exact hB_mem
      · have hη_pos : 0 < η ℓ := lt_of_le_of_ne (hη_01 ℓ).1 (Ne.symm hη0)
        -- Some `ηi i ℓ > 0`, so `ℓ ∈ V i` and `a ℓ ∈ midpointSet K ℓ ⊆ C`
        have hex_i : ∃ i : Fin 4, 0 < ηi i ℓ := by
          by_contra hno; push Not at hno
          have h0 : η ℓ = 0 := Finset.sum_eq_zero fun i _ =>
            le_antisymm (hno i) (hηi_01 i ℓ).1
          exact hη0 h0
        obtain ⟨i, hi_pos⟩ := hex_i
        have hℓ_ball : ℓ ∈ ball (roots i) (2 * rB i / 3) := by
          by_contra hnot; linarith [hηi_supp i ℓ hnot]
        have hℓ_Vi : ℓ ∈ V i := hrB_sub i (closedBall_subset_closedBall
          (by linarith [hrB_pos i]) (ball_subset_closedBall hℓ_ball))
        have ha_in : a ℓ ∈ midpointSet K ℓ := by
          rw [hV_sing i ℓ hℓ_Vi]; exact mem_singleton _
        have ha_C : a ℓ ∈ C := hsub ℓ (mem_ball_self hrk) ha_in
        rw [show A ℓ = η ℓ • a ℓ + (1 - η ℓ) • B ℓ by simp [A, hηa_eq_smul]]
        exact hC ha_C hB_mem (hη_01 ℓ).1 (by linarith [(hη_01 ℓ).2]) (by ring)
    refine ⟨A, hA_cont, ?_, ?_, hA_in_conv⟩
    · intro i ℓ hℓ
      simp only [A, hηa_eq_W i ℓ hℓ, hη_one_W i ℓ hℓ, sub_self, zero_smul, add_zero]
    · intro ℓ
      exact hA_in_conv ℓ K hK.2.1 (fun ℓ' _ => midpointSet_subset hK ℓ')
  choose Ak hAk_cont hAk_W hAk_K hAk_conv using hcellina
  -- Show that for some large `k`, `s_k ℓ = perpProj ℓ (Ak k ℓ)` has no zeros outside `⋃ i, W i`
  have hex_k : ∃ k : ℕ, ∀ ℓ : LineSpace d, ℓ ∉ (⋃ i, W i) → perpProj ℓ (Ak k ℓ) ≠ 0 := by
    by_contra hno
    push Not at hno
    choose lk hlk_notW hlk_zero using hno
    obtain ⟨lstar, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (lk k))
    have hlstar_notW : lstar ∉ ⋃ i, W i :=
      (isOpen_iUnion (fun _ => isOpen_ball)).isClosed_compl.mem_of_tendsto hφ_lim
        (Eventually.of_forall fun k => hlk_notW (φ k))
    obtain ⟨astar, -, ψ, hψ_mono, hψ_lim⟩ :=
      hK.1.tendsto_subseq (fun k => hAk_K (φ k) (lk (φ k)))
    have hℓ_sub_lim : Tendsto (fun k => lk (φ (ψ k))) atTop (𝓝 lstar) :=
      hφ_lim.comp hψ_mono.tendsto_atTop
    -- `perpProj lstar astar = 0` by continuity
    have hperp_star : perpProj lstar astar = 0 := by
      have hlim := (continuous_perpProj.continuousAt.tendsto).comp (hℓ_sub_lim.prodMk_nhds hψ_lim)
      exact tendsto_nhds_unique (hlim.congr fun k => hlk_zero (φ (ψ k))) tendsto_const_nhds
    -- Show `astar ∈ midpointSet K lstar` via upper semicontinuity + convexity of `D(lstar) + ball 0 ε`
    have hastar_mem : astar ∈ midpointSet K lstar := by
      -- Since `midpointSet K lstar` is closed, it suffices to show `∀ ε > 0, ∃ a₀ ∈ D(lstar), dist astar a₀ < ε`
      by_contra hnot_mem
      have hcl : IsClosed (midpointSet K lstar) := (midpointSet_isCompact hK lstar).isClosed
      obtain ⟨ε, hε, hball_disj⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl astar hnot_mem
      obtain ⟨δ, hδ, husc⟩ := midpointSet_usc hK lstar (ε := ε / 2) (by positivity)
      -- Convex thickening `C = {y | ∃ a₀ ∈ midpointSet K lstar, dist y a₀ < ε / 2}`
      set C : Set (E d) := {y : E d | ∃ a₀ ∈ midpointSet K lstar, dist y a₀ < ε / 2}
      have hC_conv : Convex ℝ C := by
        rintro y₁ ⟨a₁, ha₁, hd₁⟩ y₂ ⟨a₂, ha₂, hd₂⟩ α β hα hβ hαβ
        refine ⟨α • a₁ + β • a₂, midpointSet_convex hK lstar ha₁ ha₂ hα hβ hαβ, ?_⟩
        rw [dist_eq_norm] at hd₁ hd₂ ⊢
        have hrew : (α • y₁ + β • y₂) - (α • a₁ + β • a₂) = α • (y₁ - a₁) + β • (y₂ - a₂) := by
          simp only [smul_sub]; abel
        rw [hrew]
        calc ‖α • (y₁ - a₁) + β • (y₂ - a₂)‖
            ≤ ‖α • (y₁ - a₁)‖ + ‖β • (y₂ - a₂)‖ := norm_add_le _ _
          _ = α * ‖y₁ - a₁‖ + β * ‖y₂ - a₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
          _ < α * (ε / 2) + β * (ε / 2) := by
              by_cases hα0 : α = 0
              · subst hα0; have hβ1 : β = 1 := by linarith
                subst hβ1; simp; exact hd₂
              · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
                nlinarith
          _ = ε / 2 := by nlinarith
      -- For large `k`, `lk (φ (ψ k))` is within `δ/2` of `lstar` and `1/(φ(ψ k)+1) < δ/2`,
      -- and `dist (Ak ...) astar < ε / 2`!
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hℓ_sub_lim (δ / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < δ / 2)
      obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hψ_lim (ε / 2) (by positivity)
      set k := max N₁ (max N₂ N₃)
      have hk1 : dist (lk (φ (ψ k))) lstar < δ / 2 := hN₁ k (le_max_left _ _)
      have hk2 : 1 / ((φ (ψ k) : ℝ) + 1) < δ / 2 := by
        have hle : N₂ ≤ φ (ψ k) := le_trans ((le_max_left _ _).trans (le_max_right _ _))
          (le_trans (hψ_mono.id_le k) (hφ_mono.id_le (ψ k)))
        have hdiv : (1 : ℝ) / ((φ (ψ k) : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
        linarith
      have hk3 : dist (Ak (φ (ψ k)) (lk (φ (ψ k)))) astar < ε / 2 :=
        hN₃ k ((le_max_right _ _).trans (le_max_right _ _))
      have hAk_in_C : Ak (φ (ψ k)) (lk (φ (ψ k))) ∈ C := by
        refine hAk_conv (φ (ψ k)) (lk (φ (ψ k))) C hC_conv (fun ℓ' hℓ' a' ha' => ?_)
        have hdist_lstar : dist ℓ' lstar < δ := by
          have h1 : dist ℓ' (lk (φ (ψ k))) < 1 / ((φ (ψ k) : ℝ) + 1) := mem_ball.mp hℓ'
          linarith [dist_triangle ℓ' (lk (φ (ψ k))) lstar]
        exact husc ℓ' (mem_ball.mpr hdist_lstar) a' ha'
      obtain ⟨a₀, ha₀, hd_a₀⟩ := hAk_in_C
      have hdist_star : dist a₀ astar < ε := by
        linarith [dist_triangle a₀ (Ak (φ (ψ k)) (lk (φ (ψ k)))) astar,
          dist_comm a₀ (Ak (φ (ψ k)) (lk (φ (ψ k))))]
      exact hball_disj (mem_ball.mpr hdist_star) ha₀
    -- Now `lstar` is a root at 0 (`perpProj lstar astar = 0 = perpProj lstar 0`), so `lstar = roots i ∈ W i`, contradiction!
    have hroot_star : IsRoot K 0 lstar :=
      (isRoot_iff_exists_midpoint_perpProj hK h0_int lstar).mpr
        ⟨astar, hastar_mem, by simpa [perpProj] using hperp_star⟩
    obtain ⟨i, rfl⟩ := (hroots_exhaust lstar).mp hroot_star
    exact hlstar_notW (Set.mem_iUnion.mpr ⟨i, mem_ball_self (div_pos (hrB_pos i) (by norm_num))⟩)
  obtain ⟨k₀, hk₀⟩ := hex_k
  let s : LineSpace d → E d := fun ℓ => perpProj ℓ (Ak k₀ ℓ)
  refine ⟨W, s, fun _ => isOpen_ball, fun i => mem_ball_self (div_pos (hrB_pos i) (by norm_num)),
    hW_cl, hW_disj,
    continuous_perpProj.comp (continuous_id.prodMk (hAk_cont k₀)),
    fun ℓ => lineProj_perpProj ℓ _, ?_, ?_⟩
  · intro ℓ
    constructor
    · intro hs0
      by_cases hW : ℓ ∈ ⋃ i, W i
      · rcases Set.mem_iUnion.mp hW with ⟨i, hℓW⟩
        have hAk_eq : Ak k₀ ℓ = a ℓ := hAk_W k₀ i ℓ hℓW
        have hℓV : ℓ ∈ V i := hW_cl i (subset_closure hℓW)
        have ha_mem : a ℓ ∈ midpointSet K ℓ := by rw [hV_sing i ℓ hℓV]; exact mem_singleton _
        have hroot : IsRoot K 0 ℓ :=
          (isRoot_iff_exists_midpoint_perpProj hK h0_int ℓ).mpr
            ⟨a ℓ, ha_mem, by simpa [s, hAk_eq, perpProj] using hs0⟩
        exact (hroots_exhaust ℓ).mp hroot
      · exact False.elim (hk₀ ℓ hW hs0)
    · rintro ⟨i, rfl⟩
      have hW : roots i ∈ W i := mem_ball_self (div_pos (hrB_pos i) (by norm_num))
      have hAk_eq : Ak k₀ (roots i) = a (roots i) := hAk_W k₀ i (roots i) hW
      have hroot : IsRoot K 0 (roots i) := (hroots_exhaust (roots i)).mpr ⟨i, rfl⟩
      obtain ⟨a₀, ha₀, hperp⟩ := (isRoot_iff_exists_midpoint_perpProj hK h0_int (roots i)).mp hroot
      have ha_eq : a₀ = a (roots i) := by
        have hsing := hV_sing i (roots i) (hV_mem i)
        rw [hsing, mem_singleton_iff] at ha₀; exact ha₀
      simpa [s, hAk_eq, ← ha_eq, perpProj] using hperp
  · intro i ℓ hℓ
    simp only [s, hAk_W k₀ i ℓ hℓ]

/-! ### Lemma B5: Tautological disk bundle `T`, interior charts, and local homeomorphisms -/

/-- Unit disk bundle `T = {(ℓ, y) ∈ X × E d | π_ℓ y = y, ‖y‖ ≤ 1}` of the tautological line
bundle over `ℝP^{d-1}`. -/
def DiskBundle (d : ℕ) : Type :=
  {p : LineSpace d × E d // lineProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1}

noncomputable instance : MetricSpace (DiskBundle d) := Subtype.metricSpace

theorem isCompact_diskBundle_set :
    IsCompact {p : LineSpace d × E d | lineProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1} := by
  have hcl : IsClosed {p : LineSpace d × E d | lineProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1} :=
    (isClosed_eq continuous_lineProj continuous_snd).inter
      (isClosed_Iic.preimage continuous_snd.norm)
  have hsub : {p : LineSpace d × E d | lineProj p.1 p.2 = p.2 ∧ ‖p.2‖ ≤ 1} ⊆
      (Set.univ : Set (LineSpace d)) ×ˢ closedBall (0 : E d) 1 := by
    rintro ⟨ℓ, y⟩ ⟨-, hy⟩
    exact ⟨Set.mem_univ _, mem_closedBall_zero_iff.mpr hy⟩
  exact (isCompact_univ.prod (isCompact_closedBall 0 1)).of_isClosed_subset hcl hsub

instance : CompactSpace (DiskBundle d) :=
  isCompact_iff_compactSpace.mp isCompact_diskBundle_set

/-- Boundary `∂T = {(ℓ, y) ∈ T | ‖y‖ = 1}`. -/
def bundleBoundary (d : ℕ) : Set (DiskBundle d) :=
  {p : DiskBundle d | ‖p.1.2‖ = 1}

/-- Interior `int T = {(ℓ, y) ∈ T | ‖y‖ < 1}`. -/
def bundleInterior (d : ℕ) : Set (DiskBundle d) :=
  {p : DiskBundle d | ‖p.1.2‖ < 1}

theorem bundleBoundary_isClosed : IsClosed (bundleBoundary d) :=
  isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val).norm

theorem bundleInterior_isOpen : IsOpen (bundleInterior d) :=
  isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val).norm

theorem bundleInterior_eq_compl_boundary : bundleInterior d = (bundleBoundary d)ᶜ := by
  ext p
  simp only [bundleInterior, bundleBoundary, mem_ofPred_eq, mem_compl_iff]
  constructor
  · intro h; exact ne_of_lt h
  · intro h; exact lt_of_le_of_ne p.2.2 h

/-- Explicit interior Euclidean chart around any `x ∈ bundleInterior d` (used in Lemma B9
for extending local nonvanishing across all interior points). -/
theorem exists_interior_chart (x : DiskBundle d) (hx : x ∈ bundleInterior d) :
    ∃ (U : Set (DiskBundle d)) (V : Set (E d)),
      IsOpen U ∧ U ⊆ bundleInterior d ∧
      ∃ (hxU : x ∈ U), IsOpen V ∧
      ∃ (h0V : (0 : E d) ∈ V) (φ : U ≃ₜ V), φ ⟨x, hxU⟩ = ⟨0, h0V⟩ := by
  obtain ⟨u₀, hu₀, hP₀⟩ := x.1.1.2
  have hℓ₀ : x.1.1 = lineOf hu₀ := Subtype.ext hP₀
  set t₀ : ℝ := ⟪u₀, x.1.2⟫
  have hx_eq : x.1.2 = t₀ • u₀ := by
    have h1 := x.2.1
    rw [lineProj, hℓ₀, lineOf, rankOne_apply] at h1
    exact h1.symm
  have ht₀_abs : |t₀| < 1 := by
    have hnorm : ‖x.1.2‖ = |t₀| := by
      rw [hx_eq, norm_smul, Real.norm_eq_abs, hu₀, mul_one]
    exact hnorm ▸ hx
  -- Open neighborhood `U = {p | lineProj p.1.1 u₀ ≠ 0 ∧ ‖p.1.2‖ < 1}` in `DiskBundle d`
  let U : Set (DiskBundle d) := {p : DiskBundle d | lineProj p.1.1 u₀ ≠ 0 ∧ ‖p.1.2‖ < 1}
  have hU_open : IsOpen U :=
    ((isOpen_lineProj_ne_zero u₀).preimage (continuous_fst.comp continuous_subtype_val)).inter
      bundleInterior_isOpen
  have hU_sub : U ⊆ bundleInterior d := fun _ hp => hp.2
  have hx_proj : lineProj x.1.1 u₀ ≠ 0 := by
    rw [lineProj_self_of_unit x.1.1 hu₀ hℓ₀]
    intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hxU : x ∈ U := ⟨hx_proj, hx⟩
  -- Open domain `V = {z : E d | |t₀ + ⟪u₀, z⟫| < 1}` in `E d`
  let V : Set (E d) := {z : E d | |t₀ + ⟪u₀, z⟫| < 1}
  have hV_cont : Continuous (fun z : E d => |t₀ + ⟪u₀, z⟫|) :=
    (continuous_const.add (continuous_const.inner continuous_id)).abs
  have hV_open : IsOpen V := isOpen_Iio.preimage hV_cont
  have h0V : (0 : E d) ∈ V := by simpa [V] using ht₀_abs
  -- Helper: `u₀ + (z - ⟪u₀, z⟫ • u₀)` has norm `≥ 1`, hence nonzero
  let wVec : E d → E d := fun z => u₀ + (z - ⟪u₀, z⟫ • u₀)
  have hwVec_inner : ∀ z, ⟪u₀, wVec z⟫ = 1 := fun z => by
    simp only [wVec, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow]
    ring
  have hwVec_ne : ∀ z, wVec z ≠ 0 := fun z h0 => by
    have := hwVec_inner z; rw [h0, inner_zero_right] at this; norm_num at this
  have hwVec_cont : Continuous wVec := by
    have h1 : Continuous (fun z : E d => ⟪u₀, z⟫) := continuous_const.inner continuous_id
    exact continuous_const.add (continuous_id.sub (h1.smul continuous_const))
  let wUnit : E d → E d := fun z => ‖wVec z‖⁻¹ • wVec z
  have hwUnit_norm : ∀ z, ‖wUnit z‖ = 1 := fun z => by
    simp only [wUnit, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwVec_ne z))
  have hwUnit_cont : Continuous wUnit :=
    (hwVec_cont.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hwVec_ne z))).smul hwVec_cont
  -- Forward map `ψ : V → U` and inverse `φ : U → V`
  let ψFun : V → U := fun z =>
    let u := wUnit z.1
    let t := t₀ + ⟪u₀, z.1⟫
    let p : DiskBundle d := ⟨(lineOf (hwUnit_norm z.1), t • u),
      by
        simp only [u, lineProj, lineOf, rankOne_apply, inner_smul_right,
          real_inner_self_eq_norm_sq, hwUnit_norm z.1, one_pow, mul_one],
      by
        rw [norm_smul, Real.norm_eq_abs, hwUnit_norm z.1, mul_one]
        exact (z.2).le⟩
    ⟨p, by
      refine ⟨?_, ?_⟩
      · have hdot : ⟪wUnit z.1, u₀⟫ = ‖wVec z.1‖⁻¹ := by
          simp only [wUnit, inner_smul_left, RCLike.conj_to_real]
          rw [real_inner_comm, hwVec_inner z.1, mul_one]
        simp only [p, lineProj, lineOf, rankOne_apply, hdot]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hwVec_ne z.1)))
          (by intro h0; have := hwUnit_norm z.1; rw [h0, norm_zero] at this; norm_num at this)
      · change ‖t • u‖ < 1
        rw [norm_smul, Real.norm_eq_abs, hwUnit_norm z.1, mul_one]
        exact z.2⟩
  let φFun : U → V := fun p =>
    let u := localUnit u₀ p.1.1.1
    let c := ⟪u, u₀⟫
    let v := c⁻¹ • u - u₀
    let t := ⟪p.1.1.2, u⟫ - t₀
    ⟨v + t • u₀, by
      have hcu : c ≠ 0 := by
        have hproj : lineProj p.1.1.1 u₀ ≠ 0 := p.2.1
        obtain ⟨w, hw, hPw⟩ := p.1.1.1.2
        have hp1 : lineProj p.1.1.1 u₀ = ⟪w, u₀⟫ • w := by simp [lineProj, hPw, rankOne_apply]
        have hinner : ⟪u, u₀⟫ = ‖lineProj p.1.1.1 u₀‖ := by
          simp only [u, localUnit, inner_smul_left, RCLike.conj_to_real, hp1,
            norm_smul, Real.norm_eq_abs, hw, mul_one]
          have hwne : ⟪w, u₀⟫ ≠ 0 := fun h0 => hproj (by simp [hp1, h0])
          have habs : 0 < |⟪w, u₀⟫| := abs_pos.mpr hwne
          have : ⟪w, u₀⟫ * ⟪w, u₀⟫ = |⟪w, u₀⟫| ^ 2 := by rw [sq_abs]; ring
          calc |⟪w, u₀⟫|⁻¹ * (⟪w, u₀⟫ * ⟪w, u₀⟫) = |⟪w, u₀⟫|⁻¹ * |⟪w, u₀⟫| ^ 2 := by rw [this]
            _ = |⟪w, u₀⟫| := by field_simp [habs.ne']
        change ⟪u, u₀⟫ ≠ 0
        rw [hinner]
        exact norm_ne_zero_iff.mpr hproj
      have hdot_v : ⟪u₀, v⟫ = 0 := by
        change ⟪u₀, c⁻¹ • u - u₀⟫ = 0
        rw [inner_sub_right, inner_smul_right, real_inner_comm u u₀,
          show ⟪u, u₀⟫ = c from rfl, inv_mul_cancel₀ hcu,
          real_inner_self_eq_norm_sq, hu₀, one_pow, sub_self]
      have hdot_z : ⟪u₀, v + t • u₀⟫ = t := by
        simp only [inner_add_right, hdot_v, zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
      change |t₀ + ⟪u₀, v + t • u₀⟫| < 1
      rw [hdot_z, add_sub_cancel]
      -- `p.1.1.2 = ⟪p.1.1.2, u⟫ • u`, so `|⟪p.1.1.2, u⟫| = ‖p.1.1.2‖ < 1`
      have hy_u : p.1.1.2 = ⟪p.1.1.2, u⟫ • u := by
        have h1 := p.1.2.1
        have hline : p.1.1.1 = lineOf (localUnit_norm p.2.1) := (lineOf_localUnit p.2.1).symm
        rw [lineProj, hline, lineOf, rankOne_apply, real_inner_comm] at h1
        exact h1.symm
      have hnorm_y : ‖p.1.1.2‖ = |⟪p.1.1.2, u⟫| := by
        conv_lhs => rw [hy_u]
        rw [norm_smul, Real.norm_eq_abs, localUnit_norm p.2.1, mul_one]
      exact hnorm_y ▸ p.2.2⟩
  -- Verify `φFun` and `ψFun` are continuous mutual inverses!
  have hψ_cont : Continuous ψFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_rankOne.comp (hwUnit_cont.comp continuous_subtype_val)
    · have h1 : Continuous (fun z : V => t₀ + ⟪u₀, z.1⟫) :=
        continuous_const.add (continuous_const.inner continuous_subtype_val)
      exact h1.smul (hwUnit_cont.comp continuous_subtype_val)
  have hφ_cont : Continuous φFun := by
    refine Continuous.subtype_mk ?_ _
    have hlu : Continuous (fun p : U => localUnit u₀ p.1.1.1) :=
      (localUnit_continuousOn u₀).comp_continuous (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun p => p.2.1)
    have hcu_ne : ∀ p : U, ⟪localUnit u₀ p.1.1.1, u₀⟫ ≠ 0 := by
      intro p
      have hproj : lineProj p.1.1.1 u₀ ≠ 0 := p.2.1
      obtain ⟨w, hw, hPw⟩ := p.1.1.1.2
      have hp1 : lineProj p.1.1.1 u₀ = ⟪w, u₀⟫ • w := by simp [lineProj, hPw, rankOne_apply]
      have hinner : ⟪localUnit u₀ p.1.1.1, u₀⟫ = ‖lineProj p.1.1.1 u₀‖ := by
        simp only [localUnit, inner_smul_left, RCLike.conj_to_real, hp1,
          norm_smul, Real.norm_eq_abs, hw, mul_one]
        have hwne : ⟪w, u₀⟫ ≠ 0 := fun h0 => hproj (by simp [hp1, h0])
        have habs : 0 < |⟪w, u₀⟫| := abs_pos.mpr hwne
        have : ⟪w, u₀⟫ * ⟪w, u₀⟫ = |⟪w, u₀⟫| ^ 2 := by rw [sq_abs]; ring
        calc |⟪w, u₀⟫|⁻¹ * (⟪w, u₀⟫ * ⟪w, u₀⟫) = |⟪w, u₀⟫|⁻¹ * |⟪w, u₀⟫| ^ 2 := by rw [this]
          _ = |⟪w, u₀⟫| := by field_simp [habs.ne']
      rw [hinner]
      exact norm_ne_zero_iff.mpr hproj
    have hc_cont : Continuous (fun p : U => ⟪localUnit u₀ p.1.1.1, u₀⟫) :=
      hlu.inner continuous_const
    have hv_cont : Continuous (fun p : U => (⟪localUnit u₀ p.1.1.1, u₀⟫⁻¹ • localUnit u₀ p.1.1.1) - u₀) :=
      ((hc_cont.inv₀ hcu_ne).smul hlu).sub continuous_const
    have hp_cont : Continuous (fun p : U => (p.1 : DiskBundle d)) := continuous_subtype_val
    have hp1_cont : Continuous (fun p : U => p.1.1) := continuous_subtype_val.comp hp_cont
    have hy_cont : Continuous (fun p : U => p.1.1.2) := continuous_snd.comp hp1_cont
    have hinner_cont : Continuous (fun p : U => ⟪p.1.1.2, localUnit u₀ p.1.1.1⟫ - t₀) :=
      (hy_cont.inner hlu).sub continuous_const
    have ht_cont : Continuous (fun p : U => (⟪p.1.1.2, localUnit u₀ p.1.1.1⟫ - t₀) • u₀) :=
      hinner_cont.smul continuous_const
    exact hv_cont.add ht_cont
  have hleft : Function.LeftInverse ψFun φFun := by
    intro p
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · -- Line component
      change lineOf (hwUnit_norm (φFun p).1) = p.1.1.1
      set u := localUnit u₀ p.1.1.1
      have hu1 : ‖u‖ = 1 := localUnit_norm p.2.1
      set c := ⟪u, u₀⟫
      have hc_pos : 0 < c := by
        obtain ⟨w, hw, hPw⟩ := p.1.1.1.2
        have hp1 : lineProj p.1.1.1 u₀ = ⟪w, u₀⟫ • w := by simp [lineProj, hPw, rankOne_apply]
        have hwne : ⟪w, u₀⟫ ≠ 0 := fun h0 => p.2.1 (by simp [hp1, h0])
        have habs : 0 < |⟪w, u₀⟫| := abs_pos.mpr hwne
        have hinner : c = |⟪w, u₀⟫| := by
          simp only [c, u, localUnit, inner_smul_left, RCLike.conj_to_real, hp1,
            norm_smul, Real.norm_eq_abs, hw, mul_one]
          have : ⟪w, u₀⟫ * ⟪w, u₀⟫ = |⟪w, u₀⟫| ^ 2 := by rw [sq_abs]; ring
          calc |⟪w, u₀⟫|⁻¹ * (⟪w, u₀⟫ * ⟪w, u₀⟫) = |⟪w, u₀⟫|⁻¹ * |⟪w, u₀⟫| ^ 2 := by rw [this]
            _ = |⟪w, u₀⟫| := by field_simp [habs.ne']
        exact hinner ▸ habs
      have hw_eq : wVec (φFun p).1 = c⁻¹ • u := by
        have hdot_v : ⟪u₀, c⁻¹ • u - u₀⟫ = 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_comm u u₀,
            show ⟪u, u₀⟫ = c from rfl, inv_mul_cancel₀ hc_pos.ne',
            real_inner_self_eq_norm_sq, hu₀, one_pow, sub_self]
        have hdot_z : ⟪u₀, (φFun p).1⟫ = ⟪p.1.1.2, u⟫ - t₀ := by
          change ⟪u₀, (c⁻¹ • u - u₀) + (⟪p.1.1.2, u⟫ - t₀) • u₀⟫ = _
          simp only [inner_add_right, hdot_v, zero_add, inner_smul_right,
            real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
        simp only [wVec, hdot_z]
        change u₀ + ((c⁻¹ • u - u₀) + (⟪p.1.1.2, u⟫ - t₀) • u₀ - (⟪p.1.1.2, u⟫ - t₀) • u₀) = c⁻¹ • u
        abel
      have hwu_eq : wUnit (φFun p).1 = u := by
        rw [show wUnit (φFun p).1 = ‖wVec (φFun p).1‖⁻¹ • wVec (φFun p).1 from rfl,
          hw_eq, norm_smul, norm_inv, Real.norm_of_nonneg hc_pos.le, hu1, mul_one,
          inv_inv, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      rw [show lineOf (hwUnit_norm (φFun p).1) = lineOf (localUnit_norm p.2.1) by
        apply Subtype.ext; simp only [lineOf, hwu_eq]; rfl]
      exact lineOf_localUnit p.2.1
    · -- Vector component
      set u := localUnit u₀ p.1.1.1
      have hu1 : ‖u‖ = 1 := localUnit_norm p.2.1
      set c := ⟪u, u₀⟫
      have hc_pos : 0 < c := by
        obtain ⟨w, hw, hPw⟩ := p.1.1.1.2
        have hp1 : lineProj p.1.1.1 u₀ = ⟪w, u₀⟫ • w := by simp [lineProj, hPw, rankOne_apply]
        have hwne : ⟪w, u₀⟫ ≠ 0 := fun h0 => p.2.1 (by simp [hp1, h0])
        have habs : 0 < |⟪w, u₀⟫| := abs_pos.mpr hwne
        have hinner : c = |⟪w, u₀⟫| := by
          simp only [c, u, localUnit, inner_smul_left, RCLike.conj_to_real, hp1,
            norm_smul, Real.norm_eq_abs, hw, mul_one]
          have : ⟪w, u₀⟫ * ⟪w, u₀⟫ = |⟪w, u₀⟫| ^ 2 := by rw [sq_abs]; ring
          calc |⟪w, u₀⟫|⁻¹ * (⟪w, u₀⟫ * ⟪w, u₀⟫) = |⟪w, u₀⟫|⁻¹ * |⟪w, u₀⟫| ^ 2 := by rw [this]
            _ = |⟪w, u₀⟫| := by field_simp [habs.ne']
        exact hinner ▸ habs
      have hdot_v : ⟪u₀, c⁻¹ • u - u₀⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_comm u u₀,
          show ⟪u, u₀⟫ = c from rfl, inv_mul_cancel₀ hc_pos.ne',
          real_inner_self_eq_norm_sq, hu₀, one_pow, sub_self]
      have hdot_z : ⟪u₀, (φFun p).1⟫ = ⟪p.1.1.2, u⟫ - t₀ := by
        change ⟪u₀, (c⁻¹ • u - u₀) + (⟪p.1.1.2, u⟫ - t₀) • u₀⟫ = _
        simp only [inner_add_right, hdot_v, zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
      have hw_eq : wVec (φFun p).1 = c⁻¹ • u := by
        simp only [wVec, hdot_z]
        change u₀ + ((c⁻¹ • u - u₀) + (⟪p.1.1.2, u⟫ - t₀) • u₀ - (⟪p.1.1.2, u⟫ - t₀) • u₀) = c⁻¹ • u
        abel
      have hwu_eq : wUnit (φFun p).1 = u := by
        rw [show wUnit (φFun p).1 = ‖wVec (φFun p).1‖⁻¹ • wVec (φFun p).1 from rfl,
          hw_eq, norm_smul, norm_inv, Real.norm_of_nonneg hc_pos.le, hu1, mul_one,
          inv_inv, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      change (t₀ + ⟪u₀, (φFun p).1⟫) • wUnit (φFun p).1 = p.1.1.2
      rw [hdot_z, add_sub_cancel, hwu_eq]
      have h1 := p.1.2.1
      have hline : p.1.1.1 = lineOf (localUnit_norm p.2.1) := (lineOf_localUnit p.2.1).symm
      rw [lineProj, hline, lineOf, rankOne_apply, real_inner_comm] at h1
      exact h1
  have hright : Function.RightInverse ψFun φFun := by
    intro z
    apply Subtype.ext
    set u := wUnit z.1
    have hdot_u : ⟪wUnit z.1, u₀⟫ = ‖wVec z.1‖⁻¹ := by
      simp only [wUnit, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm, hwVec_inner z.1, mul_one]
    have hlu : localUnit u₀ (lineOf (hwUnit_norm z.1)) = u := by
      have hpos : 0 < ‖wVec z.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hwVec_ne z.1))
      simp only [localUnit, lineProj, lineOf, rankOne_apply, hdot_u, norm_smul,
        Real.norm_of_nonneg hpos.le, hwUnit_norm z.1, mul_one, inv_inv, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hwVec_ne z.1)), one_smul, u]
    change (⟪localUnit u₀ (lineOf (hwUnit_norm z.1)), u₀⟫⁻¹ • localUnit u₀ (lineOf (hwUnit_norm z.1)) - u₀) +
        (⟪(t₀ + ⟪u₀, z.1⟫) • u, localUnit u₀ (lineOf (hwUnit_norm z.1))⟫ - t₀) • u₀ = z.1
    rw [hlu, show ⟪u, u₀⟫ = ‖wVec z.1‖⁻¹ from hdot_u, inv_inv]
    have h1 : ‖wVec z.1‖ • u = wVec z.1 := by
      simp only [u, wUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hwVec_ne z.1)), one_smul]
    have h2 : ⟪(t₀ + ⟪u₀, z.1⟫) • u, u⟫ = t₀ + ⟪u₀, z.1⟫ := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        show ‖u‖ = 1 from hwUnit_norm z.1, one_pow, mul_one]
    rw [h1, h2, add_sub_cancel_left t₀]
    change (u₀ + (z.1 - ⟪u₀, z.1⟫ • u₀) - u₀) + ⟪u₀, z.1⟫ • u₀ = z.1
    abel
  refine ⟨U, V, hU_open, hU_sub, hxU, hV_open, h0V,
    { toFun := φFun
      invFun := ψFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hφ_cont
      continuous_invFun := hψ_cont }, ?_⟩
  apply Subtype.ext
  have hlu_x : localUnit u₀ x.1.1 = u₀ := by
    simp [localUnit, lineProj_self_of_unit x.1.1 hu₀ hℓ₀, hu₀]
  change (⟪localUnit u₀ x.1.1, u₀⟫⁻¹ • localUnit u₀ x.1.1 - u₀) +
      (⟪x.1.2, localUnit u₀ x.1.1⟫ - t₀) • u₀ = 0
  rw [hlu_x, real_inner_self_eq_norm_sq, hu₀, one_pow, inv_one, one_smul, sub_self, zero_add,
    real_inner_comm, sub_self, zero_smul]

/-- Cutoff `χ(t) = min(1, 2 - 2t)` on `[0, 1]`. -/
def bundleChi (t : ℝ) : ℝ := min 1 (2 - 2 * t)

theorem bundleChi_continuous : Continuous bundleChi :=
  continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id))

theorem bundleChi_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : bundleChi t = 1 :=
  min_eq_left (by linarith)

theorem bundleChi_one : bundleChi 1 = 0 := by norm_num [bundleChi]

theorem bundleChi_pos {t : ℝ} (ht : t < 1) : 0 < bundleChi t :=
  lt_min one_pos (by linarith)

/-- Bundle map `Φ(ℓ, y) = y + χ(‖y‖) • s(ℓ)` on `DiskBundle d`. -/
noncomputable def bundlePhi (s : LineSpace d → E d) (p : DiskBundle d) : E d :=
  p.1.2 + bundleChi ‖p.1.2‖ • s p.1.1

theorem bundlePhi_continuous {s : LineSpace d → E d} (hs : Continuous s) :
    Continuous (bundlePhi s) :=
  (continuous_snd.comp continuous_subtype_val).add
    ((bundleChi_continuous.comp (continuous_snd.comp continuous_subtype_val).norm).smul
      (hs.comp (continuous_fst.comp continuous_subtype_val)))

/-- On `∂T`, `bundlePhi s` restricts to a homeomorphism `bundleBoundary d ≃ₜ sphere 0 1`. -/
noncomputable def bundlePhi_boundary_homeo (s : LineSpace d → E d) :
    bundleBoundary d ≃ₜ sphere (0 : E d) 1 where
  toFun p := ⟨bundlePhi s p.1, by
    have h1 : ‖p.1.1.2‖ = 1 := p.2
    simp only [mem_sphere_zero_iff_norm, bundlePhi, h1, bundleChi_one, zero_smul, add_zero]⟩
  invFun y := ⟨⟨(lineOf (mem_sphere_zero_iff_norm.mp y.2), y.1),
    ⟨by
      simp only [lineProj, lineOf, rankOne_apply, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp y.2, one_pow, one_smul],
     le_of_eq (mem_sphere_zero_iff_norm.mp y.2)⟩⟩, mem_sphere_zero_iff_norm.mp y.2⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · have h1 : ‖p.1.1.2‖ = 1 := p.2
      have hphi : bundlePhi s p.1 = p.1.1.2 := by
        simp [bundlePhi, h1, bundleChi_one]
      obtain ⟨u, hu, hP⟩ := p.1.1.1.2
      have hy_eq : p.1.1.2 = ⟪u, p.1.1.2⟫ • u := by
        have := p.1.2.1; rw [lineProj, hP, rankOne_apply] at this; exact this.symm
      have habs : |⟪u, p.1.1.2⟫| = 1 := by
        have := congrArg norm hy_eq
        rw [h1, norm_smul, Real.norm_eq_abs, hu, mul_one] at this; exact this.symm
      apply Subtype.ext
      rw [hP]
      change rankOne (bundlePhi s p.1) = rankOne u
      rw [hphi]
      exact (rankOne_eq_iff h1 hu).mpr (by
        rcases abs_cases ⟪u, p.1.1.2⟫ with ⟨ha, _⟩ | ⟨ha, _⟩
        · left; have : ⟪u, p.1.1.2⟫ = 1 := by linarith
          simpa [this] using hy_eq
        · right; have : ⟪u, p.1.1.2⟫ = -1 := by linarith
          simpa [this] using hy_eq)
    · have h1 : ‖p.1.1.2‖ = 1 := p.2
      simp [bundlePhi, h1, bundleChi_one]
  right_inv y := by
    apply Subtype.ext
    have h1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    simp [bundlePhi, h1, bundleChi_one]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun p : bundleBoundary d => bundlePhi s p.1) = fun p => p.1.1.2 := by
      funext p
      have h1 : ‖p.1.1.2‖ = 1 := p.2
      simp [bundlePhi, h1, bundleChi_one]
    rw [heq]
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuousOn_lineOf.prodMk continuous_subtype_val

/-- **Lemma B5 (Zeros and local homeomorphisms of `bundlePhi s`):** Under the hypotheses of
Lemma B1 there is a continuous `s` such that `bundlePhi s` vanishes at precisely four distinct
points `x i`, and there exist `ε > 0` and pairwise disjoint open neighborhoods `O i ∋ x i` such
that `bundlePhi s` maps each `O i` homeomorphically onto `ball 0 ε`. -/
theorem bundlePhi_zeros_and_local_homeos {d : ℕ} (hd : 3 ≤ d) {K : Set (E d)} (hK : IsConvexBody K)
    (h0_mc : IsMinkowskiCenter K 0) {rU : ℝ} (hrU : 0 < rU)
    (hU_sub : ball (0 : E d) rU ⊆ interior K)
    (hcap : ∀ q ∈ ball (0 : E d) rU, {S ∈ affineDiameters K | q ∈ S}.encard ≤ 4) :
    ∃ (s : LineSpace d → E d) (x : Fin 4 → DiskBundle d) (ε : ℝ)
      (O : Fin 4 → Set (DiskBundle d)),
      Continuous s ∧
      Function.Injective x ∧
      (∀ p : DiskBundle d, bundlePhi s p = 0 ↔ ∃ i : Fin 4, p = x i) ∧
      0 < ε ∧
      (∀ i, IsOpen (O i)) ∧ (∀ i, x i ∈ O i) ∧
      (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      (∀ i, ∀ p ∈ O i, bundlePhi s p ∈ ball (0 : E d) ε) ∧
      (∀ i, ∃ h : O i ≃ₜ ball (0 : E d) ε, ∀ p : O i, (h p).1 = bundlePhi s p.1) := by
  obtain ⟨roots, hroots_inj, hroots_exhaust, hB1⟩ :=
    four_persistent_directions hd hK h0_mc hrU hU_sub hcap
  obtain ⟨V, a, hV_open, hV_mem, hV_disj, hV_sing, ha_cont⟩ :=
    single_valued_neighborhoods hK hrU hU_sub hcap hroots_inj
      (fun i => (hroots_exhaust (roots i)).mpr ⟨i, rfl⟩)
  obtain ⟨W, s, hW_open, hW_mem, hW_cl, hW_disj, hs_cont, hs_perp, hs_zero, hs_W⟩ :=
    exists_perp_field hK hrU hU_sub hroots_exhaust hV_open hV_mem hV_disj hV_sing ha_cont
  -- The four zero points `x i = (roots i, 0)`
  let x : Fin 4 → DiskBundle d := fun i => ⟨(roots i, 0), by simp [lineProj], by simp⟩
  have hx_inj : Function.Injective x := fun i j hij =>
    hroots_inj (congrArg (fun p : DiskBundle d => p.1.1) hij)
  have hPhi_zero : ∀ p : DiskBundle d, bundlePhi s p = 0 ↔ ∃ i : Fin 4, p = x i := by
    intro p
    constructor
    · intro h0
      have hsq := norm_sq_add_of_line_perp (ℓ := p.1.1) (y := p.1.2)
        (z := bundleChi ‖p.1.2‖ • s p.1.1) p.2.1
        (by
          rw [lineProj, map_smul]
          change bundleChi ‖p.1.2‖ • lineProj p.1.1 (s p.1.1) = 0
          rw [hs_perp p.1.1, smul_zero])
      rw [show p.1.2 + bundleChi ‖p.1.2‖ • s p.1.1 = 0 from h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hy0 : p.1.2 = 0 := by
        have : ‖p.1.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1.2‖, sq_nonneg ‖bundleChi ‖p.1.2‖ • s p.1.1‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hs0 : s p.1.1 = 0 := by
        simp only [bundlePhi, hy0, norm_zero, bundleChi_eq_one (t := 0) (by norm_num),
          one_smul, zero_add] at h0
        exact h0
      obtain ⟨i, hi⟩ := (hs_zero p.1.1).mp hs0
      exact ⟨i, Subtype.ext (Prod.ext hi hy0)⟩
    · rintro ⟨i, rfl⟩
      simp [bundlePhi, x, (hs_zero (roots i)).mpr ⟨i, rfl⟩]
  -- Choose disjoint closed neighborhoods `C i = closedBall (roots i) rC i ⊆ W i`
  have hC_rad : ∀ i : Fin 4, ∃ r : ℝ, 0 < r ∧ closedBall (roots i) r ⊆ W i := fun i => by
    obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.mp (hW_open i) (roots i) (hW_mem i)
    exact ⟨r₀ / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose rC hrC_pos hrC_sub using hC_rad
  let Ci : Fin 4 → Set (LineSpace d) := fun i => closedBall (roots i) (rC i)
  let Bi : Fin 4 → Set (LineSpace d) := fun i => ball (roots i) (rC i)
  have hBi_disj : ∀ i j, i ≠ j → Disjoint (Bi i) (Bi j) := fun i j hij =>
    (hW_disj i j hij).mono (ball_subset_closedBall.trans (hrC_sub i))
      (ball_subset_closedBall.trans (hrC_sub j))
  -- Apply Lemma B1 to the open neighborhoods `Bi i`
  obtain ⟨δ, hδ_pos, hδ_sub, hδ_B1⟩ :=
    hB1 Bi (fun _ => isOpen_ball) (fun i => mem_ball_self (hrC_pos i)) hBi_disj
  -- Define compact cylinders `Ki i = {p | p.1.1 ∈ Ci i ∧ ‖p.1.2‖ ≤ 1/2}` and open interiors `intKi i`
  let Ki : Fin 4 → Set (DiskBundle d) := fun i => {p | p.1.1 ∈ Ci i ∧ ‖p.1.2‖ ≤ 1 / 2}
  let intKi : Fin 4 → Set (DiskBundle d) := fun i => {p | p.1.1 ∈ Bi i ∧ ‖p.1.2‖ < 1 / 2}
  have hKi_comp : ∀ i, IsCompact (Ki i) := fun i =>
    IsClosed.isCompact (s := Ki i)
      ((isClosed_closedBall.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isClosed_Iic.preimage (continuous_snd.comp continuous_subtype_val).norm))
  have hintKi_open : ∀ i, IsOpen (intKi i) := fun i =>
    (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val).norm)
  have hintKi_sub : ∀ i, intKi i ⊆ Ki i := fun i _ hp =>
    ⟨ball_subset_closedBall hp.1, hp.2.le⟩
  -- Compact complement `T \ ⋃ intKi i` avoids all 4 zeros, so `‖bundlePhi s‖` has positive minimum `m₀`
  set Comp : Set (DiskBundle d) := (⋃ i, intKi i)ᶜ
  have hComp_comp : IsCompact Comp := (isOpen_iUnion hintKi_open).isClosed_compl.isCompact
  have hex_m0 : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ p ∈ Comp, m₀ ≤ ‖bundlePhi s p‖ := by
    by_cases hne : Comp.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hComp_comp.exists_isMinOn hne (bundlePhi_continuous hs_cont).norm.continuousOn
      have hpos : 0 < ‖bundlePhi s p₀‖ := by
        rw [norm_pos_iff]
        intro h0
        obtain ⟨i, rfl⟩ := (hPhi_zero p₀).mp h0
        exact hp₀ (Set.mem_iUnion.mpr ⟨i, mem_ball_self (hrC_pos i), by norm_num [x]⟩)
      exact ⟨‖bundlePhi s p₀‖, hpos, fun p hp => hmin hp⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p hp => by rw [hne] at hp; exact False.elim hp⟩
  obtain ⟨m₀, hm₀_pos, hm₀_bound⟩ := hex_m0
  set ε := min (m₀ / 2) (min (1 / 4 : ℝ) δ)
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) hδ_pos)
  have hε_lt_m0 : ε < m₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hε_le_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  -- On `Ki i`, `bundlePhi s p = v` iff `p.1.2 = lineProj p.1.1 v ∧ perpProj p.1.1 (a p.1.1) = perpProj p.1.1 v`
  have hPhi_on_Ki : ∀ i, ∀ p ∈ Ki i, ∀ v : E d,
      bundlePhi s p = v ↔ p.1.2 = lineProj p.1.1 v ∧ perpProj p.1.1 (a p.1.1) = perpProj p.1.1 v := by
    intro i p hp v
    have hW_mem : p.1.1 ∈ W i := hrC_sub i hp.1
    have hchi : bundleChi ‖p.1.2‖ = 1 := bundleChi_eq_one hp.2
    have hphi : bundlePhi s p = p.1.2 + perpProj p.1.1 (a p.1.1) := by
      simp only [bundlePhi, hchi, one_smul, hs_W i p.1.1 hW_mem]
    rw [hphi]
    constructor
    · intro heq
      have h1 : lineProj p.1.1 v = p.1.2 := by
        rw [← heq]
        simp only [lineProj, map_add]
        have hperp : lineProj p.1.1 (perpProj p.1.1 (a p.1.1)) = 0 := lineProj_perpProj _ _
        simp only [lineProj] at hperp
        rw [hperp, add_zero]
        exact p.2.1
      have h2 : perpProj p.1.1 v = perpProj p.1.1 (a p.1.1) := by
        rw [← heq]
        simp only [perpProj, map_add]
        have h1' : p.1.1.1 p.1.2 = p.1.2 := p.2.1
        have h2' : p.1.1.1 (perpProj p.1.1 (a p.1.1)) = 0 := lineProj_perpProj _ _
        simp only [perpProj] at h2' ⊢
        rw [h1', h2']; abel
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨hy, hq⟩
      rw [hy, hq]
      simp only [lineProj, perpProj]; abel
  -- For each `i`, build the closed-ball homeomorphism `Ki i ∩ Φ⁻¹(closedBall 0 ε) ≃ₜ closedBall 0 ε`
  -- and restrict to the open neighborhood `O i = intKi i ∩ Φ⁻¹(ball 0 ε)`!
  let O : Fin 4 → Set (DiskBundle d) := fun i => intKi i ∩ bundlePhi s ⁻¹' ball (0 : E d) ε
  have hO_open : ∀ i, IsOpen (O i) := fun i =>
    (hintKi_open i).inter (isOpen_ball.preimage (bundlePhi_continuous hs_cont))
  have hO_mem : ∀ i, x i ∈ O i := fun i =>
    ⟨⟨mem_ball_self (hrC_pos i), by norm_num [x]⟩, by
      simp only [mem_preimage, (hPhi_zero (x i)).mpr ⟨i, rfl⟩, mem_ball_self hε_pos]⟩
  have hO_disj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    Set.disjoint_left.mpr fun p h1 h2 =>
      Set.disjoint_left.mp (hBi_disj i j hij) h1.1.1 h2.1.1
  refine ⟨s, x, ε, O, hs_cont, hx_inj, hPhi_zero, hε_pos, hO_open, hO_mem, hO_disj,
    fun i p hp => hp.2, ?_⟩
  intro i
  set Dom : Set (DiskBundle d) := Ki i ∩ bundlePhi s ⁻¹' closedBall (0 : E d) ε
  have hDom_comp : IsCompact Dom :=
    (hKi_comp i).inter_right (isClosed_closedBall.preimage (bundlePhi_continuous hs_cont))
  have : CompactSpace Dom := isCompact_iff_compactSpace.mp hDom_comp
  let fDom : Dom → closedBall (0 : E d) ε := fun p => ⟨bundlePhi s p.1, p.2.2⟩
  have hfDom_cont : Continuous fDom :=
    Continuous.subtype_mk ((bundlePhi_continuous hs_cont).comp continuous_subtype_val) _
  -- Bijectivity of `fDom`: follows from B1 on `closedBall 0 δ` + `hPhi_on_Ki`!
  have hfDom_bij : Function.Bijective fDom := by
    constructor
    · -- Injective
      rintro ⟨p₁, hp₁K, hp₁B⟩ ⟨p₂, hp₂K, hp₂B⟩ heq
      have hphi_eq : bundlePhi s p₁ = bundlePhi s p₂ := congrArg Subtype.val heq
      set v := bundlePhi s p₁
      have hv_δ : v ∈ closedBall (0 : E d) δ := closedBall_subset_closedBall hε_le_δ hp₁B
      have hv_int : v ∈ interior K := hU_sub (hδ_sub hv_δ)
      obtain ⟨hy₁, hq₁⟩ := (hPhi_on_Ki i p₁ hp₁K v).mp rfl
      obtain ⟨hy₂, hq₂⟩ := (hPhi_on_Ki i p₂ hp₂K v).mp hphi_eq.symm
      have hroot₁ : IsRoot K v p₁.1.1 := by
        refine (isRoot_iff_exists_midpoint_perpProj hK hv_int p₁.1.1).mpr ⟨a p₁.1.1, ?_, hq₁⟩
        rw [hV_sing i p₁.1.1 (hW_cl i (subset_closure (hrC_sub i hp₁K.1)))]; exact mem_singleton _
      have hroot₂ : IsRoot K v p₂.1.1 := by
        refine (isRoot_iff_exists_midpoint_perpProj hK hv_int p₂.1.1).mpr ⟨a p₂.1.1, ?_, hq₂⟩
        rw [hV_sing i p₂.1.1 (hW_cl i (subset_closure (hrC_sub i hp₂K.1)))]; exact mem_singleton _
      -- Both `p₁.1.1` and `p₂.1.1` lie in `Bi i` (since `‖v‖ ≤ ε < m₀` forces `p₁, p₂ ∈ ⋃ intKi j`)
      have hin_Bi : ∀ p : DiskBundle d, p ∈ Ki i → bundlePhi s p = v → p.1.1 ∈ Bi i := by
        intro p hpK hpv
        have hnotComp : p ∉ Comp := fun hC => by
          have := hm₀_bound p hC
          rw [hpv] at this
          linarith [mem_closedBall_zero_iff.mp hp₁B]
        simp only [Comp, mem_compl_iff, not_not, mem_iUnion] at hnotComp
        obtain ⟨j, hj⟩ := hnotComp
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hW_disj j i hne)
            (hrC_sub j (ball_subset_closedBall hj.1)) (hrC_sub i hpK.1)
        exact hji ▸ hj.1
      have hℓ_eq : p₁.1.1 = p₂.1.1 := by
        obtain ⟨ℓ, -, huniq⟩ := (hδ_B1 v hv_δ).1 i
        rw [huniq p₁.1.1 ⟨hin_Bi p₁ hp₁K rfl, hroot₁⟩,
            huniq p₂.1.1 ⟨hin_Bi p₂ hp₂K hphi_eq.symm, hroot₂⟩]
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext hℓ_eq
      rw [hy₁, hy₂, hℓ_eq]
    · -- Surjective
      rintro ⟨v, hvB⟩
      have hv_δ : v ∈ closedBall (0 : E d) δ := closedBall_subset_closedBall hε_le_δ hvB
      have hv_int : v ∈ interior K := hU_sub (hδ_sub hv_δ)
      obtain ⟨ℓ, ⟨hℓBi, hℓroot⟩, -⟩ := (hδ_B1 v hv_δ).1 i
      have hℓCi : ℓ ∈ Ci i := ball_subset_closedBall hℓBi
      have hℓVi : ℓ ∈ V i := hW_cl i (subset_closure (hrC_sub i hℓCi))
      obtain ⟨a₀, ha₀, hperp⟩ := (isRoot_iff_exists_midpoint_perpProj hK hv_int ℓ).mp hℓroot
      have ha_eq : a₀ = a ℓ := by rw [hV_sing i ℓ hℓVi, mem_singleton_iff] at ha₀; exact ha₀
      have hy_norm : ‖lineProj ℓ v‖ ≤ 1 / 2 :=
        (norm_lineProj_le ℓ v).trans ((mem_closedBall_zero_iff.mp hvB).trans hε_lt_half.le)
      let p : DiskBundle d := ⟨(ℓ, lineProj ℓ v), lineProj_idem ℓ v, by linarith⟩
      have hpK : p ∈ Ki i := ⟨hℓCi, hy_norm⟩
      have hpPhi : bundlePhi s p = v := (hPhi_on_Ki i p hpK v).mpr ⟨rfl, ha_eq ▸ hperp⟩
      exact ⟨⟨p, hpK, show bundlePhi s p ∈ closedBall (0 : E d) ε by rw [hpPhi]; exact hvB⟩,
        Subtype.ext hpPhi⟩
  let eDom : Dom ≃ₜ closedBall (0 : E d) ε :=
    hfDom_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fDom hfDom_bij)
  -- Restrict `eDom` to `O i ≃ₜ ball 0 ε`!
  have hO_sub_Dom : O i ⊆ Dom := fun p ⟨hpInt, hpBall⟩ =>
    ⟨hintKi_sub i hpInt, ball_subset_closedBall hpBall⟩
  have hinv_maps : ∀ v : ball (0 : E d) ε, (eDom.symm ⟨v.1, ball_subset_closedBall v.2⟩).1 ∈ O i := by
    intro v
    set pDom := eDom.symm ⟨v.1, ball_subset_closedBall v.2⟩
    have hphi : bundlePhi s pDom.1 = v.1 := by
      have := congrArg Subtype.val (eDom.apply_symm_apply ⟨v.1, ball_subset_closedBall v.2⟩)
      exact this
    have hnotComp : pDom.1 ∉ Comp := fun hC => by
      have := hm₀_bound pDom.1 hC
      rw [hphi] at this
      linarith [mem_ball_zero_iff.mp v.2]
    simp only [Comp, mem_compl_iff, not_not, mem_iUnion] at hnotComp
    obtain ⟨j, hj⟩ := hnotComp
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hW_disj j i hne)
        (hrC_sub j (ball_subset_closedBall hj.1)) (hrC_sub i pDom.2.1.1)
    exact ⟨hji ▸ hj, show bundlePhi s pDom.1 ∈ ball (0 : E d) ε by rw [hphi]; exact v.2⟩
  refine ⟨{
    toFun := fun p => ⟨bundlePhi s p.1, p.2.2⟩
    invFun := fun v => ⟨(eDom.symm ⟨v.1, ball_subset_closedBall v.2⟩).1, hinv_maps v⟩
    left_inv := fun p => by
      apply Subtype.ext
      have := congrArg Subtype.val (eDom.symm_apply_apply ⟨p.1, hO_sub_Dom p.2⟩)
      exact this
    right_inv := fun v => by
      apply Subtype.ext
      have := congrArg Subtype.val (eDom.apply_symm_apply ⟨v.1, ball_subset_closedBall v.2⟩)
      exact this
    continuous_toFun := Continuous.subtype_mk ((bundlePhi_continuous hs_cont).comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_subtype_val.comp (eDom.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _))) _
  }, fun _ => rfl⟩

end GrunbaumAffineDiametersConjecture

