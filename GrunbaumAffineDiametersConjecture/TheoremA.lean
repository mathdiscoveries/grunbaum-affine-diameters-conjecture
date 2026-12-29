/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GrunbaumAffineDiametersConjecture.ConvexGeom
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# Part I Proof: Lemmas A3, A4, Theorem A, and `grunbaumConjecture3`

* **Lemma A3 (`exists_improving_shift`):** Minkowski gauge `minkGauge`, its homogeneity,
  subadditivity, and continuity, and the fixed improving shift along any non-diameter
  direction. Corollary: every local maximum of `logRatio K q` on `S^{d-1}` gives an
  affine diameter (`isDiamDir_of_isLocalMax_logRatio`).
* **Lemma A4 (`exists_diamDir_at_pathLevel`):** Intermediate minimax path level `pathLevel`,
  its `L^∞` stability (`abs_pathLevel_sub_le`), and existence of an affine diameter at level
  `pathLevel K q a b` whenever it lies strictly below `min (logRatio K q a) (logRatio K q b)`.
* **Sphere detour (`exists_spherePath_avoiding`):** For `d ≥ 3`, `S^{d-1}` minus any finite
  set is path-connected via a two-segment normalized detour avoiding finitely many 2-planes.
* **Theorem A (`theoremA`):** For all `d ≥ 3`, every convex body `K ⊆ ℝ^d`, and every
  Minkowski center `p` of `K`, `p ∈ interior K` and `N(p) ≥ 4`.
* **Corollary (`grunbaumConjecture3`):** `GrunbaumConjecture3` (`Conjecture 3`).

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace GrunbaumAffineDiametersConjecture

open Metric Set Filter
open scoped RealInnerProductSpace Topology unitInterval

variable {d : ℕ}

/-! ### Lemma A3: Minkowski gauge and fixed improving shift -/

/-- Minkowski gauge `P(y) = |y| / ρ_0(y / |y|)` for `0 ∈ interior K`, with `P(0) = 0`. -/
noncomputable def minkGauge (K : Set (E d)) (y : E d) : ℝ :=
  if y = 0 then 0 else ‖y‖ / radialLen K 0 (‖y‖⁻¹ • y)

theorem minkGauge_zero (K : Set (E d)) : minkGauge K 0 = 0 := by
  simp [minkGauge]

theorem minkGauge_pos {K : Set (E d)} (hK : IsConvexBody K) (h0 : (0 : E d) ∈ interior K)
    {y : E d} (hy : y ≠ 0) : 0 < minkGauge K y := by
  simp only [minkGauge, hy, ↓reduceIte]
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  exact div_pos (norm_pos_iff.mpr hy) (radialLen_pos hK h0 hu)

theorem minkGauge_nonneg {K : Set (E d)} (hK : IsConvexBody K) (h0 : (0 : E d) ∈ interior K)
    (y : E d) : 0 ≤ minkGauge K y := by
  by_cases hy : y = 0
  · subst hy; simp [minkGauge]
  · exact (minkGauge_pos hK h0 hy).le

theorem minkGauge_unit {K : Set (E d)} {u : E d} (hu : ‖u‖ = 1) :
    minkGauge K u = (radialLen K 0 u)⁻¹ := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  simp [minkGauge, hu_ne, hu]

theorem minkGauge_smul {K : Set (E d)} {c : ℝ} (hc : 0 ≤ c) (y : E d) :
    minkGauge K (c • y) = c * minkGauge K y := by
  by_cases hc0 : c = 0
  · subst hc0; simp [minkGauge]
  by_cases hy0 : y = 0
  · subst hy0; simp [minkGauge]
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hcy_ne : c • y ≠ 0 := smul_ne_zero hc0 hy0
  have hnorm_cy : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
  have hdir : ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y := by
    rw [hnorm_cy, mul_inv, smul_smul]
    congr 1
    field_simp [hc_pos.ne', (norm_ne_zero_iff.mpr hy0)]
  simp only [minkGauge, hcy_ne, hy0, ↓reduceIte]
  rw [hdir, hnorm_cy]
  ring

theorem minkGauge_le_one_iff {K : Set (E d)} (hK : IsConvexBody K) (h0 : (0 : E d) ∈ interior K)
    {y : E d} : minkGauge K y ≤ 1 ↔ y ∈ K := by
  by_cases hy : y = 0
  · subst hy; simp [minkGauge, interior_subset h0]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
  have hr_pos : 0 < radialLen K 0 u := radialLen_pos hK h0 hu
  have hy_eq : y = 0 + ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  simp only [minkGauge, hy, ↓reduceIte]
  change ‖y‖ / radialLen K 0 u ≤ 1 ↔ y ∈ K
  rw [div_le_one hr_pos]
  constructor
  · intro hle
    set θ := ‖y‖ / radialLen K 0 u
    have hθ0 : 0 ≤ θ := div_nonneg hy_pos.le hr_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hr_pos).mpr hle
    have hcomb : (1 - θ) • (0 : E d) + θ • (0 + radialLen K 0 u • u) = y := by
      have hθr : θ * radialLen K 0 u = ‖y‖ := div_mul_cancel₀ _ hr_pos.ne'
      simp only [smul_zero, zero_add, smul_smul, hθr]
      simpa using hy_eq.symm
    rw [← hcomb]
    exact hK.2.1 (interior_subset h0) (radialLen_mem hK h0 hu) (by linarith) hθ0 (by ring)
  · intro hyK
    exact le_radialLen_of_mem hK.1 hu hy_pos.le (hy_eq ▸ hyK)

theorem minkGauge_add_le {K : Set (E d)} (hK : IsConvexBody K) (h0 : (0 : E d) ∈ interior K)
    (y₁ y₂ : E d) : minkGauge K (y₁ + y₂) ≤ minkGauge K y₁ + minkGauge K y₂ := by
  by_cases h1 : y₁ = 0
  · subst h1; simp [minkGauge]
  by_cases h2 : y₂ = 0
  · subst h2; simp [minkGauge]
  set a₁ := minkGauge K y₁
  set a₂ := minkGauge K y₂
  have ha₁ : 0 < a₁ := minkGauge_pos hK h0 h1
  have ha₂ : 0 < a₂ := minkGauge_pos hK h0 h2
  have ha12 : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  have hmem1 : a₁⁻¹ • y₁ ∈ K := by
    rw [← minkGauge_le_one_iff hK h0, minkGauge_smul (inv_nonneg.mpr ha₁.le)]
    simp [a₁, inv_mul_cancel₀ ha₁.ne']
  have hmem2 : a₂⁻¹ • y₂ ∈ K := by
    rw [← minkGauge_le_one_iff hK h0, minkGauge_smul (inv_nonneg.mpr ha₂.le)]
    simp [a₂, inv_mul_cancel₀ ha₂.ne']
  have hcomb : (a₁ + a₂)⁻¹ • (y₁ + y₂) =
      (a₁ / (a₁ + a₂)) • (a₁⁻¹ • y₁) + (a₂ / (a₁ + a₂)) • (a₂⁻¹ • y₂) := by
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1; field_simp [ha₁.ne', ha12.ne']
    · congr 1; field_simp [ha₂.ne', ha12.ne']
  have hmem12 : (a₁ + a₂)⁻¹ • (y₁ + y₂) ∈ K := by
    rw [hcomb]
    refine hK.2.1 hmem1 hmem2 (div_nonneg ha₁.le ha12.le) (div_nonneg ha₂.le ha12.le) ?_
    field_simp [ha12.ne']
  have hle1 : minkGauge K ((a₁ + a₂)⁻¹ • (y₁ + y₂)) ≤ 1 :=
    (minkGauge_le_one_iff hK h0).mpr hmem12
  rw [minkGauge_smul (inv_nonneg.mpr ha12.le)] at hle1
  have := mul_le_mul_of_nonneg_left hle1 ha12.le
  rw [← mul_assoc, mul_inv_cancel₀ ha12.ne', one_mul, mul_one] at this
  exact this

theorem minkGauge_continuous {K : Set (E d)} (hK : IsConvexBody K) (h0 : (0 : E d) ∈ interior K) :
    Continuous (minkGauge K) := by
  have h0' := h0
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0'
  obtain ⟨b, hb, hball⟩ := h0'
  have hbound : ∀ z : E d, minkGauge K z ≤ (2 / b) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [minkGauge]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hmem : (b / (2 * ‖z‖)) • z ∈ K := by
      apply hball
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : b / (2 * ‖z‖) * ‖z‖ = b / 2 := by field_simp [hz_pos.ne']
      linarith
    have hle1 := (minkGauge_le_one_iff hK h0).mpr hmem
    rw [minkGauge_smul (by positivity)] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 2 * ‖z‖ / b)
    have hcancel : 2 * ‖z‖ / b * (b / (2 * ‖z‖)) = 1 := by field_simp [hb.ne', hz_pos.ne']
    rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
    rw [show 2 * ‖z‖ / b = 2 / b * ‖z‖ by ring] at hmul
    exact hmul
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε * b / 2, by positivity, fun y' hy' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hy'
  have h1 : minkGauge K y' - minkGauge K y ≤ (2 / b) * ‖y' - y‖ := by
    have := minkGauge_add_le hK h0 y (y' - y)
    have hrew : y + (y' - y) = y' := by abel
    rw [hrew] at this
    linarith [hbound (y' - y)]
  have h2 : minkGauge K y - minkGauge K y' ≤ (2 / b) * ‖y' - y‖ := by
    have := minkGauge_add_le hK h0 y' (y - y')
    have hrew : y' + (y - y') = y := by abel
    rw [hrew] at this
    have hb2 := hbound (y - y')
    rw [norm_sub_rev] at hb2
    linarith
  have hprod : (2 / b) * ‖y' - y‖ < ε := by
    calc (2 / b) * ‖y' - y‖ < (2 / b) * (ε * b / 2) :=
          mul_lt_mul_of_pos_left hy' (by positivity)
      _ = ε := by field_simp [hb.ne']
  exact ⟨by linarith, by linarith⟩

theorem minkGauge_ratio {K : Set (E d)} {y : E d} (hy : y ≠ 0) :
    minkGauge K (-y) / minkGauge K y = ratioFn K 0 (‖y‖⁻¹ • y) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [minkGauge, hny, hy, ↓reduceIte, norm_neg, smul_neg, ratioFn]
  field_simp [hyn]

/-- **Lemma A3 (Fixed improving shift):** if the chord through `q ∈ interior K` in direction
`u ∈ S^{d-1}` is not an affine diameter, there exist a shift vector `x`, radius `rV > 0`,
and `δ > 0` such that `y + t • x ≠ 0` and
`logRatio K q (‖y + t • x‖⁻¹ • (y + t • x)) > logRatio K q y`
for all `y ∈ ball u rV ∩ sphere 0 1` and `0 < t < δ`. -/
theorem exists_improving_shift {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1) (hnd : ¬ IsDiamDir K q u) :
    ∃ (x : E d) (rV δ : ℝ), 0 < rV ∧ 0 < δ ∧
      ∀ y ∈ ball u rV ∩ sphere (0 : E d) 1, ∀ t : ℝ, 0 < t → t < δ →
        y + t • x ≠ 0 ∧
        logRatio K q y < logRatio K q (‖y + t • x‖⁻¹ • (y + t • x)) := by
  set K₀ := (fun v => v - q) '' K
  have hK₀ : IsConvexBody K₀ := hK.translate q
  have h0 : (0 : E d) ∈ interior K₀ := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq ⊢
    obtain ⟨ε, hε, hb⟩ := hq
    refine ⟨ε, hε, fun z hz => ⟨z + q, hb ?_, add_sub_cancel_right z q⟩⟩
    simpa [mem_ball, dist_eq_norm] using hz
  have hrad_eq : ∀ v, radialLen K₀ 0 v = radialLen K q v := fun v => by
    have := radialLen_translate (K := K) q q v
    simpa [K₀] using this
  have hlog_eq : ∀ v, logRatio K₀ 0 v = logRatio K q v := fun v => by
    have := logRatio_translate (K := K) q q v
    simpa [K₀] using this
  have hL_eq : chordLen K₀ u = chordLen K u := chordLen_translate q u
  set L := chordLen K₀ u
  have hL_pos : 0 < L := chordLen_pos hK₀ hu
  have hL_strict : radialLen K₀ 0 u + radialLen K₀ 0 (-u) < L := by
    have hle := radialLen_add_neg_le_chordLen hK₀ h0 hu
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hnd
      exact ⟨hu, by rwa [← hrad_eq u, ← hrad_eq (-u), ← hL_eq]⟩
  obtain ⟨x, hxK₀, w, hwK₀, hxw⟩ := chordLen_mem_diffBody hK₀ hu
  have hPx : minkGauge K₀ x ≤ 1 := (minkGauge_le_one_iff hK₀ h0).mpr hxK₀
  have hPw : minkGauge K₀ w ≤ 1 := (minkGauge_le_one_iff hK₀ h0).mpr hwK₀
  let B : E d → ℝ := fun y =>
    L * minkGauge K₀ y * minkGauge K₀ (-y) - minkGauge K₀ y - minkGauge K₀ (-y) -
      L * minkGauge K₀ y * minkGauge K₀ (u - y)
  have hB_cont : Continuous B := by
    have hP := minkGauge_continuous hK₀ h0
    have hPn := hP.comp continuous_neg
    have hPu : Continuous (fun y : E d => minkGauge K₀ (u - y)) :=
      hP.comp (continuous_const.sub continuous_id)
    exact ((((continuous_const.mul hP).mul hPn).sub hP).sub hPn).sub
      ((continuous_const.mul hP).mul hPu)
  have hu' : ‖-u‖ = 1 := by simpa using hu
  have hBu_pos : 0 < B u := by
    have hr1 := radialLen_pos hK₀ h0 hu
    have hr2 := radialLen_pos hK₀ h0 hu'
    simp only [B, sub_self, minkGauge_zero, mul_zero, sub_zero, minkGauge_unit hu,
      minkGauge_unit hu']
    have hrew : L * (radialLen K₀ 0 u)⁻¹ * (radialLen K₀ 0 (-u))⁻¹ -
        (radialLen K₀ 0 u)⁻¹ - (radialLen K₀ 0 (-u))⁻¹ =
        (L - radialLen K₀ 0 u - radialLen K₀ 0 (-u)) /
          (radialLen K₀ 0 u * radialLen K₀ 0 (-u)) := by
      field_simp [hr1.ne', hr2.ne']
      ring
    rw [hrew]
    exact div_pos (by linarith) (mul_pos hr1 hr2)
  have hopen : IsOpen {y : E d | 0 < B y} := isOpen_Ioi.preimage hB_cont
  obtain ⟨rV, hrV_pos, hV_pos⟩ := Metric.isOpen_iff.mp hopen u hBu_pos
  set δ := 1 / (‖x‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨x, rV, δ, hrV_pos, hδ_pos, fun y ⟨hyV, hyS⟩ t ht0 htδ => ?_⟩
  have hy1 : ‖y‖ = 1 := by simpa using hyS
  have hy_ne : y ≠ 0 := by intro h; rw [h, norm_zero] at hy1; norm_num at hy1
  have hytx_norm : 0 < ‖y + t • x‖ := by
    have htri := norm_add_le (y + t • x) (-(t • x))
    have hrew : y + t • x + -(t • x) = y := by abel
    rw [hrew, hy1, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le] at htri
    have ht_mul : t * ‖x‖ < 1 := by
      calc t * ‖x‖ ≤ t * (‖x‖ + 1) := by nlinarith [ht0.le]
        _ < δ * (‖x‖ + 1) := mul_lt_mul_of_pos_right htδ (by positivity)
        _ = 1 := by simp only [δ]; field_simp [(by positivity : (‖x‖ + 1 : ℝ) ≠ 0)]
    linarith
  have hytx_ne : y + t • x ≠ 0 := norm_pos_iff.mp hytx_norm
  refine ⟨hytx_ne, ?_⟩
  have hineq1 : minkGauge K₀ (y + t • x) ≤ minkGauge K₀ y + t := by
    have h1 := minkGauge_add_le hK₀ h0 y (t • x)
    rw [minkGauge_smul ht0.le] at h1
    nlinarith [ht0.le, hPx]
  have hineq2 : (1 + t * L) * minkGauge K₀ (-y) ≤
      minkGauge K₀ (-(y + t • x)) + t + t * L * minkGauge K₀ (u - y) := by
    have hid : (1 + t * L) • (-y) = -(y + t • x) + t • w + (t * L) • (u - y) := by
      have hxu : (t * L) • u = t • (x - w) := by rw [← hxw, smul_smul]
      calc (1 + t * L) • (-y) = -y - (t * L) • y := by rw [add_smul, one_smul, smul_neg, sub_eq_add_neg]
        _ = -y - t • x + t • w + t • (x - w) - (t * L) • y := by rw [smul_sub]; abel
        _ = -(y + t • x) + t • w + (t * L) • (u - y) := by
            rw [← hxu, smul_sub, neg_add]; abel
    have h1 := minkGauge_smul (K := K₀) (by positivity : (0 : ℝ) ≤ 1 + t * L) (-y)
    rw [← h1, hid]
    have h2 := minkGauge_add_le hK₀ h0 (-(y + t • x) + t • w) ((t * L) • (u - y))
    have h3 := minkGauge_add_le hK₀ h0 (-(y + t • x)) (t • w)
    rw [minkGauge_smul (by positivity)] at h2
    rw [minkGauge_smul ht0.le] at h3
    nlinarith [ht0.le, hPw]
  have hPy_pos : 0 < minkGauge K₀ y := minkGauge_pos hK₀ h0 hy_ne
  have hPny_pos : 0 < minkGauge K₀ (-y) := minkGauge_pos hK₀ h0 (neg_ne_zero.mpr hy_ne)
  have hPytx_pos : 0 < minkGauge K₀ (y + t • x) := minkGauge_pos hK₀ h0 hytx_ne
  have hBy : 0 < B y := hV_pos hyV
  have hcross : minkGauge K₀ (-y) * minkGauge K₀ (y + t • x) <
      minkGauge K₀ y * minkGauge K₀ (-(y + t • x)) := by
    have hmul1 := mul_le_mul_of_nonneg_left hineq1 hPny_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hineq2 hPy_pos.le
    have hdiff : t * B y ≤
        minkGauge K₀ y * minkGauge K₀ (-(y + t • x)) -
          minkGauge K₀ (-y) * minkGauge K₀ (y + t • x) := by
      simp only [B]; nlinarith
    have htB : 0 < t * B y := mul_pos ht0 hBy
    linarith
  rw [← hlog_eq y, ← hlog_eq (‖y + t • x‖⁻¹ • (y + t • x))]
  simp only [logRatio]
  apply Real.log_lt_log (ratioFn_pos hK₀ h0 hy1)
  have hr1 : ratioFn K₀ 0 y = minkGauge K₀ (-y) / minkGauge K₀ y := by
    have := minkGauge_ratio (K := K₀) hy_ne
    simpa [hy1] using this.symm
  have hr2 : ratioFn K₀ 0 (‖y + t • x‖⁻¹ • (y + t • x)) =
      minkGauge K₀ (-(y + t • x)) / minkGauge K₀ (y + t • x) :=
    (minkGauge_ratio (K := K₀) hytx_ne).symm
  rw [hr1, hr2, div_lt_div_iff₀ hPy_pos hPytx_pos, mul_comm (minkGauge K₀ (-(y + t • x)))]
  exact hcross

/-- Every local maximum of `logRatio K q` on `S^{d-1}` gives an affine diameter through `q`. -/
theorem isDiamDir_of_isLocalMax_logRatio {K : Set (E d)} (hK : IsConvexBody K)
    {q u : E d} (hq : q ∈ interior K) (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 < r)
    (hmax : ∀ y ∈ ball u r ∩ sphere (0 : E d) 1, logRatio K q y ≤ logRatio K q u) :
    IsDiamDir K q u := by
  by_contra hnd
  obtain ⟨x, rV, δ, hrV, hδ, hshift⟩ := exists_improving_shift hK hq hu hnd
  set t := min (δ / 2) (min (1 / (2 * (‖x‖ + 1))) (r / (4 * (‖x‖ + 1))))
  have ht0 : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu_mem : u ∈ ball u rV ∩ sphere (0 : E d) 1 := ⟨mem_ball_self hrV, by simp [hu]⟩
  obtain ⟨hux_ne, hlt⟩ := hshift u hu_mem t ht0 htδ
  set w := ‖u + t • x‖⁻¹ • (u + t • x)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hux_ne)]
  have hw_dist : dist w u < r := by
    rw [dist_eq_norm]
    have htx : ‖t • x‖ ≤ t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have hnorm_diff : |‖u + t • x‖ - 1| ≤ t * ‖x‖ := by
      rw [← hu]
      exact (abs_norm_sub_norm_le (u + t • x) u).trans (by simpa [add_sub_cancel_left] using htx)
    have hux_pos : 0 < ‖u + t • x‖ := norm_pos_iff.mpr hux_ne
    have hux_ge : 1 / 2 ≤ ‖u + t • x‖ := by
      have ht1 : t ≤ 1 / (2 * (‖x‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul : t * ‖x‖ ≤ 1 / 2 := by
        have hstep : t * (‖x‖ + 1) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)
          have hrew : 1 / (2 * (‖x‖ + 1)) * (‖x‖ + 1) = 1 / 2 := by
            field_simp [(by positivity : (‖x‖ + 1 : ℝ) ≠ 0)]
          linarith
        nlinarith [norm_nonneg x]
      linarith [(abs_le.mp hnorm_diff).1]
    have hw_sub : w - u = ‖u + t • x‖⁻¹ • ((1 - ‖u + t • x‖) • u + t • x) := by
      simp only [w, smul_add, sub_smul, one_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hux_pos.ne']
      abel
    rw [hw_sub, norm_smul, norm_inv, norm_norm]
    have htri : ‖(1 - ‖u + t • x‖) • u + t • x‖ ≤ 2 * (t * ‖x‖) := by
      calc ‖(1 - ‖u + t • x‖) • u + t • x‖
          ≤ ‖(1 - ‖u + t • x‖) • u‖ + ‖t • x‖ := norm_add_le _ _
        _ = |1 - ‖u + t • x‖| * 1 + t * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs, hu, norm_smul, Real.norm_of_nonneg ht0.le]
        _ ≤ t * ‖x‖ + t * ‖x‖ := by
            rw [mul_one, abs_sub_comm]; linarith
        _ = 2 * (t * ‖x‖) := by ring
    have ht2 : t ≤ r / (4 * (‖x‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul2 : t * ‖x‖ < r / 4 := by
      have hstep : t * (‖x‖ + 1) ≤ r / 4 := by
        have := mul_le_mul_of_nonneg_right ht2 (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)
        have hrew : r / (4 * (‖x‖ + 1)) * (‖x‖ + 1) = r / 4 := by
          field_simp [(by positivity : (‖x‖ + 1 : ℝ) ≠ 0)]
        linarith
      nlinarith [ht0]
    have hinv_le : ‖u + t • x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hux_pos two_pos]; linarith
    calc ‖u + t • x‖⁻¹ * ‖(1 - ‖u + t • x‖) • u + t • x‖
        ≤ 2 * (2 * (t * ‖x‖)) := mul_le_mul hinv_le htri (norm_nonneg _) two_pos.le
      _ < 2 * (2 * (r / 4)) := by linarith
      _ = r := by ring
  exact not_le_of_gt hlt (hmax w ⟨hw_dist, by simp [hw_norm]⟩)

/-! ### Lemma A4: Intermediate path level -/

/-- A continuous path on the unit sphere `S^{d-1}` from `a` to `b`. -/
def IsSpherePath (a b : E d) (γ : I → E d) : Prop :=
  Continuous γ ∧ (∀ t : I, ‖γ t‖ = 1) ∧ γ 0 = a ∧ γ 1 = b

/-- Minimax path level `c(q) = sup_γ min_t logRatio K q (γ t)` over sphere paths from `a` to `b`. -/
noncomputable def pathLevel (K : Set (E d)) (q a b : E d) : ℝ :=
  sSup {m : ℝ | ∃ γ : I → E d, IsSpherePath a b γ ∧ ∀ t : I, m ≤ logRatio K q (γ t)}

theorem logRatio_continuousOn_sphere {K : Set (E d)} (hK : IsConvexBody K)
    {q : E d} (hq : q ∈ interior K) :
    ContinuousOn (logRatio K q) (sphere (0 : E d) 1) := by
  have h1 := logRatio_continuousOn hK
  have h2 : ContinuousOn (fun u : E d => (q, u)) (sphere (0 : E d) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hcomp := h1.comp h2 (fun u hu => ⟨hq, hu⟩)
  have hfun : ((fun p : E d × E d => logRatio K p.1 p.2) ∘ fun u : E d => (q, u)) = logRatio K q :=
    rfl
  rwa [hfun] at hcomp

theorem pathLevel_set_nonempty {K : Set (E d)} (hK : IsConvexBody K)
    {q a b : E d} (hq : q ∈ interior K)
    (hex : ∃ γ : I → E d, IsSpherePath a b γ) :
    {m : ℝ | ∃ γ : I → E d, IsSpherePath a b γ ∧ ∀ t : I, m ≤ logRatio K q (γ t)}.Nonempty := by
  obtain ⟨γ, hγ⟩ := hex
  have hcont : Continuous (fun t : I => logRatio K q (γ t)) :=
    (logRatio_continuousOn_sphere hK hq).comp_continuous hγ.1 (fun t => by simp [hγ.2.1 t])
  obtain ⟨t₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨logRatio K q (γ t₀), γ, hγ, fun t => hmin (Set.mem_univ t)⟩

theorem pathLevel_set_bddAbove {K : Set (E d)} {q a b : E d} :
    BddAbove {m : ℝ | ∃ γ : I → E d, IsSpherePath a b γ ∧ ∀ t : I, m ≤ logRatio K q (γ t)} := by
  refine ⟨logRatio K q a, ?_⟩
  rintro m ⟨γ, hγ, hm⟩
  have := hm 0
  rwa [hγ.2.2.1] at this

theorem le_pathLevel_of_path {K : Set (E d)} {q a b : E d} {γ : I → E d}
    (hγ : IsSpherePath a b γ) {m : ℝ} (hm : ∀ t : I, m ≤ logRatio K q (γ t)) :
    m ≤ pathLevel K q a b :=
  le_csSup pathLevel_set_bddAbove ⟨γ, hγ, hm⟩

theorem abs_pathLevel_sub_le {K : Set (E d)} (hK : IsConvexBody K)
    {q₁ q₂ a b : E d} (hq₁ : q₁ ∈ interior K) (hq₂ : q₂ ∈ interior K)
    (hex : ∃ γ : I → E d, IsSpherePath a b γ)
    {ε : ℝ} (hε : ∀ u : E d, ‖u‖ = 1 → |logRatio K q₁ u - logRatio K q₂ u| ≤ ε) :
    |pathLevel K q₁ a b - pathLevel K q₂ a b| ≤ ε := by
  have hstep : ∀ p₁ p₂, p₁ ∈ interior K → p₂ ∈ interior K →
      (∀ u : E d, ‖u‖ = 1 → logRatio K p₁ u - logRatio K p₂ u ≤ ε) →
      pathLevel K p₁ a b - pathLevel K p₂ a b ≤ ε := by
    intro p₁ p₂ hp₁ hp₂ hdiff
    have hle : pathLevel K p₁ a b ≤ pathLevel K p₂ a b + ε := by
      refine csSup_le (pathLevel_set_nonempty hK hp₁ hex) ?_
      rintro m ⟨γ, hγ, hm⟩
      have hm2 : m - ε ≤ pathLevel K p₂ a b := by
        refine le_pathLevel_of_path hγ (fun t => ?_)
        have h1 := hm t
        have h2 := hdiff (γ t) (hγ.2.1 t)
        linarith
      linarith
    linarith
  rw [abs_le]
  constructor
  · have := hstep q₂ q₁ hq₂ hq₁ (fun u hu => by linarith [(abs_le.mp (hε u hu)).1])
    linarith
  · exact hstep q₁ q₂ hq₁ hq₂ (fun u hu => (abs_le.mp (hε u hu)).2)

/-- Single continuous bump step used in Lemma A4. -/
private noncomputable def bumpStep (x u : E d) (r α : ℝ) (y : E d) : E d :=
  let φ := α * max 0 (1 - dist y u / r)
  ‖y + φ • x‖⁻¹ • (y + φ • x)

/-- **Lemma A4 (Intermediate path level):** if `pathLevel K q a b < min (f_q a) (f_q b)`,
some direction on `S^{d-1}` at level `pathLevel K q a b` gives an affine diameter through `q`. -/
theorem exists_diamDir_at_pathLevel {K : Set (E d)} (hK : IsConvexBody K)
    {q a b : E d} (hq : q ∈ interior K) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hex : ∃ γ : I → E d, IsSpherePath a b γ)
    (hlt : pathLevel K q a b < min (logRatio K q a) (logRatio K q b)) :
    ∃ u : E d, IsDiamDir K q u ∧ logRatio K q u = pathLevel K q a b := by
  set c := pathLevel K q a b
  have hc_lt_a : c < logRatio K q a := lt_of_lt_of_le hlt (min_le_left _ _)
  have hc_lt_b : c < logRatio K q b := lt_of_lt_of_le hlt (min_le_right _ _)
  by_contra hno
  push Not at hno
  -- Compact level set `L_c = {u ∈ S^{d-1} | f_q u = c}`
  set Lc : Set (E d) := {u ∈ sphere (0 : E d) 1 | logRatio K q u = c}
  have hLc_comp : IsCompact Lc := by
    have hclosed : IsClosed {u : sphere (0 : E d) 1 | logRatio K q u = c} :=
      isClosed_singleton.preimage (logRatio_continuousOn_sphere hK hq).domRestrict
    have hsub : Lc = Subtype.val '' {u : sphere (0 : E d) 1 | logRatio K q u = c} := by
      ext u; simp [Lc, and_comm]
    rw [hsub]
    have : CompactSpace (sphere (0 : E d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
    exact hclosed.isCompact.image continuous_subtype_val
  -- For each `u ∈ Lc`, build a continuous sphere self-map fixing `a, b` and raising `ball u r`
  have hlocal : ∀ u ∈ Lc, ∃ (r : ℝ) (step : E d → E d), 0 < r ∧
      ContinuousOn step (sphere (0 : E d) 1) ∧
      (∀ y ∈ sphere (0 : E d) 1, step y ∈ sphere (0 : E d) 1) ∧
      step a = a ∧ step b = b ∧
      (∀ y ∈ sphere (0 : E d) 1, logRatio K q y ≤ logRatio K q (step y)) ∧
      (∀ y ∈ sphere (0 : E d) 1, y ∉ ball u r → step y = y) ∧
      (∀ y ∈ ball u r ∩ sphere (0 : E d) 1, logRatio K q y < logRatio K q (step y)) := by
    intro u ⟨huS, huc⟩
    have hu1 : ‖u‖ = 1 := by simpa using huS
    have hnd : ¬ IsDiamDir K q u := fun hd => hno u hd huc
    obtain ⟨x, rV, δ, hrV, hδ, hshift⟩ := exists_improving_shift hK hq hu1 hnd
    have hua : u ≠ a := fun h => by rw [h] at huc; linarith
    have hub : u ≠ b := fun h => by rw [h] at huc; linarith
    set r := min rV (min (dist u a) (dist u b))
    have hr_pos : 0 < r :=
      lt_min hrV (lt_min (dist_pos.mpr hua) (dist_pos.mpr hub))
    set α := min (δ / 2) (1 / (2 * (‖x‖ + 1)))
    have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
    have hα_lt_δ : α < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let φ : E d → ℝ := fun y => α * max 0 (1 - dist y u / r)
    have hφ_cont : Continuous φ :=
      continuous_const.mul (continuous_const.max (continuous_const.sub
        ((continuous_id.dist continuous_const).div_const r)))
    have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => mul_nonneg hα_pos.le (le_max_left _ _)
    have hφ_le_α : ∀ y, φ y ≤ α := fun y => by
      have h1 : max 0 (1 - dist y u / r) ≤ 1 := by
        apply max_le zero_le_one
        have : 0 ≤ dist y u / r := div_nonneg dist_nonneg hr_pos.le
        linarith
      calc φ y = α * max 0 (1 - dist y u / r) := rfl
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ = α := mul_one _
    have hφ_zero_of_notMem : ∀ y, y ∉ ball u r → φ y = 0 := fun y hy => by
      rw [mem_ball, not_lt] at hy
      have h1 : 1 ≤ dist y u / r := (one_le_div hr_pos).mpr hy
      simp [φ, max_eq_left (by linarith : 1 - dist y u / r ≤ 0)]
    have hφ_pos_of_mem : ∀ y, y ∈ ball u r → 0 < φ y := fun y hy => by
      rw [mem_ball] at hy
      have h1 : dist y u / r < 1 := (div_lt_one hr_pos).mpr hy
      exact mul_pos hα_pos (lt_max_of_lt_right (by linarith))
    have hdenom_ne : ∀ y ∈ sphere (0 : E d) 1, y + φ y • x ≠ 0 := by
      intro y hyS
      have hy1 : ‖y‖ = 1 := by simpa using hyS
      have htri := norm_add_le (y + φ y • x) (-(φ y • x))
      have hrew : y + φ y • x + -(φ y • x) = y := by abel
      rw [hrew, hy1, norm_neg, norm_smul, Real.norm_of_nonneg (hφ_nonneg y)] at htri
      have hα_x : α * ‖x‖ ≤ 1 / 2 := by
        have h1 : α ≤ 1 / (2 * (‖x‖ + 1)) := min_le_right _ _
        have hstep : α * (‖x‖ + 1) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)
          have hrew2 : 1 / (2 * (‖x‖ + 1)) * (‖x‖ + 1) = 1 / 2 := by
            field_simp [(by positivity : (‖x‖ + 1 : ℝ) ≠ 0)]
          linarith
        nlinarith [norm_nonneg x]
      have hφx : φ y * ‖x‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (hφ_le_α y) (norm_nonneg x)).trans hα_x
      exact norm_pos_iff.mp (by linarith)
    refine ⟨r, bumpStep x u r α, hr_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ContinuousOn
      intro y hyS
      have hvec : Continuous (fun z : E d => z + φ z • x) :=
        continuous_id.add (hφ_cont.smul continuous_const)
      have hnorm_ne : ‖y + φ y • x‖ ≠ 0 := norm_ne_zero_iff.mpr (hdenom_ne y hyS)
      exact ((hvec.norm.continuousAt.inv₀ hnorm_ne).smul hvec.continuousAt).continuousWithinAt
    · -- Maps sphere to sphere
      intro y hyS
      simp only [mem_sphere_zero_iff_norm, bumpStep]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hdenom_ne y hyS))]
    · -- Fixes a
      have ha_not : a ∉ ball u r := by
        rw [mem_ball, not_lt, dist_comm]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hφa : φ a = 0 := hφ_zero_of_notMem a ha_not
      simp only [bumpStep]; change ‖a + φ a • x‖⁻¹ • (a + φ a • x) = a
      rw [hφa]; simp [ha]
    · -- Fixes b
      have hb_not : b ∉ ball u r := by
        rw [mem_ball, not_lt, dist_comm]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hφb : φ b = 0 := hφ_zero_of_notMem b hb_not
      simp only [bumpStep]; change ‖b + φ b • x‖⁻¹ • (b + φ b • x) = b
      rw [hφb]; simp [hb]
    · -- Never lowers `logRatio K q`
      intro y hyS
      by_cases hyB : y ∈ ball u r
      · have hyV : y ∈ ball u rV := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hyB) (min_le_left _ _))
        have hpos := hφ_pos_of_mem y hyB
        have hlt_δ := lt_of_le_of_lt (hφ_le_α y) hα_lt_δ
        exact (hshift y ⟨hyV, hyS⟩ (φ y) hpos hlt_δ).2.le
      · have hφ0 : φ y = 0 := hφ_zero_of_notMem y hyB
        have hy1 : ‖y‖ = 1 := by simpa using hyS
        have heq : bumpStep x u r α y = y := by
          simp only [bumpStep]; change ‖y + φ y • x‖⁻¹ • (y + φ y • x) = y
          rw [hφ0]; simp [hy1]
        rw [heq]
    · -- Fixes points outside `ball u r`
      intro y hyS hyB
      have hφ0 : φ y = 0 := hφ_zero_of_notMem y hyB
      have hy1 : ‖y‖ = 1 := by simpa using hyS
      simp only [bumpStep]; change ‖y + φ y • x‖⁻¹ • (y + φ y • x) = y
      rw [hφ0]; simp [hy1]
    · -- Strictly raises points inside `ball u r ∩ sphere 0 1`
      intro y ⟨hyB, hyS⟩
      have hyV : y ∈ ball u rV := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hyB) (min_le_left _ _))
      have hpos := hφ_pos_of_mem y hyB
      have hlt_δ := lt_of_le_of_lt (hφ_le_α y) hα_lt_δ
      exact (hshift y ⟨hyV, hyS⟩ (φ y) hpos hlt_δ).2
  -- Extract a finite subcover of `Lc`
  choose rU stepU hrU hcontU hmapU haU hbU hmonoU hfixU hstrictU using
    fun u : Lc => hlocal u.1 u.2
  have hcov : Lc ⊆ ⋃ u : Lc, ball u.1 (rU u) := fun u hu =>
    Set.mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hrU ⟨u, hu⟩)⟩
  obtain ⟨tFin, htCov⟩ := hLc_comp.elim_finite_subcover (fun u : Lc => ball u.1 (rU u))
    (fun u => isOpen_ball) hcov
  -- Compose the finite list of bump steps
  let steps : List Lc := tFin.toList
  let compose : List Lc → E d → E d := fun l y => l.foldl (fun acc u => stepU u acc) y
  have hcomp_props : ∀ (l : List Lc),
      ContinuousOn (compose l) (sphere (0 : E d) 1) ∧
      (∀ y ∈ sphere (0 : E d) 1, compose l y ∈ sphere (0 : E d) 1) ∧
      compose l a = a ∧ compose l b = b ∧
      (∀ y ∈ sphere (0 : E d) 1, logRatio K q y ≤ logRatio K q (compose l y)) ∧
      (∀ y ∈ sphere (0 : E d) 1, (∃ u ∈ l, y ∈ ball u.1 (rU u)) →
        logRatio K q y < logRatio K q (compose l y)) := by
    intro l
    induction l with
    | nil =>
      refine ⟨continuousOn_id, fun y hy => hy, rfl, rfl, fun _ _ => le_rfl, ?_⟩
      rintro _ _ ⟨u, hu, -⟩; simp at hu
    | cons u rest ih =>
      obtain ⟨hcont_r, hmap_r, ha_r, hb_r, hmono_r, hstrict_r⟩ := ih
      have hfold : ∀ y, compose (u :: rest) y = compose rest (stepU u y) := fun _ => rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hcont_r.comp (hcontU u) (hmapU u)
      · intro y hy; exact hmap_r _ (hmapU u y hy)
      · rw [hfold, haU u, ha_r]
      · rw [hfold, hbU u, hb_r]
      · intro y hy
        exact (hmonoU u y hy).trans (hmono_r _ (hmapU u y hy))
      · intro y hy ⟨v, hv, hyB⟩
        by_cases hyu : y ∈ ball u.1 (rU u)
        · exact lt_of_lt_of_le (hstrictU u y ⟨hyu, hy⟩) (hmono_r _ (hmapU u y hy))
        · have hstep_eq : stepU u y = y := hfixU u y hy hyu
          rw [hfold, hstep_eq]
          rcases List.mem_cons.mp hv with rfl | hv_rest
          · exact absurd hyB hyu
          · exact hstrict_r y hy ⟨v, hv_rest, hyB⟩
  obtain ⟨hT_cont, hT_map, hT_a, hT_b, hT_mono, hT_strict⟩ := hcomp_props steps
  set T := compose steps
  have hT_raises : ∀ y ∈ sphere (0 : E d) 1, c ≤ logRatio K q y → c < logRatio K q (T y) := by
    intro y hyS hyc
    rcases lt_or_eq_of_le hyc with hgt | heq
    · exact lt_of_lt_of_le hgt (hT_mono y hyS)
    · have hyLc : y ∈ Lc := ⟨hyS, heq.symm⟩
      have hmem_cov := htCov hyLc
      simp only [Set.mem_iUnion] at hmem_cov
      obtain ⟨u, huFin, hyB⟩ := hmem_cov
      have huList : u ∈ steps := Finset.mem_toList.mpr huFin
      exact heq ▸ hT_strict y hyS ⟨u, huList, hyB⟩
  -- Upgrade to `c - ε ≤ f_q y → c < f_q (T y)` via compactness of `{y ∈ S^{d-1} | f_q (T y) ≤ c}`
  set Bad : Set (E d) := {y ∈ sphere (0 : E d) 1 | logRatio K q (T y) ≤ c}
  have hBad_comp : IsCompact Bad := by
    have hcont_fT : ContinuousOn (fun y => logRatio K q (T y)) (sphere (0 : E d) 1) :=
      (logRatio_continuousOn_sphere hK hq).comp hT_cont hT_map
    have hclosed : IsClosed {y : sphere (0 : E d) 1 | logRatio K q (T y) ≤ c} :=
      isClosed_Iic.preimage hcont_fT.domRestrict
    have hsub : Bad = Subtype.val '' {y : sphere (0 : E d) 1 | logRatio K q (T y) ≤ c} := by
      ext y; simp [Bad, and_comm]
    rw [hsub]
    have : CompactSpace (sphere (0 : E d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
    exact hclosed.isCompact.image continuous_subtype_val
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ sphere (0 : E d) 1, c - ε ≤ logRatio K q y → c < logRatio K q (T y) := by
    by_cases hBad_ne : Bad.Nonempty
    · obtain ⟨y₀, hy₀Bad, hmax⟩ := hBad_comp.exists_isMaxOn hBad_ne
        ((logRatio_continuousOn_sphere hK hq).mono (fun y hy => hy.1))
      have hy₀_lt : logRatio K q y₀ < c := by
        by_contra hge; push Not at hge
        exact not_le_of_gt (hT_raises y₀ hy₀Bad.1 hge) hy₀Bad.2
      refine ⟨(c - logRatio K q y₀) / 2, by linarith, fun y hyS hge => ?_⟩
      by_contra hle; push Not at hle
      have hy_le : logRatio K q y ≤ logRatio K q y₀ := hmax ⟨hyS, hle⟩
      linarith
    · rw [not_nonempty_iff_eq_empty] at hBad_ne
      refine ⟨1, one_pos, fun y hyS _ => ?_⟩
      by_contra hle; push Not at hle
      have : y ∈ Bad := ⟨hyS, hle⟩
      rw [hBad_ne] at this; exact this
  obtain ⟨ε, hε_pos, hε_raise⟩ := hex_eps
  -- Pick a near-optimal path `γ` with `∀ t, c - ε < logRatio K q (γ t)`
  obtain ⟨m, ⟨γ, hγ, hm⟩, hm_gt⟩ :=
    exists_lt_of_lt_csSup (pathLevel_set_nonempty hK hq hex) (by linarith : c - ε < c)
  -- Apply `T` to `γ`
  have hTγ : IsSpherePath a b (T ∘ γ) := by
    refine ⟨hT_cont.comp_continuous hγ.1 (fun t => by simp [hγ.2.1 t]),
      fun t => by simpa using hT_map (γ t) (by simp [hγ.2.1 t]),
      by simp [hγ.2.2.1, hT_a], by simp [hγ.2.2.2, hT_b]⟩
  have hcont_Tγ : Continuous (fun t : I => logRatio K q ((T ∘ γ) t)) :=
    (logRatio_continuousOn_sphere hK hq).comp_continuous hTγ.1
      (fun t => mem_sphere_zero_iff_norm.mpr (hTγ.2.1 t))
  obtain ⟨t₀, _, hmin_Tγ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_Tγ.continuousOn
  have hgt_c : c < logRatio K q ((T ∘ γ) t₀) :=
    hε_raise (γ t₀) (by simp [hγ.2.1 t₀]) (by linarith [hm t₀])
  have hle_c : logRatio K q ((T ∘ γ) t₀) ≤ c :=
    le_pathLevel_of_path hTγ (fun t => hmin_Tγ (Set.mem_univ t))
  linarith

/-! ### Path-connectedness of `S^{d-1}` minus a finite set (`d ≥ 3`) -/

/-- Moment curve `(1, t, t², 0, …)` in `span {e₀, e₁, e₂}` for `d ≥ 3`: for only finitely
many `t` does its point at `t` lie in a given finite union of 2-planes through `0`. -/
private noncomputable def momentCurve {d : ℕ} (_hd : 3 ≤ d) (t : ℝ) : E d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if i.val = 0 then 1 else if i.val = 1 then t else if i.val = 2 then t ^ 2 else 0)

private theorem momentCurve_coord0 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    momentCurve hd t ⟨0, by omega⟩ = 1 := by
  simp [momentCurve]

private theorem momentCurve_coord1 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    momentCurve hd t ⟨1, by omega⟩ = t := by
  simp [momentCurve]

private theorem momentCurve_coord2 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    momentCurve hd t ⟨2, by omega⟩ = t ^ 2 := by
  simp [momentCurve]

/-- The span of any two vectors `u, x` contains `momentCurve hd t` for only finitely many `t`. -/
private theorem finite_momentCurve_in_plane {d : ℕ} (hd : 3 ≤ d) (u x : E d) :
    {t : ℝ | ∃ α β : ℝ, momentCurve hd t = α • u + β • x}.Finite := by
  set S : Set ℝ := {t : ℝ | ∃ α β : ℝ, momentCurve hd t = α • u + β • x}
  by_contra hinf
  have hinf' : S.Infinite := hinf
  have h1 : S.Nonempty := hinf'.nonempty
  obtain ⟨t₁, ht₁⟩ := h1
  have h2 : (S \ {t₁}).Nonempty := (hinf'.sdiff (Set.finite_singleton t₁)).nonempty
  obtain ⟨t₂, ht₂S, ht₂ne1⟩ := h2
  have h3 : (S \ {t₁, t₂}).Nonempty := (hinf'.sdiff (Set.toFinite {t₁, t₂})).nonempty
  obtain ⟨t₃, ht₃S, ht₃ne⟩ := h3
  have ht₁₂ : t₁ ≠ t₂ := fun h => ht₂ne1 h.symm
  have ht₁₃ : t₁ ≠ t₃ := fun h => ht₃ne (Or.inl h.symm)
  have ht₂₃ : t₂ ≠ t₃ := fun h => ht₃ne (Or.inr h.symm)
  obtain ⟨a₁, b₁, hveq₁⟩ := ht₁
  obtain ⟨a₂, b₂, hveq₂⟩ := ht₂S
  obtain ⟨a₃, b₃, hveq₃⟩ := ht₃S
  -- Find a nontrivial linear relation `c₁ (a₁, b₁) + c₂ (a₂, b₂) + c₃ (a₃, b₃) = (0, 0)`
  have hex_rel : ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      c₁ * a₁ + c₂ * a₂ + c₃ * a₃ = 0 ∧ c₁ * b₁ + c₂ * b₂ + c₃ * b₃ = 0 := by
    by_cases hdet1 : a₂ * b₃ - a₃ * b₂ ≠ 0
    · exact ⟨a₂ * b₃ - a₃ * b₂, a₃ * b₁ - a₁ * b₃, a₁ * b₂ - a₂ * b₁,
        Or.inl hdet1, by ring, by ring⟩
    · push Not at hdet1
      by_cases ha₂ : a₂ ≠ 0
      · exact ⟨0, -a₃, a₂, Or.inr (Or.inr ha₂), by ring, by linarith⟩
      · by_cases hb₂ : b₂ ≠ 0
        · exact ⟨0, -b₃, b₂, Or.inr (Or.inr hb₂), by linarith, by ring⟩
        · push Not at ha₂ hb₂
          exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by simp [ha₂], by simp [hb₂]⟩
  obtain ⟨c₁, c₂, c₃, hne0, hca, hcb⟩ := hex_rel
  have hvec_zero : c₁ • momentCurve hd t₁ + c₂ • momentCurve hd t₂ + c₃ • momentCurve hd t₃ = 0 := by
    rw [hveq₁, hveq₂, hveq₃]
    simp only [smul_add, smul_smul]
    calc (c₁ * a₁) • u + (c₁ * b₁) • x + ((c₂ * a₂) • u + (c₂ * b₂) • x) +
          ((c₃ * a₃) • u + (c₃ * b₃) • x)
        = (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) • u + (c₁ * b₁ + c₂ * b₂ + c₃ * b₃) • x := by
            simp only [add_smul]; abel
      _ = 0 := by rw [hca, hcb, zero_smul, zero_smul, add_zero]
  have heq0 : c₁ + c₂ + c₃ = 0 := by
    have := congrArg (fun v : E d => v ⟨0, by omega⟩) hvec_zero
    simpa [momentCurve_coord0] using this
  have heq1 : c₁ * t₁ + c₂ * t₂ + c₃ * t₃ = 0 := by
    have := congrArg (fun v : E d => v ⟨1, by omega⟩) hvec_zero
    simpa [momentCurve_coord1] using this
  have heq2 : c₁ * t₁ ^ 2 + c₂ * t₂ ^ 2 + c₃ * t₃ ^ 2 = 0 := by
    have := congrArg (fun v : E d => v ⟨2, by omega⟩) hvec_zero
    simpa [momentCurve_coord2] using this
  have hc1 : c₁ * (t₁ - t₂) * (t₁ - t₃) = 0 := by
    calc c₁ * (t₁ - t₂) * (t₁ - t₃)
        = (c₁ * t₁ ^ 2 + c₂ * t₂ ^ 2 + c₃ * t₃ ^ 2) -
          (t₂ + t₃) * (c₁ * t₁ + c₂ * t₂ + c₃ * t₃) + t₂ * t₃ * (c₁ + c₂ + c₃) := by ring
      _ = 0 := by rw [heq2, heq1, heq0]; ring
  have hc2 : c₂ * (t₂ - t₁) * (t₂ - t₃) = 0 := by
    calc c₂ * (t₂ - t₁) * (t₂ - t₃)
        = (c₁ * t₁ ^ 2 + c₂ * t₂ ^ 2 + c₃ * t₃ ^ 2) -
          (t₁ + t₃) * (c₁ * t₁ + c₂ * t₂ + c₃ * t₃) + t₁ * t₃ * (c₁ + c₂ + c₃) := by ring
      _ = 0 := by rw [heq2, heq1, heq0]; ring
  have hc3 : c₃ * (t₃ - t₁) * (t₃ - t₂) = 0 := by
    calc c₃ * (t₃ - t₁) * (t₃ - t₂)
        = (c₁ * t₁ ^ 2 + c₂ * t₂ ^ 2 + c₃ * t₃ ^ 2) -
          (t₁ + t₂) * (c₁ * t₁ + c₂ * t₂ + c₃ * t₃) + t₁ * t₂ * (c₁ + c₂ + c₃) := by ring
      _ = 0 := by rw [heq2, heq1, heq0]; ring
  have h10 : c₁ = 0 := by
    rcases mul_eq_zero.mp hc1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) ht₁₂
    · exact absurd (sub_eq_zero.mp h) ht₁₃
  have h20 : c₂ = 0 := by
    rcases mul_eq_zero.mp hc2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h).symm ht₁₂
    · exact absurd (sub_eq_zero.mp h) ht₂₃
  have h30 : c₃ = 0 := by
    rcases mul_eq_zero.mp hc3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h).symm ht₁₃
    · exact absurd (sub_eq_zero.mp h).symm ht₂₃
  rcases hne0 with h | h | h <;> contradiction

/-- For `d ≥ 3`, any two unit vectors `a, b ∉ F` can be joined by a continuous path on `S^{d-1}`
missing the finite set `F`. -/
theorem exists_spherePath_avoiding {d : ℕ} (hd : 3 ≤ d) {a b : E d}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (F : Finset (E d)) (haF : a ∉ F) (hbF : b ∉ F) :
    ∃ γ : I → E d, IsSpherePath a b γ ∧ ∀ t : I, γ t ∉ F := by
  let G : Finset (E d) := insert a (insert b F)
  have hbad_fin : (⋃ x ∈ G,
      ({t : ℝ | ∃ α β : ℝ, momentCurve hd t = α • a + β • x} ∪
       {t : ℝ | ∃ α β : ℝ, momentCurve hd t = α • b + β • x})).Finite :=
    G.finite_toSet.biUnion fun x _ =>
      (finite_momentCurve_in_plane hd a x).union (finite_momentCurve_in_plane hd b x)
  obtain ⟨t₀, ht₀_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht₀_avoid : ∀ x ∈ G,
      (∀ α β : ℝ, momentCurve hd t₀ ≠ α • a + β • x) ∧
      (∀ α β : ℝ, momentCurve hd t₀ ≠ α • b + β • x) := by
    intro x hx
    constructor <;> intro α β heq <;> apply ht₀_not.2 <;>
      exact Set.mem_biUnion hx (by first | exact Or.inl ⟨α, β, heq⟩ | exact Or.inr ⟨α, β, heq⟩)
  have hmc_ne : momentCurve hd t₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : E d => v ⟨0, by omega⟩) h0
    simp [momentCurve_coord0] at this
  set L₀ := ‖momentCurve hd t₀‖
  have hL₀_pos : 0 < L₀ := norm_pos_iff.mpr hmc_ne
  set w := L₀⁻¹ • momentCurve hd t₀
  have hw1 : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL₀_pos.ne']
  have hw_avoid : ∀ x ∈ G, (∀ α β : ℝ, w ≠ α • a + β • x) ∧ (∀ α β : ℝ, w ≠ α • b + β • x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := ht₀_avoid x hx
    constructor
    · intro α β heq
      apply h1 (L₀ * α) (L₀ * β)
      have hsc := congrArg (L₀ • ·) heq
      simp only [w, smul_smul, mul_inv_cancel₀ hL₀_pos.ne', one_smul, smul_add] at hsc
      exact hsc
    · intro α β heq
      apply h2 (L₀ * α) (L₀ * β)
      have hsc := congrArg (L₀ • ·) heq
      simp only [w, smul_smul, mul_inv_cancel₀ hL₀_pos.ne', one_smul, smul_add] at hsc
      exact hsc
  -- Two linear legs on `[0, 1/2]` and `[1/2, 1]`
  let seg : I → E d := fun t =>
    if (t : ℝ) ≤ 1 / 2 then
      (1 - 2 * (t : ℝ)) • a + (2 * (t : ℝ)) • w
    else
      (2 - 2 * (t : ℝ)) • w + (2 * (t : ℝ) - 1) • b
  have hseg_cont : Continuous seg := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul continuous_const).add
        ((continuous_const.mul continuous_subtype_val).smul continuous_const)
    · exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul continuous_const).add
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const)
    · intro t ht
      have h1 : 1 - 2 * (t : ℝ) = 0 := by linarith
      have h2 : 2 * (t : ℝ) = 1 := by linarith
      have h3 : 2 - 2 * (t : ℝ) = 1 := by linarith
      have h4 : 2 * (t : ℝ) - 1 = 0 := by linarith
      rw [h1, h3, h4, h2]
      simp only [zero_smul, one_smul, zero_add, add_zero]
  have hseg_ne : ∀ t : I, seg t ≠ 0 := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [seg]
    split_ifs with h
    · intro h0
      by_cases ht_zero : (t : ℝ) = 0
      · rw [ht_zero] at h0; simp at h0; rw [h0, norm_zero] at ha; norm_num at ha
      · have hs : 2 * (t : ℝ) ≠ 0 := by positivity
        apply (hw_avoid a (Finset.mem_insert_self _ _)).1 (-((1 - 2 * (t : ℝ)) / (2 * (t : ℝ)))) 0
        have h1 : (2 * (t : ℝ)) • w = -((1 - 2 * (t : ℝ)) • a) := eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg ((2 * (t : ℝ))⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_neg] at h2
        rw [h2, zero_smul, add_zero, neg_smul]
        congr 1; congr 1; ring
    · push Not at h
      intro h0
      by_cases ht_one : (t : ℝ) = 1
      · rw [ht_one] at h0
        have h21 : (2 - 2 * (1 : ℝ)) = 0 := by norm_num
        have h22 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
        rw [h21, h22, zero_smul, one_smul, zero_add] at h0
        rw [h0, norm_zero] at hb; norm_num at hb
      · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 ht_one
        have hs : 2 - 2 * (t : ℝ) ≠ 0 := by linarith
        apply (hw_avoid b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2
          (-((2 * (t : ℝ) - 1) / (2 - 2 * (t : ℝ)))) 0
        have h1 : (2 - 2 * (t : ℝ)) • w = -((2 * (t : ℝ) - 1) • b) := eq_neg_of_add_eq_zero_left h0
        have h2 := congrArg ((2 - 2 * (t : ℝ))⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_neg] at h2
        rw [h2, zero_smul, add_zero, neg_smul]
        congr 1; congr 1; ring
  let γ : I → E d := fun t => ‖seg t‖⁻¹ • seg t
  have hγ_path : IsSpherePath a b γ := by
    refine ⟨(hseg_cont.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hseg_ne t))).smul hseg_cont,
      fun t => by
        simp only [γ, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne t)),
      ?_, ?_⟩
    · have hseg0 : seg 0 = a := by
        have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [seg, Set.Icc.coe_zero, h0, ↓reduceIte]
        have h1 : (1 - 2 * (0 : ℝ)) = 1 := by norm_num
        have h2 : (2 * (0 : ℝ)) = 0 := by norm_num
        rw [h1, h2, one_smul, zero_smul, add_zero]
      simp only [γ, hseg0, ha, inv_one, one_smul]
    · have hseg1 : seg 1 = b := by
        have h1_not : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [seg, Set.Icc.coe_one, h1_not, ↓reduceIte]
        have h1 : (2 - 2 * (1 : ℝ)) = 0 := by norm_num
        have h2 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
        rw [h1, h2, zero_smul, one_smul, zero_add]
      simp only [γ, hseg1, hb, inv_one, one_smul]
  refine ⟨γ, hγ_path, fun t hxF => ?_⟩
  set x := γ t
  have hxG : x ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxF)
  set N := ‖seg t‖
  have hseg_eq : seg t = N • x := by
    simp only [N, x, γ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne t)), one_smul]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [seg] at hseg_eq
  split_ifs at hseg_eq with h
  · by_cases ht_zero : (t : ℝ) = 0
    · have hxa : x = a := by
        have ht0_eq : t = 0 := Subtype.ext ht_zero
        rw [show x = γ t from rfl, ht0_eq, hγ_path.2.2.1]
      exact haF (hxa ▸ hxF)
    · have hs : 2 * (t : ℝ) ≠ 0 := by positivity
      apply (hw_avoid x hxG).1 (-((1 - 2 * (t : ℝ)) / (2 * (t : ℝ)))) (N / (2 * (t : ℝ)))
      have h1 : (2 * (t : ℝ)) • w = N • x - (1 - 2 * (t : ℝ)) • a :=
        eq_sub_of_add_eq' hseg_eq
      have h2 := congrArg ((2 * (t : ℝ))⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_sub] at h2
      rw [h2, sub_eq_add_neg, add_comm, ← neg_smul]
      congr 1 <;> [congr 1; congr 1] <;> ring
  · push Not at h
    by_cases ht_one : (t : ℝ) = 1
    · have hxb : x = b := by
        have ht1_eq : t = 1 := Subtype.ext ht_one
        rw [show x = γ t from rfl, ht1_eq, hγ_path.2.2.2]
      exact hbF (hxb ▸ hxF)
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 ht_one
      have hs : 2 - 2 * (t : ℝ) ≠ 0 := by linarith
      apply (hw_avoid x hxG).2 (-((2 * (t : ℝ) - 1) / (2 - 2 * (t : ℝ)))) (N / (2 - 2 * (t : ℝ)))
      have h1 : (2 - 2 * (t : ℝ)) • w = N • x - (2 * (t : ℝ) - 1) • b :=
        eq_sub_of_add_eq hseg_eq
      have h2 := congrArg ((2 - 2 * (t : ℝ))⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_sub] at h2
      rw [h2, sub_eq_add_neg, add_comm, ← neg_smul]
      congr 1 <;> [congr 1; congr 1] <;> ring

/-- Convenience corollary: for `d ≥ 3`, any two unit vectors are joined by a sphere path. -/
theorem exists_spherePath {d : ℕ} (hd : 3 ≤ d) {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ γ : I → E d, IsSpherePath a b γ := by
  obtain ⟨γ, hγ, _⟩ := exists_spherePath_avoiding hd ha hb ∅ (by simp) (by simp)
  exact ⟨γ, hγ⟩

/-! ### Proof of Theorem A and `grunbaumConjecture3` -/

/-- **Theorem A (internal implementation):** For every `d ≥ 3`, every convex body `K ⊆ ℝ^d`, and
every Minkowski center `p` of `K`, `p ∈ interior K` and at least `4` distinct affine diameters
pass through `p`. -/
theorem theoremA_impl (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (p : E d) (hp : IsMinkowskiCenter K p) :
    p ∈ interior K ∧ ((4 : ℕ) : ℕ∞) ≤ {S ∈ affineDiameters K | p ∈ S}.encard := by
  have hp_int : p ∈ interior K := minkowskiCenter_mem_interior hK hp
  refine ⟨hp_int, ?_⟩
  obtain ⟨r, hrat, hmin⟩ := hp
  have hr1 : 1 ≤ r := hrat.2.1
  rcases eq_or_lt_of_le hr1 with rfl | hr_gt
  · rw [encard_eq_top_of_ratio_one (by omega) hK hp_int hrat]
    exact le_top
  -- `r > 1`: consider the set `Mset` of maximizing directions `ratioFn K p u = r`
  set Mset : Set (E d) := {u : E d | ‖u‖ = 1 ∧ ratioFn K p u = r}
  have hM_dir : ∀ u ∈ Mset, IsDiamDir K p u := fun u ⟨hu1, hueq⟩ =>
    isDiamDir_of_ratioFn_eq hK hp_int hrat hu1 hueq
  have hM_no_anti : ∀ u ∈ Mset, ∀ v ∈ Mset, u ≠ -v := by
    rintro u ⟨hu1, hueq⟩ v ⟨hv1, hveq⟩ rfl
    rw [ratioFn_neg, hveq] at hueq
    have hr0 : 0 < r := by linarith
    have hrr : r * r = 1 := by
      have h1 := congrArg (r * ·) hueq
      rw [mul_inv_cancel₀ hr0.ne'] at h1
      exact h1.symm
    nlinarith
  by_cases hMinf : Mset.Infinite
  · rw [encard_eq_top_of_infinite_diamDirs hK hp_int hMinf hM_dir hM_no_anti]
    exact le_top
  -- Finite maximizers `F`: Lemma A2 gives `F.card ≥ r + 1 > 2`, hence `F.card ≥ 3`
  rw [Set.not_infinite] at hMinf
  set F : Finset (E d) := hMinf.toFinset
  have hF_iff : ∀ u, u ∈ F ↔ ‖u‖ = 1 ∧ ratioFn K p u = r := fun u => by
    simp [F, Mset]
  have hF_card_real : r + 1 ≤ (F.card : ℝ) :=
    minkowskiCenter_max_card_ge hK hrat hmin hr_gt F hF_iff
  have hF_card : 3 ≤ F.card := by
    have : (2 : ℝ) < (F.card : ℝ) := by linarith
    have : 2 < F.card := by exact_mod_cast this
    omega
  -- Pick two distinct maximizers `u₁, u₂ ∈ F`
  obtain ⟨u₁, hu₁F, u₂, hu₂F, hu₁₂⟩ : ∃ u₁ ∈ F, ∃ u₂ ∈ F, u₁ ≠ u₂ :=
    Finset.one_lt_card.mp (by omega)
  have hu₁1 : ‖u₁‖ = 1 := ((hF_iff u₁).mp hu₁F).1
  have hu₂1 : ‖u₂‖ = 1 := ((hF_iff u₂).mp hu₂F).1
  set M := Real.log r
  have hM_pos : 0 < M := Real.log_pos hr_gt
  have hf_le : ∀ u : E d, ‖u‖ = 1 → logRatio K p u ≤ M := fun u hu1 => by
    apply Real.log_le_log (ratioFn_pos hK hp_int hu1)
    exact (isMinkowskiRatio_iff_ratioFn_le hK hp_int hr_gt.le).mp hrat u hu1
  have hf_ge : ∀ u : E d, ‖u‖ = 1 → -M ≤ logRatio K p u := fun u hu1 => by
    have h1 := hf_le (-u) (by simpa using hu1)
    rw [logRatio_neg hK hp_int hu1] at h1
    linarith
  have hf_u₁ : logRatio K p u₁ = M := by simp [logRatio, M, ((hF_iff u₁).mp hu₁F).2]
  have hf_u₂ : logRatio K p u₂ = M := by simp [logRatio, M, ((hF_iff u₂).mp hu₂F).2]
  -- Lower bound `pathLevel K p u₁ u₂ > -M` via a sphere detour avoiding `F_neg = -F`
  set Fneg : Finset (E d) := F.image Neg.neg
  have hu₁_not_neg : u₁ ∉ Fneg := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, hvF, hv_eq⟩
    exact hM_no_anti u₁ ((hF_iff u₁).mp hu₁F) v ((hF_iff v).mp hvF) hv_eq.symm
  have hu₂_not_neg : u₂ ∉ Fneg := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, hvF, hv_eq⟩
    exact hM_no_anti u₂ ((hF_iff u₂).mp hu₂F) v ((hF_iff v).mp hvF) hv_eq.symm
  obtain ⟨γ₀, hγ₀, hγ₀_avoid⟩ := exists_spherePath_avoiding hd hu₁1 hu₂1 Fneg hu₁_not_neg hu₂_not_neg
  have hcont_γ₀ : Continuous (fun t : I => logRatio K p (γ₀ t)) :=
    (logRatio_continuousOn_sphere hK hp_int).comp_continuous hγ₀.1 (fun t => by simp [hγ₀.2.1 t])
  obtain ⟨t₀, _, hmin_γ₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_γ₀.continuousOn
  have hc_gt : -M < pathLevel K p u₁ u₂ := by
    have hgt : -M < logRatio K p (γ₀ t₀) := by
      have hge := hf_ge (γ₀ t₀) (hγ₀.2.1 t₀)
      rcases lt_or_eq_of_le hge with h | h
      · exact h
      · exfalso
        have hneg_eq : logRatio K p (-(γ₀ t₀)) = M := by
          rw [logRatio_neg hK hp_int (hγ₀.2.1 t₀)]; linarith
        have hrat_neg : ratioFn K p (-(γ₀ t₀)) = r := by
          apply Real.log_injOn_pos (ratioFn_pos hK hp_int (by simpa using hγ₀.2.1 t₀))
            (by linarith : (0 : ℝ) < r)
          exact hneg_eq
        have hneg_in_F : -(γ₀ t₀) ∈ F :=
          (hF_iff _).mpr ⟨by simpa using hγ₀.2.1 t₀, hrat_neg⟩
        exact hγ₀_avoid t₀ (Finset.mem_image.mpr ⟨-(γ₀ t₀), hneg_in_F, neg_neg _⟩)
    exact lt_of_lt_of_le hgt (le_pathLevel_of_path hγ₀ (fun t => hmin_γ₀ (Set.mem_univ t)))
  -- Upper bound `pathLevel K p u₁ u₂ < M` via a small cap boundary around `u₁`
  set Frest := F.erase u₁
  have hFrest_ne : Frest.Nonempty := ⟨u₂, Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂F⟩⟩
  set dmin := Frest.inf' hFrest_ne (fun u => dist u u₁)
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro u hu
    exact dist_pos.mpr (Finset.mem_erase.mp hu).1
  set εcap := dmin / 2 with hεcap_def
  have hεcap_pos : 0 < εcap := by positivity
  set CapBdy : Set (E d) := {u ∈ sphere (0 : E d) 1 | dist u u₁ = εcap}
  have hCap_comp : IsCompact CapBdy := by
    have hclosed : IsClosed {u : sphere (0 : E d) 1 | dist u.1 u₁ = εcap} :=
      isClosed_singleton.preimage (continuous_subtype_val.dist continuous_const)
    have hsub : CapBdy = Subtype.val '' {u : sphere (0 : E d) 1 | dist u.1 u₁ = εcap} := by
      ext u; simp [CapBdy, and_comm]
    rw [hsub]
    have : CompactSpace (sphere (0 : E d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E d) 1)
    exact hclosed.isCompact.image continuous_subtype_val
  have hCap_lt : ∀ u ∈ CapBdy, logRatio K p u < M := by
    intro u ⟨huS, hdist⟩
    have hu1 : ‖u‖ = 1 := by simpa using huS
    rcases lt_or_eq_of_le (hf_le u hu1) with h | h
    · exact h
    · exfalso
      have hrat_u : ratioFn K p u = r :=
        Real.log_injOn_pos (ratioFn_pos hK hp_int hu1) (by linarith : (0 : ℝ) < r) h
      have huF : u ∈ F := (hF_iff u).mpr ⟨hu1, hrat_u⟩
      have hu_ne : u ≠ u₁ := by
        intro heq; rw [heq, dist_self] at hdist; linarith
      have hdle : dmin ≤ dist u u₁ := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hu_ne, huF⟩)
      linarith [hεcap_def]
  have hCap_cross : ∀ γ : I → E d, IsSpherePath u₁ u₂ γ → ∃ t : I, γ t ∈ CapBdy := by
    intro γ hγ
    let g : I → ℝ := fun t => dist (γ t) u₁
    have hg_cont : Continuous g := hγ.1.dist continuous_const
    have hg0 : g 0 = 0 := by simp [g, hγ.2.2.1]
    have hg1 : dmin ≤ g 1 := by
      simp only [g, hγ.2.2.2]
      exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂F⟩)
    have hmem_Icc : εcap ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith [hεcap_def]⟩
    have hconn : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
    have himg := hconn.intermediate_value (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I))
      hg_cont.continuousOn hmem_Icc
    obtain ⟨t, -, ht⟩ := himg
    exact ⟨t, ⟨by simp [hγ.2.1 t], ht⟩⟩
  have hCap_ne : CapBdy.Nonempty := by
    obtain ⟨t, ht⟩ := hCap_cross γ₀ hγ₀
    exact ⟨γ₀ t, ht⟩
  obtain ⟨u_cap, hu_cap, hmax_cap⟩ := hCap_comp.exists_isMaxOn hCap_ne
    ((logRatio_continuousOn_sphere hK hp_int).mono (fun u hu => hu.1))
  have hc_lt : pathLevel K p u₁ u₂ < M := by
    have hle_cap : pathLevel K p u₁ u₂ ≤ logRatio K p u_cap := by
      refine csSup_le (pathLevel_set_nonempty hK hp_int ⟨γ₀, hγ₀⟩) ?_
      rintro m ⟨γ, hγ, hm⟩
      obtain ⟨t, ht⟩ := hCap_cross γ hγ
      exact (hm t).trans (hmax_cap ht)
    exact lt_of_le_of_lt hle_cap (hCap_lt u_cap hu_cap)
  -- Apply Lemma A4 to get a fourth affine diameter `u₄` at level `c ∈ (-M, M)`
  obtain ⟨u₄, hu₄_dir, hu₄_level⟩ := exists_diamDir_at_pathLevel hK hp_int hu₁1 hu₂1 ⟨γ₀, hγ₀⟩
    (by rw [hf_u₁, hf_u₂, min_self]; exact hc_lt)
  have hu₄_not_F : u₄ ∉ F := by
    intro hmem
    have : logRatio K p u₄ = M := by simp [logRatio, M, ((hF_iff u₄).mp hmem).2]
    linarith
  have hu₄_not_negF : ∀ v ∈ F, u₄ ≠ -v := by
    intro v hvF heq
    have h1 : logRatio K p u₄ = -M := by
      rw [heq, logRatio_neg hK hp_int ((hF_iff v).mp hvF).1]
      simp [logRatio, M, ((hF_iff v).mp hvF).2]
    linarith
  have hu₄_ne_neg_self : u₄ ≠ -u₄ := by
    intro heq
    have h0 : u₄ = 0 := by
      have h2 : (2 : ℝ) • u₄ = 0 := by
        rw [two_smul]; calc u₄ + u₄ = -u₄ + u₄ := by nth_rw 1 [heq]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 := hu₄_dir.1; rw [h0, norm_zero] at h1; norm_num at h1
  -- Count `insert u₄ F` (`card = F.card + 1 ≥ 4`)
  set F4 := insert u₄ F
  have hF4_dir : ∀ u ∈ F4, IsDiamDir K p u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huF
    · exact hu₄_dir
    · exact hM_dir u ((hF_iff u).mp huF)
  have hF4_no_anti : ∀ u ∈ F4, ∀ v ∈ F4, u ≠ -v := by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | huF <;>
    rcases Finset.mem_insert.mp hv with rfl | hvF
    · exact hu₄_ne_neg_self
    · exact hu₄_not_negF v hvF
    · intro heq; exact hu₄_not_negF u huF (neg_eq_iff_eq_neg.mp heq.symm)
    · exact hM_no_anti u ((hF_iff u).mp huF) v ((hF_iff v).mp hvF)
  have hcard4 : 4 ≤ F4.card := by
    rw [Finset.card_insert_of_notMem hu₄_not_F]; omega
  calc ((4 : ℕ) : ℕ∞) ≤ (F4.card : ℕ∞) := by exact_mod_cast hcard4
    _ ≤ {S ∈ affineDiameters K | p ∈ S}.encard :=
        encard_ge_of_diamDirs hK hp_int F4 hF4_dir hF4_no_anti

/-- **Grünbaum's affine diameters conjecture in dimension `d = 3`** (internal implementation). -/
theorem grunbaumConjecture3_impl : GrunbaumConjecture3 := by
  intro K hK
  obtain ⟨p, hp⟩ := exists_minkowskiCenter_impl K hK
  exact ⟨p, theoremA_impl 3 le_rfl K hK p hp⟩

end GrunbaumAffineDiametersConjecture
