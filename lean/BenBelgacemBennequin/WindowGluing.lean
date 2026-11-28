import BenBelgacemBennequin.WindowInjectivity

/-!
# Gluing the windows

If the direction map of `G` is injective on the unit circle and `Ĝ` differs
from `G` by less than `δ₀` everywhere, coincides with `G` away from the
`ρ`-neighbourhoods of finitely many points `Z` of the circle, and has an
injective direction map on each window `S ∩ closedBall z β` with `ρ ≤ β/2`,
then the direction map of `Ĝ` is injective on the circle and `Ĝ` does not
vanish there. The threshold `δ₀` depends only on `G` and `β` (compactness).
-/

namespace BenBelgacemBennequin

open Set Metric

noncomputable section

theorem continuousAt_unitDirection_E3 {u : E3} (hu : u ≠ 0) :
    ContinuousAt (unitDirection : E3 → E3) u := by
  change ContinuousAt (fun x : E3 => ‖x‖⁻¹ • x) u
  exact (ContinuousAt.inv₀ continuousAt_id.norm (norm_ne_zero_iff.mpr hu)).smul continuousAt_id

/-- Perturbation of unit directions. -/
theorem norm_unitDirection_sub_le {v w : E3} (hv : v ≠ 0) :
    ‖unitDirection w - unitDirection v‖ ≤ 2 * ‖w - v‖ / ‖v‖ := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hw : w = 0
  · subst hw
    simp only [unitDirection, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul,
      norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
    rw [le_div_iff₀ hv']; linarith
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have e : unitDirection w - unitDirection v =
      ‖v‖⁻¹ • (w - v) + (‖w‖⁻¹ - ‖v‖⁻¹) • w := by
    simp only [unitDirection, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h2 : |‖w‖⁻¹ - ‖v‖⁻¹| * ‖w‖ = |‖v‖ - ‖w‖| / ‖v‖ := by
    rw [inv_sub_inv hw'.ne' hv'.ne', abs_div, abs_mul, abs_of_pos hw', abs_of_pos hv']
    field_simp
  rw [h2]
  have h3 : |‖v‖ - ‖w‖| ≤ ‖w - v‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le w v
  rw [inv_mul_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hv'.le

/-- **Gluing of windows.** -/
theorem exists_window_gluing {G : E2 → E3} {β : ℝ} (hβ : 0 < β)
    (hGc : ContinuousOn G (sphere 0 1)) (hG0 : ∀ p ∈ sphere (0 : E2) 1, G p ≠ 0)
    (hGinj : InjOn (fun p => unitDirection (G p)) (sphere 0 1)) :
    ∃ δ₀ > 0, ∀ (Ĝ : E2 → E3) (Z : Finset E2) (ρ : ℝ), ρ ≤ β / 2 →
      (∀ p ∈ sphere (0 : E2) 1, ‖Ĝ p - G p‖ < δ₀) →
      (∀ p ∈ sphere (0 : E2) 1, (∀ z ∈ Z, ρ ≤ ‖p - z‖) → Ĝ p = G p) →
      (∀ z ∈ Z, InjOn (fun p => unitDirection (Ĝ p)) (sphere 0 1 ∩ closedBall z β)) →
      (∀ p ∈ sphere (0 : E2) 1, Ĝ p ≠ 0) ∧
        InjOn (fun p => unitDirection (Ĝ p)) (sphere 0 1) := by
  set S := sphere (0 : E2) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  -- lower bound for |G|
  obtain ⟨m, hm, hmG⟩ : ∃ m > 0, ∀ p ∈ S, m ≤ ‖G p‖ := by
    have hne : S.Nonempty := ⟨angleDirection 0, by simp [S, norm_angleDirection]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hGc.norm
    exact ⟨‖G p₀‖, norm_pos_iff.mpr (hG0 p₀ hp₀), fun p hp => hmin hp⟩
  -- separation of directions at distance ≥ β/2
  have hu : ContinuousOn (fun p => unitDirection (G p)) S := fun p hp =>
    (continuousAt_unitDirection_E3 (hG0 p hp)).comp_continuousWithinAt (hGc p hp)
  set K := {pq : E2 × E2 | pq.1 ∈ S ∧ pq.2 ∈ S ∧ β / 2 ≤ ‖pq.1 - pq.2‖}
  have hK : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_sphere.preimage continuous_fst).inter
        ((isClosed_sphere.preimage continuous_snd).inter
          (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm))
    exact (hS.prod hS).of_isClosed_subset hcl fun pq hpq => ⟨hpq.1, hpq.2.1⟩
  obtain ⟨d₀, hd₀, hsep⟩ : ∃ d₀ > 0, ∀ pq ∈ K,
      d₀ ≤ ‖unitDirection (G pq.1) - unitDirection (G pq.2)‖ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun pq hpq => by rw [hKe] at hpq; exact hpq.elim⟩
    have hcont : ContinuousOn
        (fun pq : E2 × E2 => ‖unitDirection (G pq.1) - unitDirection (G pq.2)‖) K :=
      ((hu.comp continuousOn_fst fun pq hpq => hpq.1).sub
        (hu.comp continuousOn_snd fun pq hpq => hpq.2.1)).norm
    obtain ⟨pq₀, hpq₀, hmin⟩ := hK.exists_isMinOn hKne hcont
    refine ⟨_, ?_, fun pq hpq => hmin hpq⟩
    apply norm_pos_iff.mpr
    intro h
    have heq := hGinj hpq₀.1 hpq₀.2.1 (sub_eq_zero.mp h)
    have := hpq₀.2.2
    rw [heq, sub_self, norm_zero] at this
    linarith
  refine ⟨min (m / 2) (m * d₀ / 8), by positivity, ?_⟩
  intro Ĝ Z ρ hρ hclose hfar hwin
  have hδ1 : ∀ p ∈ S, ‖Ĝ p - G p‖ < m / 2 := fun p hp =>
    (hclose p hp).trans_le (min_le_left _ _)
  have hδ2 : ∀ p ∈ S, ‖Ĝ p - G p‖ < m * d₀ / 8 := fun p hp =>
    (hclose p hp).trans_le (min_le_right _ _)
  have hne : ∀ p ∈ S, Ĝ p ≠ 0 := by
    intro p hp h0
    have := hδ1 p hp
    rw [h0, zero_sub, norm_neg] at this
    linarith [hmG p hp]
  have hdir : ∀ p ∈ S, ‖unitDirection (Ĝ p) - unitDirection (G p)‖ < d₀ / 2 := by
    intro p hp
    refine (norm_unitDirection_sub_le (hG0 p hp)).trans_lt ?_
    have h1 := hδ2 p hp
    have h2 := hmG p hp
    rw [div_lt_iff₀ (norm_pos_iff.mpr (hG0 p hp))]
    nlinarith
  refine ⟨hne, fun p hp q hq hpq => ?_⟩
  by_cases hfarpq : β / 2 ≤ ‖p - q‖
  · exfalso
    have h1 := hsep (p, q) ⟨hp, hq, hfarpq⟩
    have h2 : ‖unitDirection (G p) - unitDirection (G q)‖ < d₀ := by
      have e : unitDirection (G p) - unitDirection (G q) =
          (unitDirection (G p) - unitDirection (Ĝ p)) +
            (unitDirection (Ĝ q) - unitDirection (G q)) := by
        simp only at hpq; rw [hpq]; abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      have h3 := hdir p hp
      have h4 := hdir q hq
      rw [norm_sub_rev (unitDirection (G p))]
      linarith
    linarith
  push Not at hfarpq
  by_cases hpz : ∃ z ∈ Z, ‖p - z‖ < ρ
  · obtain ⟨z, hz, hpz⟩ := hpz
    have hqz : ‖q - z‖ ≤ β := by
      have := norm_sub_le_norm_sub_add_norm_sub q p z
      rw [norm_sub_rev q p] at this; linarith
    exact hwin z hz ⟨hp, mem_closedBall_iff_norm.mpr (by linarith)⟩
      ⟨hq, mem_closedBall_iff_norm.mpr hqz⟩ hpq
  by_cases hqz : ∃ z ∈ Z, ‖q - z‖ < ρ
  · obtain ⟨z, hz, hqz⟩ := hqz
    have hpz' : ‖p - z‖ ≤ β := by
      have := norm_sub_le_norm_sub_add_norm_sub p q z; linarith
    exact hwin z hz ⟨hp, mem_closedBall_iff_norm.mpr hpz'⟩
      ⟨hq, mem_closedBall_iff_norm.mpr (by linarith)⟩ hpq
  push Not at hpz hqz
  have ep := hfar p hp hpz
  have eq := hfar q hq hqz
  simp only at hpq
  rw [ep, eq] at hpq
  exact hGinj hp hq hpq

end

end BenBelgacemBennequin
