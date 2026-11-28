import BenBelgacemBennequin.SecantDiagonal
import BenBelgacemBennequin.CurveCentering

/-!
# The secant map on Hopf's triangle

For a closed regular C¹ curve `f` of period `P`, injective on `[0, P)`, the
secant map on the triangle `T = {0 ≤ s ≤ t ≤ P}` is the unit chord direction
off the diagonal and off the corner `(0, P)`, the unit tangent on the
diagonal and minus the unit tangent at `0` at the corner. It is continuous
on `T`.
-/

namespace BenBelgacemBennequin

open Set Filter
open scoped Topology

/-- Hopf's triangle. -/
def hopfTriangle (P : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ P}

/-- The secant map extended to the diagonal and to the corner. -/
noncomputable def hopfSecant (f : ℝ → E2) (P : ℝ) (p : ℝ × ℝ) : E2 :=
  if p.1 = p.2 then normalizedVelocity f p.1
  else if p.1 = 0 ∧ p.2 = P then -normalizedVelocity f 0
  else secantDirection f p.1 p.2

variable {f : ℝ → E2} {P : ℝ}

theorem hopfSecant_diag (f : ℝ → E2) (P a : ℝ) :
    hopfSecant f P (a, a) = normalizedVelocity f a := by
  simp [hopfSecant]

theorem hopfSecant_corner (f : ℝ → E2) {P : ℝ} (hP : 0 < P) :
    hopfSecant f P (0, P) = -normalizedVelocity f 0 := by
  simp [hopfSecant, hP.ne]

theorem hopfSecant_off {f : ℝ → E2} {P : ℝ} {p : ℝ × ℝ} (h : p.1 ≠ p.2)
    (hc : ¬(p.1 = 0 ∧ p.2 = P)) :
    hopfSecant f P p = secantDirection f p.1 p.2 := by
  simp [hopfSecant, h, hc]

/-- Off the diagonal and the corner, chords of an injective closed curve do
not vanish. -/
theorem chord_ne_of_mem_triangle (hP : 0 < P) (hp : Function.Periodic f P)
    (hinj : InjOn f (Ico 0 P)) {p : ℝ × ℝ} (hT : p ∈ hopfTriangle P)
    (hlt : p.1 < p.2) (hc : ¬(p.1 = 0 ∧ p.2 = P)) : f p.2 ≠ f p.1 := by
  obtain ⟨h0, -, hP'⟩ := hT
  intro heq
  rcases lt_or_eq_of_le hP' with h2 | h2
  · have := hinj ⟨h0, hlt.trans h2⟩ ⟨h0.trans hlt.le, h2⟩ heq.symm
    linarith
  · have hfP : f p.2 = f 0 := by rw [h2]; simpa using hp 0
    have hpos : p.1 ≠ 0 := fun h => hc ⟨h, h2⟩
    have := hinj ⟨h0, h2 ▸ hlt⟩ ⟨le_rfl, hP⟩ (heq.symm.trans hfP)
    exact hpos this

theorem unitDirection_neg (u : E2) : unitDirection (-u) = -unitDirection u := by
  simp [unitDirection]

/-- Near the corner, the chord is minus a short chord around `0`. -/
theorem secantDirection_eq_neg_of_periodic (hp : Function.Periodic f P) (s t : ℝ) :
    secantDirection f s t = -secantDirection f (t - P) s := by
  have ht : f t = f (t - P) := by simpa using hp (t - P)
  change unitDirection (f t - f s) = -unitDirection (f s - f (t - P))
  rw [ht, ← unitDirection_neg, neg_sub]

theorem continuousOn_hopfSecant (hf : ContDiff ℝ 1 f) (hreg : ∀ t, deriv f t ≠ 0)
    (hP : 0 < P) (hp : Function.Periodic f P) (hinj : InjOn f (Ico 0 P)) :
    ContinuousOn (hopfSecant f P) (hopfTriangle P) := by
  intro p hT
  have hnv := continuous_normalizedVelocity hf hreg
  rcases lt_or_eq_of_le hT.2.1 with hlt | hdiag
  · by_cases hc : p.1 = 0 ∧ p.2 = P
    · -- the corner
      have hpc : p = (0, P) := Prod.ext hc.1 hc.2
      subst hpc
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hopfSecant_corner f hP]
      have hmap : Tendsto (fun q : ℝ × ℝ => (q.2 - P, q.1))
          (𝓝[hopfTriangle P \ {(0, P)}] (0, P))
          (𝓝[{q : ℝ × ℝ | q.1 < q.2}] (0, 0)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have : Tendsto (fun q : ℝ × ℝ => (q.2 - P, q.1)) (𝓝 (0, P)) (𝓝 (P - P, 0)) :=
            ((continuous_snd.sub continuous_const).prodMk continuous_fst).tendsto _
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with q hq
          obtain ⟨⟨hq1, -, hq2⟩, hqc⟩ := hq
          show q.2 - P < q.1
          rcases lt_or_eq_of_le hq1 with h | h
          · linarith
          · rcases lt_or_eq_of_le hq2 with h' | h'
            · linarith
            · exact absurd (Prod.ext h.symm h') hqc
      have hlim := ((tendsto_secantDirection_diagonal hf (hreg 0)).comp hmap).neg
      apply hlim.congr'
      have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), P), q.1 < q.2 := by
        have : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
        exact this.mem_nhds (show (0 : ℝ) < P from hP)
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with q hq hqT
      have hqc : ¬(q.1 = 0 ∧ q.2 = P) := fun h => hqT.2 (Prod.ext h.1 h.2)
      rw [hopfSecant_off hq.ne hqc, secantDirection_eq_neg_of_periodic hp]
      rfl
    · -- strictly inside, away from the corner
      have hne := chord_ne_of_mem_triangle hP hp hinj hT hlt hc
      have hU : IsOpen ({q : ℝ × ℝ | q.1 < q.2} ∩ {(0, P)}ᶜ) :=
        (isOpen_lt continuous_fst continuous_snd).inter isOpen_compl_singleton
      have hpU : p ∈ {q : ℝ × ℝ | q.1 < q.2} ∩ {(0, P)}ᶜ :=
        ⟨hlt, fun h => hc ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
      have heq : hopfSecant f P =ᶠ[𝓝 p] fun q => secantDirection f q.1 q.2 := by
        filter_upwards [hU.mem_nhds hpU] with q hq
        exact hopfSecant_off hq.1.ne (fun h => hq.2 (Prod.ext h.1 h.2))
      exact ((continuousAt_secantDirection_pair hf.continuous hne).congr heq.symm)
        |>.continuousWithinAt
  · -- the diagonal
    obtain ⟨a, b⟩ := p
    simp only at hdiag
    subst hdiag
    rw [ContinuousWithinAt, hopfSecant_diag]
    have hsplit : hopfTriangle P ⊆ {q : ℝ × ℝ | q.1 < q.2} ∪ {q | q.1 = q.2} := by
      intro q hq
      rcases lt_or_eq_of_le hq.2.1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    apply Tendsto.mono_left _ (nhdsWithin_mono _ hsplit)
    rw [nhdsWithin_union]
    apply Tendsto.sup
    · have hnc : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, a), q ≠ (0, P) := by
        apply isOpen_compl_singleton.mem_nhds
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        linarith
      apply (tendsto_secantDirection_diagonal hf (hreg a)).congr'
      filter_upwards [nhdsWithin_le_nhds hnc, self_mem_nhdsWithin] with q hq hlt
      exact (hopfSecant_off (ne_of_lt hlt) (fun h => hq (Prod.ext h.1 h.2))).symm
    · have hcont : Tendsto (fun q : ℝ × ℝ => normalizedVelocity f q.1)
          (𝓝[{q : ℝ × ℝ | q.1 = q.2}] (a, a)) (𝓝 (normalizedVelocity f a)) :=
        ((hnv.comp continuous_fst).tendsto (a, a)).mono_left nhdsWithin_le_nhds
      apply hcont.congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      obtain ⟨q1, q2⟩ := q
      simp only at hq
      subst hq
      rw [hopfSecant_diag]

theorem norm_hopfSecant (hreg : ∀ t, deriv f t ≠ 0)
    (hP : 0 < P) (hp : Function.Periodic f P) (hinj : InjOn f (Ico 0 P))
    {p : ℝ × ℝ} (hT : p ∈ hopfTriangle P) : ‖hopfSecant f P p‖ = 1 := by
  by_cases hd : p.1 = p.2
  · obtain ⟨a, b⟩ := p
    simp only at hd
    subst hd
    rw [hopfSecant_diag]
    exact norm_normalizedVelocity hreg a
  · by_cases hc : p.1 = 0 ∧ p.2 = P
    · have hpc : p = (0, P) := Prod.ext hc.1 hc.2
      subst hpc
      rw [hopfSecant_corner f hP, norm_neg]
      exact norm_normalizedVelocity hreg 0
    · rw [hopfSecant_off hd hc]
      exact secantDirection_norm
        (chord_ne_of_mem_triangle hP hp hinj hT (lt_of_le_of_ne hT.2.1 hd) hc)

end BenBelgacemBennequin
