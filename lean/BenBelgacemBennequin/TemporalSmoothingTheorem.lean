import BenBelgacemBennequin.TemporalGluing
import BenBelgacemBennequin.TimeSubdivision

/-!
# Time-smoothing lemma

A homotopy of closed regular curves whose spatial derivative is only jointly
continuous is replaced by a jointly C¹ homotopy with the same end curves,
stationary near both ends, regular at every time of `[0,1]`, with periodic
slices. The proof samples the homotopy on a uniform mesh fine enough for
Heine–Cantor (`exists_nat_subdivision_of_continuous_derivative`) and glues the
samples with `temporalGlue`.
-/

namespace BenBelgacemBennequin

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a periodic function is periodic (any normed target). -/
theorem periodic_deriv_normed {f : ℝ → E} {P : ℝ}
    (hf : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro θ
  have h := deriv_comp_add_const (f := f) (a := P) (x := θ)
  have hfun : (fun x => f (x + P)) = f := funext hf
  rw [hfun] at h
  exact h.symm

/-- Every value of a `P`-periodic function is attained on `[0, P]`. -/
theorem periodic_exists_mem_Icc_eq {F : Type*} {f : ℝ → F} {P : ℝ}
    (hf : Function.Periodic f P) (hP : 0 < P) (θ : ℝ) :
    ∃ θ' ∈ Icc (0 : ℝ) P, f θ = f θ' := by
  refine ⟨toIcoMod hP 0 θ, ?_, ?_⟩
  · have h := toIcoMod_mem_Ico hP 0 θ
    exact ⟨h.1, by linarith [h.2]⟩
  · conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hP 0 θ]
    exact (hf.zsmul _) _

/-- **Time-smoothing lemma.** -/
theorem exists_temporal_smoothing {H : ℝ → ℝ → E}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (H s))
    (hD : Continuous (fun p : ℝ × ℝ => deriv (H p.1) p.2))
    {P : ℝ} (hP : 0 < P) (hper : ∀ s, Function.Periodic (H s) P)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (H s) θ ≠ 0) :
    ∃ G : ℝ × ℝ → E, ∃ η > 0,
      ContDiff ℝ 1 G ∧
      (∀ s ≤ η, ∀ θ, G (s, θ) = H 0 θ) ∧
      (∀ s, 1 - η ≤ s → ∀ θ, G (s, θ) = H 1 θ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (fun t => G (s, t)) θ ≠ 0) ∧
      (∀ s, Function.Periodic (fun θ => G (s, θ)) P) := by
  set D : ℝ × ℝ → E := fun p => deriv (H p.1) p.2 with hDdef
  -- Uniform lower bound `m` for the spatial speed on `[0,1] × ℝ`.
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) P
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hP.le⟩⟩⟩
  obtain ⟨p₀, hp₀, hmin₀⟩ :=
    hK.exists_isMinOn hKne (continuous_norm.comp hD).continuousOn
  set m := ‖D p₀‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hreg p₀.1 hp₀.1 p₀.2)
  have hDper : ∀ s, Function.Periodic (fun θ => D (s, θ)) P :=
    fun s => periodic_deriv_normed (hper s)
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, m ≤ ‖D (s, θ)‖ := by
    intro s hs θ
    obtain ⟨θ', hθ', heq⟩ := periodic_exists_mem_Icc_eq (hDper s) hP θ
    rw [heq]
    exact hmin₀ (show (s, θ') ∈ K from ⟨hs, hθ'⟩)
  -- Uniform mesh with close neighboring slices.
  obtain ⟨n, hn, hcloseK⟩ := exists_nat_subdivision_of_continuous_derivative D hD hP hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmesh : ∀ j ≤ n, ((j : ℝ) / n) ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hnR]
    exact_mod_cast hj
  let c : ℕ → ℝ → E := fun j => H ((j : ℝ) / n)
  have hc : ∀ j ≤ n, ContDiff ℝ 1 (c j) := fun j hj => hH _ (hmesh j hj)
  have hclose : ∀ j < n, ∀ θ, ‖deriv (c (j + 1)) θ - deriv (c j) θ‖ < m / 2 := by
    intro j hj θ
    have hpair : Function.Periodic
        (fun θ => (D ((j : ℝ) / n, θ), D (((j : ℝ) + 1) / n, θ))) P :=
      fun θ => by simp only [hDper _ θ]
    obtain ⟨θ', hθ', heq⟩ := periodic_exists_mem_Icc_eq hpair hP θ
    have h1 : D ((j : ℝ) / n, θ) = D ((j : ℝ) / n, θ') := congrArg Prod.fst heq
    have h2 : D (((j : ℝ) + 1) / n, θ) = D (((j : ℝ) + 1) / n, θ') :=
      congrArg Prod.snd heq
    have hK' := hcloseK j hj θ' hθ'
    change ‖D (((j + 1 : ℕ) : ℝ) / n, θ) - D ((j : ℝ) / n, θ)‖ < m / 2
    push_cast
    rw [h1, h2, norm_sub_rev]
    exact hK'
  refine ⟨temporalGlue n c, 1 / (3 * n), by positivity, contDiff_temporalGlue hc,
    ?_, ?_, ?_, fun s => temporalGlue_periodic (fun j => hper _) s⟩
  · intro s hs θ
    rw [temporalGlue_eq_start (by
      rw [le_div_iff₀ (by positivity)] at hs
      nlinarith) θ]
    simp [c]
  · intro s hs θ
    rw [temporalGlue_eq_end (by
      have h3 : (3 : ℝ) * n * (1 / (3 * n)) = 1 := by field_simp
      nlinarith) θ]
    simp [c, hnR.ne']
  · intro s hs θ
    exact temporalGlue_regular hn hc (fun j hj θ => hmin _ (hmesh j hj) θ) hclose hs θ

end BenBelgacemBennequin
