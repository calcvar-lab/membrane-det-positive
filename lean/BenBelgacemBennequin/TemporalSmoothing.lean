import BenBelgacemBennequin.CurveCentering
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smooth time transition between nearby regular curves

A regular homotopy can be replaced locally in time by a smooth interpolation
between two nearby time slices. The transition is stationary near both ends;
closeness of spatial derivatives preserves regularity.
-/

namespace BenBelgacemBennequin

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def temporalBlend (c₀ c₁ : ℝ → E) (s θ : ℝ) : E :=
  (1 - Real.smoothTransition (3 * s - 1)) • c₀ θ +
    Real.smoothTransition (3 * s - 1) • c₁ θ

theorem temporalBlend_eq_left {c₀ c₁ : ℝ → E} (s θ : ℝ) (hs : s ≤ 1 / 3) :
    temporalBlend c₀ c₁ s θ = c₀ θ := by
  have hσ : Real.smoothTransition (3 * s - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  simp [temporalBlend, hσ]

theorem temporalBlend_eq_right {c₀ c₁ : ℝ → E} (s θ : ℝ) (hs : 2 / 3 ≤ s) :
    temporalBlend c₀ c₁ s θ = c₁ θ := by
  have hσ : Real.smoothTransition (3 * s - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [temporalBlend, hσ]

theorem contDiff_temporalBlend {c₀ c₁ : ℝ → E}
    (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => temporalBlend c₀ c₁ p.1 p.2) := by
  have hσ : ContDiff ℝ 1 (fun s : ℝ => Real.smoothTransition (3 * s - 1)) :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.mul contDiff_id |>.sub contDiff_const)
  exact ((contDiff_const.sub (hσ.comp contDiff_fst)).smul (h₀.comp contDiff_snd)).add
    ((hσ.comp contDiff_fst).smul (h₁.comp contDiff_snd))

/-- Reparameterize the stationary transition onto an arbitrary time interval. -/
noncomputable def temporalBlendOnInterval (a b : ℝ) (c₀ c₁ : ℝ → E)
    (s θ : ℝ) : E := temporalBlend c₀ c₁ ((s - a) / (b - a)) θ

theorem contDiff_temporalBlendOnInterval {a b : ℝ} {c₀ c₁ : ℝ → E}
    (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => temporalBlendOnInterval a b c₀ c₁ p.1 p.2) := by
  have htime : ContDiff ℝ 1 (fun s : ℝ => (s - a) / (b - a)) := by
    exact (contDiff_id.sub contDiff_const).div_const (b - a)
  have hparam : ContDiff ℝ 1 (fun p : ℝ × ℝ => ((p.1 - a) / (b - a), p.2)) :=
    (htime.comp contDiff_fst).prodMk contDiff_snd
  exact (contDiff_temporalBlend h₀ h₁).comp hparam

theorem temporalBlendOnInterval_eq_left {a b : ℝ} {c₀ c₁ : ℝ → E}
    (s θ : ℝ) (hs : (s - a) / (b - a) ≤ 1 / 3) :
    temporalBlendOnInterval a b c₀ c₁ s θ = c₀ θ := by
  exact temporalBlend_eq_left _ _ hs

theorem temporalBlendOnInterval_eq_right {a b : ℝ} {c₀ c₁ : ℝ → E}
    (s θ : ℝ) (hs : 2 / 3 ≤ (s - a) / (b - a)) :
    temporalBlendOnInterval a b c₀ c₁ s θ = c₁ θ := by
  exact temporalBlend_eq_right _ _ hs



theorem deriv_temporalBlend {c₀ c₁ : ℝ → E}
    (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁) (s θ : ℝ) :
    deriv (fun t => temporalBlend c₀ c₁ s t) θ =
      (1 - Real.smoothTransition (3 * s - 1)) • deriv c₀ θ +
        Real.smoothTransition (3 * s - 1) • deriv c₁ θ := by
  have hd₀ := (h₀.differentiable (by norm_num) θ).hasDerivAt
  have hd₁ := (h₁.differentiable (by norm_num) θ).hasDerivAt
  have hblend := (hd₀.const_smul (1 - Real.smoothTransition (3 * s - 1))).add
    (hd₁.const_smul (Real.smoothTransition (3 * s - 1)))
  exact hblend.deriv

/-- The spatial slices of a time blend inherit a common period. -/
theorem temporalBlend_periodic {c₀ c₁ : ℝ → E} {P : ℝ}
    (h₀ : Function.Periodic c₀ P) (h₁ : Function.Periodic c₁ P) (s : ℝ) :
    Function.Periodic (fun θ => temporalBlend c₀ c₁ s θ) P := by
  intro θ
  simp only [temporalBlend, h₀ θ, h₁ θ]


theorem temporalBlend_regular {c₀ c₁ : ℝ → E}
    (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ θ, m ≤ ‖deriv c₀ θ‖)
    (hclose : ∀ θ, ‖deriv c₁ θ - deriv c₀ θ‖ < m / 2)
    {s : ℝ} (_hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    deriv (fun t => temporalBlend c₀ c₁ s t) θ ≠ 0 := by
  rw [deriv_temporalBlend h₀ h₁]
  let σ := Real.smoothTransition (3 * s - 1)
  have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg _
  have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one _
  have hrew : (1 - σ) • deriv c₀ θ + σ • deriv c₁ θ =
      deriv c₀ θ + σ • (deriv c₁ θ - deriv c₀ θ) := by
    simp only [sub_smul, one_smul]
    module
  rw [hrew]
  have herror : ‖σ • (deriv c₁ θ - deriv c₀ θ)‖ < m / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ0]
    have hcl := hclose θ
    have hσ : σ ≤ 1 := hσ1
    have hn : 0 ≤ ‖deriv c₁ θ - deriv c₀ θ‖ := norm_nonneg _
    nlinarith
  have htriangle : ‖deriv c₀ θ‖ ≤
      ‖deriv c₀ θ + σ • (deriv c₁ θ - deriv c₀ θ)‖ +
        ‖σ • (deriv c₁ θ - deriv c₀ θ)‖ := by
    calc
      _ = ‖(deriv c₀ θ + σ • (deriv c₁ θ - deriv c₀ θ)) -
        σ • (deriv c₁ θ - deriv c₀ θ)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hpos : 0 < ‖deriv c₀ θ + σ • (deriv c₁ θ - deriv c₀ θ)‖ := by
    have hbase := hmin θ
    linarith
  exact norm_pos_iff.mp hpos


/-- A finite chain of uniformly regular curves with close neighboring
derivatives can be connected by regular stationary time blends. This is the
local gluing input for smoothing a general continuous regular homotopy. -/
theorem temporalBlend_finiteChain_regular {c : ℕ → ℝ → E} {n : ℕ} {m : ℝ}
    (hm : 0 < m)
    (hc : ∀ k ≤ n, ContDiff ℝ 1 (c k))
    (hmin : ∀ k ≤ n, ∀ θ, m ≤ ‖deriv (c k) θ‖)
    (hclose : ∀ k < n, ∀ θ,
      ‖deriv (c (k + 1)) θ - deriv (c k) θ‖ < m / 2) :
    ∀ k < n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ,
      deriv (fun t => temporalBlend (c k) (c (k + 1)) s t) θ ≠ 0 := by
  intro k hk s hs θ
  apply temporalBlend_regular (hc k (Nat.le_of_lt hk))
    (hc (k + 1) (Nat.succ_le_of_lt hk)) hm (hmin k (Nat.le_of_lt hk))
    (hclose k hk) hs θ


theorem temporalBlendOnInterval_regular {a b : ℝ} {c₀ c₁ : ℝ → E}
    (h₀ : ContDiff ℝ 1 c₀) (h₁ : ContDiff ℝ 1 c₁)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ θ, m ≤ ‖deriv c₀ θ‖)
    (hclose : ∀ θ, ‖deriv c₁ θ - deriv c₀ θ‖ < m / 2)
    {s : ℝ} (hs : (s - a) / (b - a) ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    deriv (fun t => temporalBlendOnInterval a b c₀ c₁ s t) θ ≠ 0 := by
  exact temporalBlend_regular h₀ h₁ hm hmin hclose hs θ

theorem temporalBlendOnInterval_periodic {a b : ℝ} {c₀ c₁ : ℝ → E}
    {P : ℝ} (h₀ : Function.Periodic c₀ P) (h₁ : Function.Periodic c₁ P)
    (s : ℝ) :
    Function.Periodic (fun θ => temporalBlendOnInterval a b c₀ c₁ s θ) P := by
  exact temporalBlend_periodic h₀ h₁ ((s - a) / (b - a))

end BenBelgacemBennequin
