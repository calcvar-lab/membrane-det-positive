import Det3D2D.Bridge.Definitions
import Det3D2D.Bridge.WeakConv
import BenBelgacemBennequin.IntroAcerbiFusco
import BenBelgacemBennequin.IntroPWAWeakRecovery

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Det3D2D

namespace Bridge

open Homogenization BenBelgacemBennequin

theorem hasGrowth_of_growthP_3x2 {p : ℝ} {W : Mat 3 2 → ℝ≥0∞}
    (hp : 0 < p) (hW : Sec2.GrowthP p W) : HasGrowth p W := by
  obtain ⟨c, hc, hbound⟩ := hW
  obtain ⟨K, hK, hnorm⟩ := DacorognaRelax.norm_le_frob (m := 3) (N := 2)
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F => ?_⟩
  have hF : 0 ≤ matrixFrobeniusNorm F := DacorognaRelax.frob_nonneg F
  have hpow : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hnorm F) (by linarith)
      _ = K ^ p * matrixFrobeniusNorm F ^ p :=
        Real.mul_rpow (le_of_lt hK) hF
  calc
    W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound F
    _ ≤ ENNReal.ofReal
        ((c * (1 + K ^ p)) * (1 + matrixFrobeniusNorm F ^ p)) := by
      apply ENNReal.ofReal_le_ofReal
      have hpow₀ : 0 ≤ matrixFrobeniusNorm F ^ p := by positivity
      have hK₀ : 0 ≤ K ^ p := by positivity
      nlinarith [mul_nonneg hK₀ hpow₀]

/-- Operator-norm `GrowthP` implies the Frobenius-norm growth required by the generic
weak-recovery and lower-semicontinuity arguments. -/
theorem hasGrowth_of_growthP_generic {N m : ℕ} {p : ℝ} {W : Mat m N → ℝ≥0∞}
    (hp : 0 < p) (hW : Sec2.GrowthP p W) : HasGrowth p W := by
  obtain ⟨c, hc, hbound⟩ := hW
  obtain ⟨K, hK, hnorm⟩ := DacorognaRelax.norm_le_frob (m := m) (N := N)
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F => ?_⟩
  have hF : 0 ≤ matrixFrobeniusNorm F := DacorognaRelax.frob_nonneg F
  have hpow : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hnorm F) (by linarith)
      _ = K ^ p * matrixFrobeniusNorm F ^ p := Real.mul_rpow (le_of_lt hK) hF
  calc
    W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound F
    _ ≤ ENNReal.ofReal ((c * (1 + K ^ p)) *
        (1 + matrixFrobeniusNorm F ^ p)) := ENNReal.ofReal_le_ofReal (by
      have hpow₀ : 0 ≤ matrixFrobeniusNorm F ^ p := by positivity
      have hK₀ : 0 ≤ K ^ p := by positivity
      nlinarith [mul_nonneg hK₀ hpow₀])

theorem iWeakRelax_ge_ZW_3x2 {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp 2)}
    {W : Mat 3 2 → ℝ≥0∞} (hp : 1 < p)
    (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hGrowth : HasGrowth p (ZW W)) (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Sec2.IWeakRelax q W u ≥ ∫⁻ x in S, ZW W (u.grad x) := by
  unfold Sec2.IWeakRelax
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hWeakConv := relaxationRankWeakConv_of_citedWeak s u hp hq hs
  obtain ⟨c, hc, hZbound⟩ := hGrowth
  have hZaff : ∀ F, Homogenization.Zaff W F ≤ ENNReal.ofReal
      (c * (1 + matrixFrobeniusNorm F ^ p)) := by
    intro F
    rw [← BenBelgacemBennequin.ZW_eq_Zaff]
    exact hZbound F
  have hLS := BenBelgacemBennequin.RelaxationRank.lsc_Zaff_weak hp hc.le hZaff
    hSo hSb hWeakConv
  have hpoint : ∀ F, ZW W F = Homogenization.Zaff W F :=
    fun F => BenBelgacemBennequin.ZW_eq_Zaff (W := W) F
  calc
    ∫⁻ x in S, ZW W (u.grad x) = ∫⁻ x in S, Homogenization.Zaff W (u.grad x) := by
      congr 1
      funext x
      exact hpoint (u.grad x)
    _ ≤ liminf (fun n => ∫⁻ x in S, Homogenization.Zaff W ((s n).grad x)) atTop := hLS
    _ ≤ liminf (fun n => ∫⁻ x in S, W ((s n).grad x)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n =>
        lintegral_mono fun x => Homogenization.Zaff_le W ((s n).grad x))

/-- Coercivity of the integrand passes to its affine-cell envelope in the operator-norm
convention used by `Sec2.CoerciveP`. -/
theorem coerciveP_ZW_of_coerciveP_generic {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} (hp : 1 ≤ p) {W : Mat m N → ℝ≥0∞}
    (hW : Sec2.CoerciveP p W) : Sec2.CoerciveP p (Sec2.ZW W) := by
  obtain ⟨c, hc, hW⟩ := hW
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨K₁, hK₁, hnorm₁⟩ := DacorognaRelax.frob_le_norm (m := m) (N := N)
  obtain ⟨K₂, hK₂, hnorm₂⟩ := DacorognaRelax.norm_le_frob (m := m) (N := N)
  have hCoerFrob : BenBelgacemBennequin.IsCoercive p W := by
    refine ⟨c / K₁ ^ p, div_pos hc (by positivity), fun F => ?_⟩
    have hnorm : matrixFrobeniusNorm F ≤ K₁ * ‖F‖ := hnorm₁ F
    have hpow : matrixFrobeniusNorm F ^ p ≤ K₁ ^ p * ‖F‖ ^ p := by
      calc
        matrixFrobeniusNorm F ^ p ≤ (K₁ * ‖F‖) ^ p :=
          Real.rpow_le_rpow (DacorognaRelax.frob_nonneg F) hnorm hp0
        _ = K₁ ^ p * ‖F‖ ^ p := Real.mul_rpow hK₁.le (norm_nonneg _)
    calc
      ENNReal.ofReal (c / K₁ ^ p * matrixFrobeniusNorm F ^ p) ≤
          ENNReal.ofReal (c * ‖F‖ ^ p) := ENNReal.ofReal_le_ofReal (by
            calc
              c / K₁ ^ p * matrixFrobeniusNorm F ^ p ≤
                  (c / K₁ ^ p) * (K₁ ^ p * ‖F‖ ^ p) := by gcongr
              _ = c * ‖F‖ ^ p := by field_simp)
      _ ≤ W F := hW F
  have hCoerZW := BenBelgacemBennequin.zw_coercive_of_coercive hp hCoerFrob
  obtain ⟨c', hc', hZW⟩ := hCoerZW
  refine ⟨c' / K₂ ^ p, div_pos hc' (by positivity), fun F => ?_⟩
  have hnorm : ‖F‖ ≤ K₂ * matrixFrobeniusNorm F := hnorm₂ F
  have hpow : ‖F‖ ^ p ≤ K₂ ^ p * matrixFrobeniusNorm F ^ p := by
    calc
      ‖F‖ ^ p ≤ (K₂ * matrixFrobeniusNorm F) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hp0
      _ = K₂ ^ p * matrixFrobeniusNorm F ^ p :=
        Real.mul_rpow hK₂.le (DacorognaRelax.frob_nonneg F)
  calc
    ENNReal.ofReal (c' / K₂ ^ p * ‖F‖ ^ p) ≤
        ENNReal.ofReal (c' * matrixFrobeniusNorm F ^ p) := ENNReal.ofReal_le_ofReal (by
          calc
            c' / K₂ ^ p * ‖F‖ ^ p ≤
                (c' / K₂ ^ p) * (K₂ ^ p * matrixFrobeniusNorm F ^ p) := by gcongr
            _ = c' * matrixFrobeniusNorm F ^ p := by field_simp)
    _ ≤ Sec2.ZW W F := by
      simpa only [Sec2.ZW, BenBelgacemBennequin.ZW_eq_Zaff] using hZW F

/-- Finite p-growth of the affine-cell envelope makes it continuous in every matrix
dimension: finiteness fills the effective domain, and Fonseca's local Lipschitz theorem then
applies everywhere. -/
theorem continuous_ZW_of_growth_generic {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} {W : Mat m N → ℝ≥0∞}
    (hGrowth : Sec2.GrowthP p (Sec2.ZW W)) : Continuous (Sec2.ZW W) := by
  obtain ⟨c, hc, hbound⟩ := hGrowth
  have hfinite : ∀ F, Homogenization.Zaff W F ≠ ⊤ := by
    intro F
    have hF : Homogenization.Zaff W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := by
      change Sec2.ZW W F ≤ _
      exact hbound F
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF
  have hdom : interior (Homogenization.dom (Homogenization.Zaff W)) = Set.univ := by
    rw [show Homogenization.dom (Homogenization.Zaff W) = Set.univ from
      Set.eq_univ_of_forall fun F => lt_top_iff_ne_top.mpr (hfinite F), interior_univ]
  have hreal : Continuous fun F => (Homogenization.Zaff W F).toReal := by
    refine continuous_iff_continuousAt.2 fun F => ?_
    obtain ⟨K, r, hr, hK⟩ :=
      Homogenization.citedZaffLocLip (N := N) (m := m) W F (by rw [hdom]; trivial)
    exact hK.continuousOn.continuousAt hr
  have hrepr : Homogenization.Zaff W =
      fun F => ENNReal.ofReal (Homogenization.Zaff W F).toReal :=
    funext fun F => (ENNReal.ofReal_toReal (hfinite F)).symm
  rw [show Sec2.ZW W = Homogenization.Zaff W from rfl, hrepr]
  exact ENNReal.continuous_ofReal.comp hreal

/-- Combine coercivity and upper p-growth of the cell envelope into the two-sided
G-growth bound required for affine approximation, with G the Frobenius p-power. -/
theorem hasGGrowth_ZW_of_coerciveP_growthP {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} (hp : 1 < p) {W : Mat m N → ℝ≥0∞}
    (hCoer : Sec2.CoerciveP p W) (hGrowth : Sec2.GrowthP p (Sec2.ZW W)) :
    ∃ α β : ℝ≥0, 0 < α ∧ 0 < β ∧
      Homogenization.HasGGrowth
        (fun F : Mat m N => ENNReal.ofReal (matrixFrobeniusNorm F ^ p)) α β
        (fun _ => Sec2.ZW W) := by
  have hCoerZW := coerciveP_ZW_of_coerciveP_generic (p := p) (by linarith) hCoer
  have hCoerFrob := Sec2.isCoercive_of_coerciveP (p := p) (by linarith) hCoerZW
  obtain ⟨c, hc, hbound⟩ := hGrowth
  obtain ⟨K, hK, hnorm⟩ := DacorognaRelax.norm_le_frob (m := m) (N := N)
  obtain ⟨C, hC, hlower⟩ := hCoerFrob
  let α : ℝ≥0 := ⟨C, hC.le⟩
  let β : ℝ≥0 := ⟨c * (1 + K ^ p), by positivity⟩
  have hαpos : 0 < α := by
    change 0 < (⟨C, hC.le⟩ : ℝ≥0)
    exact_mod_cast hC
  have hβpos : 0 < β := by
    change 0 < c * (1 + K ^ p)
    positivity
  have hαval : α = C.toNNReal := by
    apply Subtype.ext
    change C = (C.toNNReal : ℝ)
    exact (Real.coe_toNNReal C hC.le).symm
  have hβval : β = (c * (1 + K ^ p)).toNNReal := by
    apply Subtype.ext
    change c * (1 + K ^ p) = ((c * (1 + K ^ p)).toNNReal : ℝ)
    exact (Real.coe_toNNReal _ (by positivity)).symm
  refine ⟨α, β, hαpos, hβpos, ?_⟩
  intro x F
  constructor
  · have hpow : 0 ≤ matrixFrobeniusNorm F ^ p :=
      Real.rpow_nonneg (DacorognaRelax.frob_nonneg F) _
    have hmul : ENNReal.ofReal C * ENNReal.ofReal (matrixFrobeniusNorm F ^ p) =
        ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) :=
      (ENNReal.ofReal_mul hC.le).symm
    change (α : ℝ≥0∞) * ENNReal.ofReal (matrixFrobeniusNorm F ^ p) ≤ _
    rw [hαval, ENNReal.ofNNReal_toNNReal]
    rw [hmul]
    exact hlower F
  · have hF : 0 ≤ matrixFrobeniusNorm F := DacorognaRelax.frob_nonneg F
    have hpowF : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
      calc
        ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hnorm F) (by linarith)
        _ = K ^ p * matrixFrobeniusNorm F ^ p := Real.mul_rpow hK.le hF
    have hKp : 0 ≤ K ^ p := by positivity
    have hfp : 0 ≤ matrixFrobeniusNorm F ^ p := by positivity
    have hreal : c * (1 + ‖F‖ ^ p) ≤
        (c * (1 + K ^ p)) * (1 + matrixFrobeniusNorm F ^ p) := by
      nlinarith [mul_nonneg hKp hfp]
    have hβ : (β : ℝ≥0∞) = ENNReal.ofReal (c * (1 + K ^ p)) := by
      rw [hβval, ENNReal.ofNNReal_toNNReal]
    have hmul : ENNReal.ofReal (c * (1 + K ^ p)) *
        ENNReal.ofReal (1 + matrixFrobeniusNorm F ^ p) =
        ENNReal.ofReal ((c * (1 + K ^ p)) *
          (1 + matrixFrobeniusNorm F ^ p)) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    have hG : ENNReal.ofReal (1 + matrixFrobeniusNorm F ^ p) =
        1 + ENNReal.ofReal (matrixFrobeniusNorm F ^ p) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
      simp
    change Sec2.ZW W F ≤ _
    calc
      Sec2.ZW W F ≤ ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound F
      _ ≤ ENNReal.ofReal ((c * (1 + K ^ p)) *
          (1 + matrixFrobeniusNorm F ^ p)) := ENNReal.ofReal_le_ofReal hreal
      _ = (β : ℝ≥0∞) *
          (1 + ENNReal.ofReal (matrixFrobeniusNorm F ^ p)) := by
        calc
          _ = ENNReal.ofReal (c * (1 + K ^ p)) *
              ENNReal.ofReal (1 + matrixFrobeniusNorm F ^ p) := hmul.symm
          _ = _ := by rw [hβ, hG]

/-- Generic lower bound for the weak relaxation: weak lower semicontinuity of
`Zaff W` and the pointwise inequality `Zaff W ≤ W` give the bound in every
nontrivial matrix dimension. -/
theorem iWeakRelax_ge_ZW_generic {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hGrowth : Sec2.GrowthP p (Sec2.ZW W))
    (u : W1p N m (ENNReal.ofReal p) S) :
    Sec2.IWeakRelax q W u ≥ ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
  unfold Sec2.IWeakRelax
  refine le_iInf fun s => le_iInf fun hs => ?_
  have hWeakConv := relaxationRankWeakConv_of_weakW1pTendsto_generic s u hp hq hs
  obtain ⟨c, hc, hZbound⟩ := hGrowth
  obtain ⟨K, hK, hnorm⟩ := DacorognaRelax.norm_le_frob (m := m) (N := N)
  let C := c * (1 + K ^ p)
  have hC : 0 < C := mul_pos hc (by positivity)
  have hZaff : ∀ F, Homogenization.Zaff W F ≤
      ENNReal.ofReal (C * (1 + matrixFrobeniusNorm F ^ p)) := by
    intro F
    have hF : 0 ≤ matrixFrobeniusNorm F := DacorognaRelax.frob_nonneg F
    have hpow : ‖F‖ ^ p ≤ K ^ p * matrixFrobeniusNorm F ^ p := by
      calc
        ‖F‖ ^ p ≤ (K * matrixFrobeniusNorm F) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hnorm F) (by linarith)
        _ = K ^ p * matrixFrobeniusNorm F ^ p := Real.mul_rpow hK.le hF
    have hbound : Homogenization.Zaff W F ≤
        ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := by
      simpa only [Sec2.ZW, BenBelgacemBennequin.ZW_eq_Zaff] using hZbound F
    calc
      Homogenization.Zaff W F ≤
          ENNReal.ofReal (c * (1 + ‖F‖ ^ p)) := hbound
      _ ≤ ENNReal.ofReal (C * (1 + matrixFrobeniusNorm F ^ p)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow₀ : 0 ≤ matrixFrobeniusNorm F ^ p := by positivity
        have hK₀ : 0 ≤ K ^ p := by positivity
        nlinarith [mul_nonneg hK₀ hpow₀]
  have hLS := BenBelgacemBennequin.RelaxationRank.lsc_Zaff_weak
    (m := m) (N := N) hp hC.le hZaff hSo hSb hWeakConv
  have hpoint : ∀ F, Sec2.ZW W F = Homogenization.Zaff W F :=
    fun F => by simp only [Sec2.ZW, BenBelgacemBennequin.ZW_eq_Zaff]
  calc
    ∫⁻ x in S, Sec2.ZW W (u.grad x) =
        ∫⁻ x in S, Homogenization.Zaff W (u.grad x) := by
      congr 1 <;> funext x <;> exact hpoint (u.grad x)
    _ ≤ liminf (fun n => ∫⁻ x in S,
        Homogenization.Zaff W ((s n).grad x)) atTop := hLS
    _ ≤ liminf (fun n => ∫⁻ x in S, W ((s n).grad x)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n =>
        lintegral_mono fun x => Homogenization.Zaff_le W ((s n).grad x))

/-- The weak relaxation of an already cell-quasiconvex integrand with `p`-growth is the
integral itself. The lower bound is weak lower semicontinuity; the upper bound uses the
constant recovery sequence. -/
theorem iWeakRelax_ZW_eq_integral_generic {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hGrowth : Sec2.GrowthP p (Sec2.ZW W))
    (u : W1p N m (ENNReal.ofReal p) S) :
    Sec2.IWeakRelax q (Sec2.ZW W) u = ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
  have hGrowth' : Sec2.GrowthP p (Sec2.ZW (Sec2.ZW W)) := by
    rcases hGrowth with ⟨c, hc, hbound⟩
    refine ⟨c, hc, fun F => ?_⟩
    have hid : Sec2.ZW (Sec2.ZW W) F = Sec2.ZW W F := by
      change Homogenization.Zaff (Homogenization.Zaff W) F = Homogenization.Zaff W F
      exact Homogenization.Zaff_Zaff W F
    simpa only [hid] using hbound F
  have hLower := iWeakRelax_ge_ZW_generic hp hq hSo hSb hGrowth' (W := Sec2.ZW W) u
  have hId : ∀ F, Sec2.ZW (Sec2.ZW W) F = Sec2.ZW W F := by
    intro F
    change Homogenization.Zaff (Homogenization.Zaff W) F = Homogenization.Zaff W F
    exact Homogenization.Zaff_Zaff W F
  have hLower' : ∫⁻ x in S, Sec2.ZW W (u.grad x) ≤
      Sec2.IWeakRelax q (Sec2.ZW W) u := by
    calc
      ∫⁻ x in S, Sec2.ZW W (u.grad x) =
          ∫⁻ x in S, Sec2.ZW (Sec2.ZW W) (u.grad x) := by
        congr 1
        funext x
        exact (hId (u.grad x)).symm
      _ ≤ Sec2.IWeakRelax q (Sec2.ZW W) u := hLower
  have hconstant : Weak.W1pWeakTendsto q (fun _ : ℕ => u) u := by
    constructor <;> intro φ hφ <;> simp
  have hUpper : Sec2.IWeakRelax q (Sec2.ZW W) u ≤
      ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
    unfold Sec2.IWeakRelax
    refine iInf_le_of_le (fun _ : ℕ => u) (iInf_le_of_le hconstant ?_)
    simp
  exact le_antisymm hUpper hLower'

/-- Generic `GeneralThRelax`: growth of the affine-cell envelope gives the lower bound by
weak lower semicontinuity and the upper bound by coercive Dacorogna recovery. -/
theorem citedGeneralThRelax_generic_proof {N m : ℕ} [NeZero N] [NeZero m]
    {p : ℝ} [Nontrivial (Tgt m)]
    (hp : 1 < p) (q : ℝ≥0∞)
    (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (W : Mat m N → ℝ≥0∞) (S : Set (Sp N))
    (hW : Measurable W) (hGood : GoodDomain S) (hSL : HasLipschitzBoundary S)
    (hCoer : Sec2.CoerciveP p W) (hGrowth : Sec2.GrowthP p (Sec2.ZW W))
    (u : W1p N m (ENNReal.ofReal p) S) :
    Sec2.IWeakRelax q W u = ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
  have hCoerWeak : Weak.IsCoerciveP p W := by
    change (∃ c > 0, ∀ F, ENNReal.ofReal (c * ‖F‖ ^ p) ≤ W F)
    exact hCoer
  have hCoer' : IsCoercive p W :=
    Sec2.isCoercive_of_coerciveP (by linarith) hCoerWeak
  have hGrowthSec : HasGrowth p (Sec2.ZW W) :=
    hasGrowth_of_growthP_generic (by linarith) hGrowth
  have hGrowth' : HasGrowth p (ZW W) := by
    rcases hGrowthSec with ⟨c, hc, hb⟩
    refine ⟨c, hc, ?_⟩
    intro F
    simpa only [Sec2.ZW, BenBelgacemBennequin.ZW_eq_Zaff] using hb F
  have hZfinite : ∀ F, ZW W F ≠ ⊤ := by
    intro F
    obtain ⟨c, hc, hb⟩ := hGrowth'
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb F)
  have hFormula : QW W = ZW W :=
    QW_eq_ZW_of_ZW_finite aff0GradientCompactApproximation_proof hZfinite
  have hQfinite : ∀ F, QW W F ≠ ⊤ := by
    intro F
    rw [hFormula]
    exact hZfinite F
  have hQGrowth : HasGrowth p (QW W) := by
    simpa only [hFormula] using hGrowth'
  obtain ⟨v, hvWeak, hvEnergy, _hvAff⟩ :=
    dacorognaWeakRecovery_lipschitz_of_QW_growth_affine hp hGood hQfinite
      hQGrowth hCoer' hFormula u
  have hvWeakRank : BenBelgacemBennequin.RelaxationRank.WeakConv p v u :=
    relaxationRankWeakConv_of_citedWeak_generic v u hvWeak hp
  have hvWeakInternal : Weak.W1pWeakTendsto q v u :=
    citedWeak_of_relaxationRankWeakConv_generic v u hp hq hvWeakRank
  have hUpper : Sec2.IWeakRelax q W u ≤ ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
    unfold Sec2.IWeakRelax
    refine le_trans (iInf_le_of_le v (iInf_le_of_le hvWeakInternal le_rfl)) ?_
    have hliminf : liminf (fun n => energy W (v n)) atTop ≤
        ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
      calc
        _ ≤ limsup (fun n => energy W (v n)) atTop := Filter.liminf_le_limsup
        _ = ∫⁻ x in S, QW W (u.grad x) := hvEnergy.limsup_eq
        _ = ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
          congr 1
          funext x
          rw [hFormula, BenBelgacemBennequin.ZW_eq_Zaff, Sec2.ZW]
    exact hliminf
  have hLower := iWeakRelax_ge_ZW_generic hp hq hGood.1 hGood.2.1 hGrowth u
  exact le_antisymm hUpper hLower

theorem citedGeneralThRelax_3x2_proof (p : ℝ) (hp : 1 < p)
    (q : ℝ≥0∞) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (W : Mat 3 2 → ℝ≥0∞) (S : Set (Sp 2)) [NeZero 2]
    (hW : Measurable W) (hGood : GoodDomain S) (hSL : HasLipschitzBoundary S)
    (hCoer : Sec2.CoerciveP p W) (hGrowth : Sec2.GrowthP p (Sec2.ZW W))
    (u : W1p 2 3 (ENNReal.ofReal p) S) :
    Sec2.IWeakRelax q W u = ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
  have hCoerWeak : Weak.IsCoerciveP p W := by
    change (∃ c > 0, ∀ F, ENNReal.ofReal (c * ‖F‖ ^ p) ≤ W F)
    exact hCoer
  have hCoer' : IsCoercive p W :=
    Det3D2D.Sec2.isCoercive_of_coerciveP (by linarith) hCoerWeak
  have hGrowthSec : HasGrowth p (Sec2.ZW W) := by
    apply hasGrowth_of_growthP_3x2 (by linarith)
    exact hGrowth
  have hGrowth' : HasGrowth p (ZW W) := by
    rcases hGrowthSec with ⟨c, hc, hb⟩
    refine ⟨c, hc, ?_⟩
    intro F
    have heq : Sec2.ZW W F = BenBelgacemBennequin.ZW W F := by
      rw [Sec2.ZW, BenBelgacemBennequin.ZW_eq_Zaff]
    simpa only [heq] using hb F
  have hLocal := BenBelgacemBennequin.generalThRelax_3x2_proof
    p S W hGood hp hGrowth' hCoer'
  have hUpper : Sec2.IWeakRelax q W u ≤
      BenBelgacemBennequin.relaxedEnergy (ENNReal.ofReal p) S W u := by
    unfold Sec2.IWeakRelax BenBelgacemBennequin.relaxedEnergy
    refine le_iInf fun s => le_iInf fun hs => ?_
    have hRank := BenBelgacemBennequin.relaxationRankWeakConv_of_weakW1pTendsto
      s u hs hp
    have hCited := citedWeak_of_relaxationRankWeakConv s u hp hq hRank
    exact iInf_le_of_le s (iInf_le_of_le hCited le_rfl)
  have hRelax := hLocal.2 u
  have hQ : BenBelgacemBennequin.QW W = BenBelgacemBennequin.ZW W := hLocal.1
  have hUpper' : Sec2.IWeakRelax q W u ≤ ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
    calc
      _ ≤ BenBelgacemBennequin.relaxedEnergy (ENNReal.ofReal p) S W u := hUpper
      _ = ∫⁻ x in S, Sec2.ZW W (u.grad x) := by
        calc
          _ = ∫⁻ x in S, BenBelgacemBennequin.ZW W (u.grad x) := by simpa [hQ] using hRelax
          _ = _ := by
            congr 1
            funext x
            rw [BenBelgacemBennequin.ZW_eq_Zaff, Sec2.ZW]
  have hZeq : ∀ F, BenBelgacemBennequin.ZW W F = Sec2.ZW W F := by
    intro F
    rw [BenBelgacemBennequin.ZW_eq_Zaff, Sec2.ZW]
  have hLower : (∫⁻ x in S, Sec2.ZW W (u.grad x)) ≤ Sec2.IWeakRelax q W u := by
    simpa only [ge_iff_le, hZeq] using
      (iWeakRelax_ge_ZW_3x2 hp hq hGood.1 hGood.2.1 hGrowth' u)
  exact le_antisymm hUpper' hLower

end Bridge

end Det3D2D
