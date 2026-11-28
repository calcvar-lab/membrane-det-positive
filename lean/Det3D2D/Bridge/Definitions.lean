import Det3D2D.Section2.Cited
import Det3D2D.Weak.BridgeGen
import BenBelgacemBennequin.IntroAcerbiFusco
import BenBelgacemBennequin.AFVendor.DacorognaRelax.RelaxW1p

/- Definition bridges for the integration of the colleague's formulation with the local
`BenBelgacemBennequin` chapter. -/

open BenBelgacemBennequin Det3D2D.Weak Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Sec2

variable {m N : ℕ} {p : ℝ} {W : Mat m N → ℝ≥0∞}

/-- Frobenius growth implies the operator-norm growth convention used in `Cited`. -/
theorem growthP_of_hasGrowth (hp : 0 < p) (h : BenBelgacemBennequin.HasGrowth p W) :
    GrowthP p W := by
  obtain ⟨c, hc, hW⟩ := h
  obtain ⟨K, hK, hnorm⟩ := BenBelgacemBennequin.DacorognaRelax.frob_le_norm
  refine ⟨c * (1 + K ^ p), mul_pos hc (by positivity), fun F => ?_⟩
  have hF : 0 ≤ matrixFrobeniusNorm F := by
    unfold matrixFrobeniusNorm
    positivity
  have hpow : matrixFrobeniusNorm F ^ p ≤ K ^ p * ‖F‖ ^ p := by
    calc
      matrixFrobeniusNorm F ^ p ≤ (K * ‖F‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hnorm F) (by linarith)
      _ = K ^ p * ‖F‖ ^ p := Real.mul_rpow (le_of_lt hK) (norm_nonneg _)
  calc
    W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p)) := hW F
    _ ≤ ENNReal.ofReal (c * (1 + K ^ p) * (1 + ‖F‖ ^ p)) :=
      ENNReal.ofReal_le_ofReal (by
        have hn : 0 ≤ matrixFrobeniusNorm F ^ p := by positivity
        have ho : 0 ≤ ‖F‖ ^ p := by positivity
        have hk : 0 ≤ K ^ p := by positivity
        have hbase : 1 + matrixFrobeniusNorm F ^ p ≤
            (1 + K ^ p) * (1 + ‖F‖ ^ p) := by
          calc
            1 + matrixFrobeniusNorm F ^ p ≤ 1 + K ^ p * ‖F‖ ^ p := by linarith
            _ ≤ (1 + K ^ p) * (1 + ‖F‖ ^ p) := by nlinarith [mul_nonneg hk ho]
        calc
          c * (1 + matrixFrobeniusNorm F ^ p) ≤
              c * ((1 + K ^ p) * (1 + ‖F‖ ^ p)) := mul_le_mul_of_nonneg_left hbase hc.le
          _ = c * (1 + K ^ p) * (1 + ‖F‖ ^ p) := by ring)

/-- Operator-norm coercivity implies Frobenius-norm coercivity in finite dimensions. -/
theorem isCoercive_of_coerciveP (hp : 0 < p) (h : IsCoerciveP p W) :
    BenBelgacemBennequin.IsCoercive p W := by
  obtain ⟨c, hc, hW⟩ := h
  obtain ⟨K, hK, hnorm⟩ := BenBelgacemBennequin.DacorognaRelax.frob_le_norm
  refine ⟨c / K ^ p, div_pos hc (by positivity), fun F => ?_⟩
  have hF : 0 ≤ matrixFrobeniusNorm F := by
    unfold matrixFrobeniusNorm
    positivity
  have hpow : matrixFrobeniusNorm F ^ p ≤ K ^ p * ‖F‖ ^ p := by
    calc
      _ ≤ (K * ‖F‖) ^ p := Real.rpow_le_rpow hF (hnorm F) (by linarith)
      _ = K ^ p * ‖F‖ ^ p := Real.mul_rpow (le_of_lt hK) (norm_nonneg _)
  calc
    ENNReal.ofReal (c / K ^ p * matrixFrobeniusNorm F ^ p) ≤
        ENNReal.ofReal (c * ‖F‖ ^ p) := ENNReal.ofReal_le_ofReal (by
          calc
            c / K ^ p * matrixFrobeniusNorm F ^ p ≤
                (c / K ^ p) * (K ^ p * ‖F‖ ^ p) := by gcongr
            _ = c * ‖F‖ ^ p := by field_simp)
    _ ≤ W F := hW F

end Sec2

end Det3D2D
