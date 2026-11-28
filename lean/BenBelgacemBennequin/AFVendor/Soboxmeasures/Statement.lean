import Mathlib
import Homogenization.Basic
import Homogenization.DensityHaff
import Homogenization.Examples.ProperDomainBB
import BenBelgacemBennequin.AFVendor.Soboxmeasures.Common.Basic

namespace BenBelgacemBennequin

set_option autoImplicit true
open Homogenization

/-! Minimal vendored declarations copied from the Relaxation-rank, Dacorogna-relaxation, and Soboxmeasures-lean projects. This file retains declarations in the transitive constant closure of `RelaxationRank.lsc_Zaff_weak`; matching definitions are reused from Homogenization where available. -/




















































open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Soboxmeasures

variable {N m l : ℕ}


abbrev Rl (l : ℕ) := EuclideanSpace ℝ (Fin l)


def SupportedIn (ν : VectorMeasure (Sp N) (Rl l)) (Ω : Set (Sp N)) : Prop :=
  ∀ s, MeasurableSet s → ν (s \ Ω) = 0


def HasDensity (ν : VectorMeasure (Sp N) (Rl l)) (g : Sp N → Rl l) : Prop :=
  Integrable g ∧ ∀ s, MeasurableSet s → ν s = ∫ x in s, g x



noncomputable def Ieps {p : ℝ≥0∞} {Ω : Set (Sp N)} (f : Sp N → Mat m N → Rl l → ℝ≥0∞)
    (u : W1p N m p Ω) (ν : VectorMeasure (Sp N) (Rl l)) (O : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ (g : Sp N → Rl l) (_ : HasDensity ν g), ∫⁻ x in O, f x (u.grad x) (g x)




noncomputable def meps (p : ℝ≥0∞) (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (F : Sp N → Mat m N)
    (a : Rl l) (O : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ φg ∈ (W1p0 p O : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
    ⨅ (g : Sp N → Rl l) (_ : IntegrableOn g O) (_ : ∫ x in O, g x = a),
      ∫⁻ x in O, f x (F x + φg.2 x) (g x)



def IsTestFn (O : Set (Sp N)) (φ : Sp N → Rl l) : Prop :=
  Continuous φ ∧ ∀ x ∉ O, φ x = 0



def WeakStarTendsto (O : Set (Sp N)) (Λ : ℝ → VectorMeasure (Sp N) (Rl l))
    (ν : VectorMeasure (Sp N) (Rl l)) : Prop :=
  ∀ φ : Sp N → Rl l, IsTestFn O φ →
    Tendsto (fun ε => (Λ ε).integral φ (innerSL ℝ)) (𝓝[>] 0)
      (𝓝 (ν.integral φ (innerSL ℝ)))


def LpTendsto {p : ℝ≥0∞} {Ω : Set (Sp N)} (U : ℝ → W1p N m p Ω) (u : W1p N m p Ω) : Prop :=
  Tendsto (fun ε => eLpNorm ((U ε).toFun - u.toFun) p (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0)



def AdmissibleFamily {p : ℝ≥0∞} {Ω : Set (Sp N)} (O : Set (Sp N)) (u : W1p N m p Ω)
    (ν : VectorMeasure (Sp N) (Rl l)) (U : ℝ → W1p N m p Ω)
    (Λ : ℝ → VectorMeasure (Sp N) (Rl l)) : Prop :=
  (∀ ε > 0, SupportedIn (Λ ε) Ω) ∧ LpTendsto U u ∧ WeakStarTendsto O Λ ν


noncomputable def Iminus {p : ℝ≥0∞} {Ω : Set (Sp N)} (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞)
    (u : W1p N m p Ω) (ν : VectorMeasure (Sp N) (Rl l)) (O : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ (U : ℝ → W1p N m p Ω) (Λ : ℝ → VectorMeasure (Sp N) (Rl l))
    (_ : AdmissibleFamily O u ν U Λ), liminf (fun ε => Ieps (fε ε) (U ε) (Λ ε) O) (𝓝[>] 0)


noncomputable def Iplus {p : ℝ≥0∞} {Ω : Set (Sp N)} (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞)
    (u : W1p N m p Ω) (ν : VectorMeasure (Sp N) (Rl l)) (O : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ (U : ℝ → W1p N m p Ω) (Λ : ℝ → VectorMeasure (Sp N) (Rl l))
    (_ : AdmissibleFamily O u ν U Λ), limsup (fun ε => Ieps (fε ε) (U ε) (Λ ε) O) (𝓝[>] 0)



def GrowthC1 (p : ℝ) (Ω : Set (Sp N)) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) : Prop :=
  (∀ ε > 0, Measurable fun z : Ω × Mat m N × Rl l => fε ε z.1 z.2.1 z.2.2) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε > 0, ∀ x ∈ Ω, ∀ (ξ : Mat m N) (v : Rl l),
    ENNReal.ofReal (c * (‖ξ‖ ^ p + ‖v‖)) ≤ fε ε x ξ v ∧
    fε ε x ξ v ≤ ENNReal.ofReal (C * (1 + ‖ξ‖ ^ p + ‖v‖))



noncomputable def ratioReg (p : ℝ≥0∞) (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (x : Sp N)
    (ξ : Mat m N) (v : Rl l) (ρ : ℝ) : ℝ≥0∞ :=
  meps p f (fun _ => ξ) ((volume (cube ρ x)).toReal • v) (cube ρ x) / volume (cube ρ x)



noncomputable def ratioSing (p : ℝ≥0∞) (f : Sp N → Mat m N → Rl l → ℝ≥0∞) (σ : Measure (Sp N))
    (x : Sp N) (w : Rl l) (ρ : ℝ) : ℝ≥0∞ :=
  meps p f (fun _ => 0) ((σ (cube ρ x)).toReal • w) (cube ρ x) / σ (cube ρ x)


def Hreg (p : ℝ) (Ω : Set (Sp N)) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) : Prop :=
  ∀ O : Set (Sp N), IsOpen O → O.Nonempty → O ⊆ Ω →
  ∀ u : W1p N m (ENNReal.ofReal p) Ω, ∀ v : Sp N → Rl l, IntegrableOn v Ω →
  ∀ᵐ x ∂(volume.restrict O),
    limsup (fun ρ => limsup (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x (u.grad x) (v x) ρ)
      (𝓝[>] 0)) (𝓝[>] 0) ≤
    limsup (fun ρ => liminf (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x (u.grad x) (v x) ρ)
      (𝓝[>] 0)) (𝓝[>] 0)













noncomputable def f0 (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (x : Sp N) (ξ : Mat m N)
    (v : Rl l) : ℝ≥0∞ :=
  limsup (fun ρ => limsup (fun ε => ratioReg (ENNReal.ofReal p) (fε ε) x ξ v ρ) (𝓝[>] 0))
    (𝓝[>] 0)


noncomputable def f0s (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (σ : Measure (Sp N))
    (x : Sp N) (w : Rl l) : ℝ≥0∞ :=
  limsup (fun ρ => limsup (fun ε => ratioSing (ENNReal.ofReal p) (fε ε) σ x w ρ) (𝓝[>] 0))
    (𝓝[>] 0)




def LebesgueDecomp (Ω : Set (Sp N)) (ν : VectorMeasure (Sp N) (Rl l)) (g : Sp N → Rl l)
    (νs : VectorMeasure (Sp N) (Rl l)) (w : Sp N → Rl l) : Prop :=
  Integrable g ∧ SupportedIn νs Ω ∧ νs.variation ⟂ₘ volume ∧
  (∀ s, MeasurableSet s → ν s = (∫ x in s, g x) + νs s) ∧
  Integrable w νs.variation ∧ (∀ s, MeasurableSet s → νs s = ∫ x in s, w x ∂νs.variation) ∧
  ∀ᵐ x ∂νs.variation, ‖w x‖ = 1


noncomputable def I0 (p : ℝ) (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞)
    (F : Sp N → Mat m N) (g : Sp N → Rl l) (νs : VectorMeasure (Sp N) (Rl l)) (w : Sp N → Rl l)
    (O : Set (Sp N)) : ℝ≥0∞ :=
  (∫⁻ x in O, f0 p fε x (F x) (g x)) + ∫⁻ x in O, f0s p fε νs.variation x (w x) ∂νs.variation

























theorem Iminus_le_Iplus {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (fε : ℝ → Sp N → Mat m N → Rl l → ℝ≥0∞) (u : W1p N m p Ω) (ν : VectorMeasure (Sp N) (Rl l))
    (O : Set (Sp N)) : Iminus fε u ν O ≤ Iplus fε u ν O := by
  unfold Iminus Iplus
  gcongr with U Λ _
  exact liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

end Soboxmeasures


end BenBelgacemBennequin
