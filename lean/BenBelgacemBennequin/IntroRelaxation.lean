import BenBelgacemBennequin.IntroPolyconvex

/-!
# Weak continuity of the load term

The first step toward `relaxedTotal_eq` is to separate the linear load from the
weakly lower semicontinuous energy. The definition of weak convergence in
`IntroStatement` tests against all dual `Lᵠ` fields, so the load is one of those
tests whenever it belongs to `Lᵠ`.
-/

open MeasureTheory
open Filter
open Topology
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

/-- Translation by a finite real number is an order isomorphism of the extended reals. -/
def erealSubRealOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun := fun x => x - r
  invFun := fun x => x + r
  left_inv := fun x => EReal.sub_add_cancel
  right_inv := fun x => EReal.add_sub_cancel_right
  map_rel_iff' := by
    intro a b
    change a + ((-r : ℝ) : EReal) ≤ b + ((-r : ℝ) : EReal) ↔ a ≤ b
    exact (EReal.addLECancellable_coe (-r)).add_le_add_iff_right

theorem iInf_ereal_sub_real {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨅ i, f i) - r = ⨅ i, f i - r := by
  calc
    (⨅ i, f i) - r = erealSubRealOrderIso r (⨅ i, f i) := rfl
    _ = ⨅ i, erealSubRealOrderIso r (f i) := (erealSubRealOrderIso r).map_iInf f
    _ = ⨅ i, f i - r := rfl

/-- Coercion of an arbitrary infimum of nonnegative extended reals into `EReal`. -/
theorem iInf_ereal_coe_ennreal {ι : Sort*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) := by
  have h := Monotone.map_iInf_of_continuousAt
    (f := fun x : ℝ≥0∞ => (x : EReal)) (g := f)
    continuous_coe_ennreal_ereal.continuousAt
    (fun a b hab => EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    (by simp : (⊤ : EReal) = ((⊤ : ℝ≥0∞) : EReal))
  simpa [Function.comp_def] using h

/-- The lower limit commutes with the inclusion of nonnegative extended reals into `EReal`. -/
theorem liminf_ereal_coe_ennreal (f : ℕ → ℝ≥0∞) :
    liminf (fun n => (f n : EReal)) atTop = ((liminf f atTop : ℝ≥0∞) : EReal) := by
  have h := Monotone.map_liminf_of_continuousAt
    (F := atTop) (f := fun x : ℝ≥0∞ => (x : EReal))
    (fun a b hab => EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    f
    continuous_coe_ennreal_ereal.continuousAt
  simpa [Function.comp_def] using h.symm

/-- Liminf is unchanged except for subtraction of the limit of a convergent real sequence. -/
theorem liminf_ennreal_sub_tendsto_real (e : ℕ → ℝ≥0∞) (j : ℕ → ℝ) (J : ℝ)
    (hj : Tendsto j atTop (𝓝 J)) :
    liminf (fun n => (e n : EReal) - j n) atTop = ((liminf e atTop : ℝ≥0∞) : EReal) - J := by
  have hc : Tendsto (fun n => (j n : EReal)) atTop (𝓝 (J : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hj
  have hneg : Tendsto (fun n => -(j n : EReal)) atTop (𝓝 (-(J : EReal))) := hc.neg
  have hli := hneg.liminf_eq
  have hsu := hneg.limsup_eq
  have hlow : (liminf (fun n => (e n : EReal)) atTop) + (-(J : EReal)) ≤
      liminf (fun n => (e n : EReal) + -(j n : EReal)) atTop := by
    rw [← hli]
    change (liminf (fun n => (e n : EReal)) atTop) +
      liminf (fun n => -(j n : EReal)) atTop ≤
      liminf ((fun n => (e n : EReal)) + (fun n => -(j n : EReal))) atTop
    exact EReal.le_liminf_add
  have hupp : liminf (fun n => (e n : EReal) + -(j n : EReal)) atTop ≤
      (liminf (fun n => (e n : EReal)) atTop) + (-(J : EReal)) := by
    have hsum : liminf (fun n => -(j n : EReal) + (e n : EReal)) atTop ≤
        (limsup (fun n => -(j n : EReal)) atTop) +
          (liminf (fun n => (e n : EReal)) atTop) := by
      apply EReal.liminf_add_le
      · left
        rw [hsu]
        simpa using EReal.coe_ne_bot (-J)
      · left
        rw [hsu]
        simpa using EReal.coe_ne_top (-J)
    simpa [add_comm, hsu, Pi.add_apply] using hsum
  have hlim : liminf (fun n => (e n : EReal) + -(j n : EReal)) atTop =
      (liminf (fun n => (e n : EReal)) atTop) + (-(J : EReal)) :=
    le_antisymm hupp hlow
  calc
    liminf (fun n => (e n : EReal) - j n) atTop =
        liminf (fun n => (e n : EReal) + -(j n : EReal)) atTop := by
          congr 1
    _ = (liminf (fun n => (e n : EReal)) atTop) + (-(J : EReal)) := hlim
    _ = ((liminf e atTop : ℝ≥0∞) : EReal) - J := by
      rw [liminf_ereal_coe_ennreal]
      rfl

theorem loadTerm_tendsto_of_weakW1pTendsto
    {m N : ℕ} {p q : ℝ≥0∞} {Ω : Set (Sp N)}
    (f : Sp N → (Tgt m →L[ℝ] ℝ))
    (u : ℕ → W1p N m p Ω) (v : W1p N m p Ω)
    (hweak : WeakW1pTendsto p Ω u v)
    (hconj : p⁻¹ + q⁻¹ = 1)
    (hf : MemLp f q (volume.restrict Ω)) :
    Tendsto (fun n => loadTerm f (u n)) atTop (𝓝 (loadTerm f v)) := by
  exact hweak.1 q f hconj hf

theorem weakW1pTendsto_const {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (v : W1p N m p Ω) :
    WeakW1pTendsto p Ω (fun _ : ℕ => v) v := by
  constructor
  · intro q ℓ hconj hℓ
    exact tendsto_const_nhds
  · intro q ℓ hconj hℓ
    exact tendsto_const_nhds

/-- The relaxed total energy is the relaxed energy minus the weakly continuous load. -/
theorem relaxedTotal_eq_proof : relaxedTotal_eq := by
  intro m N p Ω W f q hΩ hp hconj hf v
  let P := fun u : ℕ → W1p N m (ENNReal.ofReal p) Ω =>
    WeakW1pTendsto (ENNReal.ofReal p) Ω u v
  have hsequence (u : ℕ → W1p N m (ENNReal.ofReal p) Ω) (hu : P u) :
      liminf (fun n => totalEnergy W f (u n)) atTop =
        ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal) - loadTerm f v := by
    have hload := loadTerm_tendsto_of_weakW1pTendsto f u v hu hconj hf
    simpa [totalEnergy] using liminf_ennreal_sub_tendsto_real
      (fun n => energy W (u n)) (fun n => loadTerm f (u n)) (loadTerm f v) hload
  have hinner (u : ℕ → W1p N m (ENNReal.ofReal p) Ω) :
      (⨅ hu : P u, liminf (fun n => totalEnergy W f (u n)) atTop) =
        (⨅ hu : P u, ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal)) -
          loadTerm f v := by
    calc
      (⨅ hu : P u, liminf (fun n => totalEnergy W f (u n)) atTop) =
          ⨅ hu : P u, (((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal) -
            loadTerm f v) := by
              apply iInf_congr
              intro hu
              exact hsequence u hu
      _ = _ := (iInf_ereal_sub_real
        (fun _ : P u => ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal))
        (loadTerm f v)).symm
  unfold relaxedTotalEnergy relaxedEnergy
  change (⨅ u, ⨅ hu : P u, liminf (fun n => totalEnergy W f (u n)) atTop) =
    ((⨅ u, ⨅ hu : P u, liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal) -
      loadTerm f v
  calc
    (⨅ u, ⨅ hu : P u, liminf (fun n => totalEnergy W f (u n)) atTop) =
        ⨅ u, ((⨅ hu : P u, ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal)) -
          loadTerm f v) := by
            apply iInf_congr
            intro u
            exact hinner u
    _ = ((⨅ u, ⨅ hu : P u,
          ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal)) -
          loadTerm f v) := (iInf_ereal_sub_real
            (fun u => ⨅ hu : P u,
              ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal))
            (loadTerm f v)).symm
    _ = ((⨅ u, ⨅ hu : P u, liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal) -
          loadTerm f v := by
            congr 1
            have houter := iInf_ereal_coe_ennreal
              (fun u : ℕ → W1p N m (ENNReal.ofReal p) Ω =>
                ⨅ hu : P u, liminf (fun n => energy W (u n)) atTop)
            calc
              (⨅ u, ⨅ hu : P u,
                  ((liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal)) =
                  ⨅ u, (((⨅ hu : P u,
                    liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
                      apply iInf_congr
                      intro u
                      exact (iInf_ereal_coe_ennreal
                        (fun _ : P u => liminf (fun n => energy W (u n)) atTop)).symm
              _ = ((⨅ u, ⨅ hu : P u,
                    liminf (fun n => energy W (u n)) atTop : ℝ≥0∞) : EReal) := houter.symm

/-- The infimum of the relaxed total functional equals the infimum of the original one.

This is the first of the three relaxation properties and follows directly from the
definition: constant sequences give one inequality, while the original infimum is
a lower bound for every liminf in the relaxation. -/
theorem relaxedTotalEnergy_inf_eq_totalEnergy_inf
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (W : Mat m N → ℝ≥0∞) (f : Sp N → (Tgt m →L[ℝ] ℝ)) :
    (⨅ u : W1p N m p Ω, totalEnergy W f u) =
      ⨅ v : W1p N m p Ω, relaxedTotalEnergy W p Ω f v := by
  apply le_antisymm
  · apply le_iInf
    intro v
    unfold relaxedTotalEnergy
    apply le_iInf
    intro u
    apply le_iInf
    intro hu
    apply le_liminf_of_le
      (hf := Filter.IsCoboundedUnder.of_frequently_le
        (a := (⊤ : EReal)) (Filter.Frequently.of_forall (fun n => le_top)))
    · filter_upwards [] with n
      exact iInf_le (fun w : W1p N m p Ω => totalEnergy W f w) (u n)
  · apply le_iInf
    intro u
    calc
      (⨅ v : W1p N m p Ω, relaxedTotalEnergy W p Ω f v) ≤
          relaxedTotalEnergy W p Ω f u := iInf_le _ u
      _ ≤ totalEnergy W f u := by
          unfold relaxedTotalEnergy
          exact iInf_le_of_le (fun _ : ℕ => u)
            (iInf_le_of_le (weakW1pTendsto_const u) (by simp))

/-- A weak limit of a minimizing sequence minimizes the relaxed total energy.

This is the second assertion in `relaxationProperties`; the equality of infima
above and the defining recovery infimum give the result without a compactness
argument. -/
theorem relaxedTotalEnergy_minimizing_of_weak_minimizing
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (W : Mat m N → ℝ≥0∞) (f : Sp N → (Tgt m →L[ℝ] ℝ))
    (u : ℕ → W1p N m p Ω) (v : W1p N m p Ω)
    (hE : Tendsto (fun n => totalEnergy W f (u n)) atTop
      (𝓝 (⨅ w : W1p N m p Ω, totalEnergy W f w)))
    (hweak : WeakW1pTendsto p Ω u v) :
    relaxedTotalEnergy W p Ω f v =
      ⨅ w : W1p N m p Ω, relaxedTotalEnergy W p Ω f w := by
  let I : EReal := ⨅ w : W1p N m p Ω, totalEnergy W f w
  have hliminf : liminf (fun n => totalEnergy W f (u n)) atTop = I := by
    exact hE.liminf_eq
  have hupper : relaxedTotalEnergy W p Ω f v ≤ I := by
    unfold relaxedTotalEnergy
    calc
      (⨅ u', ⨅ _ : WeakW1pTendsto p Ω u' v,
          liminf (fun n => totalEnergy W f (u' n)) atTop) ≤
          ⨅ _ : WeakW1pTendsto p Ω u v,
            liminf (fun n => totalEnergy W f (u n)) atTop := iInf_le _ u
      _ ≤ liminf (fun n => totalEnergy W f (u n)) atTop :=
        iInf_le (fun h : WeakW1pTendsto p Ω u v =>
          liminf (fun n => totalEnergy W f (u n)) atTop) hweak
      _ = I := hliminf
  have hmin : (⨅ w : W1p N m p Ω, relaxedTotalEnergy W p Ω f w) = I := by
    change (⨅ w : W1p N m p Ω, relaxedTotalEnergy W p Ω f w) =
      (⨅ w : W1p N m p Ω, totalEnergy W f w)
    exact (relaxedTotalEnergy_inf_eq_totalEnergy_inf W f).symm
  apply le_antisymm (hupper.trans_eq hmin.symm)
  exact iInf_le (fun w : W1p N m p Ω => relaxedTotalEnergy W p Ω f w) v

/-- The diagonal recovery statement needed for the third relaxation property.

It asks that a minimizer of the sequential weak relaxation admit one recovery
sequence whose energies converge to the original infimum. This is the diagonal
selection step, stated explicitly so it is not silently treated as an axiom. -/
def RelaxedTotalRecoveryPrinciple : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞)
    (f : Sp N → (Tgt m →L[ℝ] ℝ)) (q : ℝ≥0∞),
    GoodDomain Ω → 1 < p → Measurable W →
    (∃ C : ℝ, 0 < C ∧ ∀ F, ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) ≤ W F) →
    (ENNReal.ofReal p)⁻¹ + q⁻¹ = 1 → MemLp f q (volume.restrict Ω) →
    ∀ v : W1p N m (ENNReal.ofReal p) Ω,
      relaxedTotalEnergy W (ENNReal.ofReal p) Ω f v =
        (⨅ w : W1p N m (ENNReal.ofReal p) Ω, relaxedTotalEnergy W (ENNReal.ofReal p) Ω f w) →
      ∃ u : ℕ → W1p N m (ENNReal.ofReal p) Ω,
        WeakW1pTendsto (ENNReal.ofReal p) Ω u v ∧
        Tendsto (fun n => totalEnergy W f (u n)) atTop
          (𝓝 (⨅ w : W1p N m (ENNReal.ofReal p) Ω, totalEnergy W f w))

/-- The first two relaxation properties hold unconditionally; the third follows
from the explicitly named diagonal recovery principle. -/
theorem relaxationProperties_of_recovery_principle
    (hrec : RelaxedTotalRecoveryPrinciple) : relaxationProperties := by
  intro m N p Ω W f q hΩ hp hW hcoerc hconj hf
  refine ⟨?_, ?_, ?_⟩
  · exact relaxedTotalEnergy_inf_eq_totalEnergy_inf W f
  · intro u v hE hweak
    exact relaxedTotalEnergy_minimizing_of_weak_minimizing W f u v hE hweak
  · exact hrec m N p Ω W f q hΩ hp hW hcoerc hconj hf

end

end BenBelgacemBennequin
