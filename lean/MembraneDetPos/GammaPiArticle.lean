import Det3D2D.Bridge.GammaPi
import Det3D2D.Section3.Theorem32

/-!
# Propositions 13 and 14 of the paper, along the route of the written proofs

* `gpliminf` (Proposition 13): the thin-layer lower bound. As in the paper, the proof does not
  go through Theorem 3: after a subsequence realizing the lower limit and a uniform energy
  bound (Step 1, strong convergence of the averages), Proposition 4 (`Sec3.Ibar_le_of_seq`),
  applied to the tails on which the energy is at most `L + δ`, and Proposition 6
  (`I_mem = Ī`) give the bound; then `δ → 0`.
* `gplimsup` (Proposition 14): the recovery sequence, by the diagonal argument of the paper
  (`Bridge.theorem32_GammaPi_recovery_exact_AvgWeak_continuous`, whose diagonal index is
  `Bridge.recoveryStage N n = max {k ≤ n : N k ≤ n}` with `k ≤ N k`).
* `gammaPiConverges`: the two propositions together give `GammaPiConverges`.
-/

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace MembraneDetPos

open Det3D2D Det3D2D.Sec3 Det3D2D.Bridge

/-- **Proposition 13** (lower bound), proved as in the paper with Propositions 4 and 6. -/
theorem gpliminf {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)]
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (hIbar : ∀ u : W1p 2 3 (ENNReal.ofReal p) S, memEnergy W u = Ibar W u)
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W))
    (ψ : W1p 2 3 (ENNReal.ofReal p) S)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε n)))
    (hAvg : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ) :
    BenBelgacemBennequin.membraneEnergy
        (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ ≤
      liminf (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop := by
  -- `u_n` is the rescaled map, and `E n = J_{ε_n}(u_n) = I_{ε_n}(φ_n)`.
  have hEq : (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) =
      (fun n => energy3 W (ε n)
        (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))) := by
    funext n
    exact thinEnergy_eq_energy3_pullback_continuous hSo (hεpos n) hW (φ n)
  rw [hEq, ← memEnergy_eq_membraneEnergy_QW hQ ψ, hIbar ψ]
  let E : ℕ → ℝ≥0∞ := fun n => energy3 W (ε n)
    (W1p.pullbackThin hSo.measurableSet (hεpos n) (φ n))
  change Ibar W ψ ≤ liminf E atTop
  set L : ℝ≥0∞ := liminf E atTop with hLdef
  -- If `L = ∞`, there is nothing to prove.
  by_cases hLtop : L = ⊤
  · rw [hLtop]; exact le_top
  -- A subsequence realizing the lower limit, with `E ≤ L + 1` and `ε ≤ 1`.
  obtain ⟨s, hsE, hsTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := E)
  have hsEnergy : Tendsto (fun n => E (s n)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, L] using hsE
  let B : ℝ≥0∞ := L + 1
  have hBtop : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.one_ne_top⟩
  have hLB : L < B := ENNReal.lt_add_right hLtop (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsEnergy.eventually (Iio_mem_nhds hLB))
  have hsε : Tendsto (fun n => ε (s n)) atTop (𝓝 0) := hε.comp hsTop
  obtain ⟨Nε, hNε⟩ := eventually_atTop.1
    (hsε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let N : ℕ := max N₀ Nε
  let t : ℕ → ℕ := fun k => s (k + N)
  let ε' : ℕ → ℝ := fun k => ε (t k)
  let φ' : ∀ k, W1p 3 3 (ENNReal.ofReal p)
      (BenBelgacemBennequin.thinDomain S (ε' k)) := fun k => φ (t k)
  have htTop : Tendsto t atTop atTop := hsTop.comp (tendsto_add_atTop_nat N)
  have hε'pos : ∀ k, 0 < ε' k := fun k => hεpos (t k)
  have hε'one : ∀ k, ε' k ≤ 1 := fun k =>
    (hNε (k + N) (by dsimp [N]; omega)).le
  have hε' : Tendsto ε' atTop (𝓝 0) := hε.comp htTop
  have hAvg' : BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε' φ' ψ := by
    constructor
    · intro q' ℓ hconj hℓ
      simpa [ε', φ', Function.comp_def] using (hAvg.1 q' ℓ hconj hℓ).comp htTop
    · intro q' ℓ hconj hℓ
      simpa [ε', φ', Function.comp_def] using (hAvg.2 q' ℓ hconj hℓ).comp htTop
  have hBound : ∀ k, E (t k) ≤ B := fun k =>
    (hN₀ (k + N) (by dsimp [N]; omega)).le
  let û : ℕ → W1p 3 3 (ENNReal.ofReal p) (thin S) := fun k =>
    W1p.pullbackThin hSo.measurableSet (hε'pos k) (φ' k)
  let ψₙ : ℕ → W1p 2 3 (ENNReal.ofReal p) S := fun k =>
    avgW1p (le_of_lt hp) hSo hSb (û k)
  -- Step 1: `π u_n → ψ` in `Lᵖ`.
  have hψ : Tendsto ψₙ atTop (𝓝 ψ) :=
    avgW1p_pullbackThin_strong_of_energy_bound (q := q) hp hSo hSb hSL hcoer
      hε'pos hε'one φ' ψ hAvg' hBtop hBound
  have havg : ∀ k, ∀ᵐ x ∂(volume.restrict S), avg (û k).toFun x = (ψₙ k).toFun x :=
    fun k => (avgW1p_toFun_ae (le_of_lt hp) hSo hSb (û k)).mono fun x hx => hx.symm
  have hsub : Tendsto (fun k => E (t k)) atTop (𝓝 L) :=
    hsEnergy.comp (tendsto_add_atTop_nat N)
  -- Step 2: Proposition 4 on the tails where `E ≤ L + δ`, then `δ → 0`.
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hLδ : L < L + δ := ENNReal.lt_add_right hLtop (by exact_mod_cast hδ.ne')
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hsub.eventually (Iio_mem_nhds hLδ))
  have hδtop : L + (δ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.coe_ne_top⟩
  exact Ibar_le_of_seq hp.le hW hcoer hSo hSb ψ (fun k => ε' (k + M))
    (fun k => hε'pos (k + M)) (hε'.comp (tendsto_add_atTop_nat M))
    (fun k => ψₙ (k + M)) (hψ.comp (tendsto_add_atTop_nat M))
    (fun k => û (k + M)) (fun k => havg (k + M)) hδtop
    (fun k => (hM (k + M) (by omega)).le)

/-- **Proposition 14** (recovery sequences), by the diagonal argument of the paper. -/
theorem gplimsup {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : M33 → ℝ≥0∞} (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (ψ : W1p 2 3 (ENNReal.ofReal p) S) (hfinite : memEnergy W ψ ≠ ∞)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ∀ n, W1p 3 3 (ENNReal.ofReal p)
        (BenBelgacemBennequin.thinDomain S (ε n)),
      BenBelgacemBennequin.AvgWeakTendsto (ENNReal.ofReal p) S ε φ ψ ∧
      limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
        memEnergy W ψ :=
  theorem32_GammaPi_recovery_exact_AvgWeak_continuous hq hp hSo hSb hW hcoer h32 ψ
    hfinite hεpos hε

/-- Propositions 13 and 14 give the `Γ(π)`-convergence (proof of Theorem 1). -/
theorem gammaPiConverges {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞}
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hp : 1 < p) {S : Set (Sp 2)} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSL : HasLipschitzBoundary S) {W : M33 → ℝ≥0∞}
    (hW : Continuous W) (hcoer : Sec3.IsCoercive3 p W)
    (h32 : Theorem32Statement (ENNReal.ofReal p) S W)
    (hIbar : ∀ u : W1p 2 3 (ENNReal.ofReal p) S, memEnergy W u = Ibar W u)
    (hQ : BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W) =
      BenBelgacemBennequin.ZW (BenBelgacemBennequin.W0 W)) :
    BenBelgacemBennequin.GammaPiConverges (ENNReal.ofReal p) S W
      (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) := by
  intro ε hεpos hε
  constructor
  · intro ψ φ hAvg
    exact gpliminf (q := q) hp hSo hSb hSL hW hcoer hIbar hQ ψ hεpos hε φ hAvg
  · intro ψ
    by_cases hfinite : memEnergy W ψ ≠ ∞
    · obtain ⟨φ, hAvg, hlim⟩ := gplimsup hq hp hSo hSb hW hcoer h32 ψ hfinite hεpos hε
      refine ⟨φ, hAvg, ?_⟩
      calc
        limsup (fun n => BenBelgacemBennequin.thinEnergy W (ε n) (φ n)) atTop ≤
            memEnergy W ψ := hlim
        _ = BenBelgacemBennequin.membraneEnergy
            (BenBelgacemBennequin.QW (BenBelgacemBennequin.W0 W)) ψ :=
          memEnergy_eq_membraneEnergy_QW hQ ψ
    · obtain ⟨φ, hAvg⟩ := exists_constant_AvgWeakTendsto (p := p) hp.le hSo hSb ψ hεpos
      refine ⟨φ, hAvg, ?_⟩
      have htop : memEnergy W ψ = ∞ := by
        by_contra hne
        exact hfinite hne
      rw [← memEnergy_eq_membraneEnergy_QW hQ ψ, htop]
      exact le_top

end MembraneDetPos
