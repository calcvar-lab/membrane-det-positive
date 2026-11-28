import Det3D2D.Section2.Cited
import Det3D2D.Weak.Bounded
import BenBelgacemBennequin.IntroAcerbiFusco

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Det3D2D

namespace Bridge

open Homogenization

lemma holderExponent_eq_ofReal {p : ℝ} {q : ℝ≥0∞} (hp : 1 < p)
    (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q) :
    q = ENNReal.ofReal (p / (p - 1)) := by
  have hqR : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hp
    · field_simp <;> ring
  have hq' : ENNReal.HolderConjugate (ENNReal.ofReal p)
      (ENNReal.ofReal (p / (p - 1))) := hqR.ennrealOfReal
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) q := hq
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p)
      (ENNReal.ofReal (p / (p - 1))) := hq'
  exact ENNReal.HolderTriple.unique_of_ne_zero
    (p := ENNReal.ofReal p) (q := q) (r := 1)
    (ENNReal.ofReal (p / (p - 1))) (by norm_num)

/-- Componentwise weak convergence of the colleague's formulation gives the
scalar component tests used by the Relaxation-rank lower-semicontinuity lemma. -/
theorem relaxationRankWeakConv_of_citedWeak
    {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp 2)}
    (s : ℕ → W1p 2 3 (ENNReal.ofReal p) S) (u : W1p 2 3 (ENNReal.ofReal p) S)
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hweak : Weak.W1pWeakTendsto q s u) :
    BenBelgacemBennequin.RelaxationRank.WeakConv p s u := by
  have hqeq := holderExponent_eq_ofReal hp hq
  subst q
  unfold Weak.W1pWeakTendsto at hweak
  intro ψ hψ
  constructor
  · intro i
    let φ : Sp 2 → Tgt 3 := fun x =>
      (Pi.single (M := fun _ : Fin 3 => ℝ) i (ψ x) : Fin 3 → ℝ)
    have hφ : MemLp φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict S) := by
      change MemLp ((fun r : ℝ => Pi.single (M := fun _ : Fin 3 => ℝ) i r) ∘ ψ)
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict S)
      exact (Isometry.single (E := fun _ : Fin 3 => ℝ) i).lipschitz.comp_memLp
        (by simp) hψ
    have h := hweak.1 φ hφ
    simpa [φ, dotProduct, Pi.single_apply] using h
  · intro i j
    have h := hweak.2 i j ψ hψ
    simpa [Weak.mcoef] using h

/-- A scalar component formulation reconstructs the vector-valued weak tests used in the
colleague's definition. -/
theorem citedWeak_of_relaxationRankWeakConv
    {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp 2)}
    (s : ℕ → W1p 2 3 (ENNReal.ofReal p) S) (u : W1p 2 3 (ENNReal.ofReal p) S)
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hweak : BenBelgacemBennequin.RelaxationRank.WeakConv p s u) :
    Weak.W1pWeakTendsto q s u := by
  have hqeq := holderExponent_eq_ofReal hp hq
  subst q
  change
    (∀ ψ : Sp 2 → ℝ, MemLp ψ (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict S) →
      (∀ i, Tendsto (fun n => ∫ x in S, (s n).toFun x i * ψ x) atTop
        (𝓝 (∫ x in S, u.toFun x i * ψ x))) ∧
      ∀ i j, Tendsto (fun n => ∫ x in S,
        (s n).grad x (Pi.single j 1) i * ψ x) atTop
        (𝓝 (∫ x in S, u.grad x (Pi.single j 1) i * ψ x))) at hweak
  constructor
  · intro φ hφ
    have hcoord : ∀ i : Fin 3,
        MemLp (fun x => φ x i) (ENNReal.ofReal (p / (p - 1))) (volume.restrict S) :=
      fun i => hφ.eval i
    have hseq : ∀ n,
        (∫ x in S, (s n).toFun x ⬝ᵥ φ x) =
          ∑ i : Fin 3, ∫ x in S, (s n).toFun x i * φ x i := by
      intro n
      calc
        _ = ∫ x in S, ∑ i : Fin 3, (s n).toFun x i * φ x i := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [dotProduct]
        _ = _ := integral_finsetSum _ fun i _ =>
          Det3D2D.Weak.integrable_mul_of_holder ((s n).memLp.eval i) (hcoord i)
    have hlim :
        (∫ x in S, u.toFun x ⬝ᵥ φ x) =
          ∑ i : Fin 3, ∫ x in S, u.toFun x i * φ x i := by
      calc
        _ = ∫ x in S, ∑ i : Fin 3, u.toFun x i * φ x i := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [dotProduct]
        _ = _ := integral_finsetSum _ fun i _ =>
          Det3D2D.Weak.integrable_mul_of_holder (u.memLp.eval i) (hcoord i)
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      (hweak (fun x => φ x i) (hcoord i)).1 i
    simpa only [hseq, hlim] using ht
  · intro i j φ hφ
    exact (hweak φ hφ).2 i j

/-- Dimension-free reconstruction of the article's weak convergence tests from the
componentwise formulation used by the lower-semicontinuity library. -/
theorem citedWeak_of_relaxationRankWeakConv_generic
    {N m : ℕ} {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp N)}
    (s : ℕ → W1p N m (ENNReal.ofReal p) S)
    (u : W1p N m (ENNReal.ofReal p) S)
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hweak : BenBelgacemBennequin.RelaxationRank.WeakConv p s u) :
    Weak.W1pWeakTendsto q s u := by
  have hqeq := holderExponent_eq_ofReal hp hq
  subst q
  change
    (∀ ψ : Sp N → ℝ, MemLp ψ (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict S) →
      (∀ i, Tendsto (fun n => ∫ x in S, (s n).toFun x i * ψ x) atTop
        (𝓝 (∫ x in S, u.toFun x i * ψ x))) ∧
      ∀ i j, Tendsto (fun n => ∫ x in S,
        (s n).grad x (Pi.single j 1) i * ψ x) atTop
        (𝓝 (∫ x in S, u.grad x (Pi.single j 1) i * ψ x))) at hweak
  constructor
  · intro φ hφ
    have hcoord : ∀ i : Fin m,
        MemLp (fun x => φ x i) (ENNReal.ofReal (p / (p - 1))) (volume.restrict S) :=
      fun i => hφ.eval i
    have hseq (n : ℕ) :
        (∫ x in S, (s n).toFun x ⬝ᵥ φ x) =
          ∑ i : Fin m, ∫ x in S, (s n).toFun x i * φ x i := by
      calc
        _ = ∫ x in S, ∑ i : Fin m, (s n).toFun x i * φ x i := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [dotProduct]
        _ = _ := integral_finsetSum _ fun i _ =>
          Det3D2D.Weak.integrable_mul_of_holder ((s n).memLp.eval i) (hcoord i)
    have hlim :
        (∫ x in S, u.toFun x ⬝ᵥ φ x) =
          ∑ i : Fin m, ∫ x in S, u.toFun x i * φ x i := by
      calc
        _ = ∫ x in S, ∑ i : Fin m, u.toFun x i * φ x i := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [dotProduct]
        _ = _ := integral_finsetSum _ fun i _ =>
          Det3D2D.Weak.integrable_mul_of_holder (u.memLp.eval i) (hcoord i)
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ =>
      (hweak (fun x => φ x i) (hcoord i)).1 i
    simpa only [hseq, hlim] using ht
  · intro i j φ hφ
    exact (hweak φ hφ).2 i j

/-- Generic conversion from the paper's continuous-dual weak convergence to the
componentwise weak tests needed by the Fonseca--Müller lower bound. -/
theorem relaxationRankWeakConv_of_citedWeak_generic
    {N m : ℕ} {p : ℝ} {Ω : Set (Sp N)}
    (u : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (v : W1p N m (ENNReal.ofReal p) Ω)
    (hweak : BenBelgacemBennequin.WeakW1pTendsto (ENNReal.ofReal p) Ω u v)
    (hp : 1 < p) : BenBelgacemBennequin.RelaxationRank.WeakConv p u v := by
  intro ψ hψ
  constructor
  · intro i
    let P : Tgt m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let ℓ : Sp N → (Tgt m →L[ℝ] ℝ) := fun x => ψ x • P
    have hℓ : MemLp ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
      refine ⟨hψ.aestronglyMeasurable.smul_const P, ?_⟩
      have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖ℓ x‖ ≤ ‖P‖ * ‖ψ x‖ := by
        filter_upwards [] with x
        change ‖ψ x • P‖ ≤ ‖P‖ * ‖ψ x‖
        calc
          ‖ψ x • P‖ ≤ ‖ψ x‖ * ‖P‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = ‖P‖ * ‖ψ x‖ := mul_comm _ _
      have hnorm : eLpNorm ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
          ENNReal.ofReal ‖P‖ * eLpNorm ψ (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict Ω) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := ℓ) (g := ψ) (c := ‖P‖)
          hbound (ENNReal.ofReal (p / (p - 1)))
      exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr hψ.eLpNorm_ne_top))
    have hpqR : Real.HolderConjugate p (p / (p - 1)) :=
      Real.HolderConjugate.conjExponent hp
    have hpq : ENNReal.HolderConjugate (ENNReal.ofReal p)
        (ENNReal.ofReal (p / (p - 1))) := hpqR.ennrealOfReal
    have hconj : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal (p / (p - 1)))⁻¹ = 1 :=
      ENNReal.holderConjugate_iff.mp hpq
    have hconv := hweak.1 (ENNReal.ofReal (p / (p - 1))) ℓ hconj hℓ
    have hseq : (fun n => ∫ x in Ω, ℓ x ((u n).toFun x)) = fun n =>
        ∫ x in Ω, (u n).toFun x i * ψ x := by
      funext n
      apply integral_congr_ae
      filter_upwards [] with x
      simp [ℓ, P, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hlim : ∫ x in Ω, ℓ x (v.toFun x) =
        ∫ x in Ω, v.toFun x i * ψ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [ℓ, P, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    simpa only [hseq, hlim] using hconv
  · intro i j
    let P : Mat m N →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.apply ℝ (Tgt m) (Pi.single j (1 : ℝ)))
    let ℓ : Sp N → (Mat m N →L[ℝ] ℝ) := fun x => ψ x • P
    have hcoord (A : Mat m N) : P A = A (Pi.single j 1) i := by rfl
    have hℓ : MemLp ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := by
      refine ⟨hψ.aestronglyMeasurable.smul_const P, ?_⟩
      have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖ℓ x‖ ≤ ‖P‖ * ‖ψ x‖ := by
        filter_upwards [] with x
        change ‖ψ x • P‖ ≤ ‖P‖ * ‖ψ x‖
        calc
          ‖ψ x • P‖ ≤ ‖ψ x‖ * ‖P‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = ‖P‖ * ‖ψ x‖ := mul_comm _ _
      have hnorm : eLpNorm ℓ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
          ENNReal.ofReal ‖P‖ * eLpNorm ψ (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict Ω) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := ℓ) (g := ψ) (c := ‖P‖)
          hbound (ENNReal.ofReal (p / (p - 1)))
      exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr hψ.eLpNorm_ne_top))
    have hpqR : Real.HolderConjugate p (p / (p - 1)) :=
      Real.HolderConjugate.conjExponent hp
    have hpq : ENNReal.HolderConjugate (ENNReal.ofReal p)
        (ENNReal.ofReal (p / (p - 1))) := hpqR.ennrealOfReal
    have hconj : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal (p / (p - 1)))⁻¹ = 1 :=
      ENNReal.holderConjugate_iff.mp hpq
    have hconv := hweak.2 (ENNReal.ofReal (p / (p - 1))) ℓ hconj hℓ
    have hseq : (fun n => ∫ x in Ω, ℓ x ((u n).grad x)) = fun n =>
        ∫ x in Ω, (u n).grad x (Pi.single j 1) i * ψ x := by
      funext n
      apply integral_congr_ae
      filter_upwards [] with x
      change (ψ x • P) ((u n).grad x) = _
      rw [smul_apply, hcoord]
      simp [smul_eq_mul, mul_comm]
    have hlim : ∫ x in Ω, ℓ x (v.grad x) =
        ∫ x in Ω, v.grad x (Pi.single j 1) i * ψ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (ψ x • P) (v.grad x) = _
      rw [smul_apply, hcoord]
      simp [smul_eq_mul, mul_comm]
    simpa only [hseq, hlim] using hconv

/-- The two weak-convergence interfaces agree in the membrane dimensions. -/
theorem citedWeak_iff_relaxationRankWeakConv
    {p : ℝ} {q : ℝ≥0∞} {S : Set (Sp 2)}
    (s : ℕ → W1p 2 3 (ENNReal.ofReal p) S) (u : W1p 2 3 (ENNReal.ofReal p) S)
    (hp : 1 < p) (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q) :
    Weak.W1pWeakTendsto q s u ↔
      BenBelgacemBennequin.RelaxationRank.WeakConv p s u :=
  ⟨relaxationRankWeakConv_of_citedWeak s u hp hq,
    citedWeak_of_relaxationRankWeakConv s u hp hq⟩

/-- Generic version of the forward weak-convergence bridge, used for the
three-dimensional relaxation argument. -/
theorem relaxationRankWeakConv_of_weakW1pTendsto_generic
    {N m : ℕ} {p : ℝ} {q : ℝ≥0∞} {Ω : Set (Sp N)}
    (s : ℕ → W1p N m (ENNReal.ofReal p) Ω)
    (u : W1p N m (ENNReal.ofReal p) Ω) (hp : 1 < p)
    (hq : ENNReal.HolderConjugate (ENNReal.ofReal p) q)
    (hweak : Weak.W1pWeakTendsto q s u) :
    BenBelgacemBennequin.RelaxationRank.WeakConv p s u := by
  have hqeq := holderExponent_eq_ofReal hp hq
  subst q
  unfold Weak.W1pWeakTendsto at hweak
  intro ψ hψ
  constructor
  · intro i
    let φ : Sp N → Tgt m := fun x =>
      (Pi.single (M := fun _ : Fin m => ℝ) i (ψ x) : Fin m → ℝ)
    have hφ : MemLp φ (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict Ω) := by
      change MemLp ((fun r : ℝ => Pi.single (M := fun _ : Fin m => ℝ) i r) ∘ ψ)
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)
      exact (Isometry.single (E := fun _ : Fin m => ℝ) i).lipschitz.comp_memLp
        (by simp) hψ
    have h := hweak.1 φ hφ
    simpa [φ, dotProduct, Pi.single_apply] using h
  · intro i j
    have h := hweak.2 i j ψ hψ
    simpa [Weak.mcoef] using h

end Bridge

end Det3D2D
