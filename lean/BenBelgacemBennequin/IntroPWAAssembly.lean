import BenBelgacemBennequin.IntroVitaliLip
import BenBelgacemBennequin.IntroPWARecovery
import Homogenization.Product

/-! Finite gluing of cell competitors over a piecewise-affine Sobolev map. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Homogenization

namespace BenBelgacemBennequin

noncomputable section

variable {m N : ℕ}

/-- On a finite affine partition, Vitali cell correctors can be glued into one Sobolev
competitor whose energy is within `|Ω| ε` of the quasiconvex-envelope energy. This is the
finite-patch part of Dacorogna's recovery construction; the vanishing-amplitude diagonal is
separate. -/
theorem exists_pwaffine_energy_competitor
    {r : ℝ} {Ω : Set (Sp N)} {W : Mat m N → ℝ≥0∞}
    (hr : 1 < r) (hΩ : GoodDomain Ω)
    (hQfinite : ∀ F, QW W F ≠ ⊤) (hformula : QW W = ZW W)
    (u : W1p N m (ENNReal.ofReal r) Ω)
    (hu : u ∈ AffSet (ENNReal.ofReal r) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → W1p N m (ENNReal.ofReal r) Ω,
    ∃ g : ℕ → Sp N → Tgt m,
      (∀ k, (w k).toFun = u.toFun + g k) ∧
      (∀ k, (w k).grad = u.grad + fderiv ℝ (g k)) ∧
      (∀ k, ∃ K : ℝ≥0, LipschitzWith K (g k)) ∧
      (∃ K : ℝ≥0, ∀ k, LipschitzWith K (g k)) ∧
      (∀ k x, x ∉ Ω → g k x = 0) ∧
      (∃ b : ℕ → ℝ, Tendsto (fun k : ℕ => ENNReal.ofReal (b k)) atTop (𝓝 0) ∧
        ∀ k x, ‖g k x‖ ≤ b k) ∧
      (∀ k, energy W (w k) ≤ energy (QW W) u + volume Ω * ENNReal.ofReal ε) ∧
      (∀ k, energy (QW W) u ≤ energy W (w k)) ∧
      (∀ k, w k ∈ AffSet (ENNReal.ofReal r) Ω) := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨⟨⟨K₀, hK₀⟩, n, U, ξ, hUo, hUΩ, hUd, hUf, hUc, huU⟩, hgrad⟩ := hu
  let δ : ℝ := ε / ((volume Ω).toReal + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcell : ∀ i : Fin n, ∃ φ ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)),
      ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ φ y) ≤
        Homogenization.Zaff W (ξ i) + ENNReal.ofReal δ := by
    intro i
    have hZeq : Homogenization.Zaff W (ξ i) = QW W (ξ i) := by
      calc
        Homogenization.Zaff W (ξ i) = ZW W (ξ i) := congrFun (Zaff_eq_ZW W) (ξ i)
        _ = QW W (ξ i) := by rw [hformula]
    have hZfinite : Homogenization.Zaff W (ξ i) ≠ ⊤ := by
      rw [hZeq]
      exact hQfinite _
    have hlt : Homogenization.Zaff W (ξ i) <
        Homogenization.Zaff W (ξ i) + ENNReal.ofReal δ :=
      ENNReal.lt_add_right hZfinite (ENNReal.ofReal_pos.mpr hδ).ne'
    have hdef : Homogenization.Zaff W (ξ i) =
        ⨅ φ ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)),
          ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ φ y) := rfl
    rw [hdef] at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨φ, hφlt⟩ := hlt
    rw [iInf_lt_iff] at hφlt
    obtain ⟨hφ, hE⟩ := hφlt
    exact ⟨φ, hφ, hE.le⟩
  choose φ hφ hφE using hcell
  have hφzero (i : Fin n) : φ i ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) :=
    ⟨(hφ i).1, (hφ i).2.1⟩
  choose Kφ hKφ using fun i => (hφ i).1
  have hMexists : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖φ i y‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (hKφ i).continuous.bounded_above_of_compact_support
      (HasCompactSupport.intro (isBounded_cube 1 (0 : Sp N)).isCompact_closure
        fun y hy => (hφ i).2.1 y (fun hcube : y ∈ cube 1 (0 : Sp N) =>
          hy (subset_closure hcube)))
    refine ⟨M, ?_, hM⟩
    exact (norm_nonneg (φ i 0)).trans (hM 0)
  choose M hM₀ hM using hMexists
  have hpatch : ∀ i : Fin n, ∀ k : ℕ,
      ∃ ψ ∈ (Aff0 (U i) : Set (Sp N → Tgt m)), LipschitzWith (Kφ i) ψ ∧
        (∀ x, ‖ψ x‖ ≤ 2 * (1 / ((k : ℝ) + 1)) * M i) ∧
        ∫⁻ x in U i, W (ξ i + fderiv ℝ ψ x) =
          volume (U i) * ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y) := by
    intro i k
    exact exists_vitali_competitor_uniform_lip W (hUo i) (hφ i)
      (hKφ i) (hM i) (by positivity) (ξ i)
  choose ψ hψ hψLip hψbound hψE using hpatch
  let G : ℕ → Sp N → Tgt m := fun k => ∑ i, ψ i k
  have hGLip : ∀ k, LipschitzWith (∑ i, Kφ i) (G k) := by
    intro k
    exact lipschitzWith_sum Finset.univ fun i => hψLip i k
  have hGzero : ∀ k x, x ∉ Ω → G k x = 0 := by
    intro k x hx
    apply sum_eq_zero_off_patches (fun i => ψ i k) (fun i => (hψ i k).2.1)
    intro hxU
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxU
    exact hx (hUΩ i hi)
  have hGbound : ∀ k x, ‖G k x‖ ≤
      ∑ i, 2 * (1 / ((k : ℝ) + 1)) * M i := by
    intro k x
    dsimp [G]
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hψbound i k x)
  let w : ℕ → W1p N m p Ω := fun k => u.addLip hΩ.1 hΩ.2.1 (G k) (hGLip k)
  have hgradPiece : ∀ k i, ∀ᵐ x ∂(volume.restrict (U i)),
      (w k).grad x = ξ i + fderiv ℝ (ψ i k) x ∧ u.grad x = ξ i := by
    intro k i
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hUΩ i) hgrad,
      ae_restrict_mem (hUo i).measurableSet] with x hxgrad hxU
    have hbase : u.grad x = ξ i := by rw [hxgrad, (huU i x hxU).fderiv]
    have hloc : G k =ᶠ[𝓝 x] ψ i k := by
      filter_upwards [(hUo i).mem_nhds hxU] with y hy
      exact sum_eq_corrector_on_patch hUd (fun j => ψ j k)
        (fun j z hz => (hψ j k).2.1 z hz) hy
    have hderiv : fderiv ℝ (G k) x = fderiv ℝ (ψ i k) x := hloc.fderiv_eq
    refine ⟨?_, hbase⟩
    change u.grad x + fderiv ℝ (G k) x = _
    rw [hbase, hderiv]
  have henergyEq (k : ℕ) : energy W (w k) =
      ∑ i, volume (U i) * ∫⁻ y in cube 1 0,
        W (ξ i + fderiv ℝ (φ i) y) := by
    unfold energy
    rw [lintegral_eq_sum_pieces hUo hUΩ hUd hUc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hψE i k]
    exact lintegral_congr_ae ((hgradPiece k i).mono fun x hx => congrArg W hx.1)
  have hvolPieces : ∑ i, volume (U i) ≤ volume Ω := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hUd hij)
      (fun i _ => (hUo i).measurableSet)]
    exact measure_mono (iUnion₂_subset fun i _ => hUΩ i)
  have htarget : energy (QW W) u = ∑ i, volume (U i) * QW W (ξ i) := by
    unfold energy
    rw [lintegral_eq_sum_pieces hUo hUΩ hUd hUc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hae : (fun x => QW W (u.grad x)) =ᵐ[volume.restrict (U i)]
        (fun _ => QW W (ξ i)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hUΩ i) hgrad,
        ae_restrict_mem (hUo i).measurableSet] with x hx hxU
      rw [hx, (huU i x hxU).fderiv]
    rw [lintegral_congr_ae hae, setLIntegral_const, mul_comm]
  have htarget' : (∑ i, volume (U i) * QW W (ξ i)) = energy (QW W) u := htarget.symm
  have hcover : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ i, U i := by
    rw [ae_restrict_iff' hΩ.1.measurableSet]
    refine ae_iff.2 (measure_mono_null
      (fun x (hx : ¬ (x ∈ Ω → x ∈ ⋃ i, U i)) => ?_) hUc)
    have hxΩ : x ∈ Ω := by
      by_contra hnot
      exact hx (fun hΩx => (hnot hΩx).elim)
    exact ⟨hxΩ, fun hnot => hx (fun _ => hnot)⟩
  let b : ℕ → ℝ := fun k => 2 * (1 / ((k : ℝ) + 1)) * (∑ i, M i)
  have hb : Tendsto (fun k : ℕ => ENNReal.ofReal (b k)) atTop (𝓝 0) := by
    have hrecip : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbR : Tendsto (fun k : ℕ => b k) atTop (𝓝 0) := by
      convert (hrecip.const_mul (2 * ∑ i, M i)) using 1
      · ext k
        dsimp [b]
        ring
      · simp
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hbR
  have hGbound' : ∀ k x, ‖G k x‖ ≤ b k := by
    intro k x
    calc
      ‖G k x‖ ≤ ∑ i, 2 * (1 / ((k : ℝ) + 1)) * M i := hGbound k x
      _ = b k := by
        dsimp [b]
        rw [← Finset.mul_sum]
  have hsum : ∑ i, volume (U i) *
      ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y) ≤
      (∑ i, volume (U i) * QW W (ξ i)) +
        (∑ i, volume (U i)) * ENNReal.ofReal δ := by
    calc
      ∑ i, volume (U i) * ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y)
          ≤ ∑ i, volume (U i) * (Homogenization.Zaff W (ξ i) + ENNReal.ofReal δ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hφE i)
      _ = (∑ i, volume (U i) * QW W (ξ i)) +
            (∑ i, volume (U i)) * ENNReal.ofReal δ := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hZ : Homogenization.Zaff W (ξ i) = QW W (ξ i) := by
            calc
              Homogenization.Zaff W (ξ i) = ZW W (ξ i) := congrFun (Zaff_eq_ZW W) (ξ i)
              _ = QW W (ξ i) := by rw [hformula]
          rw [hZ, mul_add, mul_comm (volume (U i))]
  have hcellLower (i : Fin n) : QW W (ξ i) ≤
      ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y) := by
    have hZeq : Homogenization.Zaff W (ξ i) = QW W (ξ i) := by
      calc
        Homogenization.Zaff W (ξ i) = ZW W (ξ i) := congrFun (Zaff_eq_ZW W) (ξ i)
        _ = QW W (ξ i) := by rw [hformula]
    rw [← hZeq]
    change (⨅ ψ ∈ (Aff0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)),
      ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ ψ y)) ≤ _
    exact iInf_le_of_le (φ i) (iInf_le_of_le (hφ i) le_rfl)
  have hsumLower : (∑ i, volume (U i) * QW W (ξ i)) ≤
      ∑ i, volume (U i) *
        ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y) :=
    Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hcellLower i)
  have hδle : ENNReal.ofReal δ ≤ ENNReal.ofReal ε := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < (volume Ω).toReal + 1)).2
    have hvol : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
    nlinarith [hvol, hε]
  refine ⟨w, G, ?_, ?_, ?_, ?_, hGzero, ⟨b, hb, hGbound'⟩, ?_, ?_, ?_⟩
  · intro k
    rfl
  · intro k
    rfl
  · intro k
    exact ⟨∑ i, Kφ i, hGLip k⟩
  · exact ⟨∑ i, Kφ i, hGLip⟩
  · intro k
    rw [henergyEq k]
    calc
      ∑ i, volume (U i) * ∫⁻ y in cube 1 0, W (ξ i + fderiv ℝ (φ i) y)
          ≤ (∑ i, volume (U i) * QW W (ξ i)) +
              (∑ i, volume (U i)) * ENNReal.ofReal δ := hsum
      _ ≤ (∑ i, volume (U i) * QW W (ξ i)) + volume Ω * ENNReal.ofReal δ := by
        exact add_le_add le_rfl (mul_le_mul' hvolPieces le_rfl)
      _ ≤ (∑ i, volume (U i) * QW W (ξ i)) + volume Ω * ENNReal.ofReal ε := by
        exact add_le_add le_rfl (mul_le_mul' le_rfl hδle)
      _ = energy (QW W) u + volume Ω * ENNReal.ofReal ε := by rw [htarget']
  · intro k
    rw [henergyEq k, htarget]
    exact hsumLower
  · intro k
    refine ⟨?_, ?_⟩
    · have hpwaff : IsPWAffine Ω ((w k).toFun) := by
        rw [show (w k).toFun = u.toFun + G k by rfl]
        exact IsPWAffine.add_sum_Aff0 hK₀ hUo hUΩ hUd hUf hUc huU
          (fun i => hψ i k)
      exact hpwaff
    · have hGdiff : ∀ᵐ x ∂(volume : Measure (Sp N)),
        DifferentiableAt ℝ (G k) x := (hGLip k).ae_differentiableAt
      filter_upwards [hgrad, hcover, ae_restrict_of_ae hGdiff] with x huGrad hxU hGx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxU
      have huD : HasFDerivAt u.toFun (ξ i) x := huU i x hxi
      have hwGrad (x : Sp N) : (w k).grad x = u.grad x + fderiv ℝ (G k) x := by
        rfl
      rw [show (w k).toFun = u.toFun + G k by rfl]
      calc
        (w k).grad x = u.grad x + fderiv ℝ (G k) x := hwGrad x
        _ = fderiv ℝ u.toFun x + fderiv ℝ (G k) x := by rw [huGrad]
        _ = fderiv ℝ (u.toFun + G k) x := (fderiv_add huD.differentiableAt hGx).symm

/-- A globally Lipschitz vector-valued correction that vanishes off an open set has zero
derivative almost everywhere on the complement, including irregular boundary points. -/
theorem ae_fderiv_eq_zero_of_lipschitz_zero_outside
    {m N : ℕ} {Ω : Set (Sp N)} {g : Sp N → Tgt m} {K : ℝ≥0}
    (hΩ : IsOpen Ω) (hLip : LipschitzWith K g)
    (hzero : ∀ x, x ∉ Ω → g x = 0) :
    ∀ᵐ x ∂(volume : Measure (Sp N)), x ∉ Ω → fderiv ℝ g x = 0 := by
  classical
  have hcoord (j : Fin m) : ∀ᵐ x ∂(volume : Measure (Sp N)), x ∉ Ω →
      fderiv ℝ (fun y => g y j) x = 0 := by
    have hLipj : LipschitzWith K (fun y => g y j) :=
      LipschitzWith.of_dist_le_mul fun x y =>
        (dist_le_pi_dist (g x) (g y) j).trans (hLip.dist_le_mul x y)
    have hzeroj : ∀ x ∈ Ωᶜ, g x j = 0 := fun x hx => congrFun (hzero x hx) j
    exact (ae_restrict_iff' hΩ.measurableSet.compl).1
      ((Homogenization.ae_fderiv_eq_zero_of_eq_zero_on hLipj
        hΩ.measurableSet.compl hzeroj).mono fun x hx => hx.2)
  have hall : ∀ᵐ x ∂(volume : Measure (Sp N)),
      ∀ j : Fin m, x ∉ Ω → fderiv ℝ (fun y => g y j) x = 0 := by
    exact MeasureTheory.ae_all_iff.mpr hcoord
  filter_upwards [hall, hLip.ae_differentiableAt] with x hx hdiff
  intro hxΩ
  ext v j
  have hj := hx j hxΩ
  rw [fderiv_apply hdiff j] at hj
  have hval := congrArg (fun L : Sp N →L[ℝ] ℝ => L v) hj
  simpa using hval

end

end BenBelgacemBennequin
