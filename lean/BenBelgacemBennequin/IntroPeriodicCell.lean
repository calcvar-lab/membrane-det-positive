import BenBelgacemBennequin.IntroMeanGradient
import Homogenization.DensityHaff
import Homogenization.SobolevCompact
import Homogenization.AffSobolev
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

set_option maxHeartbeats 500000

/-!
# Exact energy on one periodic cell

The cell-copy identity from Homogenization specializes to autonomous integrands without any
growth assumption. This is the local energy calculation needed in a direct Ball–Murat recovery
construction; only the treatment of cell boundaries and the weak averaging step remain.
-/

open MeasureTheory
open Filter Topology
open Set
open Homogenization
open scoped ENNReal NNReal

namespace BenBelgacemBennequin

/-- A uniform bound tending to zero forces convergence to zero in every finite-measure `Lᵖ`
seminorm. This is the strong-function-component estimate for the small-amplitude periodic
correctors. -/
theorem tendsto_eLpNorm_zero_of_ae_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) (f : ℕ → α → E) (b : ℕ → ℝ)
    (hb : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b n) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hone : MemLp (fun _ : α => (1 : ℝ)) p μ := by
    exact memLp_const_enorm (c := (1 : ℝ)) (by simp)
  have hconst : eLpNorm (fun _ : α => (1 : ℝ)) p μ < ⊤ := hone.eLpNorm_lt_top
  have hmul : Tendsto
      (fun n => ENNReal.ofReal (b n) * eLpNorm (fun _ : α => (1 : ℝ)) p μ)
      atTop (𝓝 0) := by
    simpa [mul_comm] using
      ENNReal.Tendsto.const_mul hb (Or.inr hconst.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul ?_ ?_
  · intro n
    positivity
  · intro n
    have hbound' : ∀ᵐ x ∂μ,
        ‖f n x‖ ≤ b n * ‖(1 : ℝ)‖ := by
      filter_upwards [hbound n] with x hx
      simpa using hx
    simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbound' p

/-- In particular, globally glued corrections with amplitude `εₙ M → 0` converge strongly to
zero in `Lᵖ` on every finite-measure domain. -/
theorem tendsto_eLpNorm_zero_of_glued_amplitude {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) (g : ℕ → α → E) (ε : ℕ → ℝ) (M : ℝ)
    (hε : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0))
    (hg : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ ε n * M) :
    Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_zero_of_ae_bound p g (fun n => ε n * M) hε hg

theorem lintegral_autonomous_cellCopy {m N : ℕ} (W : Mat m N → ℝ≥0∞)
    (φ : Sp N → Tgt m) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (z : Fin N → ℤ) (F : Mat m N) :
    ∫⁻ x in gridCell (ε * ((k : ℝ) + 1)) z,
      W (F + fderiv ℝ (cellCopy φ ε ((k : ℝ) + 1) z) x) =
      ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in cube ((k : ℝ) + 1) 0, W (F + fderiv ℝ φ y) := by
  let L : Sp N → Mat m N → ℝ≥0∞ := fun _ A => W A
  have hL : IsPeriodic L := by
    intro z x ξ
    rfl
  have h := Homogenization.lintegral_cellCopy (L := L) hL φ hε k z F
  simpa [L] using h

/-- Translating the centered-cell corrector back to `(0,1)^N` preserves its cell energy. -/
theorem lintegral_centeredCorrector_eq_unitCube {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (φ : Sp N → Tgt m) (F : Mat m N) :
    ∫⁻ y in cube 1 (0 : Sp N),
      W (F + fderiv ℝ (fun x => φ (x + fun _ : Fin N => (1 / 2 : ℝ))) y) =
    ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  classical
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  have hshift : ∀ y, y + c ∈ unitCube N ↔ y ∈ cube 1 (0 : Sp N) := by
    intro y
    rw [unitCube_eq_cube_one_center]
    simp only [Homogenization.cube, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro hy i
      have hi := hy i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
    · intro hy i
      have hi := hy i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
  have hpre : cube 1 (0 : Sp N) = (fun y : Sp N => y + c) ⁻¹' unitCube N := by
    ext y
    exact (hshift y).symm
  let φc : Sp N → Tgt m := fun y => φ (y + c)
  let H : Sp N → ℝ≥0∞ := fun y => W (F + fderiv ℝ φ y)
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) c
  have hemb : MeasurableEmbedding (fun y : Sp N => y + c) :=
    (MeasurableEquiv.addRight c).measurableEmbedding
  have hchange := hmp.setLIntegral_comp_preimage_emb hemb H (unitCube N)
  rw [hpre]
  have hmeas : MeasurableSet ((fun y : Sp N => y + c) ⁻¹' unitCube N) :=
    hpre ▸ (isOpen_cube 1 (0 : Sp N)).measurableSet
  calc
    ∫⁻ y in (fun y : Sp N => y + c) ⁻¹' unitCube N,
        W (F + fderiv ℝ φc y) =
      ∫⁻ y in (fun y : Sp N => y + c) ⁻¹' unitCube N, H (y + c) := by
        refine setLIntegral_congr_fun hmeas fun y hy => ?_
        simp [H, φc, fderiv_comp_add_right]
    _ = ∫⁻ y in unitCube N, H y := hchange
    _ = _ := rfl

/-- Exact energy on a glued microscopic cell. On the cell, the glued Lipschitz correction is the
rescaled translate of the centered corrector; the cell-copy change of variables and the centered
to unit-cube translation therefore give the original cell energy exactly. -/
theorem lintegral_glued_gridCopy_cell {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (φ : Sp N → Tgt m) (F : Mat m N)
    {ε : ℝ} (hε : 0 < ε) (Λ : Finset (Fin N → ℤ))
    (g : Sp N → Tgt m)
    (hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
        (ε • Homogenization.zcast z) x)
    (z : Fin N → ℤ) (hz : z ∈ Λ) :
    ∫⁻ x in gridCell ε z, W (F + fderiv ℝ g x) =
      ENNReal.ofReal (ε ^ N) * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
  classical
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  let ψ : Sp N → Tgt m := fun y => φ (y + c)
  have hcopy : Homogenization.zcopy ψ ε (ε • Homogenization.zcast z) =
      Homogenization.cellCopy ψ ε 1 z := by
    funext x
    simp [Homogenization.zcopy, Homogenization.affMap, Homogenization.cellCopy,
      ψ, c, one_smul, smul_smul, hε.ne']
  have hcell : ∀ x ∈ gridCell ε z,
      fderiv ℝ g x = fderiv ℝ (Homogenization.cellCopy ψ ε 1 z) x := by
    intro x hx
    have hopen : IsOpen (gridCell ε z) := by
      exact isOpen_cube _ _
    have hnhds : gridCell ε z ∈ nhds x := hopen.mem_nhds hx
    have heq : g =ᶠ[nhds x] Homogenization.cellCopy ψ ε 1 z := by
      filter_upwards [hnhds] with y hy
      rw [hlocal z hz y hy, hcopy]
    exact Filter.EventuallyEq.fderiv_eq heq
  have henergy :
      ∫⁻ x in gridCell ε z, W (F + fderiv ℝ g x) =
        ∫⁻ x in gridCell ε z,
          W (F + fderiv ℝ (Homogenization.cellCopy ψ ε 1 z) x) := by
    refine setLIntegral_congr_fun (isOpen_cube _ _).measurableSet fun x hx => ?_
    rw [hcell x hx]
  rw [henergy]
  have hcopyEnergy := lintegral_autonomous_cellCopy W ψ hε 0 z F
  have hcopyEnergy' :
      ∫⁻ x in gridCell ε z,
        W (F + fderiv ℝ (Homogenization.cellCopy ψ ε 1 z) x) =
      ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ ψ y) := by
    simpa using hcopyEnergy
  rw [hcopyEnergy']
  have hcenter :
      ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ ψ y) =
        ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
    exact lintegral_centeredCorrector_eq_unitCube W φ F
  rw [hcenter]

/-- Sum of the exact energies on any finite family of glued grid cells. -/
theorem sum_lintegral_glued_gridCopies {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (φ : Sp N → Tgt m) (F : Mat m N)
    {ε : ℝ} (hε : 0 < ε) (Λ : Finset (Fin N → ℤ))
    (g : Sp N → Tgt m)
    (hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
        (ε • Homogenization.zcast z) x) :
    ∑ z ∈ Λ, ∫⁻ x in gridCell ε z, W (F + fderiv ℝ g x) =
      (Λ.card : ℝ≥0∞) *
        (ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) := by
  classical
  calc
    ∑ z ∈ Λ, ∫⁻ x in gridCell ε z, W (F + fderiv ℝ g x) =
        ∑ z ∈ Λ, ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) := by
            apply Finset.sum_congr rfl
            intro z hz
            exact lintegral_glued_gridCopy_cell W φ F hε Λ g hlocal z hz
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The tails of an integrable nonnegative ENNReal function have vanishing integral. This is the
truncation step needed to control oscillatory energy on small leftover sets without multiplying
those sets by the possibly infinite affine value `W F`. -/
theorem tendsto_lintegral_tsub_nat_of_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂μ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ x, f x - (n : ℝ≥0∞) ∂μ) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, Measurable (fun x => f x - (n : ℝ≥0∞)) := by
    intro n
    exact hf.sub measurable_const
  have hanti : ∀ᵐ x ∂μ, Antitone (fun n : ℕ => f x - (n : ℝ≥0∞)) := by
    filter_upwards [] with x
    intro i j hij
    exact tsub_le_tsub_left (by exact_mod_cast hij) (f x)
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => f x - (n : ℝ≥0∞)) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hf hfin] with x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (f x).toReal
    have hlt : f x < (N : ℝ≥0∞) := by
      exact (ENNReal.toReal_lt_toReal hx.ne (by simp)).mp (by simpa using hN)
    have hevent : ∀ᶠ n : ℕ in atTop, f x - (n : ℝ≥0∞) = 0 := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      have hle : f x ≤ (n : ℝ≥0∞) := le_of_lt (lt_of_lt_of_le hlt (by exact_mod_cast hn))
      exact tsub_eq_zero_of_le hle
    exact tendsto_const_nhds.congr' (hevent.mono fun n hn => hn.symm)
  simpa using lintegral_tendsto_of_tendsto_of_antitone
    (hf := fun n => (hmeas n).aemeasurable) (h_anti := hanti)
    (h0 := by simpa using hfin) (h_tendsto := hlim)

/-- For a measurable autonomous integrand with finite periodic cell energy, the cell energy above
a constant threshold tends to zero. This is the quantitative tail input for uniform integrability
of the global oscillatory energies. -/
theorem tendsto_periodicCell_energy_tail {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (hW : Measurable W) (F : Mat m N)
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hcell : ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y) ≠ ⊤) :
    Tendsto (fun k : ℕ => ∫⁻ y in unitCube N,
      W (F + fderiv ℝ φ y) - (k : ℝ≥0∞)) atTop (𝓝 0) := by
  let f : Sp N → ℝ≥0∞ := fun y => W (F + fderiv ℝ φ y)
  have hf : Measurable f := by
    exact hW.comp (measurable_const.add (measurable_fderiv ℝ φ))
  have hfin : ∫⁻ y, f y ∂(volume.restrict (unitCube N)) ≠ ⊤ := by
    simpa [f] using hcell
  simpa [f] using tendsto_lintegral_tsub_nat_of_finite hf hfin

/-- Splitting a nonnegative energy at a finite threshold bounds its integral on a measurable set
by a constant part and the integral of its ENNReal tail. -/
theorem setLIntegral_le_const_add_tsub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {A : Set α} (hA : MeasurableSet A)
    {f : α → ℝ≥0∞} (hf : Measurable f) (M : ℝ≥0∞) :
    ∫⁻ x in A, f x ∂μ ≤ M * μ A + ∫⁻ x in A, f x - M ∂μ := by
  have hpoint : f ≤ fun x => M + (f x - M) := by
    intro x
    by_cases h : f x ≤ M
    · calc
        f x ≤ M := h
        _ ≤ M + (f x - M) := le_add_of_nonneg_right (by positivity)
    · have hMf : M ≤ f x := le_of_not_ge h
      exact (add_tsub_cancel_of_le hMf).symm.le
  calc
    ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in A, M + (f x - M) ∂μ := lintegral_mono hpoint
    _ = M * μ A + ∫⁻ x in A, f x - M ∂μ := by
      rw [lintegral_add_left (μ := μ.restrict A) measurable_const]
      simp [Measure.restrict_apply, hA]

/-- The total cell energy over the finitely many microscopic cubes whose closures lie in a
bounded open set is exactly their number times the rescaled cell energy. -/
theorem sum_lintegral_autonomous_cellCopy {m N : ℕ} (W : Mat m N → ℝ≥0∞)
    (φ : Sp N → Tgt m) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (Λ : Finset (Fin N → ℤ))
    (F : Mat m N) :
    ∑ z ∈ Λ,
        ∫⁻ x in gridCell (ε * ((k : ℝ) + 1)) z,
          W (F + fderiv ℝ (cellCopy φ ε ((k : ℝ) + 1) z) x) =
      (Λ.card : ℝ≥0∞) *
        (ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in cube ((k : ℝ) + 1) 0, W (F + fderiv ℝ φ y)) := by
  have hterm : ∀ z ∈ Λ,
      ∫⁻ x in gridCell (ε * ((k : ℝ) + 1)) z,
        W (F + fderiv ℝ (cellCopy φ ε ((k : ℝ) + 1) z) x) =
      ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in cube ((k : ℝ) + 1) 0, W (F + fderiv ℝ φ y) := by
    intro z hz
    exact lintegral_autonomous_cellCopy W φ hε k z F
  calc
    _ = ∑ _z ∈ Λ, ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in cube ((k : ℝ) + 1) 0, W (F + fderiv ℝ φ y) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact hterm z hz
    _ = _ := by simp

/-- The volume of the union of the interior grid cells is its number of cells times the cell
volume. -/
theorem volume_finiteGridCells {N : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (Sp N)) (hA : Bornology.IsBounded A) :
    volume (⋃ z ∈ (finite_gridCells hs hA).toFinset, gridCell s z) =
      (((finite_gridCells hs hA).toFinset.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal s ^ N := by
  classical
  let Λ := (finite_gridCells hs hA).toFinset
  have hCd : Set.PairwiseDisjoint (Λ : Set (Fin N → ℤ)) (fun z => gridCell s z) := by
    intro z hz z' hz' hzz'
    exact gridCell_disjoint hs hzz'
  have hCm : ∀ z ∈ Λ, MeasurableSet (gridCell s z) := by
    intro z hz
    exact (isOpen_cube s _).measurableSet
  rw [measure_biUnion_finset hCd hCm]
  simp [gridCell, volume_cube, Λ, Finset.sum_const, nsmul_eq_mul]

/-- A compact subset of an open set is covered, up to the null grid skeleton, by the finitely many
grid cells whose closures lie in the open set, once the mesh is sufficiently small. -/
theorem compact_ae_subset_finiteGridCells {N : ℕ} {Ω K : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ > 0, ∀ ε : ℝ, (hε : 0 < ε) → ε < δ →
      volume (K \ (⋃ z ∈ (finite_gridCells hε hΩb).toFinset,
        gridCell ε z)) = 0 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ
  let Λ := (finite_gridCells hε hΩb).toFinset
  let U : Set (Sp N) := ⋃ z ∈ Λ, gridCell ε z
  have hskel : volume (⋃ z : Fin N → ℤ, frontier (gridCell ε z)) = 0 := by
    apply measure_iUnion_null
    intro z
    exact Homogenization.volume_frontier_cube ε (ε • Homogenization.zcast z)
  have hsub : K \ U ⊆ ⋃ z : Fin N → ℤ, frontier (gridCell ε z) := by
    intro x hx
    have hxK : x ∈ K := hx.1
    have hxU : x ∉ U := hx.2
    let z : Fin N → ℤ := fun i => round (x i / ε)
    have hxcl : x ∈ closure (gridCell ε z) := by
      exact Homogenization.mem_closure_gridCell_round hε x
    have hzclose : closure (gridCell ε z) ⊆ Ω := by
      intro y hy
      have hxcl' : x ∈ closure (cube ε (ε • Homogenization.zcast z)) := by
        simpa [gridCell] using hxcl
      have hy' : y ∈ closure (cube ε (ε • Homogenization.zcast z)) := by
        simpa [gridCell] using hy
      have hdist := dist_le_of_mem_closure_cube hε hxcl' hy'
      exact hδΩ (Metric.mem_cthickening_of_dist_le y x δ K hxK (by
        calc
          dist y x = dist x y := dist_comm _ _
          _ ≤ ε := hdist
          _ ≤ δ := hεδ.le))
    have hzfin : z ∈ Λ := by
      change z ∈ (finite_gridCells hε hΩb).toFinset
      exact (finite_gridCells hε hΩb).mem_toFinset.mpr hzclose
    have hxcell : x ∈ gridCell ε z ∨ x ∈ frontier (gridCell ε z) := by
      have hopen : IsOpen (gridCell ε z) := isOpen_cube _ _
      rw [closure_eq_interior_union_frontier] at hxcl
      simpa [hopen.interior_eq] using hxcl
    rcases hxcell with hxcell | hxfront
    · have : x ∈ U := Set.mem_iUnion₂.2 ⟨z, hzfin, hxcell⟩
      exact (hxU this).elim
    · exact Set.mem_iUnion.2 ⟨z, hxfront⟩
  apply measure_mono_null hsub hskel

/-- The volume of the union of the grid cells whose closures lie in a bounded open set tends to
the volume of that open set as the mesh tends to zero. -/
theorem volume_finiteGridCells_tendsto {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Tendsto (fun n : ℕ =>
      volume (⋃ z ∈ (finite_gridCells (by positivity : (0 : ℝ) <
        1 / ((n : ℝ) + 1)) hΩb).toFinset,
          gridCell (1 / ((n : ℝ) + 1)) z)) atTop (𝓝 (volume Ω)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  change Tendsto (fun n : ℕ =>
    volume (⋃ z ∈ (finite_gridCells (hεpos n) hΩb).toFinset,
      gridCell (ε n) z)) atTop (𝓝 (volume Ω))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨K, hKΩ, hKcompact, haK⟩ := hΩ.exists_lt_isCompact ha
    obtain ⟨δ, hδ, hcompact⟩ :=
      compact_ae_subset_finiteGridCells hΩ hΩb hKcompact hKΩ
    have hεevent : ∀ᶠ n : ℕ in atTop, ε n < δ :=
      hεlim.eventually (Iio_mem_nhds hδ)
    filter_upwards [hεevent] with n hεn
    let U : Set (Sp N) := ⋃ z ∈ (finite_gridCells (hεpos n) hΩb).toFinset,
      gridCell (ε n) z
    have hres := hcompact (ε n) (hεpos n) hεn
    change volume (K \ U) = 0 at hres
    have hKcover : K ⊆ U ∪ (K \ U) := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr ⟨hx, hxU⟩
    have hKle : volume K ≤ volume U := by
      calc
        volume K ≤ volume (U ∪ (K \ U)) := measure_mono hKcover
        _ ≤ volume U + volume (K \ U) := measure_union_le _ _
        _ = volume U := by rw [hres]; simp
    exact lt_of_lt_of_le haK hKle
  · intro a ha
    filter_upwards [] with n
    let U : Set (Sp N) := ⋃ z ∈ (finite_gridCells (hεpos n) hΩb).toFinset,
      gridCell (ε n) z
    have hUΩ : U ⊆ Ω := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
      exact (finite_gridCells (hεpos n) hΩb).mem_toFinset.mp hz (subset_closure hxz)
    have hle : volume U ≤ volume Ω := measure_mono hUΩ
    exact lt_of_le_of_lt hle ha

/-- The part of a bounded open set not covered by interior grid cells has measure tending to
zero as the mesh tends to zero. This is the boundary-layer estimate used to compare a global
periodic corrector with its finite-cell truncation. -/
theorem volume_finiteGridCells_complement_tendsto_zero {N : ℕ} {Ω : Set (Sp N)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Tendsto (fun n : ℕ => volume (Set.diff Ω
      (⋃ z ∈ (Homogenization.finite_gridCells (by positivity : (0 : ℝ) <
        1 / ((n : ℝ) + 1)) hΩb).toFinset,
          gridCell (1 / ((n : ℝ) + 1)) z))) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈
    (Homogenization.finite_gridCells (by positivity : 0 < ε n) hΩb).toFinset,
      gridCell (ε n) z
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hUmeas (n : ℕ) : MeasurableSet (U n) := by
    change MeasurableSet (⋃ z ∈
      (Homogenization.finite_gridCells (hεpos n) hΩb).toFinset, gridCell (ε n) z)
    exact (isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_cube _ _).measurableSet
  have hUΩ (n : ℕ) : U n ⊆ Ω := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact (Homogenization.finite_gridCells (hεpos n) hΩb).mem_toFinset.mp hz
      (subset_closure hxz)
  have hvolU : Tendsto (fun n : ℕ => volume (U n)) atTop (𝓝 (volume Ω)) := by
    simpa [U, ε] using volume_finiteGridCells_tendsto hΩ hΩb
  have hΩfinite : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hsub (n : ℕ) : volume (Set.diff Ω (U n)) = volume Ω - volume (U n) := by
    have hdecomp : volume Ω = volume (U n) + volume (Set.diff Ω (U n)) := by
      have hUnion : U n ∪ Set.diff Ω (U n) = Ω := by
        ext x
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact hUΩ n hx
          · exact hx
        · intro hx
          by_cases hxU : x ∈ U n
          · exact Or.inl hxU
          · exact Or.inr ⟨hx, hxU⟩
      calc
        volume Ω = volume (U n ∪ Set.diff Ω (U n)) := congrArg volume hUnion.symm
        _ = volume (U n) + volume (Set.diff Ω (U n)) :=
          measure_union (Set.disjoint_sdiff_right) (hΩ.measurableSet.diff (hUmeas n))
    have hUne : volume (U n) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (hUΩ n)) (lt_top_iff_ne_top.mpr hΩfinite)).ne
    rw [hdecomp]
    exact (ENNReal.add_sub_cancel_left hUne).symm
  have hT : Tendsto (fun n => volume Ω - volume (U n)) atTop
      (𝓝 (volume Ω - volume Ω)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hvolU (Or.inl hΩfinite)
  have hT0 : Tendsto (fun n => volume Ω - volume (U n)) atTop (𝓝 0) := by
    simpa using hT
  exact Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hsub n).symm) hT0

/-- If a Lipschitz correction vanishes off finitely many open grid cells, its derivative is zero
almost everywhere off their union. The only possible exceptions are the cell skeleton and the
Rademacher exceptional set. -/
theorem ae_fderiv_eq_zero_outside_finiteGridCells {m N : ℕ}
    {Λ : Finset (Fin N → ℤ)} {ε : ℝ}
    {g : Sp N → Tgt m} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hout : ∀ x ∉ ⋃ z ∈ Λ, gridCell ε z, g x = 0) :
    ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ ⋃ z ∈ Λ, gridCell ε z → fderiv ℝ g x = 0 := by
  classical
  let S : Set (Sp N) := {x | ∃ z ∈ Λ, x ∈ frontier (gridCell ε z)}
  have hglobal : volume (⋃ z : Fin N → ℤ, frontier (gridCell ε z)) = 0 := by
    apply measure_iUnion_null
    intro z
    exact Homogenization.volume_frontier_cube ε (ε • Homogenization.zcast z)
  have hSnull : volume S = 0 := by
    apply measure_mono_null ?_ hglobal
    rintro x ⟨z, hz, hxz⟩
    exact Set.mem_iUnion.2 ⟨z, hxz⟩
  have hSae : ∀ᵐ x ∂(volume : Measure (Sp N)), x ∉ S := by
    rw [ae_iff]
    simpa [S] using hSnull
  filter_upwards [hg.ae_differentiableAt, hSae] with x hdiff hxS hxU
  let ι := {z : Fin N → ℤ // z ∈ Λ}
  letI : Fintype ι := Fintype.ofFinset Λ (fun _ => Iff.rfl)
  let V : Set (Sp N) := ⋂ z : ι, (closure (gridCell ε z.1))ᶜ
  have hxV : x ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
    intro z
    have hxfront : x ∉ frontier (gridCell ε z.1) := by
      intro h
      exact hxS ⟨z.1, z.2, h⟩
    have hopen : IsOpen (gridCell ε z.1) := isOpen_cube _ _
    have hxcell : x ∉ gridCell ε z.1 := by
      intro h
      exact hxU (Set.mem_iUnion₂.2 ⟨z.1, z.2, h⟩)
    intro hcl
    rw [closure_eq_interior_union_frontier] at hcl
    rw [hopen.interior_eq] at hcl
    rcases hcl with hcl | hcl
    · exact hxcell hcl
    · exact hxfront hcl
  have hVopen : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro z
    exact isOpen_compl_iff.mpr isClosed_closure
  have hVnhds : V ∈ 𝓝 x := hVopen.mem_nhds hxV
  have heq : g =ᶠ[𝓝 x] (fun _ => (0 : Tgt m)) := by
    filter_upwards [hVnhds] with y hy
    apply hout y
    intro hyU
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hyU
    have hycl : y ∈ closure (gridCell ε z) := subset_closure hyz
    have hyV : y ∈ V := hy
    exact (Set.mem_iInter.1 hyV ⟨z, hz⟩) hycl
  rw [heq.fderiv_eq]
  simp

/-- Exact energy decomposition for a finite-cell competitor: every selected cell contributes the
periodic cell energy, and the complement contributes only the unperturbed affine energy. -/
theorem energy_finiteGrid_gluing_identity {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩ : IsOpen Ω) {W : Mat m N → ℝ≥0∞}
    {Λ : Finset (Fin N → ℤ)} {ε : ℝ} (hε : 0 < ε)
    (F : Mat m N) (φ : Sp N → Tgt m) (g : Sp N → Tgt m)
    {K : ℝ≥0} (hg : LipschitzWith K g)
    (u : W1p N m p Ω)
    (hdisj : ∀ z ∈ Λ, ∀ z' ∈ Λ, z ≠ z' →
      Disjoint (gridCell ε z) (gridCell ε z'))
    (hinside : ∀ z ∈ Λ, gridCell ε z ⊆ Ω)
    (hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
        (ε • Homogenization.zcast z) x)
    (hout : ∀ x ∉ ⋃ z ∈ Λ, gridCell ε z, g x = 0)
    (hgrad : u.grad = fun x => F + fderiv ℝ g x) :
    energy W u =
      (((Λ.card : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) +
        volume (Ω \ (⋃ z ∈ Λ, gridCell ε z)) * W F := by
  classical
  let U : Set (Sp N) := ⋃ z ∈ Λ, gridCell ε z
  have hUΩ : U ⊆ Ω := Set.iUnion₂_subset fun z hz => hinside z hz
  let ι := {z : Fin N → ℤ // z ∈ Λ}
  letI : Fintype ι := Fintype.ofFinset Λ (fun _ => Iff.rfl)
  let U' : Set (Sp N) := ⋃ z : ι, gridCell ε z.1
  have hUU' : U' = U := by
    ext x
    simp only [U', U, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨z, hz⟩, hxz⟩
      exact ⟨z, hz, hxz⟩
    · rintro ⟨z, hz, hxz⟩
      exact ⟨⟨z, hz⟩, hxz⟩
  have hUopen : IsOpen U := by
    rw [← hUU']
    exact isOpen_iUnion fun z => isOpen_cube _ _
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hcomplmeas : MeasurableSet (Ω \ U) := hΩ.measurableSet.diff hUmeas
  have hzero := ae_fderiv_eq_zero_outside_finiteGridCells
    (Λ := Λ) (ε := ε) hg hout
  have hzeroRestr : ∀ᵐ x ∂(volume.restrict (Ω \ U)), fderiv ℝ g x = 0 := by
    rw [ae_restrict_iff' hcomplmeas]
    filter_upwards [hzero] with x hx hxΩcomp
    exact hx (fun hxU => hxΩcomp.2 hxU)
  have houter :
      ∫⁻ x in Ω \ U, W (F + fderiv ℝ g x) = volume (Ω \ U) * W F := by
    have heq : (fun x => W (F + fderiv ℝ g x)) =ᵐ[volume.restrict (Ω \ U)]
        (fun _ => W F) := by
      filter_upwards [hzeroRestr] with x hx
      rw [hx, add_zero]
    rw [lintegral_congr_ae heq, lintegral_const]
    simp [Measure.restrict_apply, hcomplmeas, mul_comm]
  have hdisj' : Set.PairwiseDisjoint (Λ : Set (Fin N → ℤ)) (fun z => gridCell ε z) := by
    intro z hz z' hz' hzz'
    exact hdisj z hz z' hz' hzz'
  have hcellmeas : ∀ z ∈ Λ, MeasurableSet (gridCell ε z) := by
    intro z hz
    exact (isOpen_cube ε _).measurableSet
  have hinsideIntegral :
      ∫⁻ x in U, W (F + fderiv ℝ g x) =
        (((Λ.card : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal (ε ^ N) *
            ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
    change ∫⁻ x in (⋃ z ∈ Λ, gridCell ε z), W (F + fderiv ℝ g x) = _
    rw [lintegral_biUnion_finset hdisj' hcellmeas]
    exact sum_lintegral_glued_gridCopies W φ F hε Λ g hlocal
  have hsplit := lintegral_inter_add_sdiff (μ := volume)
    (f := fun x => W (F + fderiv ℝ g x)) Ω hUmeas
  have hinter : Ω ∩ U = U := Set.inter_eq_right.mpr hUΩ
  have hfirst : ∫⁻ x in Ω ∩ U, W (F + fderiv ℝ g x) =
      ∫⁻ x in U, W (F + fderiv ℝ g x) := by
    rw [hinter]
  have henergy' : energy W u =
      (∫⁻ x in U, W (F + fderiv ℝ g x)) +
        (∫⁻ x in (Ω \ U), W (F + fderiv ℝ g x)) := by
    calc
      energy W u = ∫⁻ x in Ω, W (F + fderiv ℝ g x) := by
        rw [energy, hgrad]
      _ = (∫⁻ x in U, W (F + fderiv ℝ g x)) +
          (∫⁻ x in (Ω \ U), W (F + fderiv ℝ g x)) := by
        calc
          ∫⁻ x in Ω, W (F + fderiv ℝ g x) =
              (∫⁻ x in Ω ∩ U, W (F + fderiv ℝ g x)) +
                (∫⁻ x in (Ω \ U), W (F + fderiv ℝ g x)) := hsplit.symm
          _ = (∫⁻ x in U, W (F + fderiv ℝ g x)) +
                (∫⁻ x in (Ω \ U), W (F + fderiv ℝ g x)) := by rw [hfirst]
  change energy W u =
    (((Λ.card : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) +
      volume (Ω \ U) * W F
  calc
    energy W u =
        (∫⁻ x in U, W (F + fderiv ℝ g x)) +
          (∫⁻ x in (Ω \ U), W (F + fderiv ℝ g x)) := henergy'
    _ = (((Λ.card : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal (ε ^ N) *
            ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) +
          volume (Ω \ U) * W F := by
        simpa using congrArg₂ (fun a b : ℝ≥0∞ => a + b) hinsideIntegral houter

/-- Glue rescaled copies of a Lipschitz zero-boundary corrector on a finite family of disjoint
grid cells. The resulting map is globally Lipschitz and agrees with the appropriate copy on
each open cell. -/
theorem exists_lipschitz_glued_gridCopies {m N : ℕ}
    {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) (Λ : Finset (Fin N → ℤ))
    (hΛ : ∀ z ∈ Λ, ∀ z' ∈ Λ, z ≠ z' →
      Disjoint (gridCell ε z) (gridCell ε z')) :
    ∃ g : Sp N → Tgt m, LipschitzWith K g ∧
      (∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
        g x = Homogenization.zcopy
          (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
          (ε • Homogenization.zcast z) x) ∧
      (∀ x ∉ ⋃ z ∈ Λ, gridCell ε z, g x = 0) ∧
      (∀ x, ‖g x‖ ≤ ε * M) := by
  classical
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  let φc : Sp N → Tgt m := fun y => φ (y + c)
  have htr : LipschitzWith 1 (fun y : Sp N => y + c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [dist_add_right]
  have hKc : LipschitzWith K φc := by
    simpa only [mul_one, Function.comp_def, φc] using hK.comp htr
  have hshift : ∀ y, y + c ∈ unitCube N ↔ y ∈ cube 1 (0 : Sp N) := by
    intro y
    rw [unitCube_eq_cube_one_center]
    simp only [Homogenization.cube, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro hy i
      have hi := hy i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.zero_apply, Pi.add_apply] at hi ⊢
      constructor <;> linarith
    · intro hy i
      have hi := hy i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.zero_apply, Pi.add_apply] at hi ⊢
      constructor <;> linarith
  have hzeroC : ∀ y ∉ cube 1 (0 : Sp N), φc y = 0 := by
    intro y hy
    apply hzero
    exact fun h => hy ((hshift y).1 h)
  let ι := {z : Fin N → ℤ // z ∈ Λ}
  letI : Fintype ι := Fintype.ofFinset Λ (fun _ => Iff.rfl)
  let O : ι → Set (Sp N) := fun z => gridCell ε z.1
  let f : ι → Sp N → Tgt m := fun z =>
    Homogenization.zcopy φc ε (ε • Homogenization.zcast z.1)
  have hOo : ∀ z, IsOpen (O z) := fun z => isOpen_cube _ _
  have hOd : Pairwise fun z z' : ι => Disjoint (O z) (O z') := by
    intro z z' h
    exact hΛ z.1 z.2 z'.1 z'.2 (fun heq => h (Subtype.ext heq))
  have hf : ∀ z, LipschitzWith K (f z) := by
    intro z
    exact Homogenization.zcopy_lipschitz hε (ε • Homogenization.zcast z.1) hKc
  have hf0 : ∀ z, ∀ y ∉ O z, f z y = 0 := by
    intro z y hy
    exact Homogenization.zcopy_eq_zero hε (ε • Homogenization.zcast z.1) hzeroC hy
  let g : Sp N → Tgt m := fun x => ∑' z, f z x
  have hg : LipschitzWith K g := by
    exact Homogenization.lipschitzWith_tsum_cells hOo hOd hf hf0
  have hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy φc ε (ε • Homogenization.zcast z) x := by
    intro z hz x hx
    change (∑' q : ι, f q x) = f ⟨z, hz⟩ x
    exact Homogenization.tsum_cells_of_mem hOd hf0 hx
  have hout : ∀ x ∉ ⋃ z ∈ Λ, gridCell ε z, g x = 0 := by
    intro x hx
    change (∑' z : ι, f z x) = 0
    apply Homogenization.tsum_cells_of_notMem hf0
    intro z hz
    change x ∈ gridCell ε z.1 at hz
    exact hx (Set.mem_iUnion₂.2 ⟨z.1, z.2, hz⟩)
  have hbound : ∀ x, ‖g x‖ ≤ ε * M := by
    have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
    intro x
    by_cases hx : ∃ z ∈ Λ, x ∈ gridCell ε z
    · obtain ⟨z, hz, hx⟩ := hx
      rw [hlocal z hz x hx]
      simp only [Homogenization.zcopy, inv_inv, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hM _) hε.le
    · have hx' : x ∉ ⋃ z ∈ Λ, gridCell ε z := by
        intro hx'
        obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx'
        exact hx ⟨z, hz, hxz⟩
      rw [hout x hx', norm_zero]
      exact mul_nonneg hε.le hM0
  exact ⟨g, hg, hlocal, hout, hbound⟩

/-- The globally periodic correction obtained by gluing one rescaled copy on every grid cell. -/
noncomputable def periodicGridCopySum {m N : ℕ} (φ : Sp N → Tgt m) (ε : ℝ) :
    Sp N → Tgt m := fun x =>
      ∑' z : Fin N → ℤ,
        Homogenization.zcopy φ ε (ε • Homogenization.zcast z) x

/-- Countably many copies on the full grid still give a globally Lipschitz correction. -/
theorem lipschitz_periodicGridCopySum {m N : ℕ}
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith K (periodicGridCopySum φ ε) := by
  let O : (Fin N → ℤ) → Set (Sp N) := fun z => gridCell ε z
  let f : (Fin N → ℤ) → Sp N → Tgt m := fun z =>
    Homogenization.zcopy φ ε (ε • Homogenization.zcast z)
  have hOo : ∀ z, IsOpen (O z) := fun z => isOpen_cube _ _
  have hOd : Pairwise fun z z' : Fin N → ℤ => Disjoint (O z) (O z') := by
    intro z z' h
    exact gridCell_disjoint hε h
  have hf : ∀ z, LipschitzWith K (f z) := by
    intro z
    exact Homogenization.zcopy_lipschitz hε (ε • Homogenization.zcast z) hK
  have hf0 : ∀ z, ∀ y ∉ O z, f z y = 0 := by
    intro z y hy
    exact Homogenization.zcopy_eq_zero hε (ε • Homogenization.zcast z) hzero hy
  have h := Homogenization.lipschitzWith_tsum_cells hOo hOd hf hf0
  change LipschitzWith K (fun x =>
    ∑' z : Fin N → ℤ, Homogenization.zcopy φ ε (ε • Homogenization.zcast z) x)
  exact h

/-- On a grid cell, the periodic sum is exactly its unique local copy. -/
theorem periodicGridCopySum_eq_copy {m N : ℕ}
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    {ε : ℝ} (hε : 0 < ε) (z : Fin N → ℤ) {x : Sp N}
    (hx : x ∈ gridCell ε z) :
    periodicGridCopySum φ ε x =
      Homogenization.zcopy φ ε (ε • Homogenization.zcast z) x := by
  let O : (Fin N → ℤ) → Set (Sp N) := fun z => gridCell ε z
  let f : (Fin N → ℤ) → Sp N → Tgt m := fun z =>
    Homogenization.zcopy φ ε (ε • Homogenization.zcast z)
  have hOo : ∀ z, IsOpen (O z) := fun z => isOpen_cube _ _
  have hOd : Pairwise fun z z' : Fin N → ℤ => Disjoint (O z) (O z') := by
    intro z z' h
    exact gridCell_disjoint hε h
  have hf : ∀ z, LipschitzWith K (f z) := by
    intro z
    exact Homogenization.zcopy_lipschitz hε (ε • Homogenization.zcast z) hK
  have hf0 : ∀ z, ∀ y ∉ O z, f z y = 0 := by
    intro z y hy
    exact Homogenization.zcopy_eq_zero hε (ε • Homogenization.zcast z) hzero hy
  change (∑' z' : Fin N → ℤ, f z' x) = f z x
  exact Homogenization.tsum_cells_of_mem hOd hf0 hx

/-- Exact extended-valued energy of the all-cell periodic correction on any one microscopic
cell. This is the cellwise input for replacing the finite-support gluing by the genuinely
periodic Ball--Murat ansatz. -/
theorem lintegral_periodicGridCopySum_cell {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    {ε : ℝ} (hε : 0 < ε) (z : Fin N → ℤ) :
    ∫⁻ x in gridCell ε z,
      W (F + fderiv ℝ (periodicGridCopySum φ ε) x) =
      ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) := by
  let ψ : Sp N → Tgt m := φ
  have hcopy : Homogenization.zcopy ψ ε (ε • Homogenization.zcast z) =
      Homogenization.cellCopy ψ ε 1 z := by
    funext x
    simp [Homogenization.zcopy, Homogenization.affMap, Homogenization.cellCopy,
      ψ, one_smul, smul_smul, hε.ne']
  have hcell : ∀ x ∈ gridCell ε z,
      fderiv ℝ (periodicGridCopySum φ ε) x =
        fderiv ℝ (Homogenization.cellCopy ψ ε 1 z) x := by
    intro x hx
    have hopen : IsOpen (gridCell ε z) := isOpen_cube _ _
    have hnhds : gridCell ε z ∈ nhds x := hopen.mem_nhds hx
    have heq : periodicGridCopySum φ ε =ᶠ[nhds x]
        Homogenization.cellCopy ψ ε 1 z := by
      filter_upwards [hnhds] with y hy
      rw [periodicGridCopySum_eq_copy hK hzero hε z hy, hcopy]
    exact Filter.EventuallyEq.fderiv_eq heq
  have henergy :
      ∫⁻ x in gridCell ε z, W (F + fderiv ℝ (periodicGridCopySum φ ε) x) =
        ∫⁻ x in gridCell ε z,
          W (F + fderiv ℝ (Homogenization.cellCopy ψ ε 1 z) x) := by
    refine setLIntegral_congr_fun (isOpen_cube _ _).measurableSet fun x hx => ?_
    rw [hcell x hx]
  rw [henergy]
  simpa [ψ] using lintegral_autonomous_cellCopy W φ hε 0 z F

/-- Exact periodic energy on a finite union of disjoint grid cells. This identity is the
interior-cell part of the periodic Riemann-sum argument on a general bounded open set. -/
theorem lintegral_periodicGridCopySum_finiteCells {m N : ℕ}
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    {ε : ℝ} (hε : 0 < ε) (Λ : Finset (Fin N → ℤ))
    (hdisj : ∀ z ∈ Λ, ∀ z' ∈ Λ, z ≠ z' →
      Disjoint (gridCell ε z) (gridCell ε z')) :
    ∫⁻ x in (⋃ z ∈ Λ, gridCell ε z),
        W (F + fderiv ℝ (periodicGridCopySum φ ε) x) =
      (Λ.card : ℝ≥0∞) *
        (ENNReal.ofReal (ε ^ N) *
          ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y)) := by
  classical
  have hdisj' : Set.PairwiseDisjoint (Λ : Set (Fin N → ℤ))
      (fun z => gridCell ε z) := by
    intro z hz z' hz' hzz'
    exact hdisj z hz z' hz' hzz'
  have hcellmeas : ∀ z ∈ Λ, MeasurableSet (gridCell ε z) := by
    intro z hz
    exact (isOpen_cube ε _).measurableSet
  rw [lintegral_biUnion_finset hdisj' hcellmeas]
  calc
    ∑ z ∈ Λ, ∫⁻ x in gridCell ε z,
        W (F + fderiv ℝ (periodicGridCopySum φ ε) x) =
      ∑ z ∈ Λ, ENNReal.ofReal (ε ^ N) *
        ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact lintegral_periodicGridCopySum_cell W F hK hzero hε z
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Multiplication by a fixed ENNReal preserves convergence to a positive finite-domain mass,
including when the fixed energy is `+∞`. -/
theorem tendsto_ENNReal_mul_const_of_pos {a : ℕ → ℝ≥0∞} {A : ℝ≥0∞}
    (hA : 0 < A) (hAfin : A ≠ ⊤)
    (ha : Tendsto a atTop (𝓝 A)) (b : ℝ≥0∞) :
    Tendsto (fun n => a n * b) atTop (𝓝 (A * b)) := by
  by_cases hb : b = ⊤
  · subst b
    have hAne : A ≠ 0 := ne_of_gt hA
    have hpos : ∀ᶠ n in atTop, a n ≠ 0 := by
      filter_upwards [ha.eventually (Ioi_mem_nhds hA)] with n hn
      exact ne_of_gt hn
    have hconst : Tendsto (fun _ : ℕ => (⊤ : ℝ≥0∞)) atTop (𝓝 ⊤) := tendsto_const_nhds
    have heq : (fun n => a n * ⊤) =ᶠ[atTop] fun _ => (⊤ : ℝ≥0∞) := by
      filter_upwards [hpos] with n hn
      simp [hn]
    simpa [ENNReal.mul_top, hAne] using hconst.congr' heq.symm
  · exact ENNReal.Tendsto.mul ha (Or.inr hb) tendsto_const_nhds
      (Or.inr hAfin)

/-- The periodic ansatz recovers the cell energy on the union of the fully interior cells;
the formula and convergence are valid for extended-valued, merely measurable integrands. -/
theorem tendsto_lintegral_periodicGridCopySum_interiorCells {m N : ℕ}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty)
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0) :
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈
      (Homogenization.finite_gridCells (by positivity : 0 < ε n) hΩb).toFinset,
        gridCell (ε n) z
    Tendsto (fun n => ∫⁻ x in U n,
      W (F + fderiv ℝ (periodicGridCopySum φ (ε n)) x)) atTop
      (𝓝 (volume Ω * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y))) := by
  classical
  dsimp
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let Λ : ℕ → Finset (Fin N → ℤ) := fun n =>
    (Homogenization.finite_gridCells (by positivity : 0 < ε n) hΩb).toFinset
  let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈ Λ n, gridCell (ε n) z
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hvolU : Tendsto (fun n => volume (U n)) atTop (𝓝 (volume Ω)) := by
    simpa [U, Λ, ε] using volume_finiteGridCells_tendsto (N := N) hΩo hΩb
  have hvolUeq (n : ℕ) : volume (U n) =
      ((Λ n).card : ℝ≥0∞) * (ENNReal.ofReal (ε n)) ^ N := by
    simpa [U, Λ, ε] using
      volume_finiteGridCells (hε n) Ω hΩb
  have hdisj (n : ℕ) : ∀ z ∈ Λ n, ∀ z' ∈ Λ n, z ≠ z' →
      Disjoint (gridCell (ε n) z) (gridCell (ε n) z') := by
    intro z hz z' hz' hzz'
    exact gridCell_disjoint (hε n) hzz'
  have henergy (n : ℕ) : ∫⁻ x in U n,
      W (F + fderiv ℝ (periodicGridCopySum φ (ε n)) x) =
      volume (U n) * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) := by
    calc
      _ = ((Λ n).card : ℝ≥0∞) *
          ((ENNReal.ofReal (ε n)) ^ N *
            ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y)) := by
          have hc := lintegral_periodicGridCopySum_finiteCells W F hK hzero
            (hε n) (Λ n) (hdisj n)
          rw [ENNReal.ofReal_pow (hε n).le] at hc
          exact hc
      _ = _ := by rw [hvolUeq]; simp [mul_assoc]
  have hvolPos : 0 < volume Ω := IsOpen.measure_pos (μ := volume) hΩo hΩne
  exact Filter.Tendsto.congr' (l₂ :=
      𝓝 (volume Ω * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y)))
    (Filter.Eventually.of_forall fun n => (henergy n).symm)
    (tendsto_ENNReal_mul_const_of_pos hvolPos hΩb.measure_lt_top.ne hvolU
      (∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y)))

/-- Uniform tail control for the global periodic ansatz on arbitrary measurable subsets of a
bounded open domain. A fixed larger ball is covered a.e. by its interior grid cells; the cell
identity bounds the tail there by the ball volume times the one-cell tail. The estimate is
independent of the subset and never involves `W F`. -/
theorem exists_uniform_tail_bound_periodicGridCopySum {m N : ℕ}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (W : Mat m N → ℝ≥0∞) (hW : Measurable W) (F : Mat m N)
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    (hcell : ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ M : ℝ≥0∞, ∀ᶠ n : ℕ in atTop,
      ∀ A : Set (Sp N), MeasurableSet A → A ⊆ Ω →
        ∫⁻ x in A, W (F + fderiv ℝ (periodicGridCopySum φ
            (1 / ((n : ℝ) + 1))) x) ≤
          M * volume A + C * ∫⁻ y in cube 1 (0 : Sp N),
            W (F + fderiv ℝ φ y) - M := by
  classical
  obtain ⟨R, hRpos, hΩball⟩ := hΩb.subset_ball_lt 0 (0 : Sp N)
  let B : Set (Sp N) := Metric.ball 0 (R + 1)
  let Kball : Set (Sp N) := Metric.closedBall 0 R
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBbounded : Bornology.IsBounded B := Metric.isBounded_ball
  have hKcompact : IsCompact Kball := isCompact_closedBall 0 R
  have hKsub : Kball ⊆ B := by
    intro x hx
    exact Metric.closedBall_subset_ball (x := (0 : Sp N)) (ε₁ := R) (ε₂ := R + 1)
      (by linarith [hRpos]) hx
  obtain ⟨δ, hδ, hcover⟩ := compact_ae_subset_finiteGridCells
    hBopen hBbounded hKcompact hKsub
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hεevent : ∀ᶠ n : ℕ in atTop, ε n < δ :=
    hεlim.eventually (Iio_mem_nhds hδ)
  refine ⟨volume B, hBbounded.measure_lt_top.ne, ?_⟩
  intro M
  refine hεevent.mono ?_
  intro n hεδ A hAmeas hAΩ
  let Λ : Finset (Fin N → ℤ) :=
    (Homogenization.finite_gridCells (hεpos n) hBbounded).toFinset
  let U : Set (Sp N) := ⋃ z ∈ Λ, gridCell (ε n) z
  have hcoverN : volume (Kball \ U) = 0 := by
    change volume (Kball \ (⋃ z ∈
      (Homogenization.finite_gridCells (hεpos n) hBbounded).toFinset,
        gridCell (ε n) z)) = 0
    exact hcover (ε n) (hεpos n) hεδ
  have hAinK : A ⊆ Kball := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    exact le_of_lt (by simpa [dist_comm] using hΩball (hAΩ hx))
  have hAE : A ≤ᵐ[volume] U := by
    have hnull : ∀ᵐ x ∂(volume : Measure (Sp N)), x ∉ Kball \ U := by
      rw [ae_iff]
      have hset : {x : Sp N | ¬ x ∉ Kball \ U} = Kball \ U := by
        ext x
        simp
      rw [hset]
      exact hcoverN
    filter_upwards [hnull] with x hx
    intro hxA
    by_contra hxU
    exact hx ⟨hAinK hxA, hxU⟩
  let Wtail : Mat m N → ℝ≥0∞ := fun X => W X - M
  have hWtail : Measurable Wtail := hW.sub measurable_const
  let H : Sp N → ℝ≥0∞ := fun x => W (F + fderiv ℝ
    (periodicGridCopySum φ (ε n)) x)
  let Htail : Sp N → ℝ≥0∞ := fun x => H x - M
  have hH : Measurable H := hW.comp
    (measurable_const.add (measurable_fderiv ℝ (periodicGridCopySum φ (ε n))))
  have hHtail : Measurable Htail := hH.sub measurable_const
  have htailU : ∫⁻ x in U, Htail x =
      volume U * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) - M := by
    have hdisj : ∀ z ∈ Λ, ∀ z' ∈ Λ, z ≠ z' →
        Disjoint (gridCell (ε n) z) (gridCell (ε n) z') := by
      intro z hz z' hz' hzz'
      exact gridCell_disjoint (hεpos n) hzz'
    have hsum := lintegral_periodicGridCopySum_finiteCells
      Wtail F hK hzero (hεpos n) Λ hdisj
    have hvol : volume U = ((Λ.card : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (ε n)) ^ N := by
      simpa [U, Λ] using volume_finiteGridCells (hεpos n) B hBbounded
    calc
      _ = ((Λ.card : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal ((ε n) ^ N) *
            ∫⁻ y in cube 1 (0 : Sp N), Wtail (F + fderiv ℝ φ y)) := by
          simpa [Htail, H, Wtail] using hsum
      _ = volume U * ∫⁻ y in cube 1 (0 : Sp N), Wtail (F + fderiv ℝ φ y) := by
          rw [hvol, ENNReal.ofReal_pow (hεpos n).le]
          simp [mul_assoc]
  have htailA : ∫⁻ x in A, Htail x ≤
      volume B * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) - M := by
    calc
      ∫⁻ x in A, Htail x ≤ ∫⁻ x in U, Htail x := lintegral_mono_set' hAE
      _ = volume U * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) - M := htailU
      _ ≤ volume B * ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) - M := by
        have hUsub : U ⊆ B := by
          intro x hx
          obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
          have hclosure : closure (gridCell (ε n) z) ⊆ B :=
            (Homogenization.finite_gridCells (hεpos n) hBbounded).mem_toFinset.mp hz
          exact hclosure (subset_closure hxz)
        exact mul_le_mul_left (measure_mono hUsub) _
  have henergyMeas : Measurable H := hH
  have hsplit := setLIntegral_le_const_add_tsub (volume : Measure (Sp N))
    hAmeas henergyMeas M
  calc
    _ ≤ M * volume A + ∫⁻ x in A, Htail x := by simpa [Htail, H, ε] using hsplit
    _ ≤ _ := add_le_add_right htailA (M * volume A)

/-- Full-domain periodic energy averaging for a measurable integrand with finite cell energy.
The interior cells give the exact main term; the remaining part tends to zero by the uniform
truncation bound, not by charging the layer at the affine energy. -/
theorem tendsto_lintegral_periodicGridCopySum_on_open {m N : ℕ}
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) (W : Mat m N → ℝ≥0∞) (hW : Measurable W)
    (F : Mat m N) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    (hcell : ∫⁻ y in cube 1 (0 : Sp N), W (F + fderiv ℝ φ y) ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ x in Ω,
      W (F + fderiv ℝ (periodicGridCopySum φ (1 / ((n : ℝ) + 1))) x))
      atTop (𝓝 (volume Ω * ∫⁻ y in cube 1 (0 : Sp N),
        W (F + fderiv ℝ φ y))) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈
    (Homogenization.finite_gridCells (by positivity : 0 < ε n) hΩb).toFinset,
      gridCell (ε n) z
  let A : ℕ → Set (Sp N) := fun n => Ω \ U n
  let H : ℕ → Sp N → ℝ≥0∞ := fun n x =>
    W (F + fderiv ℝ (periodicGridCopySum φ (ε n)) x)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hvolU : Tendsto (fun n => volume (U n)) atTop (𝓝 (volume Ω)) := by
    simpa [U, ε] using volume_finiteGridCells_tendsto (N := N) hΩo hΩb
  have hvolA : Tendsto (fun n => volume (A n)) atTop (𝓝 0) := by
    change Tendsto (fun n => volume (Ω.diff (U n))) atTop (𝓝 0)
    simpa [U, ε] using volume_finiteGridCells_complement_tendsto_zero
      (N := N) hΩo hΩb
  have hint : Tendsto (fun n => ∫⁻ x in U n, H n x) atTop
      (𝓝 (volume Ω * ∫⁻ y in cube 1 (0 : Sp N),
        W (F + fderiv ℝ φ y))) := by
    simpa [U, H, ε] using tendsto_lintegral_periodicGridCopySum_interiorCells
      hΩo hΩb hΩne W F hK hzero
  obtain ⟨C, hCtop, hUI⟩ := exists_uniform_tail_bound_periodicGridCopySum
    hΩo hΩb W hW F hK hzero hcell
  let T : ℕ → ℝ≥0∞ := fun k => ∫⁻ y in cube 1 (0 : Sp N),
      W (F + fderiv ℝ φ y) - (k : ℝ≥0∞)
  have hcellTail : Tendsto T atTop (𝓝 0) := by
    let f : Sp N → ℝ≥0∞ := fun y => W (F + fderiv ℝ φ y)
    have hf : Measurable f := hW.comp
      (measurable_const.add (measurable_fderiv ℝ φ))
    have hfin : ∫⁻ y, f y ∂(volume.restrict (cube 1 (0 : Sp N))) ≠ ⊤ := by
      simpa [f] using hcell
    simpa [T, f] using tendsto_lintegral_tsub_nat_of_finite hf hfin
  have hscaled : Tendsto (fun k => C * T k) atTop (𝓝 0) :=
    by simpa using ENNReal.Tendsto.const_mul hcellTail (Or.inr hCtop)
  have hAmeas (n : ℕ) : MeasurableSet (A n) := by
    have hUopen : IsOpen (U n) := by
      change IsOpen (⋃ z ∈ (Homogenization.finite_gridCells
        (hεpos n) hΩb).toFinset, gridCell (ε n) z)
      exact isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_cube _ _
    exact hΩo.measurableSet.diff hUopen.measurableSet
  have hUΩ (n : ℕ) : U n ⊆ Ω := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact (Homogenization.finite_gridCells (hεpos n) hΩb).mem_toFinset.mp hz
      (subset_closure hxz)
  have hdecomp (n : ℕ) : Ω = U n ∪ A n := by
    ext x
    by_cases hx : x ∈ U n
    · have hxΩ := hUΩ n hx
      simp [A, hx, hxΩ]
    · simp [A, hx]
  have hsplit (n : ℕ) : ∫⁻ x in Ω, H n x =
      (∫⁻ x in U n, H n x) + ∫⁻ x in A n, H n x := by
    rw [hdecomp n, lintegral_union (hAmeas n) (Set.disjoint_sdiff_right)]
  have hrest : Tendsto (fun n => ∫⁻ x in A n, H n x) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro η hη
    have hhalf : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have htailEvent : ∀ᶠ k : ℕ in atTop, C * T k ≤ η / 2 :=
      (ENNReal.tendsto_nhds_zero.1 hscaled) (η / 2) hhalf
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 htailEvent
    have hvolTerm : Tendsto (fun n => (k : ℝ≥0∞) * volume (A n)) atTop (𝓝 0) :=
      by simpa using ENNReal.Tendsto.const_mul hvolA (Or.inr (ENNReal.natCast_ne_top k))
    have hvolEvent : ∀ᶠ n : ℕ in atTop, (k : ℝ≥0∞) * volume (A n) ≤ η / 2 :=
      (ENNReal.tendsto_nhds_zero.1 hvolTerm) (η / 2) hhalf
    have hUIk := hUI (k : ℝ≥0∞)
    filter_upwards [hvolEvent, hUIk] with n hv hbound
    have hbound' := hbound (A n) (hAmeas n) (Set.diff_subset)
    calc
      ∫⁻ x in A n, H n x ≤
          (k : ℝ≥0∞) * volume (A n) + C * T k := by
            simpa [H, ε, T] using hbound'
      _ ≤ η / 2 + η / 2 := add_le_add hv (hk k le_rfl)
      _ = η := ENNReal.add_halves η
  have hsumlim : Tendsto
      (fun n => (∫⁻ x in U n, H n x) + ∫⁻ x in A n, H n x)
      atTop (𝓝 ((volume Ω * ∫⁻ y in cube 1 (0 : Sp N),
        W (F + fderiv ℝ φ y)) + 0)) := hint.add hrest
  have hfull : (fun n => ∫⁻ x in Ω, H n x) =ᶠ[atTop]
      fun n => (∫⁻ x in U n, H n x) + ∫⁻ x in A n, H n x := by
    filter_upwards [] with n
    exact hsplit n
  have hresult := hsumlim.congr' hfull.symm
  simpa [H, ε] using hresult

/-- The periodic grid correction has the expected vanishing amplitude everywhere. -/
theorem norm_periodicGridCopySum_le {m N : ℕ}
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    {M ε : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M) (hε : 0 < ε) (x : Sp N) :
    ‖periodicGridCopySum φ ε x‖ ≤ ε * M := by
  classical
  by_cases hx : ∃ z : Fin N → ℤ, x ∈ gridCell ε z
  · obtain ⟨z, hx⟩ := hx
    rw [periodicGridCopySum_eq_copy hK hzero hε z hx]
    have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
    simp only [Homogenization.zcopy, Homogenization.affMap, inv_inv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hM _) hε.le
  · have hout : x ∉ ⋃ z : Fin N → ℤ, gridCell ε z := by
      intro hx'
      obtain ⟨z, hxz⟩ := Set.mem_iUnion.1 hx'
      exact hx ⟨z, hxz⟩
    have hzero' : periodicGridCopySum φ ε x = 0 := by
      change (∑' z : Fin N → ℤ,
        Homogenization.zcopy φ ε (ε • Homogenization.zcast z) x) = 0
      apply Homogenization.tsum_cells_of_notMem
        (fun z y hy => Homogenization.zcopy_eq_zero hε
          (ε • Homogenization.zcast z) hzero hy)
      intro z hz
      exact hout (Set.mem_iUnion.2 ⟨z, hz⟩)
    rw [hzero', norm_zero]
    exact mul_nonneg hε.le ((norm_nonneg (φ 0)).trans (hM 0))

/-- The countable cell gluing is invariant under integer grid translations. -/
theorem periodicGridCopySum_periodic {m N : ℕ} {φ : Sp N → Tgt m}
    {ε : ℝ} (hε : 0 < ε) (k : Fin N → ℤ) (x : Sp N) :
    periodicGridCopySum φ ε (x + ε • Homogenization.zcast k) =
      periodicGridCopySum φ ε x := by
  classical
  have hzadd (z : Fin N → ℤ) :
      Homogenization.zcast (z + k) = Homogenization.zcast z + Homogenization.zcast k := by
    ext i
    simp [Homogenization.zcast]
  have hzsub (z : Fin N → ℤ) :
      Homogenization.zcast (z - k) = Homogenization.zcast z - Homogenization.zcast k := by
    ext i
    simp [Homogenization.zcast]
  have haff (z : Fin N → ℤ) :
      Homogenization.affMap ε (ε • Homogenization.zcast z)
          (x + ε • Homogenization.zcast k) =
        Homogenization.affMap ε (ε • Homogenization.zcast (z - k)) x := by
    simp only [Homogenization.affMap, smul_add, smul_smul, inv_mul_cancel₀ hε.ne',
      one_smul, hzsub]
    abel
  change (∑' z : Fin N → ℤ,
      Homogenization.zcopy φ ε (ε • Homogenization.zcast z)
        (x + ε • Homogenization.zcast k)) =
    ∑' z : Fin N → ℤ, Homogenization.zcopy φ ε
      (ε • Homogenization.zcast z) x
  have hterm (z : Fin N → ℤ) :
      Homogenization.zcopy φ ε (ε • Homogenization.zcast z)
        (x + ε • Homogenization.zcast k) =
      Homogenization.zcopy φ ε (ε • Homogenization.zcast (z - k)) x := by
    simp only [Homogenization.zcopy]
    rw [haff]
  calc
    _ = ∑' z : Fin N → ℤ, Homogenization.zcopy φ ε
          (ε • Homogenization.zcast (z - k)) x := by
            apply tsum_congr
            intro z
            exact hterm z
    _ = ∑' z : Fin N → ℤ, Homogenization.zcopy φ ε
          (ε • Homogenization.zcast z) x := by
            simpa [Equiv.addRight, sub_eq_add_neg] using
              (Equiv.addRight (-k)).tsum_eq
                (fun z : Fin N → ℤ => Homogenization.zcopy φ ε
                  (ε • Homogenization.zcast z) x)

/-- The gradient of the globally glued periodic corrector inherits the same lattice
periodicity wherever it is defined as a Fréchet derivative. -/
theorem fderiv_periodicGridCopySum_periodic {m N : ℕ}
    {φ : Sp N → Tgt m} {ε : ℝ} (hε : 0 < ε)
    (k : Fin N → ℤ) (x : Sp N) :
    fderiv ℝ (periodicGridCopySum φ ε)
      (x + ε • Homogenization.zcast k) =
    fderiv ℝ (periodicGridCopySum φ ε) x := by
  have hEq : (fun y : Sp N => periodicGridCopySum φ ε
      (y + ε • Homogenization.zcast k)) = periodicGridCopySum φ ε := by
    funext y
    exact periodicGridCopySum_periodic hε k y
  have hderiv := congrArg (fun f : Sp N → Tgt m => fderiv ℝ f x) hEq
  simpa only [fderiv_comp_add_right] using hderiv

/-- The gradient of a globally glued periodic corrector has mean zero on every microscopic
open cell. The cell boundaries are null, and on the open cell the correction is exactly one
rescaled zero-boundary copy. -/
theorem integral_fderiv_periodicGridCopySum_eq_zero {m N : ℕ}
    {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)))
    {ε : ℝ} (hε : 0 < ε) (z : Fin N → ℤ) :
    ∫ x in gridCell ε z, fderiv ℝ (periodicGridCopySum φ ε) x = 0 := by
  classical
  obtain ⟨⟨Kφ, hφLip⟩, hφzero⟩ := hφ
  let copy : Sp N → Tgt m :=
    Homogenization.zcopy φ ε (ε • Homogenization.zcast z)
  have hcopyLip : LipschitzWith Kφ copy :=
    Homogenization.zcopy_lipschitz hε (ε • Homogenization.zcast z) hφLip
  have hcopyZero : ∀ x ∉ gridCell ε z, copy x = 0 := by
    intro x hx
    exact Homogenization.zcopy_eq_zero hε (ε • Homogenization.zcast z) hφzero hx
  have hcopyCompact : HasCompactSupport copy :=
    HasCompactSupport.intro (Homogenization.isBounded_cube ε (ε • Homogenization.zcast z)).isCompact_closure
      (fun x hx => hcopyZero x (fun h => hx (subset_closure h)))
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  have hcopyMem :
      (copy, fderiv ℝ copy) ∈
        Homogenization.W1p0 (ENNReal.ofReal 1) (gridCell ε z) := by
    refine ⟨hcopyZero, hcopyLip.continuous.memLp_of_hasCompactSupport hcopyCompact,
      ?_, LipschitzWith.hasWeakGrad hcopyLip univ⟩
    exact (hcopyCompact.fderiv (𝕜 := ℝ)).memLp_of_bound
      (measurable_fderiv ℝ copy).aestronglyMeasurable Kφ
      (Filter.Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hcopyLip)
  have hcopyMean := Homogenization.W1p0.integral_grad_eq_zero
    (isOpen_cube ε (ε • Homogenization.zcast z))
    (Homogenization.isBounded_cube ε (ε • Homogenization.zcast z))
    (Homogenization.volume_frontier_cube ε (ε • Homogenization.zcast z)) hcopyMem
  have hderiv : ∀ x ∈ gridCell ε z,
      fderiv ℝ (periodicGridCopySum φ ε) x = fderiv ℝ copy x := by
    intro x hx
    have heq : periodicGridCopySum φ ε =ᶠ[nhds x] copy := by
      filter_upwards [(isOpen_cube ε (ε • Homogenization.zcast z)).mem_nhds hx]
        with y hy
      rw [periodicGridCopySum_eq_copy hφLip hφzero hε z hy]
    exact heq.fderiv_eq
  calc
    ∫ x in gridCell ε z, fderiv ℝ (periodicGridCopySum φ ε) x =
        ∫ x in gridCell ε z, fderiv ℝ copy x := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem
            (isOpen_cube ε (ε • Homogenization.zcast z)).measurableSet]
          intro x hx
          exact hderiv x hx
    _ = 0 := hcopyMean

/-- Every selected finite-grid cell still has zero mean correction gradient. This transfers the
periodic mean-zero identity to the finite gluing, which is the cancellation needed to test weak
convergence cell by cell. -/
theorem integral_fderiv_finiteGrid_gluing_eq_zero {m N : ℕ}
    {Λ : Finset (Fin N → ℤ)} {ε : ℝ} (hε : 0 < ε)
    {φ : Sp N → Tgt m} (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)))
    {g : Sp N → Tgt m} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
        (ε • Homogenization.zcast z) x)
    (z : Fin N → ℤ) (hz : z ∈ Λ) :
    ∫ x in gridCell ε z, fderiv ℝ g x = 0 := by
  classical
  obtain ⟨⟨Kφ, hφLip⟩, hφzero⟩ := hφ
  let c : Sp N := fun _ => (1 / 2 : ℝ)
  let ψ : Sp N → Tgt m := fun y => φ (y + c)
  have hshift : ∀ y, y + c ∈ unitCube N ↔ y ∈ cube 1 (0 : Sp N) := by
    intro y
    rw [unitCube_eq_cube_one_center]
    simp only [Homogenization.cube, Set.mem_pi, mem_univ, true_implies]
    constructor <;> intro h i
    · have hi := h i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
    · have hi := h i
      simp only [Set.mem_Ioo] at hi ⊢
      simp [c, Pi.add_apply] at hi ⊢
      constructor <;> linarith
  have hψLip : LipschitzWith Kφ ψ := by
    have hc : LipschitzWith 1 (fun y : Sp N => y + c) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp [dist_add_right]
    simpa only [Function.comp_def, ψ, mul_one] using hφLip.comp hc
  have hψzero : ∀ y ∉ cube 1 (0 : Sp N), ψ y = 0 := by
    intro y hy
    apply hφzero
    exact fun h => hy ((hshift y).1 h)
  have hψ : ψ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) :=
    ⟨⟨Kφ, hψLip⟩, hψzero⟩
  let per : Sp N → Tgt m := periodicGridCopySum ψ ε
  have hperMean := integral_fderiv_periodicGridCopySum_eq_zero hψ hε z
  have hlocal' : ∀ x ∈ gridCell ε z, g x = per x := by
    intro x hx
    rw [hlocal z hz x hx]
    exact (periodicGridCopySum_eq_copy hψLip hψzero hε z hx).symm
  have hderiv : ∀ x ∈ gridCell ε z, fderiv ℝ g x = fderiv ℝ per x := by
    intro x hx
    have heq : g =ᶠ[𝓝 x] per := by
      filter_upwards [(isOpen_cube ε (ε • Homogenization.zcast z)).mem_nhds hx]
        with y hy
      exact hlocal' y hy
    exact heq.fderiv_eq
  calc
    ∫ x in gridCell ε z, fderiv ℝ g x =
        ∫ x in gridCell ε z, fderiv ℝ per x := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem
            (isOpen_cube ε (ε • Homogenization.zcast z)).measurableSet]
          intro x hx
          exact hderiv x hx
    _ = 0 := hperMean

/-- A constant continuous-linear test also annihilates the gradient on each selected cell.
This is the cellwise cancellation used when approximating variable dual tests by constants. -/
theorem integral_const_test_fderiv_finiteGrid_gluing_eq_zero {m N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Λ : Finset (Fin N → ℤ)} {ε : ℝ} (hε : 0 < ε)
    {φ : Sp N → Tgt m} (hφ : φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)))
    {g : Sp N → Tgt m} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hlocal : ∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
      g x = Homogenization.zcopy
        (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
        (ε • Homogenization.zcast z) x)
    (z : Fin N → ℤ) (hz : z ∈ Λ)
    (L : Mat m N →L[ℝ] E)
    (hint : Integrable (fun x => fderiv ℝ g x)
      (volume.restrict (gridCell ε z))) :
    ∫ x in gridCell ε z, L (fderiv ℝ g x) = 0 := by
  rw [ContinuousLinearMap.integral_comp_comm L hint,
    integral_fderiv_finiteGrid_gluing_eq_zero hε hφ hg hlocal z hz]
  simp

/-- Strong `Lᵖ` convergence to zero of globally Lipschitz corrections implies distributional
convergence of their gradients against smooth compactly supported scalar tests. This is the
integration-by-parts step in the weak-gradient part of Ball--Murat recovery. -/
theorem tendsto_integral_smul_fderiv_of_eLpNorm_zero {m N : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hLip : ∀ n, LipschitzWith K (g n))
    (hMem : ∀ n, MemLp (g n) (ENNReal.ofReal p) volume)
    (hsmall : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) volume)
      atTop (𝓝 0))
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcs : HasCompactSupport ψ)
    (v : Sp N) :
    Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
      atTop (𝓝 0) := by
  let c : Sp N → ℝ := fun x => fderiv ℝ ψ x v
  have hc : Continuous c := by
    exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hccs : HasCompactSupport c := hψcs.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨r, hr⟩ := hccs.isCompact.isBounded.subset_closedBall (0 : Sp N)
  have hsupport : ∀ y, c y ≠ 0 → y ∈ Metric.closedBall (0 : Sp N) r := by
    intro y hy
    exact hr (subset_tsupport c (by simpa [Function.support] using hy))
  have hzero : MemLp (fun _ : Sp N => (0 : Tgt m)) (ENNReal.ofReal p) volume := by
    exact MemLp.zero
  have hsmall' : Tendsto (fun n => eLpNorm (g n - (fun _ => 0))
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmall
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    simp
  have hI : Tendsto (fun n => ∫ x, c x • g n x) atTop
      (𝓝 (∫ x, c x • (0 : Tgt m))) :=
    Homogenization.tendsto_integral_smul_of_eLpNorm hp hc hsupport hMem hzero hsmall'
  have hI0 : Tendsto (fun n => ∫ x, c x • g n x) atTop (𝓝 0) := by
    simpa using hI
  have hIBP (n : ℕ) :
      (∫ x, c x • g n x) = -(∫ x, ψ x • fderiv ℝ (g n) x v) := by
    have hw := (hLip n).hasWeakGrad (Set.univ : Set (Sp N)) ψ hψ hψcs
      (Set.subset_univ _) v
    simpa only [c] using hw
  have hneg : Tendsto (fun n => -(∫ x, c x • g n x)) atTop (𝓝 0) := by
    simpa using hI0.neg
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hneg
  filter_upwards [] with n
  rw [hIBP n]
  simp

set_option maxHeartbeats 1000000 in
/-- A globally defined Lipschitz corrector need not belong to `Lᵖ` on the whole space. For
compactly supported tests, however, a uniform amplitude bound tending to zero suffices: apply
integration by parts and estimate the corrector only on a compact ball containing the test's
derivative support. This is the distributional-gradient step for the all-cell periodic ansatz. -/
theorem tendsto_integral_smul_fderiv_of_glued_amplitude {m N : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hLip : ∀ n, LipschitzWith K (g n))
    (b : ℕ → ℝ) (hb : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    (hbound : ∀ n x, ‖g n x‖ ≤ b n)
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcs : HasCompactSupport ψ)
    (v : Sp N) :
    Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
  let c : Sp N → ℝ := fun x => fderiv ℝ ψ x v
  have hc : Continuous c := by
    exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hccs : HasCompactSupport c := hψcs.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨r, hr⟩ := hccs.isCompact.isBounded.subset_closedBall (0 : Sp N)
  let B : Set (Sp N) := Metric.closedBall (0 : Sp N) r
  have hsupport : ∀ y, c y ≠ 0 → y ∈ B := by
    intro y hy
    exact hr (subset_tsupport c (by simpa [Function.support] using hy))
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let μ : Measure (Sp N) := volume.restrict B
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hsmallμ : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound (μ := μ) (ENNReal.ofReal p) g b hb
      (fun n => Filter.Eventually.of_forall (hbound n))
  let gB : ℕ → Sp N → Tgt m := fun n => B.indicator (g n)
  have hb0 (n : ℕ) : 0 ≤ b n := le_trans (norm_nonneg (g n 0)) (hbound n 0)
  have hmem (n : ℕ) : MemLp (gB n) (ENNReal.ofReal p) volume := by
    rw [memLp_indicator_iff_restrict hBmeas]
    apply MemLp.of_le_mul (c := b n) (memLp_const (1 : ℝ))
      (hLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hsmall : Tendsto (fun n => eLpNorm (gB n) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmallμ
    filter_upwards [] with n
    rw [show eLpNorm (gB n) (ENNReal.ofReal p) volume =
      eLpNorm (g n) (ENNReal.ofReal p) (volume.restrict B) by
        exact eLpNorm_indicator_eq_eLpNorm_restrict hBmeas]
  have hzero : MemLp (fun _ : Sp N => (0 : Tgt m)) (ENNReal.ofReal p) volume :=
    MemLp.zero
  have hsmallDiff : Tendsto (fun n => eLpNorm
      (gB n - (fun _ : Sp N => (0 : Tgt m))) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmall
    filter_upwards [] with n
    congr 1
    ext x
    simp
  have hI : Tendsto (fun n => ∫ x, c x • gB n x) atTop (𝓝 0) := by
    have h := Homogenization.tendsto_integral_smul_of_eLpNorm hp hc hsupport hmem hzero hsmallDiff
    simpa using h
  have hI' : Tendsto (fun n => ∫ x, c x • g n x) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hI
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : c x = 0
    · simp [hx]
    · have hxB : x ∈ B := hsupport x hx
      simp [gB, hxB]
  have hIBP (n : ℕ) :
      (∫ x, c x • g n x) = -(∫ x, ψ x • fderiv ℝ (g n) x v) := by
    have hw := (hLip n).hasWeakGrad (Set.univ : Set (Sp N)) ψ hψ hψcs
      (Set.subset_univ _) v
    simpa only [c] using hw
  have hneg : Tendsto (fun n => -(∫ x, c x • g n x)) atTop (𝓝 0) := by
    simpa using hI'.neg
  apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hneg
  filter_upwards [] with n
  rw [hIBP n]
  simp

/-- The full periodic grid correctors have distributional gradients converging to zero. This
follows from their exact lattice periodicity and small global amplitude; the proof only uses the
compact-test estimate above and does not truncate the oscillations at `∂Ω`. -/
theorem tendsto_integral_smul_fderiv_periodicGridCopySum {m N : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0))
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψcs : HasCompactSupport ψ) (v : Sp N) :
    Tendsto (fun n => ∫ x, ψ x •
      fderiv ℝ (periodicGridCopySum φ (ε n)) x v) atTop (𝓝 0) := by
  exact tendsto_integral_smul_fderiv_of_glued_amplitude hp
    (fun n => lipschitz_periodicGridCopySum hK hzero (hε n))
    (fun n => ε n * M) hscale
    (fun n x => norm_periodicGridCopySum_le hK hzero hM (hε n) x)
    hψ hψcs v

/-- A uniformly vanishing family of Lipschitz corrections supported in one compact set satisfies
the distributional-gradient convergence hypothesis used above. This form applies directly to the
finite-grid competitors, whose supports all lie in `closure Ω`. -/
theorem tendsto_integral_smul_fderiv_of_compact_support_vanishing {m N : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {g : ℕ → Sp N → Tgt m} {K : Set (Sp N)} (hK : IsCompact K)
    {C : ℝ≥0} (hLip : ∀ n, LipschitzWith C (g n))
    (hsupp : ∀ n x, x ∉ K → g n x = 0)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hbound : ∀ n x, ‖g n x‖ ≤ b n)
    (hsmall : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (𝓝 0))
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcs : HasCompactSupport ψ)
    (v : Sp N) :
    Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hsmallK : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p)
      (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_zero_of_ae_bound (μ := volume.restrict K)
      (ENNReal.ofReal p) g b hsmall
    intro n
    exact Filter.Eventually.of_forall (hbound n)
  have hMem (n : ℕ) : MemLp (g n) (ENNReal.ofReal p) volume := by
    have hsupp' : HasCompactSupport (g n) :=
      HasCompactSupport.intro hK (fun x hx => hsupp n x hx)
    exact (hLip n).continuous.memLp_of_hasCompactSupport hsupp'
  have hsmallFull : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (l₂ := 𝓝 0) ?_ hsmallK
    filter_upwards [] with n
    have heq : eLpNorm (g n) (ENNReal.ofReal p) volume =
        eLpNorm (K.indicator (g n)) (ENNReal.ofReal p) volume := by
      apply eLpNorm_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hsupp n x hx]
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
  exact tendsto_integral_smul_fderiv_of_eLpNorm_zero hp hLip hMem hsmallFull
    hψ hψcs v

/-- Convergence of the two terms in the finite-cell energy decomposition when the cell
integrand and the affine background value are finite. -/
theorem tendsto_ENNReal_finiteGrid_energy_sum {E G A : ℝ≥0∞}
    {a b : ℕ → ℝ≥0∞} (hA : A ≠ ⊤) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 0)) (hE : E ≠ ⊤) (hG : G ≠ ⊤) :
    Tendsto (fun n => a n * E + b n * G) atTop (𝓝 (A * E)) := by
  have hfirst := ENNReal.Tendsto.mul ha (Or.inr hE) tendsto_const_nhds (Or.inr hA)
  have hsecond := ENNReal.Tendsto.mul hb (Or.inr hG) tendsto_const_nhds (Or.inr (by simp))
  have hsum := hfirst.add hsecond
  simpa using hsum

/-- Strong `Lᵖ` convergence implies weak convergence against every `Lᵖ` dual field. This is the
function-component estimate used for the affine part of the Ball--Murat sequence. -/
theorem tendsto_integral_clm_apply_of_eLpNorm_zero {α E : Type*}
    [MeasureSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {p q : ℝ≥0∞} [CompleteSpace E]
    [ENNReal.HolderTriple q p 1]
    {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) p μ)
    (hsmall : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0))
    {ℓ : α → E →L[ℝ] ℝ} (hℓ : MemLp ℓ q μ) :
    Tendsto (fun n => ∫ x, ℓ x (f n x) ∂μ) atTop (𝓝 0) := by
  have hℓtop : eLpNorm ℓ q μ ≠ ⊤ := hℓ.eLpNorm_lt_top.ne
  have hprodlim : Tendsto (fun n => eLpNorm ℓ q μ * eLpNorm (f n) p μ)
      atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) hsmall
      (Or.inr hℓtop)
    simpa using hh
  have hbound (n : ℕ) : edist (∫ x, ℓ x (f n x) ∂μ) 0 ≤
      eLpNorm ℓ q μ * eLpNorm (f n) p μ := by
    have hprodMem : MemLp (fun x => ℓ x (f n x)) 1 μ := by
      refine MemLp.of_bilin (fun L : E →L[ℝ] ℝ => fun z : E => L z) 1 hℓ (hf n)
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hℓ.1 (hf n).1) ?_
      · filter_upwards [] with x
        have hx := (ℓ x).le_opNorm (f n x)
        rw [one_mul]
        exact_mod_cast hx
    have hint : Integrable (fun x => ℓ x (f n x)) μ := memLp_one_iff_integrable.mp hprodMem
    have hI : ‖∫ x, ℓ x (f n x) ∂μ‖ₑ ≤ ∫⁻ x, ‖ℓ x (f n x)‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ℓ x (f n x))
    have hLp : eLpNorm (fun x => ℓ x (f n x)) 1 μ ≤
        eLpNorm ℓ q μ * eLpNorm (f n) p μ := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := q) (q := p) (r := 1)
        hℓ.1 (hf n).1 (fun L : E →L[ℝ] ℝ => fun z : E => L z) 1
        (Filter.Eventually.of_forall fun x => by
          have hx := (ℓ x).le_opNorm (f n x)
          rw [one_mul]
          exact_mod_cast hx)
    calc
      edist (∫ x, ℓ x (f n x) ∂μ) 0
          = ‖∫ x, ℓ x (f n x) ∂μ‖₊ := by
        rw [edist_dist, dist_zero_right]
        rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
        rfl
      _ ≤ ∫⁻ x, ‖ℓ x (f n x)‖₊ ∂μ := by simpa [enorm_eq_nnnorm] using hI
      _ = eLpNorm (fun x => ℓ x (f n x)) 1 μ := by
        symm
        exact eLpNorm_one_eq_lintegral_enorm
      _ ≤ eLpNorm ℓ q μ * eLpNorm (f n) p μ := hLp
  have hEdist : Tendsto (fun n => edist (∫ x, ℓ x (f n x) ∂μ) 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprodlim
      (fun _ => zero_le) hbound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : ENNReal.ofReal ε > 0 := ENNReal.ofReal_pos.mpr hε
  have hevent : ∀ᶠ n in atTop, edist (∫ x, ℓ x (f n x) ∂μ) 0 < ENNReal.ofReal ε :=
    hEdist.eventually (Iio_mem_nhds hε')
  filter_upwards [hevent] with n hn
  have hn' : ENNReal.ofReal (dist (∫ x, ℓ x (f n x) ∂μ) 0) < ENNReal.ofReal ε := by
    simpa [edist_dist] using hn
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn'

/-- Hölder's inequality bounds an integral of a duality pairing by the two `Lᵖ` seminorms. This
is the uniform error estimate used to pass from smooth dual fields to arbitrary `Lᵠ` tests. -/
theorem edist_integral_clm_apply_le_eLpNorm_mul {α E : Type*}
    [MeasureSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {p q : ℝ≥0∞} [CompleteSpace E] [ENNReal.HolderTriple q p 1]
    {f : α → E} (hf : MemLp f p μ) {ℓ : α → E →L[ℝ] ℝ} (hℓ : MemLp ℓ q μ) :
    edist (∫ x, ℓ x (f x) ∂μ) 0 ≤ eLpNorm ℓ q μ * eLpNorm f p μ := by
  have hprodMem : MemLp (fun x => ℓ x (f x)) 1 μ := by
    refine MemLp.of_bilin (fun L : E →L[ℝ] ℝ => fun z : E => L z) 1 hℓ hf
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hℓ.1 hf.1) ?_
    filter_upwards [] with x
    have hx := (ℓ x).le_opNorm (f x)
    rw [one_mul]
    exact_mod_cast hx
  have hint : Integrable (fun x => ℓ x (f x)) μ := memLp_one_iff_integrable.mp hprodMem
  have hI : ‖∫ x, ℓ x (f x) ∂μ‖ₑ ≤ ∫⁻ x, ‖ℓ x (f x)‖ₑ ∂μ :=
    enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ℓ x (f x))
  have hLp : eLpNorm (fun x => ℓ x (f x)) 1 μ ≤ eLpNorm ℓ q μ * eLpNorm f p μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := q) (q := p) (r := 1)
      hℓ.1 hf.1 (fun L : E →L[ℝ] ℝ => fun z : E => L z) 1
      (Filter.Eventually.of_forall fun x => by
        have hx := (ℓ x).le_opNorm (f x)
        rw [one_mul]
        exact_mod_cast hx)
  calc
    edist (∫ x, ℓ x (f x) ∂μ) 0 = ‖∫ x, ℓ x (f x) ∂μ‖₊ := by
      rw [edist_dist, dist_zero_right]
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      rfl
    _ ≤ ∫⁻ x, ‖ℓ x (f x)‖₊ ∂μ := by simpa [enorm_eq_nnnorm] using hI
    _ = eLpNorm (fun x => ℓ x (f x)) 1 μ := by
      symm
      exact eLpNorm_one_eq_lintegral_enorm
    _ ≤ eLpNorm ℓ q μ * eLpNorm f p μ := hLp

/-- Strong convergence to zero in `Lᵖ` implies the corresponding weak convergence against every
Hölder-dual test on a restricted Lebesgue measure. -/
theorem weakLpTendsto_zero_of_eLpNorm_zero {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} {f : ℕ → Sp N → Tgt m}
    (hf : ∀ n, MemLp (f n) p (volume.restrict Ω))
    (hsmall : Tendsto (fun n => eLpNorm (f n) p (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto p Ω f 0 := by
  intro q ℓ hconj hℓ
  letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
  simpa using tendsto_integral_clm_apply_of_eLpNorm_zero hf hsmall hℓ

/-- A globally Lipschitz map has an Lp derivative on every bounded domain, with the usual
uniform bound. This is the boundedness input for extending distributional convergence of the
finite-grid gradients to all Lq dual tests. -/
theorem memLp_fderiv_of_lipschitz_bounded_domain {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩb : Bornology.IsBounded Ω)
    {g : Sp N → Tgt m} {K : ℝ≥0} (hg : LipschitzWith K g) :
    MemLp (fderiv ℝ g) p (volume.restrict Ω) := by
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  apply MemLp.of_le_mul (c := (K : ℝ)) (memLp_const (1 : ℝ))
    (measurable_fderiv ℝ g).aestronglyMeasurable
  filter_upwards [] with x
  have hx := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hg
  simpa using hx

/-- The same Lipschitz bound gives a uniform `Lᵖ` seminorm estimate for gradients on a bounded
domain. This is the quantitative bound needed to extend distributional convergence from smooth
tests to the full dual space. -/
theorem eLpNorm_fderiv_le_of_lipschitz_bounded_domain {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} (hΩb : Bornology.IsBounded Ω)
    {g : Sp N → Tgt m} {K : ℝ≥0} (hg : LipschitzWith K g) :
    eLpNorm (fderiv ℝ g) p (volume.restrict Ω) ≤
      ENNReal.ofReal (K : ℝ) *
        eLpNorm (fun _ : Sp N => (1 : ℝ)) p (volume.restrict Ω) := by
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hconst : MemLp (fun _ : Sp N => (1 : ℝ)) p (volume.restrict Ω) :=
    memLp_const_enorm (c := (1 : ℝ)) (by simp)
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      ‖fderiv ℝ g x‖ ≤ (K : ℝ) * ‖(1 : ℝ)‖ := by
    filter_upwards [] with x
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hg
  simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul hae p

/-- A bounded domain admits a global smooth compactly supported multiplier equal to one on the
domain. It lets smooth approximations of dual fields be converted into compactly supported test
fields without changing their values on `Ω`. -/
theorem exists_smooth_compact_cutoff_eq_one_of_bounded_domain {N : ℕ}
    {Ω : Set (Sp N)} (hΩb : Bornology.IsBounded Ω) :
    ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ Ω, χ x = 1 := by
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : Sp N)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  let χ : ContDiffBump (0 : Sp N) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_⟩
  intro x hx
  apply χ.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' := hR₀ hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  change ‖x‖ ≤ max R₀ 0 + 1
  exact (hx'.trans (by linarith [le_max_left R₀ 0]))

/-- A continuous function on a finite-dimensional Euclidean space can be approximated uniformly
on any prescribed compact set by a globally smooth function. This is the compact-convergence
density theorem for smooth maps, in a form suited to approximating the dual tests. -/
theorem exists_contDiff_approx_on_compact {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Sp N → E} (hf : Continuous f) {K : Set (Sp N)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sp N → E, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ x ∈ K, dist (g x) (f x) < ε := by
  let fC : C(Sp N, E) := ⟨f, hf⟩
  have hmem : fC ∈ closure {g : C(Sp N, E) | ContDiff ℝ (⊤ : ℕ∞) g} :=
    ContinuousMap.dense_setOfPred_contDiff fC
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)] at hmem
  simp only [Prod.forall, mem_ofPred_eq, and_imp] at hmem
  obtain ⟨g, hg, hclose⟩ := hmem K ε hK hε
  exact ⟨g, hg, fun x hx => hclose x hx⟩

/-- Smooth compactly supported fields are dense in finite `Lᵠ` on bounded open domains.
The construction first uses regularity of restricted Lebesgue measure to get a continuous
compactly supported approximant, then smooths it uniformly on `closure Ω` and multiplies by the
cutoff equal to one there. -/
theorem exists_contDiff_compactSupport_eLp_approx {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Sp N)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    {f : Sp N → E} (hf : MemLp f q (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Sp N → E, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (f - ψ) q (volume.restrict Ω) < ENNReal.ofReal ε := by
  classical
  let μ : Measure (Sp N) := volume.restrict Ω
  have hμtop : μ Set.univ ≠ ⊤ := by
    change (volume.restrict Ω) Set.univ ≠ ⊤
    rw [Measure.restrict_apply_univ Ω]
    exact hΩb.measure_lt_top.ne
  haveI : Measure.Regular μ := Measure.Regular.restrict_of_measure_ne_top
    (μ := volume) hΩb.measure_lt_top.ne
  haveI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμtop⟩
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 3)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδne : δ ≠ 0 := hδpos.ne'
  obtain ⟨f₀, hf₀cs, hf₀err, hf₀cont, hf₀mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hqtop hδne
  obtain ⟨χ, hχsmooth, hχcs, hχone⟩ :=
    exists_smooth_compact_cutoff_eq_one_of_bounded_domain hΩb
  let K : Set (Sp N) := closure Ω
  have hK : IsCompact K := hΩb.isCompact_closure
  have hscale : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmooth : ∀ n : ℕ, ∃ ψ : Sp N → E,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ∀ x ∈ K, dist (ψ x) (f₀ x) < 1 / ((n : ℝ) + 1) := by
    intro n
    exact exists_contDiff_approx_on_compact hf₀cont hK (by positivity)
  choose ψ hψsmooth hψapprox using hsmooth
  let θ : ℕ → Sp N → E := fun n x => χ x • ψ n x
  have hθsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (θ n) :=
    hχsmooth.smul (hψsmooth n)
  have hθcs (n : ℕ) : HasCompactSupport (θ n) :=
    hχcs.smul_right (f' := ψ n)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ,
      ‖f₀ x - θ n x‖ ≤ 1 / ((n : ℝ) + 1) := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    have hxK : x ∈ K := subset_closure hx
    change ‖f₀ x - χ x • ψ n x‖ ≤ _
    rw [hχone x hx, one_smul]
    simpa [dist_eq_norm, norm_sub_rev] using (hψapprox n x hxK).le
  have hsmall : Tendsto (fun n => eLpNorm (fun x => f₀ x - θ n x) q μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_bound q (fun n x => f₀ x - θ n x)
      (fun n => 1 / ((n : ℝ) + 1)) hscale hbound
  have hδevent : ∀ᶠ n in atTop,
      eLpNorm (fun x => f₀ x - θ n x) q μ < δ :=
    hsmall.eventually (Iio_mem_nhds hδpos)
  obtain ⟨n, hn⟩ := hδevent.exists
  have hθmeas : AEStronglyMeasurable (θ n) μ := (hθsmooth n).continuous.aestronglyMeasurable
  have hf₀meas : AEStronglyMeasurable f₀ μ := hf₀mem.aestronglyMeasurable
  have hadd : f - θ n = (f - f₀) + (f₀ - θ n) := by
    funext x
    symm
    exact sub_add_sub_cancel (f x) (f₀ x) (θ n x)
  have hdiffmem : MemLp (f - f₀) q μ := hf.sub hf₀mem
  have hfin : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨θ n, hθsmooth n, hθcs n, ?_⟩
  calc
    eLpNorm (f - θ n) q μ = eLpNorm ((f - f₀) + (f₀ - θ n)) q μ := by rw [hadd]
    _ ≤ eLpNorm (f - f₀) q μ + eLpNorm (f₀ - θ n) q μ :=
      eLpNorm_add_le (hf.aestronglyMeasurable.sub hf₀meas) (hf₀meas.sub hθmeas) hq1
    _ < δ + δ := ENNReal.add_lt_add_of_le_of_lt hdiffmem.eLpNorm_lt_top.ne hf₀err hn
    _ < ENNReal.ofReal ε := by
      have hreal : ε / 3 + ε / 3 < ε := by linarith
      change ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) < ENNReal.ofReal ε
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hreal

/-- An affine map plus a globally Lipschitz correction defines a `W^{1,p}` map on a bounded
open domain, with the expected gradient. -/
theorem exists_W1p_affine_add_lipschitz {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Tgt m) (A : Mat m N) (x₀ : Sp N)
    (g : Sp N → Tgt m) {K : ℝ≥0} (hg : LipschitzWith K g) :
    ∃ u : W1p N m p Ω,
      u.toFun = Homogenization.affineMap a A x₀ + g ∧
      u.grad = fun x => A + fderiv ℝ g x := by
  classical
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let u₀ : W1p N m p Ω := {
    toFun := Homogenization.affineMap a A x₀
    grad := fun _ => A
    memLp := Homogenization.memLp_affineMap hΩb a A x₀ p
    memLp_grad := memLp_const A
    weak := Homogenization.hasWeakGrad_affineMap Ω a A x₀
  }
  let u := u₀.addLip hΩo hΩb g hg
  exact ⟨u, rfl, rfl⟩

/-- A finite interior-grid version of the oscillating ansatz. It is an admissible `W^{1,p}`
competitor, has amplitude `O(ε)`, agrees with a rescaled corrector on every selected cell, and
vanishes outside their union. Choosing all cells whose closures lie in `Ω` is the boundary-layer
construction used in the periodic recovery proof. -/
theorem exists_finiteGrid_W1p_perturbation {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m)
    {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) (Λ : Finset (Fin N → ℤ))
    (hΛdisj : ∀ z ∈ Λ, ∀ z' ∈ Λ, z ≠ z' →
      Disjoint (gridCell ε z) (gridCell ε z'))
    (hΛinside : ∀ z ∈ Λ, gridCell ε z ⊆ Ω) :
    ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      LipschitzWith K g ∧
      (∀ z ∈ Λ, ∀ x ∈ gridCell ε z,
        g x = Homogenization.zcopy
          (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) ε
          (ε • Homogenization.zcast z) x) ∧
      (∀ x ∉ ⋃ z ∈ Λ, gridCell ε z, g x = 0) ∧
      (∀ x, ‖g x‖ ≤ ε * M) ∧
      (⋃ z ∈ Λ, gridCell ε z) ⊆ Ω ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x := by
  classical
  obtain ⟨g, hgLip, hlocal, hout, hbound⟩ :=
    exists_lipschitz_glued_gridCopies hK hzero hM hε Λ hΛdisj
  obtain ⟨u, huFun, huGrad⟩ :=
    exists_W1p_affine_add_lipschitz (p := p) hΩo hΩb (0 : Tgt m) F 0 g hgLip
  exact ⟨g, u, hgLip, hlocal, hout, hbound,
    Set.iUnion₂_subset fun z hz => hΛinside z hz, huFun, huGrad⟩

/-- The all-cell periodic corrector gives the Ball--Murat oscillating ansatz as a genuine
`W^{1,p}` map on every bounded open domain. Its function perturbation is uniformly `O(ε)`, while
its weak gradient is represented by the derivative of the globally Lipschitz periodic gluing. -/
theorem exists_periodicGrid_W1p_perturbation {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0}
    (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      g = periodicGridCopySum φ ε ∧ LipschitzWith K g ∧
      (∀ x, ‖g x‖ ≤ ε * M) ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x := by
  let g : Sp N → Tgt m := periodicGridCopySum φ ε
  have hgLip : LipschitzWith K g := lipschitz_periodicGridCopySum hK hzero hε
  obtain ⟨u, huFun, huGrad⟩ :=
    exists_W1p_affine_add_lipschitz (p := p) hΩo hΩb (0 : Tgt m) F 0 g hgLip
  exact ⟨g, u, rfl, hgLip, norm_periodicGridCopySum_le hK hzero hM hε,
    huFun, huGrad⟩

/-- Choosing the interior cells at each mesh size gives a sequence of admissible competitors whose
function parts converge strongly to the affine map. The gradient and energy conclusions are kept
separate: this lemma isolates the amplitude estimate needed in the Ball--Murat argument. -/
theorem exists_finiteGrid_recovery_sequence_strong_function {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧
      (∀ n x, x ∉ Ω → g n x = 0) ∧
      Tendsto (fun n => eLpNorm (fun x => g n x) p (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let Λ : ℕ → Finset (Fin N → ℤ) := fun n =>
    (Homogenization.finite_gridCells (hε n) hΩb).toFinset
  have hdisj (n : ℕ) : ∀ z ∈ Λ n, ∀ z' ∈ Λ n, z ≠ z' →
      Disjoint (gridCell (ε n) z) (gridCell (ε n) z') := by
    intro z hz z' hz' hzz'
    exact gridCell_disjoint (hε n) hzz'
  have hinside (n : ℕ) : ∀ z ∈ Λ n, gridCell (ε n) z ⊆ Ω := by
    intro z hz x hx
    exact (Homogenization.finite_gridCells (hε n) hΩb).mem_toFinset.mp hz (subset_closure hx)
  have hex (n : ℕ) : ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      LipschitzWith K g ∧
      (∀ z ∈ Λ n, ∀ x ∈ gridCell (ε n) z,
        g x = Homogenization.zcopy
          (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) (ε n)
          (ε n • Homogenization.zcast z) x) ∧
      (∀ x ∉ ⋃ z ∈ Λ n, gridCell (ε n) z, g x = 0) ∧
      (∀ x, ‖g x‖ ≤ ε n * M) ∧
      (⋃ z ∈ Λ n, gridCell (ε n) z) ⊆ Ω ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x := by
    exact exists_finiteGrid_W1p_perturbation (p := p) hΩo hΩb F φ hK hzero M hM
      (hε n) (Λ n) (hdisj n) (hinside n)
  choose g u hgLip hlocal hout hbound hUΩ hfun hgrad using hex
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hsmall : Tendsto (fun n => eLpNorm (g n) p (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_glued_amplitude (μ := volume.restrict Ω) p g ε M hscale
    (fun n => Filter.Eventually.of_forall (hbound n))
  have hzeroOutside (n : ℕ) (x : Sp N) (hx : x ∉ Ω) : g n x = 0 := by
    apply hout n x
    intro hxU
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxU
    exact hx (hinside n z hz hxz)
  exact ⟨u, g, hgLip, hfun, hgrad, hbound, hzeroOutside, hsmall⟩

/-- The finite-grid correction in the Ball--Murat ansatz converges weakly to zero in `Lᵖ`.
This records the function component in precisely the dual-test formulation used by
`WeakW1pTendsto`; its proof only needs the already established uniform amplitude bound. -/
theorem weakLpTendsto_zero_of_strong_recovery_component {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} {g : ℕ → Sp N → Tgt m}
    (hMem : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hsmall : Tendsto (fun n => eLpNorm (g n) p (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto p Ω g 0 :=
  weakLpTendsto_zero_of_eLpNorm_zero hMem hsmall

/-- Adding a fixed Lp function preserves weak convergence, in the dual-test definition used here.
The proof establishes the product integrability needed to split each Bochner integral. -/
theorem weakLpTendsto_add_const_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} {g : ℕ → Sp N → E} {c : Sp N → E}
    (hc : MemLp c p (volume.restrict Ω))
    (hgm : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hg : WeakLpTendsto p Ω g 0) :
    WeakLpTendsto p Ω (fun n x => c x + g n x) c := by
  intro q ℓ hconj hℓ
  letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
  have hprod (f : Sp N → E) (hf : MemLp f p (volume.restrict Ω)) :
      Integrable (fun x => ℓ x (f x)) (volume.restrict Ω) := by
    have hmem : MemLp (fun x => ℓ x (f x)) 1 (volume.restrict Ω) := by
      refine MemLp.of_bilin (fun L : E →L[ℝ] ℝ => fun z : E => L z)
        1 hℓ hf
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          hℓ.1 hf.1) ?_
      filter_upwards [] with x
      have hx := (ℓ x).le_opNorm (f x)
      rw [one_mul]
      exact_mod_cast hx
    exact memLp_one_iff_integrable.mp hmem
  have hconstInt := hprod c hc
  have hzeroInt (n : ℕ) := hprod (g n) (hgm n)
  have hzeroT := hg q ℓ hconj hℓ
  have hconstT : Tendsto (fun _ : ℕ => ∫ x in Ω, ℓ x (c x)) atTop
      (𝓝 (∫ x in Ω, ℓ x (c x))) := tendsto_const_nhds
  have hsumT := hconstT.add hzeroT
  have heq : (fun n => ∫ x in Ω, ℓ x (c x + g n x)) =
      fun n => (∫ x in Ω, ℓ x (c x)) + (∫ x in Ω, ℓ x (g n x)) := by
    funext n
    calc
      ∫ x in Ω, ℓ x (c x + g n x) =
          ∫ x in Ω, (ℓ x) (c x) + (ℓ x) (g n x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact map_add (ℓ x) (c x) (g n x)
      _ = _ := integral_add hconstInt (hzeroInt n)
  rw [heq]
  simpa using hsumT

/-- The sum of two weakly null `Lᵖ` sequences is weakly null. This is the linearity step used
when comparing the periodic ansatz with its finite-cell truncation. -/
theorem weakLpTendsto_add_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    {f g : ℕ → Sp N → E}
    (hfMem : ∀ n, MemLp (f n) p (volume.restrict Ω))
    (hgMem : ∀ n, MemLp (g n) p (volume.restrict Ω))
    (hf : WeakLpTendsto p Ω f 0) (hg : WeakLpTendsto p Ω g 0) :
    WeakLpTendsto p Ω (fun n x => f n x + g n x) 0 := by
  intro q ℓ hconj hℓ
  letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
  have hprod (v : ℕ → Sp N → E) (hv : ∀ n, MemLp (v n) p (volume.restrict Ω))
      (n : ℕ) : Integrable (fun x => ℓ x (v n x)) (volume.restrict Ω) := by
    have hmem : MemLp (fun x => ℓ x (v n x)) 1 (volume.restrict Ω) := by
      refine MemLp.of_bilin (fun L : E →L[ℝ] ℝ => fun z : E => L z)
        1 hℓ (hv n)
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          hℓ.1 (hv n).1) ?_
      filter_upwards [] with x
      have hx := (ℓ x).le_opNorm (v n x)
      rw [one_mul]
      exact_mod_cast hx
    exact memLp_one_iff_integrable.mp hmem
  have hsum := (hf q ℓ hconj hℓ).add (hg q ℓ hconj hℓ)
  have heq : (fun n => ∫ x in Ω, ℓ x (f n x + g n x)) =
      fun n => (∫ x in Ω, ℓ x (f n x)) + (∫ x in Ω, ℓ x (g n x)) := by
    funext n
    calc
      ∫ x in Ω, ℓ x (f n x + g n x) =
          ∫ x in Ω, ℓ x (f n x) + ℓ x (g n x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact map_add (ℓ x) (f n x) (g n x)
      _ = _ := integral_add (hprod f hfMem n) (hprod g hgMem n)
  rw [heq]
  simpa using hsum

/-- The actual functions in the finite-grid recovery sequence converge weakly to the affine
background in Lp(Ω). This completes the function half of the W1p convergence statement. -/
theorem exists_finiteGrid_recovery_sequence_function_weak_affine {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧
      WeakLpTendsto p Ω (fun n x => (u n).toFun x) (Homogenization.affineMap 0 F 0) := by
  obtain ⟨u, g, hgLip, hfun, hgrad, hbound, _hsupport, hsmall⟩ :=
    exists_finiteGrid_recovery_sequence_strong_function (p := p) hΩo hΩb F φ hK hzero
      M hM hM0 ε hε hscale
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hgm (n : ℕ) : MemLp (g n) p (volume.restrict Ω) := by
    apply MemLp.of_le_mul (c := ε n * M) (memLp_const (1 : ℝ))
      (hgLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hc : MemLp (Homogenization.affineMap 0 F 0) p (volume.restrict Ω) :=
    Homogenization.memLp_affineMap hΩb 0 F 0 p
  have hgweak := weakLpTendsto_zero_of_eLpNorm_zero hgm hsmall
  have hsum := weakLpTendsto_add_const_of_zero hc hgm hgweak
  refine ⟨u, g, hgLip, hfun, hgrad, hbound, ?_⟩
  simpa [hfun] using hsum

/-- The untruncated periodic ansatz has a weakly convergent function component on every bounded
open domain. Unlike the finite-grid construction, its correction is defined on the whole space;
the amplitude estimate alone gives strong, hence weak, convergence of the function values. -/
theorem exists_periodicGrid_recovery_sequence_weak_function {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧
      WeakLpTendsto p Ω (fun n x => (u n).toFun x) (Homogenization.affineMap 0 F 0) := by
  classical
  let hex (n : ℕ) : ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      g = periodicGridCopySum φ (ε n) ∧ LipschitzWith K g ∧
      (∀ x, ‖g x‖ ≤ ε n * M) ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x :=
    exists_periodicGrid_W1p_perturbation hΩo hΩb F φ hK hzero M hM (hε n)
  choose g u hgeq hgLip hbound hfun hgrad using hex
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hmem (n : ℕ) : MemLp (g n) p μ := by
    apply MemLp.of_le_mul (c := ε n * M) (memLp_const (1 : ℝ))
      (hgLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  have hsmall : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_glued_amplitude (μ := μ) p g ε M hscale
      (fun n => Filter.Eventually.of_forall (hbound n))
  have hweakG : WeakLpTendsto p Ω g 0 :=
    weakLpTendsto_zero_of_strong_recovery_component hmem hsmall
  have hconst : MemLp (Homogenization.affineMap 0 F 0) p μ :=
    Homogenization.memLp_affineMap hΩb 0 F 0 p
  have hweak := weakLpTendsto_add_const_of_zero hconst hmem hweakG
  refine ⟨u, g, hgLip, hfun, hgrad, hbound, ?_⟩
  simpa [hfun] using hweak

/-- For finite real exponents, the finite-grid corrections also converge distributionally at the
gradient level against every smooth compactly supported scalar test and every fixed direction.
The support is contained in the bounded domain, so the previously proved integration-by-parts
lemma applies with one common compact set. -/
theorem exists_finiteGrid_recovery_sequence_distributional_gradient {m N : ℕ} {r : ℝ}
    {Ω : Set (Sp N)} (hr : 1 ≤ r) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧
      (∀ ψ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
          atTop (𝓝 0)) := by
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal hr⟩
  obtain ⟨u, g, hgLip, hfun, hgrad, hbound, hsupport, hsmall⟩ :=
    exists_finiteGrid_recovery_sequence_strong_function
      (p := ENNReal.ofReal r) hΩo hΩb F φ hK hzero M hM hM0 ε hε hscale
  have hdist (ψ : Sp N → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hψcs : HasCompactSupport ψ) (v : Sp N) :
      Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v) atTop (𝓝 0) := by
    have hsupp (n : ℕ) (x : Sp N) (hx : x ∉ closure Ω) : g n x = 0 := by
      apply hsupport n x
      intro hxΩ
      exact hx (subset_closure hxΩ)
    exact tendsto_integral_smul_fderiv_of_compact_support_vanishing
      (p := r) hr (hK := hΩb.isCompact_closure) (hLip := hgLip)
      hsupp (fun n => ε n * M) (fun n => mul_nonneg (le_of_lt (hε n)) hM0)
      hbound hscale hψ hψcs v
  exact ⟨u, g, hgLip, hfun, hgrad, hbound, hdist⟩

/-- Distributional convergence of the gradients also holds after applying a fixed scalar-valued
continuous linear functional to the derivative. The compactly supported smooth multiplier makes
the product integrable, and continuity of the functional lets it pass through the Bochner
integral. -/
theorem tendsto_integral_clm_smul_fderiv_of_distributional_gradient
    {m N : ℕ} {g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hLip : ∀ n, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcs : HasCompactSupport ψ)
    (v : Sp N) (L : Tgt m →L[ℝ] ℝ) :
    Tendsto (fun n => ∫ x, ψ x * L (fderiv ℝ (g n) x v)) atTop (𝓝 0) := by
  have hInt (n : ℕ) : Integrable (fun x => ψ x • fderiv ℝ (g n) x v) := by
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψcs
    rw [← memLp_one_iff_integrable]
    refine (hψcs.smul_right (f' := fun y => fderiv ℝ (g n) y v)).memLp_of_bound ?_
      (Cψ * (K * ‖v‖)) ?_
    · exact hψ.continuous.aestronglyMeasurable.smul
        ((measurable_fderiv_apply_const ℝ (g n) v).aestronglyMeasurable)
    · filter_upwards [] with y
      change ‖ψ y • fderiv ℝ (g n) y v‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (hCψ y)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (norm_fderiv_le_of_lipschitz ℝ (hLip n)) (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hCψ y))
  have hcomp : Tendsto
      (fun n => L (∫ x, ψ x • fderiv ℝ (g n) x v)) atTop (𝓝 (L 0)) :=
    (L.continuous.tendsto (0 : Tgt m)).comp (hDist ψ hψ hψcs v)
  have heq (n : ℕ) :
      L (∫ x, ψ x • fderiv ℝ (g n) x v) =
        ∫ x, ψ x * L (fderiv ℝ (g n) x v) := by
    calc
      L (∫ x, ψ x • fderiv ℝ (g n) x v) =
          ∫ x, L (ψ x • fderiv ℝ (g n) x v) := (L.integral_comp_comm (hInt n)).symm
      _ = ∫ x, ψ x * L (fderiv ℝ (g n) x v) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact map_smul L (ψ x) (fderiv ℝ (g n) x v)
  have hcomp' := hcomp.congr' (Filter.Eventually.of_forall fun n => heq n)
  simpa using hcomp'

/-- Every matrix is the finite sum of its scalar entries times the corresponding rank-one
coordinate matrices. This explicit basis expansion is used to reduce dual tests on gradients to
the scalar directional tests in the distributional convergence lemma. -/
theorem mat_eq_sum_rankOne_coords {m N : ℕ} (A : Mat m N) :
    A = ∑ ij : Fin m × Fin N,
      matCoordEquiv m N A ij •
        Homogenization.rankOne (Pi.single ij.1 (1 : ℝ)) (Pi.single ij.2 (1 : ℝ)) := by
  apply (matCoordEquiv m N).injective
  rw [map_sum]
  simp_rw [map_smul]
  ext ij
  rw [Fintype.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ij]
  · rw [Homogenization.matCoordEquiv_rankOne]
    simp
  · intro x hx hxne
    rw [Homogenization.matCoordEquiv_rankOne]
    have hx' : x.1 ≠ ij.1 ∨ x.2 ≠ ij.2 := by
      rcases eq_or_ne x.1 ij.1 with h1 | h1
      · right
        intro h2
        exact hxne (Prod.ext h1 h2)
      · exact Or.inl h1
    rcases hx' with h1 | h2
    · simp [h1]
    · simp [h2]
  · simp

/-- A continuous linear functional on the matrix space is determined by the matrix coordinates;
this is the corresponding scalar expansion of its action. -/
theorem clm_apply_eq_sum_rankOne_coords {m N : ℕ}
    (L : Mat m N →L[ℝ] ℝ) (A : Mat m N) :
    L A = ∑ ij : Fin m × Fin N,
      matCoordEquiv m N A ij *
        L (Homogenization.rankOne (Pi.single ij.1 (1 : ℝ)) (Pi.single ij.2 (1 : ℝ))) := by
  calc
    L A = L (∑ ij : Fin m × Fin N,
        matCoordEquiv m N A ij •
          Homogenization.rankOne (Pi.single ij.1 (1 : ℝ)) (Pi.single ij.2 (1 : ℝ))) :=
      congrArg L (mat_eq_sum_rankOne_coords A)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- A smooth compactly supported field of linear functionals on matrices has vanishing pairing
with the finite-grid gradients whenever all scalar directional distributional tests vanish. The
finite-dimensional matrix expansion is made explicit, so this lemma is the bridge from scalar
distributional convergence to smooth dual-field tests. -/
theorem tendsto_integral_smooth_matrixField_of_distributional_gradient
    {m N : ℕ} {g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hLip : ∀ n, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    (Ψ : Sp N → Mat m N →L[ℝ] ℝ)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨcs : HasCompactSupport Ψ) :
    (∀ n, Integrable (fun x => Ψ x (fderiv ℝ (g n) x))) ∧
      Tendsto (fun n => ∫ x, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
  classical
  let out : Fin m → Tgt m →L[ℝ] ℝ := ContinuousLinearMap.proj
  let c : Fin m × Fin N → Sp N → ℝ := fun ij x =>
    Ψ x (Homogenization.rankOne (Pi.single ij.1 (1 : ℝ)) ((Pi.single ij.2 (1 : ℝ) : Sp N)))
  have hc (ij : Fin m × Fin N) : ContDiff ℝ (⊤ : ℕ∞) (c ij) := by
    dsimp [c]
    exact hΨ.clm_apply contDiff_const
  have hccs (ij : Fin m × Fin N) : HasCompactSupport (c ij) := by
    dsimp [c]
    exact hΨcs.comp_left
      (g := fun L : Mat m N →L[ℝ] ℝ =>
        L (Homogenization.rankOne (Pi.single ij.1 (1 : ℝ)) ((Pi.single ij.2 (1 : ℝ) : Sp N))))
      (by simp)
  have htermInt (n : ℕ) (ij : Fin m × Fin N) :
      Integrable (fun x =>
        let evalOut : Tgt m →L[ℝ] ℝ := out ij.1
        c ij x * evalOut (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N)))) := by
    let evalOut : Tgt m →L[ℝ] ℝ := out ij.1
    change Integrable (fun x => c ij x * evalOut
      (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N))))
    obtain ⟨Cψ, hCψ⟩ := (hc ij).continuous.bounded_above_of_compact_support (hccs ij)
    have hvec : Integrable (fun x => c ij x •
        fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N))) := by
      rw [← memLp_one_iff_integrable]
      refine ((hccs ij).smul_right
        (f' := fun y => fderiv ℝ (g n) y ((Pi.single ij.2 (1 : ℝ) : Sp N)))).memLp_of_bound ?_
        (Cψ * (K * ‖(Pi.single ij.2 (1 : ℝ) : Sp N)‖)) ?_
      · exact (hc ij).continuous.aestronglyMeasurable.smul
          ((measurable_fderiv_apply_const ℝ (g n) ((Pi.single ij.2 (1 : ℝ) : Sp N))).aestronglyMeasurable)
      · filter_upwards [] with y
        change ‖c ij y • fderiv ℝ (g n) y ((Pi.single ij.2 (1 : ℝ) : Sp N))‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul (hCψ y)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (norm_fderiv_le_of_lipschitz ℝ (hLip n)) (norm_nonneg _)))
          (norm_nonneg _) ((norm_nonneg _).trans (hCψ y))
    have hcomp := evalOut.integrable_comp hvec
    simpa [evalOut, smul_eq_mul, map_smul] using hcomp
  have hterm (ij : Fin m × Fin N) : Tendsto
      (fun n => ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N)))) atTop (𝓝 0) := by
    exact tendsto_integral_clm_smul_fderiv_of_distributional_gradient hLip hDist
      (hc ij) (hccs ij) ((Pi.single ij.2 (1 : ℝ) : Sp N)) (out ij.1)
  have hpoint (n : ℕ) (x : Sp N) : Ψ x (fderiv ℝ (g n) x) =
      ∑ ij : Fin m × Fin N, c ij x * (out ij.1)
        (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N))) := by
    rw [clm_apply_eq_sum_rankOne_coords]
    apply Finset.sum_congr rfl
    intro ij hij
    rcases ij with ⟨i, j⟩
    rw [Homogenization.matCoordEquiv_apply]
    simp [c, out, ContinuousLinearMap.proj_apply, mul_comm]
  have hsum (n : ℕ) : ∫ x, Ψ x (fderiv ℝ (g n) x) =
      ∑ ij : Fin m × Fin N, ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N))) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (hpoint n))]
    exact integral_finset_sum Finset.univ (fun ij hij => htermInt n ij)
  have hfieldInt (n : ℕ) : Integrable (fun x => Ψ x (fderiv ℝ (g n) x)) := by
    have hterms : Integrable (fun x =>
        ∑ ij : Fin m × Fin N, c ij x * (out ij.1)
          (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N)))) :=
      integrable_finset_sum Finset.univ (fun ij hij => htermInt n ij)
    exact hterms.congr (Filter.Eventually.of_forall fun x => (hpoint n x).symm)
  have hTsum := tendsto_finset_sum Finset.univ (fun ij hij => hterm ij)
  have hTsum0 : Tendsto
      (fun n => ∑ ij : Fin m × Fin N, ∫ x, c ij x * (out ij.1)
        (fderiv ℝ (g n) x ((Pi.single ij.2 (1 : ℝ) : Sp N)))) atTop (𝓝 0) := by
    simpa using hTsum
  exact ⟨hfieldInt, Filter.Tendsto.congr'
    (Filter.Eventually.of_forall fun n => (hsum n).symm) hTsum0⟩

/-- Smooth dual fields may be integrated over the domain or over the whole space with the same
result when the gradients vanish almost everywhere off the domain. This packages the preceding
whole-space distributional estimate in the restricted-measure convention of `WeakLpTendsto`. -/
theorem tendsto_integral_restricted_smooth_matrixField_of_distributional_gradient
    {m N : ℕ} {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    {g : ℕ → Sp N → Tgt m} {K : ℝ≥0}
    (hLip : ∀ n, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    (hzero : ∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0)
    (Ψ : Sp N → Mat m N →L[ℝ] ℝ)
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨcs : HasCompactSupport Ψ) :
    Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) atTop (𝓝 0) := by
  obtain ⟨hInt, hT⟩ := tendsto_integral_smooth_matrixField_of_distributional_gradient
    hLip hDist Ψ hΨ hΨcs
  have hEq (n : ℕ) : (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) =
      ∫ x, Ψ x (fderiv ℝ (g n) x) := by
    have hzeroComp : ∀ᵐ x ∂(volume.restrict Ωᶜ),
        Ψ x (fderiv ℝ (g n) x) = 0 := by
      rw [ae_restrict_iff' hΩo.measurableSet.compl]
      filter_upwards [hzero n] with x hx hxΩc
      simp [hx hxΩc]
    have hcomp : ∫ x in Ωᶜ, Ψ x (fderiv ℝ (g n) x) = 0 :=
      integral_eq_zero_of_ae hzeroComp
    have hsplit := integral_add_compl hΩo.measurableSet (hInt n)
    calc
      ∫ x in Ω, Ψ x (fderiv ℝ (g n) x) =
          (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) + 0 := (add_zero _).symm
      _ = (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) +
          ∫ x in Ωᶜ, Ψ x (fderiv ℝ (g n) x) := by rw [hcomp]
      _ = ∫ x, Ψ x (fderiv ℝ (g n) x) := hsplit
  exact hT.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)

set_option maxHeartbeats 1000000

/-- Distributional convergence plus a uniform `Lᵖ` bound on the gradients extends convergence
from smooth compactly supported matrix tests to every test in the dual `Lᵠ` space. The argument
uses the proved density of smooth compactly supported fields and Hölder's inequality. -/
theorem weakLpTendsto_fderiv_zero_of_distributional_gradient
    {m N : ℕ} {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hp : 1 < p) (hpTop : p ≠ ⊤)
    {g : ℕ → Sp N → Tgt m} {K : ℝ≥0} (hLip : ∀ n, LipschitzWith K (g n))
    (hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0))
    (hzero : ∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0) :
    WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 := by
  classical
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let B : ℝ≥0∞ := ENNReal.ofReal (K : ℝ) *
    eLpNorm (fun _ : Sp N => (1 : ℝ)) p μ
  have hconst : MemLp (fun _ : Sp N => (1 : ℝ)) p μ :=
    memLp_const_enorm (c := (1 : ℝ)) (by simp)
  have hB : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact hconst.eLpNorm_ne_top
  have hGradMem (n : ℕ) : MemLp (fderiv ℝ (g n)) p μ := by
    exact memLp_fderiv_of_lipschitz_bounded_domain hΩb (hLip n)
  have hGradBound (n : ℕ) : eLpNorm (fderiv ℝ (g n)) p μ ≤ B := by
    exact eLpNorm_fderiv_le_of_lipschitz_bounded_domain hΩb (hLip n)
  intro q ℓ hconj hℓ
  have hHolder : ENNReal.HolderConjugate p q := by
    rw [ENNReal.HolderConjugate, ENNReal.holderTriple_iff]
    simpa [add_comm] using hconj
  have hq1 : 1 ≤ q := by
    letI : ENNReal.HolderConjugate q p := hHolder.symm
    exact ENNReal.HolderConjugate.one_le q p
  have hqTop : q ≠ ⊤ := by
    rw [hHolder.conj_eq]
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ENNReal.one_ne_top
    · apply ENNReal.inv_ne_top.mpr
      exact ne_of_gt (tsub_pos_of_lt hp)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (4 * (B.toReal + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ψ, hΨ, hΨcs, happrox⟩ :=
    exists_contDiff_compactSupport_eLp_approx hΩo hΩb hq1 hqTop hℓ hδ
  let diffTest : Sp N → Mat m N →L[ℝ] ℝ := fun x => ℓ x - Ψ x
  have hdiffEq : diffTest = ℓ - Ψ := by
    funext x
    rfl
  have hdiffAEMeas : AEStronglyMeasurable diffTest μ := by
    exact hℓ.aestronglyMeasurable.sub hΨ.continuous.aestronglyMeasurable
  have hdiffMem : MemLp diffTest q μ := by
    refine ⟨hdiffAEMeas, ?_⟩
    rw [hdiffEq]
    simpa [μ] using lt_trans happrox ENNReal.ofReal_lt_top
  have hΨmem : MemLp Ψ q μ := by
    have hsub := hℓ.sub hdiffMem
    have heq : ℓ - diffTest = Ψ := by
      ext x
      simp [diffTest]
    rw [heq] at hsub
    exact hsub
  have hSmooth : Tendsto (fun n => ∫ x in Ω, Ψ x (fderiv ℝ (g n) x))
      atTop (𝓝 0) :=
    tendsto_integral_restricted_smooth_matrixField_of_distributional_gradient
      hΩo hLip hDist hzero Ψ hΨ hΨcs
  have hSmoothEvent : ∀ᶠ n in atTop,
      dist (∫ x in Ω, Ψ x (fderiv ℝ (g n) x)) 0 < ε / 2 :=
    (Metric.tendsto_nhds.1 hSmooth) (ε / 2) (by linarith)
  have hδB : δ * B.toReal < ε / 2 := by
    have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hratio : B.toReal / (4 * (B.toReal + 1)) < (1 : ℝ) / 4 := by
      rw [div_lt_iff₀ (by positivity : 0 < 4 * (B.toReal + 1))]
      nlinarith
    calc
      δ * B.toReal = ε * (B.toReal / (4 * (B.toReal + 1))) := by
        dsimp [δ]
        ring
      _ < ε * ((1 : ℝ) / 4) := mul_lt_mul_of_pos_left hratio hε
      _ < ε / 2 := by nlinarith
  filter_upwards [hSmoothEvent] with n hSm
  let I : ℝ := ∫ x in Ω, ℓ x (fderiv ℝ (g n) x)
  let J : ℝ := ∫ x in Ω, Ψ x (fderiv ℝ (g n) x)
  let E : ℝ := ∫ x in Ω, diffTest x (fderiv ℝ (g n) x)
  have hsplit : I = J + E := by
    dsimp [I, J, E, diffTest]
    have hIntJ : Integrable (fun x => Ψ x (fderiv ℝ (g n) x)) μ := by
      letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
      have hprod : MemLp (fun x => Ψ x (fderiv ℝ (g n) x)) 1 μ := by
        refine MemLp.of_bilin (fun L : (Sp N →L[ℝ] Tgt m) →L[ℝ] ℝ =>
          fun z : Sp N →L[ℝ] Tgt m => L z) 1 hΨmem (hGradMem n)
          ((ContinuousLinearMap.id ℝ ((Sp N →L[ℝ] Tgt m) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hΨmem.1 (hGradMem n).1) ?_
        filter_upwards [] with x
        have hx := (Ψ x).le_opNorm (fderiv ℝ (g n) x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hprod
    have hIntL : Integrable (fun x => ℓ x (fderiv ℝ (g n) x)) μ := by
      letI : ENNReal.HolderTriple q p 1 := ⟨by simpa [add_comm] using hconj⟩
      have hprod : MemLp (fun x => ℓ x (fderiv ℝ (g n) x)) 1 μ := by
        refine MemLp.of_bilin (fun L : (Sp N →L[ℝ] Tgt m) →L[ℝ] ℝ =>
          fun z : Sp N →L[ℝ] Tgt m => L z) 1 hℓ (hGradMem n)
          ((ContinuousLinearMap.id ℝ ((Sp N →L[ℝ] Tgt m) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
            hℓ.1 (hGradMem n).1) ?_
        filter_upwards [] with x
        have hx := (ℓ x).le_opNorm (fderiv ℝ (g n) x)
        rw [one_mul]
        exact_mod_cast hx
      exact memLp_one_iff_integrable.mp hprod
    have hsubInt := integral_sub hIntL hIntJ
    have hsubPoint (x : Sp N) :
        (ℓ x - Ψ x) (fderiv ℝ (g n) x) =
          ℓ x (fderiv ℝ (g n) x) - Ψ x (fderiv ℝ (g n) x) := by
      simp
    have hsubEq : ∫ x in Ω, (ℓ x - Ψ x) (fderiv ℝ (g n) x) =
        (∫ x in Ω, ℓ x (fderiv ℝ (g n) x)) -
          ∫ x in Ω, Ψ x (fderiv ℝ (g n) x) := by
      calc
        ∫ x in Ω, (ℓ x - Ψ x) (fderiv ℝ (g n) x) =
            ∫ x in Ω, (ℓ x (fderiv ℝ (g n) x) -
              Ψ x (fderiv ℝ (g n) x)) := by
                apply integral_congr_ae
                filter_upwards [] with x
                exact hsubPoint x
        _ = _ := hsubInt
    linarith [hsubEq]
  have hErrBound : edist E 0 ≤ eLpNorm diffTest q μ * eLpNorm
      (fderiv ℝ (g n)) p μ := by
    dsimp [E]
    exact edist_integral_clm_apply_le_eLpNorm_mul (hGradMem n) hdiffMem
  have hApproxEN : eLpNorm diffTest q μ < ENNReal.ofReal δ := by
    rw [hdiffEq]
    simpa [μ] using happrox
  have hErrBound'' : edist E 0 ≤ ENNReal.ofReal δ * B := by
    calc
      edist E 0 ≤ eLpNorm diffTest q μ * eLpNorm (fderiv ℝ (g n)) p μ := hErrBound
      _ ≤ ENNReal.ofReal δ * B := mul_le_mul hApproxEN.le (hGradBound n) (by simp) (by simp)
  have hprod : ENNReal.ofReal δ * B = ENNReal.ofReal (δ * B.toReal) := by
    have hBrep : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
    calc
      ENNReal.ofReal δ * B = ENNReal.ofReal δ * ENNReal.ofReal B.toReal :=
        congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal δ * z) hBrep
      _ = ENNReal.ofReal (δ * B.toReal) := (ENNReal.ofReal_mul hδ.le).symm
  have hErrBoundReal : edist E 0 ≤ ENNReal.ofReal (δ * B.toReal) := by
    rw [← hprod]
    exact hErrBound''
  have hdistE : dist E 0 ≤ δ * B.toReal := by
    have hEd : ENNReal.ofReal (dist E 0) ≤ ENNReal.ofReal (δ * B.toReal) := by
      simpa [edist_dist] using hErrBoundReal
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ.le ENNReal.toReal_nonneg)).mp hEd
  have hdist : dist I 0 < ε := by
    have htriangle : dist I 0 ≤ dist J 0 + dist E 0 := by
      rw [hsplit]
      calc
        dist (J + E) 0 ≤ dist (J + E) J + dist J 0 := dist_triangle _ _ _
        _ = dist E 0 + dist J 0 := by simp [dist_add_left, dist_comm]
        _ = dist J 0 + dist E 0 := add_comm _ _
    have hSm' : dist J 0 < ε / 2 := by simpa [J] using hSm
    linarith
  simpa [I] using hdist

/-- The finite-grid correction has zero mean gradient on the whole domain at every scale.
Cellwise cancellation is summed over the selected disjoint cubes; outside their union the
derivative vanishes almost everywhere. -/
theorem exists_finiteGrid_recovery_sequence_zero_mean_gradient {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧
      (∀ n, ∫ x in Ω, fderiv ℝ (g n) x = 0) := by
  classical
  let Λ : ℕ → Finset (Fin N → ℤ) := fun n =>
    (Homogenization.finite_gridCells (hε n) hΩb).toFinset
  let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈ Λ n, gridCell (ε n) z
  have hdisj (n : ℕ) : ∀ z ∈ Λ n, ∀ z' ∈ Λ n, z ≠ z' →
      Disjoint (gridCell (ε n) z) (gridCell (ε n) z') := by
    intro z hz z' hz' hzz'
    exact gridCell_disjoint (hε n) hzz'
  have hinside (n : ℕ) : ∀ z ∈ Λ n, gridCell (ε n) z ⊆ Ω := by
    intro z hz x hx
    exact (Homogenization.finite_gridCells (hε n) hΩb).mem_toFinset.mp hz
      (subset_closure hx)
  have hUΩ (n : ℕ) : U n ⊆ Ω := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact hinside n z hz hxz
  have hex (n : ℕ) : ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      LipschitzWith K g ∧
      (∀ z ∈ Λ n, ∀ x ∈ gridCell (ε n) z,
        g x = Homogenization.zcopy
          (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) (ε n)
          (ε n • Homogenization.zcast z) x) ∧
      (∀ x ∉ U n, g x = 0) ∧
      (∀ x, ‖g x‖ ≤ ε n * M) ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x := by
    obtain ⟨g, u, hglip, hloc, hout', hbnd, _, hfun, hgr⟩ :=
      exists_finiteGrid_W1p_perturbation (p := p) hΩo hΩb F φ hK hzero M hM
        (hε n) (Λ n) (hdisj n) (hinside n)
    refine ⟨g, u, hglip, hloc, ?_, hbnd, hfun, hgr⟩
    intro x hx
    apply hout' x
    simpa [U] using hx
  choose g u hgLip hlocal hout hbound hfun hgrad using hex
  have hmean (n : ℕ) : ∫ x in Ω, fderiv ℝ (g n) x = 0 := by
    let f : Sp N → Mat m N := fderiv ℝ (g n)
    have hmem : MemLp f 1 (volume.restrict Ω) :=
      memLp_fderiv_of_lipschitz_bounded_domain (p := 1) hΩb (hgLip n)
    have hInt : IntegrableOn f Ω volume := by
      change Integrable f (volume.restrict Ω)
      exact memLp_one_iff_integrable.mp hmem
    have hUopen : IsOpen (U n) := by
      change IsOpen (⋃ z ∈ Λ n, gridCell (ε n) z)
      exact isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_cube _ _
    have hUmeas : MeasurableSet (U n) := hUopen.measurableSet
    have hzeroOutside : ∀ᵐ x ∂(volume.restrict (Ω \ U n)), f x = 0 := by
      have hglobal := ae_fderiv_eq_zero_outside_finiteGridCells (hgLip n) (hout n)
      filter_upwards [ae_restrict_of_ae hglobal,
        ae_restrict_mem (hΩo.measurableSet.diff hUmeas)] with x hx hmemx
      exact hx hmemx.2
    have hcompInt : IntegrableOn f (Ω \ U n) volume := hInt.mono_set sdiff_subset
    have hcompZero : ∫ x in Ω \ U n, f x = 0 := by
      apply integral_eq_zero_of_ae
      exact hzeroOutside
    have hleft : ∫ x in Ω ∩ U n, f x = ∫ x in U n, f x := by
      have hset : Ω ∩ U n = U n := Set.inter_eq_right.mpr (hUΩ n)
      rw [hset]
    have hsplit := integral_inter_add_sdiff hUmeas hInt
    have hUeq : ∫ x in U n, f x = ∑ z ∈ Λ n, ∫ x in gridCell (ε n) z, f x := by
      exact integral_biUnion_finset (Λ n)
        (fun z hz => (isOpen_cube _ _).measurableSet)
        (by
          intro z hz z' hz' hzz'
          exact hdisj n z hz z' hz' hzz')
        (fun z hz => (hInt.mono_set (hinside n z hz)))
    have hcellzero (z : Fin N → ℤ) (hz : z ∈ Λ n) :
        ∫ x in gridCell (ε n) z, f x = 0 :=
      integral_fderiv_finiteGrid_gluing_eq_zero (hε n)
        (hφ := ⟨⟨K, hK⟩, hzero⟩) (g := g n)
        (hgLip n) (hlocal n) z hz
    have hsumzero : (∑ z ∈ Λ n, ∫ x in gridCell (ε n) z, f x) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      exact hcellzero z hz
    calc
      ∫ x in Ω, f x = (∫ x in Ω ∩ U n, f x) + (∫ x in Ω \ U n, f x) :=
        (integral_inter_add_sdiff hUmeas hInt).symm
      _ = ∫ x in U n, f x := by rw [hleft, hcompZero, add_zero]
      _ = 0 := by rw [hUeq, hsumzero]
  exact ⟨u, g, hgLip, hfun, hgrad, hbound, hmean⟩

/-- The function component of the finite-grid Ball--Murat sequence converges weakly to its
affine limit. The only input beyond the already constructed competitors is the uniform
`O(εₙ)` amplitude bound; finite measure of the domain turns it into strong `Lᵖ` convergence. -/
theorem exists_finiteGrid_recovery_sequence_weak_function {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : Mat m N) (φ : Sp N → Tgt m) {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0)) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, ‖g n x‖ ≤ ε n * M) ∧ WeakLpTendsto p Ω g 0 := by
  obtain ⟨u, g, hgLip, hfun, hgrad, hbound, _hsupport, hsmall⟩ :=
    exists_finiteGrid_recovery_sequence_strong_function (p := p) hΩo hΩb F φ hK hzero M hM hM0
      ε hε hscale
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hmem (n : ℕ) : MemLp (g n) p (volume.restrict Ω) := by
    apply MemLp.of_le_mul (c := ε n * M) (memLp_const (1 : ℝ))
      (hgLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa using hbound n x
  exact ⟨u, g, hgLip, hfun, hgrad, hbound,
    weakLpTendsto_zero_of_eLpNorm_zero hmem hsmall⟩

/-- For finite affine and cell energies, the same finite-cell competitors recover the periodic
cell energy on any bounded open domain. The energy is split into the exact cell contribution and
the affine boundary layer, whose measure tends to zero. -/
theorem exists_finiteGrid_recovery_sequence_energy_tendsto {m N : ℕ} {p : ℝ≥0∞}
    {Ω : Set (Sp N)} [Fact (1 ≤ p)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) (φ : Sp N → Tgt m)
    {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M)
    (hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤)
    (hF : W F ≠ ⊤) :
    ∃ u : ℕ → W1p N m p Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, x ∉ Ω → g n x = 0) ∧
      (∀ n x, ‖g n x‖ ≤ (1 / ((n : ℝ) + 1)) * M) ∧
      (∀ (n : ℕ) z, z ∈ (Homogenization.finite_gridCells
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hΩb).toFinset →
        ∀ x ∈ gridCell (1 / ((n : ℝ) + 1)) z,
          g n x = Homogenization.zcopy
            (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ)))
            (1 / ((n : ℝ) + 1))
            ((1 / ((n : ℝ) + 1)) • Homogenization.zcast z) x) ∧
      (∀ (n : ℕ) x, x ∉ ⋃ z ∈ (Homogenization.finite_gridCells
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hΩb).toFinset,
        gridCell (1 / ((n : ℝ) + 1)) z → g n x = 0) ∧
      (∀ n, ∀ᵐ x ∂(volume : Measure (Sp N)), x ∉ Ω → fderiv ℝ (g n) x = 0) ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  let Λ : ℕ → Finset (Fin N → ℤ) := fun n =>
    (Homogenization.finite_gridCells (hε n) hΩb).toFinset
  let U : ℕ → Set (Sp N) := fun n => ⋃ z ∈ Λ n, gridCell (ε n) z
  have hdisj (n : ℕ) : ∀ z ∈ Λ n, ∀ z' ∈ Λ n, z ≠ z' →
      Disjoint (gridCell (ε n) z) (gridCell (ε n) z') := by
    intro z hz z' hz' hzz'
    exact gridCell_disjoint (hε n) hzz'
  have hinside (n : ℕ) : ∀ z ∈ Λ n, gridCell (ε n) z ⊆ Ω := by
    intro z hz x hx
    exact (Homogenization.finite_gridCells (hε n) hΩb).mem_toFinset.mp hz (subset_closure hx)
  have hUΩ (n : ℕ) : U n ⊆ Ω := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact hinside n z hz hxz
  have hex (n : ℕ) : ∃ g : Sp N → Tgt m, ∃ u : W1p N m p Ω,
      LipschitzWith K g ∧
      (∀ z ∈ Λ n, ∀ x ∈ gridCell (ε n) z,
        g x = Homogenization.zcopy
          (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ))) (ε n)
          (ε n • Homogenization.zcast z) x) ∧
      (∀ x ∉ U n, g x = 0) ∧
      (∀ x, ‖g x‖ ≤ ε n * M) ∧
      (⋃ z ∈ Λ n, gridCell (ε n) z) ⊆ Ω ∧
      u.toFun = Homogenization.affineMap 0 F 0 + g ∧
      u.grad = fun x => F + fderiv ℝ g x := by
    exact exists_finiteGrid_W1p_perturbation hΩo hΩb F φ hK hzero M hM
      (hε n) (Λ n) (hdisj n) (hinside n)
  choose g u hgLip hlocal hout hbound hUΩ' hfun hgrad using hex
  have hzeroOutside (n : ℕ) (x : Sp N) (hx : x ∉ Ω) : g n x = 0 := by
    apply hout n x
    intro hxU
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxU
    exact hx (hinside n z hz hxz)
  have hderivZero (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Sp N)),
      x ∉ Ω → fderiv ℝ (g n) x = 0 := by
    have hglobal := ae_fderiv_eq_zero_outside_finiteGridCells (hgLip n) (hout n)
    filter_upwards [hglobal] with x hx hxΩ
    apply hx
    intro hxU
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxU
    exact hxΩ (hinside n z hz hxz)
  have hvolU : Tendsto (fun n => volume (U n)) atTop (𝓝 (volume Ω)) := by
    simpa [U, Λ, ε] using volume_finiteGridCells_tendsto (N := N) hΩo hΩb
  have hΩfinite : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hvolComp : Tendsto (fun n => volume (Ω \ U n)) atTop (𝓝 0) := by
    have hsub (n : ℕ) : volume (Ω \ U n) = volume Ω - volume (U n) := by
      have hUopen (n : ℕ) : IsOpen (U n) := by
        change IsOpen (⋃ z ∈ Λ n, gridCell (ε n) z)
        exact isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_cube _ _
      have hUmeas := (hUopen n).measurableSet
      have hcomMeas := hΩo.measurableSet.diff hUmeas
      have hdis : Disjoint (U n) (Ω \ U n) := Set.disjoint_sdiff_right
      have hUnion : U n ∪ (Ω \ U n) = Ω := by
        ext x
        constructor
        · intro hx
          rcases hx with hx | hx
          · exact hUΩ n hx
          · exact hx.1
        · intro hx
          by_cases hxU : x ∈ U n
          · exact Or.inl hxU
          · exact Or.inr ⟨hx, hxU⟩
      have hdecomp : volume Ω = volume (U n) + volume (Ω \ U n) := by
        calc
          volume Ω = volume (U n ∪ (Ω \ U n)) := congrArg volume hUnion.symm
          _ = volume (U n) + volume (Ω \ U n) := measure_union hdis hcomMeas
      have hUne : volume (U n) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (hUΩ n)) (lt_top_iff_ne_top.mpr hΩfinite)).ne
      rw [hdecomp]
      exact (ENNReal.add_sub_cancel_left hUne).symm
    have hsubT : Tendsto (fun n => volume Ω - volume (U n)) atTop
        (𝓝 (volume Ω - volume Ω)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hvolU (Or.inl hΩfinite)
    simpa [hsub] using hsubT
  have hvolUeq (n : ℕ) : volume (U n) =
      ((Λ n).card : ℝ≥0∞) * ENNReal.ofReal (ε n ^ N) := by
    simpa [U, Λ, ENNReal.ofReal_pow (hε n).le] using volume_finiteGridCells (hε n) Ω hΩb
  have henergyEq (n : ℕ) : energy W (u n) =
      volume (U n) * (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) +
        volume (Ω \ U n) * W F := by
    have h := energy_finiteGrid_gluing_identity hΩo (p := p) (W := W) (Λ := Λ n)
      (ε := ε n) (hε n) F φ (g n) (hgLip n) (u n) (hdisj n) (hinside n)
      (hlocal n) (hout n) (hgrad n)
    calc
      energy W (u n) =
          ((Λ n).card : ℝ≥0∞) * (ENNReal.ofReal (ε n ^ N) *
            (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) +
            volume (Ω \ U n) * W F := h
      _ = volume (U n) * (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) +
            volume (Ω \ U n) * W F := by rw [hvolUeq n]; simp [mul_assoc]
  have henergyT : Tendsto (fun n => energy W (u n)) atTop
      (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
    apply Filter.Tendsto.congr' (l₂ :=
      𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) ?_
      (tendsto_ENNReal_finiteGrid_energy_sum hΩfinite hvolU hvolComp hcell hF)
    filter_upwards [] with n
    exact (henergyEq n).symm
  exact ⟨u, g, hgLip, hfun, hgrad, hzeroOutside,
    (fun n x => hbound n x),
    (fun n z hz x hx => by simpa [ε] using hlocal n z hz x hx),
    (fun n x hx => hout n x (by simpa [U, Λ, ε] using hx)), hderivZero, henergyT⟩

/-- In the finite-energy case, the finite-grid competitors can be chosen once so that they
simultaneously recover the cell energy and converge weakly to the affine map in `W^{1,p}`.
This packages the energy and distributional-gradient arguments for later use in the
Ball--Murat implication. -/
theorem exists_finiteGrid_recovery_sequence_weakW1p_energy
    {m N : ℕ} {r : ℝ} {Ω : Set (Sp N)}
    (hr : 1 < r) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (W : Mat m N → ℝ≥0∞) (F : Mat m N) (φ : Sp N → Tgt m)
    {K : ℝ≥0} (hK : LipschitzWith K φ)
    (hzero : ∀ y ∉ unitCube N, φ y = 0)
    (M : ℝ) (hM : ∀ y, ‖φ y‖ ≤ M) (hM0 : 0 ≤ M)
    (hcell : (∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)) ≠ ⊤)
    (hF : W F ≠ ⊤) :
    ∃ u : ℕ → W1p N m (ENNReal.ofReal r) Ω, ∃ g : ℕ → Sp N → Tgt m,
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, (u n).toFun = Homogenization.affineMap 0 F 0 + g n) ∧
      (∀ n, (u n).grad = fun x => F + fderiv ℝ (g n) x) ∧
      (∀ n x, x ∉ Ω → g n x = 0) ∧
      (∀ n x, ‖g n x‖ ≤ (1 / ((n : ℝ) + 1)) * M) ∧
      (∀ (n : ℕ) z, z ∈ (Homogenization.finite_gridCells
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hΩb).toFinset →
        ∀ x ∈ gridCell (1 / ((n : ℝ) + 1)) z,
          g n x = Homogenization.zcopy
            (fun y => φ (y + fun _ : Fin N => (1 / 2 : ℝ)))
            (1 / ((n : ℝ) + 1))
            ((1 / ((n : ℝ) + 1)) • Homogenization.zcast z) x) ∧
      (∀ (n : ℕ) x, x ∉ ⋃ z ∈ (Homogenization.finite_gridCells
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hΩb).toFinset,
        gridCell (1 / ((n : ℝ) + 1)) z → g n x = 0) ∧
      (∃ v : W1p N m (ENNReal.ofReal r) Ω,
        WeakW1pTendsto (ENNReal.ofReal r) Ω u v ∧
        v.toFun = Homogenization.affineMap 0 F 0 ∧ v.grad = fun _ => F) ∧
      Tendsto (fun n => energy W (u n)) atTop
        (𝓝 (volume Ω * ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y))) := by
  classical
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp : 1 < p := by
    dsimp [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hr)).2 hr
  have hpTop : p ≠ ⊤ := by
    dsimp [p]
    exact ENNReal.ofReal_ne_top
  letI : Fact (1 ≤ p) := ⟨le_of_lt hp⟩
  obtain ⟨u, g, hgLip, hfun, hgrad, hzeroOutside, hbound, hlocal, hout,
      hderivZero, henergy⟩ :=
    exists_finiteGrid_recovery_sequence_energy_tendsto
      (p := p) hΩo hΩb W F φ hK hzero M hM hcell hF
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hscale : Tendsto (fun n => ENNReal.ofReal (ε n * M)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n => ε n * M) atTop (𝓝 0) := by
      simpa [mul_comm] using hεlim.const_mul M
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
  let μ : Measure (Sp N) := volume.restrict Ω
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hmemG (n : ℕ) : MemLp (g n) p μ := by
    apply MemLp.of_le_mul (c := ε n * M) (memLp_const (1 : ℝ))
      (hgLip n).continuous.aestronglyMeasurable
    filter_upwards [] with x
    simpa [ε] using hbound n x
  have hsmallG : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_glued_amplitude (μ := μ) p g ε M hscale
      (fun n => Filter.Eventually.of_forall (hbound n))
  have hweakG : WeakLpTendsto p Ω g 0 :=
    weakLpTendsto_zero_of_strong_recovery_component hmemG hsmallG
  have hconst : MemLp (Homogenization.affineMap 0 F 0) p μ :=
    Homogenization.memLp_affineMap hΩb 0 F 0 p
  have hzLip : LipschitzWith (0 : ℝ≥0) (fun _ : Sp N => (0 : Tgt m)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp
  obtain ⟨v, hvFun, hvGrad⟩ :=
    exists_W1p_affine_add_lipschitz (p := p) hΩo hΩb 0 F 0
      (fun _ => 0) hzLip
  have hweakFun : WeakLpTendsto p Ω (fun n x => (u n).toFun x) v.toFun := by
    have hsum := weakLpTendsto_add_const_of_zero hconst hmemG hweakG
    have hvFun' : v.toFun = Homogenization.affineMap 0 F 0 := by
      calc
        v.toFun = Homogenization.affineMap 0 F 0 + (fun _ => 0) := hvFun
        _ = Homogenization.affineMap 0 F 0 := by ext x; simp
    simpa [hfun, hvFun'] using hsum
  have hDist : ∀ (ψ : Sp N → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ v : Sp N, Tendsto (fun n => ∫ x, ψ x • fderiv ℝ (g n) x v)
        atTop (𝓝 0) := by
    intro ψ hψ hψcs v
    have hsupp (n : ℕ) (x : Sp N) (hx : x ∉ closure Ω) : g n x = 0 :=
      hzeroOutside n x (fun hxΩ => hx (subset_closure hxΩ))
    have hbound' (n : ℕ) (x : Sp N) : ‖g n x‖ ≤ ε n * M := by
      simpa [ε] using hbound n x
    exact tendsto_integral_smul_fderiv_of_compact_support_vanishing
      (p := r) (le_of_lt hr) (hK := hΩb.isCompact_closure) (hLip := hgLip)
      hsupp (fun n => ε n * M)
        (fun n => mul_nonneg (le_of_lt (hε n)) hM0) hbound' hscale hψ hψcs v
  have hweakD : WeakLpTendsto p Ω (fun n x => fderiv ℝ (g n) x) 0 :=
    weakLpTendsto_fderiv_zero_of_distributional_gradient
      hΩo hΩb hp hpTop hgLip hDist hderivZero
  have hconstGrad : MemLp (fun _ : Sp N => F) p μ := memLp_const F
  have hweakGrad : WeakLpTendsto p Ω (fun n x => (u n).grad x) (fun _ => F) := by
    have hsum : WeakLpTendsto p Ω
        (fun n x => (fun _ : Sp N => F) x + fderiv ℝ (g n) x) (fun _ => F) :=
      weakLpTendsto_add_const_of_zero (p := p) (Ω := Ω)
        (g := fun n x => fderiv ℝ (g n) x) (c := fun _ => F) hconstGrad
        (fun n => memLp_fderiv_of_lipschitz_bounded_domain hΩb (hgLip n)) hweakD
    simpa [hgrad] using hsum
  have hvFun' : v.toFun = Homogenization.affineMap 0 F 0 := by
    calc
      v.toFun = Homogenization.affineMap 0 F 0 + (fun _ => 0) := hvFun
      _ = Homogenization.affineMap 0 F 0 := by ext x; simp
  have hvGrad' : v.grad = fun _ => F := by simpa using hvGrad
  exact ⟨u, g, hgLip, hfun, hgrad, hzeroOutside, hbound, hlocal, hout,
    ⟨v, ⟨hweakFun, by simpa [hvGrad'] using hweakGrad⟩, hvFun', hvGrad'⟩, henergy⟩

end BenBelgacemBennequin
