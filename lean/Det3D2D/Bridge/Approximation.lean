import Det3D2D.Section3.Approximation
import BenBelgacemBennequin.GEWhitneyFinal
import BenBelgacemBennequin.ArticleRefinement

open Set Filter Topology MeasureTheory Homogenization
open scoped ENNReal NNReal

namespace Det3D2D

namespace Bridge

private theorem exists_cell_enum {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) (i : Fin n) :
    ∃ v : Fin 3 → Fin m, (↑(T.cells i) : Set (Fin m)) = Set.range v := by
  classical
  obtain ⟨a, b, c, -, -, -, h⟩ := Finset.card_eq_three.mp (T.cells_card i)
  refine ⟨![a, b, c], ?_⟩
  rw [h]
  ext z
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp

private noncomputable def cellEnum {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) (i : Fin n) : Fin 3 → Fin m :=
  (exists_cell_enum T i).choose

private theorem cellEnum_range {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) (i : Fin n) :
    (↑(T.cells i) : Set (Fin m)) = Set.range (cellEnum T i) :=
  (exists_cell_enum T i).choose_spec

private noncomputable def modelVert {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) : Fin n → Fin 3 → Homogenization.Sp 2 :=
  fun i j => BenBelgacemBennequin.toSp2 (T.position (cellEnum T i j))

private theorem modelHull_eq {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) (i : Fin n) :
    Det3D2D.Sec3.closedTri (modelVert T i) =
      BenBelgacemBennequin.toSp2 '' T.triangle i := by
  classical
  have hpos : T.position '' (↑(T.cells i) : Set _) =
      Set.range (fun j => T.position (cellEnum T i j)) := by
    rw [cellEnum_range]
    exact (Set.range_comp T.position (cellEnum T i)).symm
  have hrange : Set.range (modelVert T i) =
      BenBelgacemBennequin.toSp2 '' (T.position '' (↑(T.cells i) : Set _)) := by
    change Set.range (BenBelgacemBennequin.toSp2 ∘ T.position ∘ cellEnum T i) = _
    rw [Set.range_comp, Set.range_comp, cellEnum_range]
  rw [Det3D2D.Sec3.closedTri, T.triangle_eq_hull i, hrange]
  exact (AffineMap.image_convexHull (𝕜 := ℝ) (E := BenBelgacemBennequin.E2)
    (F := Homogenization.Sp 2) BenBelgacemBennequin.toSp2.toLinearEquiv.toAffineEquiv _).symm

private theorem modelVertexRange {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) (i : Fin n) :
    Set.range (modelVert T i) = BenBelgacemBennequin.toSp2 ''
      (T.position '' (↑(T.cells i) : Set _)) := by
  classical
  have hpos : T.position '' (↑(T.cells i) : Set _) =
      Set.range (fun j => T.position (cellEnum T i j)) := by
    rw [cellEnum_range]
    exact (Set.range_comp T.position (cellEnum T i)).symm
  change Set.range (BenBelgacemBennequin.toSp2 ∘ T.position ∘ cellEnum T i) = _
  rw [Set.range_comp, Set.range_comp, cellEnum_range]

private theorem regularPlaneMesh_to_isRegularMesh {n m : ℕ}
    (T : BenBelgacemBennequin.RegularPlaneMesh n m) :
    Sec3.IsRegularMesh (modelVert T) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hInterior : (interior (convexHull ℝ
        (Set.range (fun j : Fin 3 => T.position (cellEnum T i j))))).Nonempty := by
      have hpos : T.position '' (↑(T.cells i) : Set _) =
          Set.range (fun j => T.position (cellEnum T i j)) := by
        rw [cellEnum_range]
        exact (Set.range_comp T.position (cellEnum T i)).symm
      rw [← hpos, ← T.triangle_eq_hull i]
      obtain ⟨z, r, hr, hball⟩ := T.triangle_contains_ball i
      exact ⟨z, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
    have hspan : affineSpan ℝ (Set.range (fun j : Fin 3 => T.position (cellEnum T i j))) = ⊤ := by
      rw [← affineSpan_convexHull]
      exact ((convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top).mp hInterior
    have hInd := BenBelgacemBennequin.affineIndependent_of_span_top
      (fun j : Fin 3 => T.position (cellEnum T i j)) hspan
    exact (AffineEquiv.affineIndependent_iff
      BenBelgacemBennequin.toSp2.toLinearEquiv.toAffineEquiv).2 hInd
  · intro i j hij
    have hlocal : Disjoint (interior (T.triangle i)) (interior (T.triangle j)) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
      rcases T.conforming i j hij with h | ⟨v, -, -, h⟩ | ⟨v, w, -, -, -, -, -, h⟩
      · rw [h]
        simp
      · rw [h]
        simp
      · rw [h]
        exact BenBelgacemBennequin.interior_segment_eq_empty _ _
    rw [modelHull_eq T i, modelHull_eq T j]
    change Disjoint (interior (BenBelgacemBennequin.toSp2.toHomeomorph '' T.triangle i))
      (interior (BenBelgacemBennequin.toSp2.toHomeomorph '' T.triangle j))
    rw [← BenBelgacemBennequin.toSp2.toHomeomorph.image_interior,
      ← BenBelgacemBennequin.toSp2.toHomeomorph.image_interior]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, hab⟩
    have hab' : a = b := BenBelgacemBennequin.toSp2.injective hab.symm
    subst b
    exact (Set.disjoint_left.mp hlocal) ha hb
  · intro i j hij
    let Pi : Set (BenBelgacemBennequin.E2) := T.position '' (↑(T.cells i) : Set _)
    let Pj : Set (BenBelgacemBennequin.E2) := T.position '' (↑(T.cells j) : Set _)
    have hPi : Pi ⊆ T.triangle i := by
      intro x hx
      rw [T.triangle_eq_hull i]
      exact subset_convexHull ℝ _ hx
    have hPj : Pj ⊆ T.triangle j := by
      intro x hx
      rw [T.triangle_eq_hull j]
      exact subset_convexHull ℝ _ hx
    have hcommon : convexHull ℝ (Pi ∩ Pj) = T.triangle i ∩ T.triangle j := by
      rcases T.conforming i j hij with hempty | ⟨v, hvi, hvj, hface⟩ |
          ⟨v, w, hvw, hvi, hwi, hvj, hwj, hface⟩
      · have he : Pi ∩ Pj = ∅ := by
          ext x
          constructor
          · intro hx
            have hxT : x ∈ T.triangle i ∩ T.triangle j := ⟨hPi hx.1, hPj hx.2⟩
            rw [hempty] at hxT
            exact hxT.elim
          · simp
        simp [he, hempty]
      · have he : Pi ∩ Pj = {T.position v} := by
          ext x
          constructor
          · intro hx
            have hxT : x ∈ T.triangle i ∩ T.triangle j := ⟨hPi hx.1, hPj hx.2⟩
            rw [hface] at hxT
            simpa using hxT
          · intro hx
            have hx' : x = T.position v := by simpa using hx
            subst x
            exact ⟨⟨v, hvi, rfl⟩, ⟨v, hvj, rfl⟩⟩
        simp [he, hface]
      · have hsub : Pi ∩ Pj ⊆ segment ℝ (T.position v) (T.position w) := by
          intro x hx
          have hxT : x ∈ T.triangle i ∩ T.triangle j := ⟨hPi hx.1, hPj hx.2⟩
          rw [hface] at hxT
          exact hxT
        have hpair : ({T.position v, T.position w} : Set BenBelgacemBennequin.E2) ⊆ Pi ∩ Pj := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact ⟨⟨v, hvi, rfl⟩, ⟨v, hvj, rfl⟩⟩
          · exact ⟨⟨w, hwi, rfl⟩, ⟨w, hwj, rfl⟩⟩
        apply le_antisymm
        · rw [hface]
          exact convexHull_min (𝕜 := ℝ) (s := Pi ∩ Pj)
            (t := segment ℝ (T.position v) (T.position w)) hsub
            (convex_segment (𝕜 := ℝ) (T.position v) (T.position w))
        · rw [hface, ← convexHull_pair]
          exact convexHull_mono hpair
    calc
      Sec3.closedTri (modelVert T i) ∩ Sec3.closedTri (modelVert T j) =
          BenBelgacemBennequin.toSp2 '' (T.triangle i ∩ T.triangle j) := by
        rw [modelHull_eq T i, modelHull_eq T j,
          ← Set.image_inter BenBelgacemBennequin.toSp2.injective]
      _ = BenBelgacemBennequin.toSp2 '' convexHull ℝ (Pi ∩ Pj) := by rw [← hcommon]
      _ = convexHull ℝ (BenBelgacemBennequin.toSp2 '' (Pi ∩ Pj)) :=
        AffineMap.image_convexHull (𝕜 := ℝ) (E := BenBelgacemBennequin.E2)
          (F := Homogenization.Sp 2) BenBelgacemBennequin.toSp2.toLinearEquiv.toAffineEquiv _
      _ = convexHull ℝ (Set.range (modelVert T i) ∩ Set.range (modelVert T j)) := by
        rw [modelVertexRange T i, modelVertexRange T j,
          ← Set.image_inter BenBelgacemBennequin.toSp2.injective]

private theorem affRegC_to_article {ψ : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3}
    (hψ : BenBelgacemBennequin.AffRegC ψ) : Sec3.IsAffRegC (BenBelgacemBennequin.toModel ψ) := by
  obtain ⟨hcont, n, m, T, A, b, haff, hzero⟩ := hψ
  refine ⟨BenBelgacemBennequin.toTgt3.continuous.comp
      (hcont.comp BenBelgacemBennequin.toSp2.symm.continuous), n, modelVert T,
    regularPlaneMesh_to_isRegularMesh T, ?_, ?_⟩
  · intro i
    refine ⟨BenBelgacemBennequin.toTgt3 (b i),
      (BenBelgacemBennequin.toTgt3 : BenBelgacemBennequin.E3 →L[ℝ] Homogenization.Tgt 3).comp
        ((A i).comp (BenBelgacemBennequin.toSp2.symm : Homogenization.Sp 2 →L[ℝ]
          BenBelgacemBennequin.E2)), ?_⟩
    intro x hx
    have hx' : BenBelgacemBennequin.toSp2.symm x ∈ T.triangle i := by
      have hmem : x ∈ BenBelgacemBennequin.toSp2 '' interior (T.triangle i) := by
        have hfun : (BenBelgacemBennequin.toSp2.toHomeomorph :
            BenBelgacemBennequin.E2 → Homogenization.Sp 2) = BenBelgacemBennequin.toSp2 := by
          funext y
          rfl
        have htri : BenBelgacemBennequin.toSp2 '' interior (T.triangle i) =
            interior (Sec3.closedTri (modelVert T i)) := by
          calc
            BenBelgacemBennequin.toSp2 '' interior (T.triangle i) =
                BenBelgacemBennequin.toSp2.toHomeomorph '' interior (T.triangle i) := by
                  rw [← hfun]
            _ = interior (BenBelgacemBennequin.toSp2.toHomeomorph '' T.triangle i) :=
              BenBelgacemBennequin.toSp2.toHomeomorph.image_interior (T.triangle i)
            _ = interior (BenBelgacemBennequin.toSp2 '' T.triangle i) := by rw [hfun]
            _ = interior (Sec3.closedTri (modelVert T i)) := by rw [← modelHull_eq T i]
        rw [htri]
        exact hx
      rcases hmem with ⟨y, hy, hxy⟩
      have : y = BenBelgacemBennequin.toSp2.symm x := by
        have hyEq : BenBelgacemBennequin.toSp2.symm x = y := by
          rw [← hxy]
          simp
        exact hyEq.symm
      simpa [this] using interior_subset hy
    change BenBelgacemBennequin.toTgt3
        (ψ (BenBelgacemBennequin.toSp2.symm x)) = _
    rw [haff i (BenBelgacemBennequin.toSp2.symm x) hx']
    rw [map_add]
    change BenBelgacemBennequin.toTgt3 ((A i) (BenBelgacemBennequin.toSp2.symm x)) +
        BenBelgacemBennequin.toTgt3 (b i) =
      BenBelgacemBennequin.toTgt3 (b i) +
        BenBelgacemBennequin.toTgt3 ((A i) (BenBelgacemBennequin.toSp2.symm x))
    exact add_comm _ _
  · intro x hx
    have hx' : BenBelgacemBennequin.toSp2.symm x ∉ ⋃ i, T.triangle i := by
      intro h
      rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
      have : x ∈ Sec3.closedTri (modelVert T i) := by
        rw [modelHull_eq T i]
        exact ⟨BenBelgacemBennequin.toSp2.symm x, hi, by simp⟩
      exact hx (Set.mem_iUnion.mpr ⟨i, this⟩)
    change BenBelgacemBennequin.toTgt3
      (ψ (BenBelgacemBennequin.toSp2.symm x)) = 0
    rw [hzero _ hx']
    simp

private theorem locInj_to_article {ψ : BenBelgacemBennequin.E2 → BenBelgacemBennequin.E3}
    {Ω : Set (Homogenization.Sp 2)}
    (hψ : BenBelgacemBennequin.LocallyInjectiveOn ψ
      (BenBelgacemBennequin.toSp2.symm '' closure Ω)) :
    Sec3.LocInjOn (BenBelgacemBennequin.toModel ψ) (closure Ω) := by
  intro x hx
  let y := BenBelgacemBennequin.toSp2.symm x
  have hy : y ∈ BenBelgacemBennequin.toSp2.symm '' closure Ω := ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hinj⟩ := hψ y hy
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp
    BenBelgacemBennequin.toSp2.symm.continuous.continuousAt r hr
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hab
  have ha' : dist (BenBelgacemBennequin.toSp2.symm a) y < r := by
    exact hmap (by simpa [y] using ha)
  have hb' : dist (BenBelgacemBennequin.toSp2.symm b) y < r := by
    exact hmap (by simpa [y] using hb)
  have hψeq : ψ (BenBelgacemBennequin.toSp2.symm a) =
      ψ (BenBelgacemBennequin.toSp2.symm b) :=
    BenBelgacemBennequin.toTgt3.injective (by simpa [BenBelgacemBennequin.toModel] using hab)
  have hpre : BenBelgacemBennequin.toSp2.symm a = BenBelgacemBennequin.toSp2.symm b :=
    hinj ha' hb' hψeq
  exact BenBelgacemBennequin.toSp2.symm.injective hpre

set_option maxHeartbeats 800000 in
theorem citedTh43_of_local_proof {P : ℝ≥0∞} (hP1 : 1 ≤ P) (hPtop : P < ⊤) :
    Sec3.CitedTh43 P := by
  intro hP1' hPtop' S hS hSb hSL u
  choose ψ hA hI hLip hv hd using fun n : ℕ =>
    BenBelgacemBennequin.exists_affRegLi_approx
      BenBelgacemBennequin.whitneyTypicalDensity_proof
      BenBelgacemBennequin.elementsFinisProp_proof u hS hSb hSL hP1 hPtop
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)))
  choose s hfun hgrad using fun n : ℕ =>
    let ⟨K, hK⟩ := hLip n
    BenBelgacemBennequin.exists_w1p_of_lipschitz hK hSb hS.measurableSet P
  refine ⟨s, ?_, ?_⟩
  · intro n
    refine ⟨BenBelgacemBennequin.toModel (ψ n),
      affRegC_to_article (hA n), locInj_to_article (hI n), hfun n, ?_⟩
    rw [hgrad n]
  · refine ⟨?_, ?_⟩
    · have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) (fun n => by
          change eLpNorm ((s n).toFun - u.toFun) P (volume.restrict S) ≤ _
          rw [hfun n]
          simpa only [Nat.cast_add, Nat.cast_one] using hv n)
    · have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) (fun n => by
          change eLpNorm ((s n).grad - u.grad) P (volume.restrict S) ≤ _
          rw [hgrad n]
          change eLpNorm (fun x => fderiv ℝ (BenBelgacemBennequin.toModel (ψ n)) x -
            u.grad x) P (volume.restrict S) ≤ _
          simpa only [Nat.cast_add, Nat.cast_one] using hd n)

end Bridge

end Det3D2D
