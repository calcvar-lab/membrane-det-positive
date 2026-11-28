# Registry — `paper/main.tex`

This registry maps the numbered statements of the article to the Lean declarations of this
directory. It is read by `visual-paper/build/build.py`.

**Status.** `proved` means that the listed declarations prove the statement of the article, in the
formal setting described in Appendix A of the article (Subsection A.3 gives the conventions on
norms and on the hypotheses). Every numbered statement is `proved`. Remarks are not listed.

All the declarations listed here use only the axioms `propext`, `Classical.choice` and
`Quot.sound` (`lake env lean scripts/CheckArticle.lean`).

| LaTeX label | Lean declaration / location | Status | Note | Cost |
|---|---|---|---|---|
| `th:main` | `MembraneDetPos.mainTheorem`, `MembraneDetPos.MainStatement`, `MembraneDetPos.thMemb2_proof`, `MembraneDetPos.hasLipschitzBoundary_of_isLipschitzDomainN` — [`Main.lean`](MembraneDetPos/Main.lean), [`Statement.lean`](MembraneDetPos/Statement.lean), [`Proof.lean`](MembraneDetPos/Proof.lean), [`Lipschitz.lean`](MembraneDetPos/Lipschitz.lean) | proved | Same objects, quantifiers, hypotheses (H1)–(H3) with `det > 0`, and conclusion as Theorem 1. | — |
| `def:qc` | `IsQuasiconvex`, `QW` — [`IntroStatement.lean`](BenBelgacemBennequin/IntroStatement.lean) | proved | Lean definition. | — |
| `def:Z` | `ZW`, `Aff0`, `IsPWAffine` — [`IntroStatement.lean`](BenBelgacemBennequin/IntroStatement.lean) | proved | Lean definition. | — |
| `def:gammapi` | `GammaPiConverges`, `AvgWeakTendsto`, `WeakLpTendsto`, `thinEnergy`, `membraneEnergy` — [`IntroStatement.lean`](BenBelgacemBennequin/IntroStatement.lean) | proved | Lean definition. | — |
| `lem:W0` | `MembraneDetPos.Article.lem_W0`, `Det3D2D.Sec3.continuous_W0`, `Det3D2D.Sec3.W0_eq_top_iff`, `W0_has_growth_of_cross_lower_bound_of_positive_det` — [`Article.lean`](MembraneDetPos/Article.lean), [`Basic.lean`](Det3D2D/Section3/Basic.lean), [`IntroMembraneDacorogna.lean`](BenBelgacemBennequin/IntroMembraneDacorogna.lean) | proved | The four items, in the notation of the statement. | — |
| `prop:Zfacts` | `Homogenization.Zenvelopefacts_i_paper`, `Homogenization.meanZaff`, `Homogenization.lemmaree`, `ZW_eq_Zaff` — [`ZenvelopefactsPaper.lean`](Homogenization/ZenvelopefactsPaper.lean), [`ZaffFinite.lean`](Homogenization/ZaffFinite.lean) | proved | Results of the Homogenization paper, proved in its formalization. | — |
| `lem:affapprox` | `aff0GradientCompactApproximation_proof` — [`IntroAff0Compact.lean`](BenBelgacemBennequin/IntroAff0Compact.lean) | proved | Proved for all dimensions m, N. | — |
| `prop:Z` | `MembraneDetPos.Article.prop_Z`, `continuous_ZW_of_finite_values`, `isQuasiconvex_ZW_of_finite_ZW`, `quasiconvex_finite_imp_rankOneConvex_proof`, `QW_eq_ZW_of_ZW_finite` — [`Article.lean`](MembraneDetPos/Article.lean), [`IntroQuasiconvexification.lean`](BenBelgacemBennequin/IntroQuasiconvexification.lean), [`IntroRankOne.lean`](BenBelgacemBennequin/IntroRankOne.lean) | proved | — | — |
| `prop:ZW0growth` | `BenBelgacemBennequin.thExample_mNplus1_membrane_of_Hyp3` — [`IntroChapter2.lean`](BenBelgacemBennequin/IntroChapter2.lean) | proved | `HasGrowth p (ZW (W0 W))` under (H3) and `1 < p`. | — |
| `cor:ZW0` | `MembraneDetPos.Article.cor_ZW0` — [`Article.lean`](MembraneDetPos/Article.lean) | proved | — | — |
| `th:relax` | `Det3D2D.Bridge.citedGeneralThRelax_3x2_proof` — [`Relaxation.lean`](Det3D2D/Bridge/Relaxation.lean) | proved | Uses the formalized theorems of Acerbi–Fusco and Dacorogna in the case m = 3, N = 2. | — |
| `th:reduced` | `MembraneDetPos.Article.th_reduced`, `MembraneDetPos.theorem32_unconditional` — [`Article.lean`](MembraneDetPos/Article.lean), [`Proof.lean`](MembraneDetPos/Proof.lean) | proved | Γ-convergence of the reduced functionals for the topology of Lᵖ (`Theorem32Statement`). | — |
| `prop:liminfseq` | `Det3D2D.Sec3.Ibar_le_of_seq` — [`GammaLiminf.lean`](Det3D2D/Section3/GammaLiminf.lean) | proved | — | — |
| `prop:liminf` | `Det3D2D.Sec3.Ibar_le_GammaLiminf` — [`GammaLiminf.lean`](Det3D2D/Section3/GammaLiminf.lean) | proved | — | — |
| `prop:Ibar` | `Det3D2D.Sec3.Ibar_eq_integral_ZW` — [`Membrane.lean`](Det3D2D/Section3/Membrane.lean) | proved | — | — |
| `th:michael` | `Det3D2D.Michael.exists_selection_through` — [`Michael.lean`](Det3D2D/Section5/Michael.lean) | proved | Proved for compact metric spaces. | — |
| `th:interchange` | `Det3D2D.iInf_lintegral_contSelAE_eq_iUnion` — [`InfIntegral.lean`](Det3D2D/Section5/InfIntegral.lean) | proved | — | — |
| `prop:W0interchange` | `Det3D2D.Sec3.lintegral_W0_eq_iInf` — [`DetPositive.lean`](Det3D2D/Section3/DetPositive.lean) | proved | — | — |
| `prop:immersion` | `Det3D2D.Sec3.limsup_energyRed_le_I0`, `Det3D2D.Sec3.limsup_energyRed_le_W0` — [`Prop3Gamma.lean`](Det3D2D/Section3/Prop3Gamma.lean), [`Prop3.lean`](Det3D2D/Section3/Prop3.lean) | proved | — | — |
| `prop:limsupdiff` | `Det3D2D.Sec3.gammaLimsup_energyRed_le_IdiffStar` — [`Prop3Gamma.lean`](Det3D2D/Section3/Prop3Gamma.lean) | proved | — | — |
| `th:bbb` | `Det3D2D.Bridge.citedBenBelgacemBennequin_proof` — [`BBBMesh.lean`](Det3D2D/Bridge/BBBMesh.lean) | proved | The vertex smoothing uses `hopf_umlaufsatz` and `whitney_graustein`. | — |
| `th:density` | `Det3D2D.Bridge.citedTh43_of_local_proof` — [`Approximation.lean`](Det3D2D/Bridge/Approximation.lean) | proved | — | — |
| `lem:bbbtransfer` | `Det3D2D.Sec3.exists_Cstar_near_of_AffLi` — [`Equality37.lean`](Det3D2D/Section3/Equality37.lean) | proved | — | — |
| `prop:diffaff` | `Det3D2D.Sec3.IdiffStar_le_IAffLi` — [`Equality37.lean`](Det3D2D/Section3/Equality37.lean) | proved | — | — |
| `prop:RW0` | `Det3D2D.Sec3.Renv_eq_iInf_Rseq`, `Det3D2D.Sec3.rankOneConvexOn_Renv`, `Det3D2D.Sec3.Renv_le`, `Det3D2D.Sec3.upperSemicontinuous_Rseq`, `Det3D2D.Sec3.Renv_W0_growth_continuous` — [`KohnStrang.lean`](Det3D2D/Section3/KohnStrang.lean), [`RankOneEnvelope.lean`](Det3D2D/Section3/RankOneEnvelope.lean), [`LamData.lean`](Det3D2D/Section3/LamData.lean) | proved | — | — |
| `lem:lamdata` | `Det3D2D.Sec3.exists_lam_data` — [`LamData.lean`](Det3D2D/Section3/LamData.lean) | proved | — | — |
| `lem:lamstep` | `Det3D2D.Sec3.exists_lam_step` — [`Lemma312.lean`](Det3D2D/Section3/Lemma312.lean) | proved | The construction of the proof is `lamPhi` (`LamTriangle.lean`), with `eventually_lintegral_lam_le`, `isAffRegC_add_lamSum`, `locInjOn_add_lamSum`. | — |
| `prop:laminate` | `Det3D2D.Sec3.IAffLi_le_Renv` — [`Lemma312.lean`](Det3D2D/Section3/Lemma312.lean) | proved | — | — |
| `th:equality` | `Det3D2D.Sec3.Ibar_eq_IdiffStar` — [`Theorem37.lean`](Det3D2D/Section3/Theorem37.lean) | proved | With the two approximation theorems supplied by `citedBenBelgacemBennequin_proof` and `citedTh43_of_local_proof`. | — |
| `lem:rescale` | `Det3D2D.Bridge.W1p.pushThin`, `Det3D2D.Bridge.thinEnergy_eq_energy3_pushThin_continuous`, `Det3D2D.Bridge.avgFun_pushThin_eq_avg_ae`, `Det3D2D.Bridge.avgGrad_pushThin_eq_avgW1p_grad_ae` — [`GammaPi.lean`](Det3D2D/Bridge/GammaPi.lean) | proved | — | — |
| `prop:gpliminf` | `MembraneDetPos.gpliminf` — [`GammaPiArticle.lean`](MembraneDetPos/GammaPiArticle.lean) | proved | Stated with `QW (W0 W)`, equal to `ZW (W0 W)` by `cor:ZW0`. Same route as the paper: `prop:liminfseq` and `prop:Ibar`. | — |
| `prop:gplimsup` | `MembraneDetPos.gplimsup`, `Det3D2D.Bridge.theorem32_GammaPi_recovery_exact_AvgWeak_continuous` — [`GammaPiArticle.lean`](MembraneDetPos/GammaPiArticle.lean), [`GammaPi.lean`](Det3D2D/Bridge/GammaPi.lean) | proved | Diagonal index `recoveryStage N n = max {k ≤ n : N k ≤ n}`. | — |
| `def:typical` | `IsTypical`, `IsCuspPoint`, `planeJac` — [`GEStatement.lean`](BenBelgacemBennequin/GEStatement.lean) | proved | Lean definition. | — |
| `th:whitney` | `whitneyTypicalDensity_proof` — [`GEWhitneyFinal.lean`](BenBelgacemBennequin/GEWhitneyFinal.lean) | proved | In the C¹-on-compacts form stated in the paper. | — |
| `lem:stability` | `immLin_of_close` — [`GEImmersion.lean`](BenBelgacemBennequin/GEImmersion.lean) | proved | — | — |
| `lem:cutoff` | `exists_capacity_cutoff` — [`GECapacity.lean`](BenBelgacemBennequin/GECapacity.lean) | proved | — | — |
| `prop:transversal` | `exists_positive_along_kernel`, `kerField` — [`GEVectorField.lean`](BenBelgacemBennequin/GEVectorField.lean) | proved | — | — |
| `th:GE` | `gromovEliashbergBis_proof` — [`GEWhitneyFinal.lean`](BenBelgacemBennequin/GEWhitneyFinal.lean) | proved | — | — |
| `prop:FE` | `elementsFinisProp_proof` — [`GEElementsFinis.lean`](BenBelgacemBennequin/GEElementsFinis.lean) | proved | — | — |
| `lem:timesmooth` | `exists_temporal_smoothing` — [`TemporalSmoothingTheorem.lean`](BenBelgacemBennequin/TemporalSmoothingTheorem.lean) | proved | — | — |
| `lem:equator` | `exists_spherical_regular_homotopy` — [`TheoremT.lean`](BenBelgacemBennequin/TheoremT.lean) | proved | — | — |
| `lem:conical` | `exists_smoothing_of_spherical_regular_homotopy` — [`RadialLift.lean`](BenBelgacemBennequin/RadialLift.lean) | proved | — | — |
| `th:cone` | `exists_vertex_smoothing` — [`VertexSmoothing.lean`](BenBelgacemBennequin/VertexSmoothing.lean) | proved | — | — |
