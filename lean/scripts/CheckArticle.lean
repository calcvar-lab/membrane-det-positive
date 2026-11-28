import MembraneDetPos
import Homogenization.ZenvelopefactsPaper
import Homogenization.ZaffFinite
import Det3D2D.Section5.Michael
import Det3D2D.Section5.InfIntegral
import BenBelgacemBennequin.GEWhitneyFinal
import BenBelgacemBennequin.GEImmersion
import BenBelgacemBennequin.GECapacity
import BenBelgacemBennequin.GEVectorField
import BenBelgacemBennequin.GEElementsFinis
import BenBelgacemBennequin.TemporalSmoothingTheorem
import BenBelgacemBennequin.TheoremT
import BenBelgacemBennequin.RadialLift
import BenBelgacemBennequin.VertexSmoothing

/-! Axioms of every declaration listed in `REGISTRY.md` for a numbered statement of the article. -/

#print axioms MembraneDetPos.mainTheorem
#print axioms MembraneDetPos.Article.lem_W0
#print axioms Homogenization.Zenvelopefacts_i_paper
#print axioms Homogenization.meanZaff
#print axioms Homogenization.lemmaree
#print axioms BenBelgacemBennequin.aff0GradientCompactApproximation_proof
#print axioms MembraneDetPos.Article.prop_Z
#print axioms BenBelgacemBennequin.thExample_mNplus1_membrane_of_Hyp3
#print axioms MembraneDetPos.Article.cor_ZW0
#print axioms Det3D2D.Bridge.citedGeneralThRelax_3x2_proof
#print axioms MembraneDetPos.Article.th_reduced
#print axioms Det3D2D.Sec3.Ibar_le_of_seq
#print axioms Det3D2D.Sec3.Ibar_le_GammaLiminf
#print axioms Det3D2D.Sec3.Ibar_eq_integral_ZW
#print axioms Det3D2D.Michael.exists_selection_through
#print axioms Det3D2D.iInf_lintegral_contSelAE_eq_iUnion
#print axioms Det3D2D.Sec3.lintegral_W0_eq_iInf
#print axioms Det3D2D.Sec3.limsup_energyRed_le_I0
#print axioms Det3D2D.Sec3.gammaLimsup_energyRed_le_IdiffStar
#print axioms Det3D2D.Bridge.citedBenBelgacemBennequin_proof
#print axioms Det3D2D.Bridge.citedTh43_of_local_proof
#print axioms Det3D2D.Sec3.exists_Cstar_near_of_AffLi
#print axioms Det3D2D.Sec3.IdiffStar_le_IAffLi
#print axioms Det3D2D.Sec3.Renv_eq_iInf_Rseq
#print axioms Det3D2D.Sec3.upperSemicontinuous_Rseq
#print axioms Det3D2D.Sec3.Renv_W0_growth_continuous
#print axioms Det3D2D.Sec3.exists_lam_data
#print axioms Det3D2D.Sec3.exists_lam_step
#print axioms Det3D2D.Sec3.IAffLi_le_Renv
#print axioms Det3D2D.Sec3.Ibar_eq_IdiffStar
#print axioms Det3D2D.Bridge.thinEnergy_eq_energy3_pushThin_continuous
#print axioms Det3D2D.Bridge.avgFun_pushThin_eq_avg_ae
#print axioms Det3D2D.Bridge.avgGrad_pushThin_eq_avgW1p_grad_ae
#print axioms MembraneDetPos.gpliminf
#print axioms MembraneDetPos.gplimsup
#print axioms BenBelgacemBennequin.whitneyTypicalDensity_proof
#print axioms BenBelgacemBennequin.immLin_of_close
#print axioms BenBelgacemBennequin.exists_capacity_cutoff
#print axioms BenBelgacemBennequin.exists_positive_along_kernel
#print axioms BenBelgacemBennequin.gromovEliashbergBis_proof
#print axioms BenBelgacemBennequin.elementsFinisProp_proof
#print axioms BenBelgacemBennequin.exists_temporal_smoothing
#print axioms BenBelgacemBennequin.exists_spherical_regular_homotopy
#print axioms BenBelgacemBennequin.exists_smoothing_of_spherical_regular_homotopy
#print axioms BenBelgacemBennequin.exists_vertex_smoothing
