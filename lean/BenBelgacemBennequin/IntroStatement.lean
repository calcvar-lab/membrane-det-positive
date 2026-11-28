import BenBelgacemBennequin.SobolevBridge
import BenBelgacemBennequin.GEStatement
import Homogenization.Examples.ProperDomain

/-!
# Chapter 1 of the article: definitions and target statements

`\section{Introduction and preliminaries}` (§1.1–§1.4). This file only contains
definitions and the target statements (as `Prop`s); proofs live in the
`Intro*.lean` modules. The classical theorems quoted in §1 (Ball–Murat,
Acerbi–Fusco, Dacorogna, Le Dret–Raoult) are first used as explicit hypotheses,
never as axioms, and then proved.

Conventions: `W : 𝕄^{m×N} → [0,∞]` (`Mat m N → ℝ≥0∞`), `Y = ]0,1[^N`, `|F|` is
the Frobenius norm `matrixFrobeniusNorm`, `1 < p < ∞`, weak convergence in
`Lᵖ(Ω;E)` is tested against `L^{p'}(Ω;E*)`.
-/

namespace BenBelgacemBennequin

open MeasureTheory Set Filter Topology Homogenization
open scoped ENNReal NNReal

noncomputable section

variable {m N : ℕ}

/-! ### §1.1 Functionals and weak convergence -/

/-- The unit cube `Y = ]0,1[^N`. -/
def unitCube (N : ℕ) : Set (Sp N) := Set.pi univ fun _ => Ioo 0 1

/-- `W^{1,∞}_0(U;ℝᵐ)`: Lipschitz maps vanishing outside `U`. -/
def W1inf0 (U : Set (Sp N)) : Set (Sp N → Tgt m) :=
  {φ | (∃ K, LipschitzWith K φ) ∧ ∀ y ∉ U, φ y = 0}

/-- Weak convergence in `Lᵖ(Ω;E)`, `1 < p < ∞`: testing against `L^{p'}(Ω;E*)`. -/
def WeakLpTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (Ω : Set (Sp N)) (f : ℕ → Sp N → E) (g : Sp N → E) : Prop :=
  ∀ (q : ℝ≥0∞) (ℓ : Sp N → (E →L[ℝ] ℝ)), p⁻¹ + q⁻¹ = 1 → MemLp ℓ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ℓ x (f n x)) atTop (𝓝 (∫ x in Ω, ℓ x (g x)))

/-- Weak convergence `uₙ ⇀ u` in `W^{1,p}(Ω;ℝᵐ)`. -/
def WeakW1pTendsto (p : ℝ≥0∞) (Ω : Set (Sp N)) (u : ℕ → W1p N m p Ω) (v : W1p N m p Ω) : Prop :=
  WeakLpTendsto p Ω (fun n => (u n).toFun) v.toFun ∧
    WeakLpTendsto p Ω (fun n => (u n).grad) v.grad

/-- `I(φ) = ∫_Ω W(∇φ)`. -/
def energy (W : Mat m N → ℝ≥0∞) {p : ℝ≥0∞} {Ω : Set (Sp N)} (u : W1p N m p Ω) : ℝ≥0∞ :=
  ∫⁻ x in Ω, W (u.grad x)

/-- `I` is sequentially weakly lower semicontinuous (swlsc) in `W^{1,p}(Ω;ℝᵐ)`. -/
def IsSWLSC (p : ℝ≥0∞) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞) : Prop :=
  ∀ (u : ℕ → W1p N m p Ω) (v : W1p N m p Ω), WeakW1pTendsto p Ω u v →
    energy W v ≤ liminf (fun n => energy W (u n)) atTop

/-- The growth condition of order `p`, `W(F) ≤ c(1 + |F|ᵖ)` (CondCroiss). -/
def HasGrowth (p : ℝ) (W : Mat m N → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F, W F ≤ ENNReal.ofReal (c * (1 + matrixFrobeniusNorm F ^ p))

/-- Coercivity of order `p`, `W(F) ≥ C|F|ᵖ` (standing assumption of the article, §1.1).
Without it the weak relaxation formulas fail: `W(t) = (1+t²)⁻¹` has `𝒬W = 0`. -/
def IsCoercive (p : ℝ) (W : Mat m N → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ F, ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) ≤ W F

/-! ### §1.2 Convexity notions -/

/-- **Definition Def_Quasi** (Morrey): `W(F) ≤ ∫_Y W(F + ∇φ)` for `φ ∈ W^{1,∞}_0(Y)`. -/
def IsQuasiconvex (W : Mat m N → ℝ≥0∞) : Prop :=
  ∀ (F : Mat m N) (φ : Sp N → Tgt m), φ ∈ (W1inf0 (unitCube N) : Set (Sp N → Tgt m)) →
    W F ≤ ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)

/-- Convexity (CondConvexity), for `[0,∞]`-valued `W`. -/
def IsConvexW (W : Mat m N → ℝ≥0∞) : Prop :=
  ∀ (F F' : Mat m N) (t : ℝ), 0 < t → t < 1 →
    W (t • F + (1 - t) • F') ≤ ENNReal.ofReal t * W F + ENNReal.ofReal (1 - t) * W F'

/-- Rank-one matrices `a ⊗ b`. -/
def rankOne (a : Tgt m) (b : Sp N →L[ℝ] ℝ) : Mat m N := b.smulRight a

/-- Rank-one convexity: (CondConvexity) along `F - F' = a ⊗ b`. -/
def IsRankOneConvex (W : Mat m N → ℝ≥0∞) : Prop :=
  ∀ (F : Mat m N) (a : Tgt m) (b : Sp N →L[ℝ] ℝ) (t : ℝ), 0 < t → t < 1 →
    W (F + t • rankOne a b) ≤
      ENNReal.ofReal t * W (F + rankOne a b) + ENNReal.ofReal (1 - t) * W F

/-- The determinant of a square matrix. -/
def matDet (F : Mat N N) : ℝ := LinearMap.det (F : Sp N →ₗ[ℝ] Sp N)

/-- Polyconvexity for `m = N = 3`: `W(F) = g(F, cof F, det F)` with `g` convex
(`cof F` represented by the adjugate). -/
def IsPolyconvex3 (W : Mat 3 3 → ℝ≥0∞) : Prop :=
  ∃ g : Mat 3 3 × Mat 3 3 × ℝ → ℝ≥0∞,
    (∀ (z z' : Mat 3 3 × Mat 3 3 × ℝ) (t : ℝ), 0 < t → t < 1 →
      g (t • z + (1 - t) • z') ≤ ENNReal.ofReal t * g z + ENNReal.ofReal (1 - t) * g z') ∧
    ∀ F, W F = g (F, LinearMap.toContinuousLinearMap
      (Matrix.toLin' (Matrix.transpose (Matrix.adjugate (LinearMap.toMatrix' (F : Sp 3 →ₗ[ℝ] Sp 3))))),
      matDet F)

/-! ### §1.3 Relaxation -/

/-- The relaxed functional `Ī(φ) = inf {liminf I(φₙ) : φₙ ⇀ φ}` (DefFunctRelax). -/
def relaxedEnergy (p : ℝ≥0∞) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞) (v : W1p N m p Ω) :
    ℝ≥0∞ :=
  ⨅ (u : ℕ → W1p N m p Ω) (_ : WeakW1pTendsto p Ω u v), liminf (fun n => energy W (u n)) atTop

/-- The quasiconvex envelope `𝒬W`: the supremum of the Borel quasiconvex `g ≤ W`. -/
def QW (W : Mat m N → ℝ≥0∞) (F : Mat m N) : ℝ≥0∞ :=
  ⨆ (g : Mat m N → ℝ≥0∞) (_ : Measurable g ∧ IsQuasiconvex g ∧ g ≤ W), g F

/-- `𝒵W(F) = inf {∫_Y W(F + ∇φ) : φ ∈ Aff₀(Y;ℝᵐ)}` (DefOfZW). -/
def ZW (W : Mat m N → ℝ≥0∞) (F : Mat m N) : ℝ≥0∞ :=
  ⨅ φ ∈ (Aff0 (unitCube N) : Set (Sp N → Tgt m)), ∫⁻ y in unitCube N, W (F + fderiv ℝ φ y)

/-- The linear term `J(φ) = ∫_Ω ⟨f, φ⟩`. -/
def loadTerm {p : ℝ≥0∞} {Ω : Set (Sp N)} (f : Sp N → (Tgt m →L[ℝ] ℝ)) (u : W1p N m p Ω) : ℝ :=
  ∫ x in Ω, f x (u.toFun x)

/-- `E = I − J` with values in `ℝ ∪ {+∞}`. -/
def totalEnergy (W : Mat m N → ℝ≥0∞) {p : ℝ≥0∞} {Ω : Set (Sp N)}
    (f : Sp N → (Tgt m →L[ℝ] ℝ)) (u : W1p N m p Ω) : EReal :=
  (energy W u : EReal) - (loadTerm f u : EReal)

/-- The relaxed functional `Ē` of `E` (PrelaxBiS, without boundary condition). -/
def relaxedTotalEnergy (W : Mat m N → ℝ≥0∞) (p : ℝ≥0∞) (Ω : Set (Sp N))
    (f : Sp N → (Tgt m →L[ℝ] ℝ)) (v : W1p N m p Ω) : EReal :=
  ⨅ (u : ℕ → W1p N m p Ω) (_ : WeakW1pTendsto p Ω u v),
    liminf (fun n => totalEnergy W f (u n)) atTop

/-! ### §1.4 3D-2D passage -/

/-- The point `(x, t) ∈ ℝ³` for `x ∈ ℝ²`. -/
def liftPt (x : Sp 2) (t : ℝ) : Sp 3 := ![x 0, x 1, t]

/-- The inclusion `ℝ² → ℝ³`, `v ↦ (v, 0)`. -/
def inclPlane : Sp 2 →L[ℝ] Sp 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![v 0, v 1, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- `S_ε = S × ]-ε/2, ε/2[`. -/
def thinDomain (S : Set (Sp 2)) (ε : ℝ) : Set (Sp 3) :=
  {y | ![y 0, y 1] ∈ S ∧ |y 2| < ε / 2}

/-- `(ξ | ζ) ∈ 𝕄^{3×3}` for `ξ ∈ 𝕄^{3×2}`, `ζ ∈ ℝ³`. -/
def matJoin (ξ : Mat 3 2) (ζ : Tgt 3) : Mat 3 3 :=
  ξ.comp (LinearMap.toContinuousLinearMap
      { toFun := fun v : Sp 3 => (![v 0, v 1] : Sp 2)
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight ζ

/-- `W₀(ξ) = inf_ζ W(ξ | ζ)` (W_0). -/
def W0 (W : Mat 3 3 → ℝ≥0∞) (ξ : Mat 3 2) : ℝ≥0∞ := ⨅ ζ : Tgt 3, W (matJoin ξ ζ)

/-- `I_ε(φ) = ε⁻¹ ∫_{S_ε} W(∇φ)` (TriDimEnerMem). -/
def thinEnergy (W : Mat 3 3 → ℝ≥0∞) {p : ℝ≥0∞} {S : Set (Sp 2)} (ε : ℝ)
    (φ : W1p 3 3 p (thinDomain S ε)) : ℝ≥0∞ :=
  ENNReal.ofReal ε⁻¹ * ∫⁻ y in thinDomain S ε, W (φ.grad y)

/-- `I_mem(ψ) = ∫_S W_mem(∇ψ)` (BiDimEnerMem). -/
def membraneEnergy (Wmem : Mat 3 2 → ℝ≥0∞) {p : ℝ≥0∞} {S : Set (Sp 2)}
    (ψ : W1p 2 3 p S) : ℝ≥0∞ :=
  ∫⁻ x in S, Wmem (ψ.grad x)

/-- The thickness average `π_ε(φ)` (PourAJOUTRmK) and its in-plane gradient. -/
def avgFun {p : ℝ≥0∞} {S : Set (Sp 2)} (ε : ℝ) (φ : W1p 3 3 p (thinDomain S ε)) (x : Sp 2) :
    Tgt 3 :=
  ε⁻¹ • ∫ t in Ioo (-(ε / 2)) (ε / 2), φ.toFun (liftPt x t)

def avgGrad {p : ℝ≥0∞} {S : Set (Sp 2)} (ε : ℝ) (φ : W1p 3 3 p (thinDomain S ε)) (x : Sp 2) :
    Mat 3 2 :=
  ε⁻¹ • ∫ t in Ioo (-(ε / 2)) (ε / 2), (φ.grad (liftPt x t)).comp inclPlane

/-- `π_{εₙ}(φₙ) ⇀ ψ` in `W^{1,p}(S;ℝ³)`. -/
def AvgWeakTendsto (p : ℝ≥0∞) (S : Set (Sp 2)) (ε : ℕ → ℝ)
    (φ : ∀ n, W1p 3 3 p (thinDomain S (ε n))) (ψ : W1p 2 3 p S) : Prop :=
  WeakLpTendsto p S (fun n => avgFun (ε n) (φ n)) ψ.toFun ∧
    WeakLpTendsto p S (fun n => avgGrad (ε n) (φ n)) ψ.grad

/-- **Definition DefGammaPiConvergence**: `I_mem = Γ(π)-lim_{ε→0} I_ε`, along every
sequence `εₙ → 0⁺`. -/
def GammaPiConverges (p : ℝ≥0∞) (S : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞)
    (Wmem : Mat 3 2 → ℝ≥0∞) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    (∀ (ψ : W1p 2 3 p S) (φ : ∀ n, W1p 3 3 p (thinDomain S (ε n))),
      AvgWeakTendsto p S ε φ ψ →
        membraneEnergy Wmem ψ ≤ liminf (fun n => thinEnergy W (ε n) (φ n)) atTop) ∧
    ∀ ψ : W1p 2 3 p S, ∃ φ : ∀ n, W1p 3 3 p (thinDomain S (ε n)),
      AvgWeakTendsto p S ε φ ψ ∧
        limsup (fun n => thinEnergy W (ε n) (φ n)) atTop ≤ membraneEnergy Wmem ψ

/-! ### Target statements -/

/-- Lipschitz domains of `ℝᴺ`: near each boundary point `x`, after a linear change of
coordinates `A` (bi-Lipschitz, so the class is the usual one), `Ω` is the strict epigraph
`{y_i > g(y)}` of a Lipschitz function `g` of the other coordinates, inside a cylinder. -/
def IsLipschitzDomainN (Ω : Set (Sp N)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (A : Sp N ≃L[ℝ] Sp N) (i : Fin N) (g : Sp N → ℝ) (K : ℝ≥0) (r h : ℝ),
    0 < r ∧ 0 < h ∧ LipschitzWith K g ∧ (∀ y, g y = g (Function.update y i 0)) ∧ g 0 = 0 ∧
    (∀ y, ‖Function.update y i 0‖ < r → |g y| < h / 2) ∧
    ∀ z : Sp N, ‖Function.update (A (z - x)) i 0‖ < r → |A (z - x) i| < h →
      (z ∈ Ω ↔ g (A (z - x)) < A (z - x) i)

/-- Common hypotheses on the domain: bounded, open, nonempty, Lipschitz. -/
def GoodDomain (Ω : Set (Sp N)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsLipschitzDomainN Ω

/-- Convexity implies quasiconvexity. -/
def convex_imp_quasiconvex : Prop :=
  ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → IsConvexW W → IsQuasiconvex W

/-- In the scalar case `min(m,N) = 1`, finite quasiconvex functions are convex. -/
def scalar_quasiconvex_imp_convex : Prop :=
  ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), (m = 1 ∨ N = 1) → Measurable W → (∀ F, W F ≠ ⊤) →
    IsQuasiconvex W → IsConvexW W

/-- `F ↦ |det F|` is quasiconvex but not convex (`m = N > 1`). -/
def absDet_quasiconvex_not_convex : Prop :=
  ∀ N : ℕ, 1 < N →
    IsQuasiconvex (fun F : Mat N N => ENNReal.ofReal |matDet F|) ∧
      ¬ IsConvexW (fun F : Mat N N => ENNReal.ofReal |matDet F|)

/-- Polyconvexity implies quasiconvexity (`m = N = 3`). -/
def polyconvex_imp_quasiconvex : Prop :=
  ∀ W : Mat 3 3 → ℝ≥0∞, Measurable W → IsPolyconvex3 W → IsQuasiconvex W

/-- Finite quasiconvex functions are rank-one convex. -/
def quasiconvex_finite_imp_rankOneConvex : Prop :=
  ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → (∀ F, W F ≠ ⊤) →
    IsQuasiconvex W → IsRankOneConvex W

/-- **Theorem CondNessDeQuasi** (Ball–Murat, Cor. 3.2). -/
def condNessDeQuasi : Prop :=
  ∀ (m N : ℕ) (p : ℝ≥0∞) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞),
    GoodDomain Ω → 1 < p → p < ⊤ → Measurable W → IsSWLSC p Ω W → IsQuasiconvex W

/-- **Theorem BallSciTheorem** (Ball–Murat, Thm. 4.5(i)): `W(F) = |F|ᵖ + h(det F)`,
`h` lsc and convex, `p ≥ N`. -/
def ballSciTheorem : Prop :=
  ∀ (N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (h : ℝ → ℝ≥0∞),
    GoodDomain Ω → 1 < p → (N : ℝ) ≤ p → LowerSemicontinuous h →
    (∀ (s t r : ℝ), 0 < r → r < 1 →
      h (r * s + (1 - r) * t) ≤ ENNReal.ofReal r * h s + ENNReal.ofReal (1 - r) * h t) →
    IsSWLSC (ENNReal.ofReal p) Ω
      (fun F : Mat N N => ENNReal.ofReal (matrixFrobeniusNorm F ^ p) + h (matDet F))

/-- **Theorem AcerbiFuscoTheorem**: continuous, quasiconvex, growth of order `p`
`⇒` `I` swlsc in `W^{1,p}`. -/
def acerbiFuscoTheorem : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞),
    GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) → IsQuasiconvex W →
    HasGrowth p W → IsSWLSC (ENNReal.ofReal p) Ω W

/-- The three properties of relaxation (§1.3), without boundary condition: `α = ᾱ`,
weak limits of minimizing sequences minimize `Ē`, and minimizers of `Ē` are weak
limits of minimizing sequences (`W` coercive). -/
def relaxationProperties : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞) (f : Sp N → (Tgt m →L[ℝ] ℝ))
    (q : ℝ≥0∞), GoodDomain Ω → 1 < p → Measurable W →
    (∃ C : ℝ, 0 < C ∧ ∀ F, ENNReal.ofReal (C * matrixFrobeniusNorm F ^ p) ≤ W F) →
    (ENNReal.ofReal p)⁻¹ + q⁻¹ = 1 → MemLp f q (volume.restrict Ω) →
    (⨅ u, totalEnergy W f (u : W1p N m (ENNReal.ofReal p) Ω)) =
        (⨅ u, relaxedTotalEnergy W (ENNReal.ofReal p) Ω f u) ∧
    (∀ (u : ℕ → W1p N m (ENNReal.ofReal p) Ω) (v : W1p N m (ENNReal.ofReal p) Ω),
      Tendsto (fun n => totalEnergy W f (u n)) atTop (𝓝 (⨅ w : W1p N m (ENNReal.ofReal p) Ω, totalEnergy W f w)) →
      WeakW1pTendsto (ENNReal.ofReal p) Ω u v →
      relaxedTotalEnergy W (ENNReal.ofReal p) Ω f v = ⨅ w : W1p N m (ENNReal.ofReal p) Ω, relaxedTotalEnergy W (ENNReal.ofReal p) Ω f w) ∧
    (∀ v : W1p N m (ENNReal.ofReal p) Ω,
      relaxedTotalEnergy W (ENNReal.ofReal p) Ω f v = (⨅ w : W1p N m (ENNReal.ofReal p) Ω, relaxedTotalEnergy W (ENNReal.ofReal p) Ω f w) →
      ∃ u : ℕ → W1p N m (ENNReal.ofReal p) Ω, WeakW1pTendsto (ENNReal.ofReal p) Ω u v ∧
        Tendsto (fun n => totalEnergy W f (u n)) atTop (𝓝 (⨅ w : W1p N m (ENNReal.ofReal p) Ω, totalEnergy W f w)))

/-- `Ē = Ī − J` (§1.3). -/
def relaxedTotal_eq : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞) (f : Sp N → (Tgt m →L[ℝ] ℝ))
    (q : ℝ≥0∞), GoodDomain Ω → 1 < p → (ENNReal.ofReal p)⁻¹ + q⁻¹ = 1 →
    MemLp f q (volume.restrict Ω) → ∀ v : W1p N m (ENNReal.ofReal p) Ω,
      relaxedTotalEnergy W (ENNReal.ofReal p) Ω f v =
        (relaxedEnergy (ENNReal.ofReal p) Ω W v : EReal) - (loadTerm f v : EReal)

/-- **Theorem DacorognaTheorem**: `W` continuous, coercive, with growth `⇒` (FunctRelax) holds
with `W̄ = 𝒬W = 𝒵W`. -/
def dacorognaTheorem : Prop :=
  ∀ (m N : ℕ) (p : ℝ) (Ω : Set (Sp N)) (W : Mat m N → ℝ≥0∞),
    GoodDomain Ω → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) → HasGrowth p W →
    IsCoercive p W →
    QW W = ZW W ∧ ∀ v : W1p N m (ENNReal.ofReal p) Ω,
      relaxedEnergy (ENNReal.ofReal p) Ω W v = ∫⁻ x in Ω, QW W (v.grad x)

/-- **Theorem QuasiconvexificationFormulaTheorem** (Dacorogna): `W` finite `⇒ 𝒬W = 𝒵W`. -/
def quasiconvexificationFormula : Prop :=
  ∀ (m N : ℕ) (W : Mat m N → ℝ≥0∞), Measurable W → (∀ F, W F ≠ ⊤) → QW W = ZW W

/-- **Theorem LeDretRaoult**: `W` continuous with growth `⇒ I_mem = Γ(π)-lim I_ε`
with `W_mem = 𝒬W₀`. -/
def leDretRaoultTheorem : Prop :=
  ∀ (p : ℝ) (S : Set (Sp 2)) (W : Mat 3 3 → ℝ≥0∞),
    GoodDomain S → IsLipschitzDomain S → 1 < p → Continuous W → (∀ F, W F ≠ ⊤) →
    HasGrowth p W → IsCoercive p W →
    GammaPiConverges (ENNReal.ofReal p) S W (QW (W0 W))

end

end BenBelgacemBennequin
