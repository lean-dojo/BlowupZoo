/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.ClosedRayPrice

public import BoussinesqBlowup.Boundary.Analysis.HolderGapRate
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearBudget
public import BoussinesqBlowup.Boundary.Interfaces.HolderBounds
public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates

/-!
# The tables of the nonlinear terms as formulas

## Motivation

The final inequalities check sums of tables of the nonlinear terms, so they do not determine
the single tables. Which formula does each table have to dominate, and which quantities of the
approximate solutions are assumed to be bounded for that? (question `bb-assumed`)

## The idea

The forcing budget, the finite-rank budget and the nonlinear Hölder budget hold tables of the
pieces of the nonlinear terms of the modified system of Chen and Hou, Part I (5.104): the velocity
quantities `U/x₁`, `V/x₂`, `Ũ`, `Ṽ`, `Ũ_x`, `V_x`, `U_y` of the combined velocity
`U = u(ω + ε̄)` (5.93), the strain flow `Ŵ_{2,M}` (5.110b), and the transport, stretching and
finite-rank pieces of the two-point forcing (D.14) with the increments `|U(x) - U(z)|`. This
module fixes each table by a formula of Supplementary material I, Sections 8.1-8.5 and 8.9, in
quantities that are bounded by other hypotheses, and states the comparisons that make the tables
bound the pieces themselves.

The formulas follow the decomposition (5.93) `Ũ = U_A + U_FM`: the remainder `U_A` of the
finite-rank velocity approximation is bounded by the velocity tables (the tables
`vorticityVelocity`, `poissonVelocity` and the Hölder tables of Part II, Lemma 2.3, with the
better of the decaying and the growing weight as in (5.60)-(5.61)), and the finite-mode part
`U_FM = û(ω₁ + ε̄₁) + ũ(Ψ̂₂) - ε̄_xy(0) ∇^⊥((x y³/6) χ_ε̄)` by the bounds of the functionals, the
fields of the modes and the corrector in closed form, and time integrals of the velocities of
the approximate space-time solutions (`NonlinearTableBudget`). The constant `E = E_*` is the
bootstrap threshold and `a = FrozenProfile.strainBound = μ₆ E_* + |u_x(ε̄)(0)|` bounds the strain
`U_x(0)` (5.113).

* One-point formulas: `NonlinearTableBudget.velocityEnvelope` for `|Ũ_f(x)|`.
* Two-point formulas on `x ≠ z`, `h = x - z`, `B_j = μ_{h,j} g_j(h)`,
  `R_j(y) = (ψ_j/φ_{M,j})(y) E` with `φ_{M,j} = max(φ_j, μ_{g,j} φ_{g,j})`:
  `strainFreeIncrement` (`|δŨ|`, `|δṼ|` by the mean value theorem with segment maxima of the
  gradient tables), `weightedGradientIncrement` (`|δ(ψ₁ Ũ_x)|`, ... from the Hölder tables along
  the rectangular paths, Part I (5.40)-(5.42)), `gradientIncrement`,
  `velocityIncrementEnvelope`, `stretchEnvelope` ((D.14c)), `transportEnvelope` ((D.14b) with
  the near-origin form (8.49)), `finiteRankEnvelope` ((D.14d)-(D.14e), the factorization of
  Supplementary material I, Section 8.5.3 through `ψ_u` and `ψ₁`).
* `productBound`: the product estimate (8.22) with both splittings and the endpoint values.

## Main results

* `gradientComponent`, `planarComponent`, `originJetScalar`, `strainFlowScalar`, `holderFactor`,
  `holderValue`, `strainWeightRate`, `weightRateCoefficient`, `remainderRateCoefficient`: the
  notation of the formulas (definitions).
* `productBound`, `FrozenProfile.poissonLegPrice`, `remainderQuotientBound`, `remainderPathBound`,
  `ForcingBudget.remainderValue`: the product estimate and the bounds of the weighted remainder
  (definitions).
* `NonlinearTableBudget`: the tables `finiteVelocity`, `finiteVelocityIncrement`,
  `strainFlowIncrement`, `gradientMax`, `derivativeMax` (definition), and the formulas built on
  it: `functionalBound`, `finiteModeValue`, `finiteModeIncrement`, `velocityEnvelope`,
  `weightedGradientIncrement`, `gradientIncrement`, `strainFreeIncrement`,
  `velocityIncrementEnvelope`, `stretchEnvelope`, `transportRateIncrement`, `transportEnvelope`,
  `velocityFactorValue`, `velocityFactorIncrement`, `stateFactorValue`, `stateFactorIncrement`,
  `finiteRankEnvelope` (definitions).
* `NonlinearPointInputs` (all): the strain-flow integral, the two segment maxima and the full
  velocity quotient. `NonlinearEnvelopeInputs` adds two bounds for arbitrary scaled budgets;
  on the plane they hold by construction from the physical one-point envelope.
* `NonlinearEnvelopeInputs.holderPieces` (all): the nominal tuple satisfies the individual
  nonlinear pair estimates. `NonlinearTableCertificates.holderPieces_bound_le` (all) shows that
  every valid old tuple pays the nominal total.

## Relations

The budgets `ForcingBudget`, `FiniteRankNonlinearBudget` and `NonlinearHolderBudget` are defined
in `Interfaces/ForcingBounds.lean` and `Interfaces/NonlinearBudget.lean`; the velocity tables
`VelocityBudget` and the budgets `SpaceTimeBudget` of the modes in `Interfaces/Certificates.lean`;
the localized norms `PoissonErrorBudget` in `Interfaces/PoissonErrorCertificates.lean`.

In `Interfaces/Bundle.lean`, `NumericalBounds.nonlinearPointInputs` supplies the independent
checks on `Budgets.nonlinearTables`. `Stability/NonlinearTables.lean` proves that the formulas bound
the pieces of the nonlinear terms, `Stability/RelaxedTables.lean` the same for relaxed tables,
and `Stability/SplitNonlinearBounds.lean` concludes that the nonlinear bounds of the bootstrap
hold along a split (`SplitHistory.IsSplit.nonlinearBounded`). For 3D Euler,
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` uses the notation of the formulas.

## What stays open

The independent checks and the regional comparisons for the total are still inputs. The
construction of the nominal tuple does not verify a numerical margin.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.93)-(5.115), Appendix D.1,
  (D.3), (D.14), and its Supplementary material I, Sections 8.1-8.5, 8.9.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set MeasureTheory
open PDE (partialDerivWithin)

set_option linter.missingDocs true

/-- The gradient quantities `Ũ_x`, `V_x`, `U_y` in the order of
`ForcingBudget.strainFreeGradient`. -/
def gradientComponent : Fin 3 → VelocityComponent :=
  ![.ux, .vx, .uy]

/-- The velocity quantities `Ũ`, `Ṽ` in the order of `FiniteRankNonlinearBudget.velocity`. -/
def planarComponent : Fin 2 → VelocityComponent :=
  ![.u, .v]

/-- The second-order jet `D²_j f(0)` of the `j`-th component used by `Ŵ_{2,M}`: `∂_xy f(0)` for
the first two components and `∂_xx f(0)` for the third, as limits from the upper half-plane. -/
def originJetScalar (j : Fin 3) (f : ℝ^2 → ℝ) : ℝ :=
  ![mixedDerivAtOrigin f, mixedDerivAtOrigin f, xxDerivAtOrigin f] j

/-- The `j`-th component of the strain flow `Ŵ_{2,M}` of Part I (5.110b) as a function of the
`j`-th component `f` of the state: `c_j f - x ∂ₓf + y ∂ᵧf - D²_j f(0) f_{χ,j}` with
`c = (1, 1, 3)`, the derivatives within the closed upper half-plane. -/
def strainFlowScalar (j : Fin 3) (f : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  ![1, 1, 3] j * f x - x 0 * partialDerivWithin 0 f {y | 0 ≤ y 1} x +
      x 1 * partialDerivWithin 1 f {y | 0 ≤ y 1} x -
    originJetScalar j f * (nonlinearRange j).component j x

/-- **The product estimate** (Supplementary material I (8.22)) from bounds `δf ≤ df`,
`|f(x)| ≤ fx`, `|f(z)| ≤ fz` and the same for `g`: the better of
`df gx + fz dg`, `df gz + fx dg` and the endpoint values `fx gx + fz gz` bounds
`|f(x) g(x) - f(z) g(z)|`. -/
def productBound (df fx fz dg gx gz : ℝ) : ℝ :=
  min (min (df * gx + fz * dg) (df * gz + fx * dg)) (fx * gx + fz * gz)

/-- The Hölder factor `B_j = μ_{h,j} g_j(x - z)` of the `j`-th Hölder component. -/
def holderFactor (j : Fin 3) (x z : ℝ^2) : ℝ :=
  holderScale j * holderGap j (x - z)

/-- The bound `R_j(y) = (ψ_j/φ_{M,j})(y) E_*` of `|W₁ⱼ ψⱼ(y)|` under `E₄ ≤ E_*`, with
`φ_{M,j} = max(φ_j, μ_{g,j} φ_{g,j})`: the energy `E₃` controls both `|W₁ⱼ| φ_j` and
`μ_{g,j} |W₁ⱼ| φ_{g,j}`. Part I (D.14c) writes `ψ_j/φ_j`, which grows like `|y|^{1/42}` for
`j = 2, 3`. In `stretchEnvelope` it multiplies `B_j` times the bound `gradientIncrement` of the
increments of the velocity gradient, whose Hölder route divides a bound of `δ(ψ₁ Ũ_x)` by `ψ₁`,
of order `|y|^{-1/6}`; on far pairs at short distance that product grows like
`|y|^{1/6 + 1/42}`, and the far-pair constant of (D.16) could not bound it. Part I, Section 5.9.3
treats the far field with the growing weight, `|η₁ ψ₂/ψ₁| ≤ ‖η₁ φ_{g,2}‖ ψ₂/(ψ₁ φ_{g,2})`, which is
why `α_{g,n} = 1/3 + 10⁻⁸`; with `φ_{M,j}` the same balance holds here, since
`ψ_j/(ψ₁ φ_{M,j})` is bounded for `j = 2, 3`. -/
def holderValue (j : Fin 3) (y : ℝ^2) : ℝ :=
  holderWeight j y / max (decayWeight j y) (growScale j * growWeight j y) * energyThreshold

/-- The coefficient `T_{c_ω}/U_x(0) = (x ∂ₓψ_j - y ∂ᵧψ_j)/ψ_j` of the transport of the weight by
the linear strain, Part I (5.118). -/
def strainWeightRate (j : Fin 3) (y : ℝ^2) : ℝ :=
  (y 0 * partialDerivWithin 0 (holderWeight j) {y | 0 ≤ y 1} y -
    y 1 * partialDerivWithin 1 (holderWeight j) {y | 0 ≤ y 1} y) / holderWeight j y

/-- The logarithmic derivative `∂_l ψ_j/ψ_j` of the Hölder weight. -/
def weightRateCoefficient (j : Fin 3) (l : Fin 2) (y : ℝ^2) : ℝ :=
  partialDerivWithin l (holderWeight j) {y | 0 ≤ y 1} y / holderWeight j y

/-- The coefficient `∂_l ψ_j/(ψ_j ψ_u)` of the weighted remainder `ψ_u U_A` in `T_{uA}`,
Supplementary material I (8.46). -/
def remainderRateCoefficient (j : Fin 3) (l : Fin 2) (y : ℝ^2) : ℝ :=
  weightRateCoefficient j l y / velocityHolderWeight y

/-- A nonnegative price for the fixed velocity quotient on a coordinate leg. -/
abbrev PoissonLegPrice := VelocityComponent → Fin 2 → ℝ^2 → ℝ^2 → NNReal

/-- The actual weighted velocity quotient of the frozen Poisson error, zero on a degenerate leg. -/
def FrozenProfile.poissonLegPrice (P : FrozenProfile) (A : VelocityApproximation) :
    PoissonLegPrice := fun f _ a c ↦
  ⟨HolderSpace.holderQuotient (1 / 2) (P.poissonVelocityRemainder A f) a c,
    HolderSpace.holderQuotient_nonneg⟩

/-- The localized Part II alternative, when the pair source tables are supplied. -/
def PoissonLocalPairCertificate.legPrice {P : FrozenProfile} {A : VelocityApproximation}
    {v : VelocityBudget A} (prices : PoissonLocalPairCertificate P v) : PoissonLegPrice :=
  fun f i a c ↦
    ⟨∑ j, max (v.localHolder f i j a c) 0 * max (prices.holderRegion j a c) 0 +
      max (v.localHolderSingular f i a c) 0 * max (prices.holderSingular a c) 0,
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (mul_nonneg (le_max_right _ _) (le_max_right _ _))⟩

/-- The bound of the Hölder quotient of the weighted remainder `ψ_f U_{f,A}` between two points
that differ only in the coordinate `i`: the better of the velocity certificates with the decaying
weight `φ₁` (control at most `E_*`) and with the growing weight `φ_{g,1}` (control at most
`E_*/μ_{g,1}`), plus the chosen price of the fixed Poisson increment. -/
def remainderQuotientBound {A : VelocityApproximation} (v : VelocityBudget A)
    (fixed : PoissonLegPrice) (f : VelocityComponent) (i : Fin 2) (a c : ℝ^2) : ℝ :=
  min (max (v.holder f 0 i a c) 0 * energyThreshold)
      (max (v.holder f 1 i a c) 0 * (energyThreshold / growScale 0)) +
    (fixed f i a c : ℝ)

/-- The bound of `|ψ_f U_{f,A}(x) - ψ_f U_{f,A}(z)|`: the better of the two rectangular paths
through `(z₁, x₂)` and `(x₁, z₂)`, each leg the quotient bound times the square root of its
length, Part I (5.40)-(5.42). -/
def remainderPathBound {A : VelocityApproximation} (v : VelocityBudget A)
    (fixed : PoissonLegPrice) (f : VelocityComponent) (x z : ℝ^2) : ℝ :=
  min (remainderQuotientBound v fixed f 0 x !₂[z 0, x 1] * |x 0 - z 0| ^ (1 / 2 : ℝ) +
      remainderQuotientBound v fixed f 1 !₂[z 0, x 1] z * |x 1 - z 1| ^ (1 / 2 : ℝ))
    (remainderQuotientBound v fixed f 1 x !₂[x 0, z 1] * |x 1 - z 1| ^ (1 / 2 : ℝ) +
      remainderQuotientBound v fixed f 0 !₂[x 0, z 1] z * |x 0 - z 0| ^ (1 / 2 : ℝ))

/-- The bound `(ψ_f/ρ_f)(y) (C_f(y) E_* + C_ε̄,f(y))` of the weighted remainder `|ψ_f U_{f,A}(y)|`
from the forcing tables of the velocity remainder of `ω₁` and of the Poisson error. -/
def ForcingBudget.remainderValue (bf : ForcingBudget) (f : VelocityComponent) (y : ℝ^2) : ℝ :=
  f.seminormWeight y / f.supWeight y *
    (bf.vorticityVelocity f y * energyThreshold + bf.poissonVelocity f y)

/-- The cost of the signed, weighted strain increment, integrated before summing modes. -/
def FiniteRankData.strainPairCost (D : FiniteRankData) (cap : D.Mode → ENNReal)
    (j : Fin 3) (x z : ℝ^2) : ENNReal :=
  ∑ mode, cap mode * ∫⁻ time in Ioi 0, ENNReal.ofReal
    |strainFlowScalar j ((D.solution mode time).component j) x * holderWeight j x -
      strainFlowScalar j ((D.solution mode time).component j) z * holderWeight j z|

/-- The exact coefficient-weighted time cost of a spatial observation of the mode streams. -/
def FiniteRankData.streamObservationCost (D : FiniteRankData) (cap : D.Mode → ENNReal)
    (Q : (ℝ^2 → ℝ) → ℝ) : ENNReal :=
  ∑ mode, cap mode * ∫⁻ time in Ioi 0, ENNReal.ofReal |Q (D.solutionStream mode time)|

/-- The two free tables of segment maxima. -/
structure NonlinearTableInput where
  /-- Bounds of the gradient tables `ForcingBudget.strainFreeGradient` on the segment `[x, z]`. -/
  gradientMax : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of the derivative budgets of `Ŵ₂ⱼ` of order `1` (index `0`) and `2` (index `1`) on
  the segment `[x, z]`. -/
  derivativeMax : Fin 3 → Fin 2 → ℝ^2 → ℝ^2 → ℝ

/-- Auxiliary prices for the nonlinear argument. A stored bundle completes the two segment tables
with physical stream and strain costs; an upper table is an optional sufficient price. -/
structure NonlinearTableBudget where
  /-- The two segment maxima of the tabulated first and second derivatives. -/
  toNonlinearTableInput : NonlinearTableInput
  /-- Bounds of `∑_m c_m E_* ∫₀^∞ |ũ_f(Ψ̂_m(τ))(x)| dτ`. -/
  finiteVelocity : VelocityComponent → ℝ^2 → ℝ
  /-- Bounds of `∑_m c_m E_* ∫₀^∞ |ũ_f(Ψ̂_m(τ))(x) - ũ_f(Ψ̂_m(τ))(z)| dτ`. -/
  finiteVelocityIncrement : VelocityComponent → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `∑_m c_m E_* ∫₀^∞ |δ(Ŵ_{M}(F̂_m(τ))_j ψ_j)(x, z)| dτ`. -/
  strainFlowIncrement : Fin 3 → ℝ^2 → ℝ^2 → ℝ

@[inherit_doc NonlinearTableInput.gradientMax]
abbrev NonlinearTableBudget.gradientMax (self : NonlinearTableBudget) :=
  self.toNonlinearTableInput.gradientMax

@[inherit_doc NonlinearTableInput.derivativeMax]
abbrev NonlinearTableBudget.derivativeMax (self : NonlinearTableBudget) :=
  self.toNonlinearTableInput.derivativeMax

/-- Optional upper tables for the exact one- and two-point stream observations. -/
structure NonlinearTableBudget.BoundsModePrices (bn : NonlinearTableBudget) (D : FiniteRankData)
    (st : SpaceTimeBudget D) : Prop where
  /-- At every point of the quadrant and for each velocity quantity `f`, the table `finiteVelocity`
  is nonnegative and dominates the velocity of the finite-rank part:
  `∑_m c_m E_* ∫₀^∞ |ũ_f(Ψ̂_m(τ))(x)| dτ`, the coefficient-weighted time integrals of the
  strain-free velocity of the stream functions of the modes. This bounds the term `ũ(-Δφ̂^N)` of
  `U_FM` in Part I (5.93a), with (5.85), (5.87) and (5.89). The paper prints no table. -/
  finiteVelocity_ge : ∀ f, ∀ x ∈ quadrant,
    ∑ m, ENNReal.ofReal (st.coefficient m * energyThreshold) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |strainFreeVelocity (D.solutionStream m τ) f x| ≤
      ENNReal.ofReal (bn.finiteVelocity f x) ∧ 0 ≤ bn.finiteVelocity f x
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table
  `finiteVelocityIncrement` is nonnegative and dominates the same sum of time integrals for the
  differences `ũ_f(Ψ̂_m(τ))(x) - ũ_f(Ψ̂_m(τ))(z)`. It bounds the increments of the term `ũ(-Δφ̂^N)`
  of Part I (5.93a) in the two-point estimates (D.14). The paper prints no table. -/
  finiteVelocityIncrement_ge : ∀ f, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    ∑ m, ENNReal.ofReal (st.coefficient m * energyThreshold) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |strainFreeVelocity (D.solutionStream m τ) f x -
          strainFreeVelocity (D.solutionStream m τ) f z| ≤
      ENNReal.ofReal (bn.finiteVelocityIncrement f x z) ∧ 0 ≤ bn.finiteVelocityIncrement f x z

/-- A sufficient alternative to the physical pair price on ordered quadrant pairs. -/
def NonlinearTableBudget.BoundsStrainPair (bn : NonlinearTableBudget) (D : FiniteRankData)
    (st : SpaceTimeBudget D) : Prop :=
  ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    D.strainPairCost (fun m ↦ ENNReal.ofReal (st.coefficient m * energyThreshold)) j x z ≤
      ENNReal.ofReal (bn.strainFlowIncrement j x z) ∧ 0 ≤ bn.strainFlowIncrement j x z

/-- A positive coordinate ray at a point of the quadrant stays in the quadrant. -/
theorem coordinateLine_mem_quadrant (axis : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant)
    {t : ℝ} (ht : 0 < t) : PDE.coordinateLine axis x t ∈ quadrant := by
  fin_cases axis <;> constructor <;> simp [PDE.coordinateLine, ht, hx.1, hx.2]

namespace NonlinearTableBudget

variable (bn : NonlinearTableBudget) {A : VelocityApproximation} (v : VelocityBudget A)
  (e : PoissonErrorBudget v)

/-- The bound `c_i E_* + |aᵢ(ε̄₁)|` of the functional `aᵢ(ω₁ + ε̄₁)` of the velocity
approximation. -/
def functionalBound (i : Fin A.rank) : ℝ :=
  v.functional i * energyThreshold + e.functional i

/-- The bound of the finite-mode velocity `|U_{FM,f}(y)|`: the modes of the approximation with
the functional bounds, the corrector `u(ε̄₂)` and the velocity of the finite-rank part. -/
def finiteModeValue (f : VelocityComponent) (y : ℝ^2) : ℝ :=
  ∑ i, functionalBound v e i * |A.mode i f y| +
    e.mixed * |streamVelocity poissonCorrector f y| + bn.finiteVelocity f y

/-- The bound of `|U_{FM,f}(x) - U_{FM,f}(z)|`: the explicit differences of the modes and of the
corrector and the certified differences of the velocity of the finite-rank part. -/
def finiteModeIncrement (f : VelocityComponent) (x z : ℝ^2) : ℝ :=
  ∑ i, functionalBound v e i * |A.mode i f x - A.mode i f z| +
    e.mixed * |streamVelocity poissonCorrector f x - streamVelocity poissonCorrector f z| +
    bn.finiteVelocityIncrement f x z

/-- **The velocity envelope** of `|Ũ_f(x)|`, Part I (5.93), (5.96):
`(C_f(x) E_* + C_ε̄,f(x))/ρ_f(x) + |U_{FM,f}|`-bound. -/
def velocityEnvelope (bf : ForcingBudget) (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  (bf.vorticityVelocity f x * energyThreshold + bf.poissonVelocity f x) / f.supWeight x +
    bn.finiteModeValue v e f x

/-- Read the larger of the candidate and the physical price only on the observation domain. -/
def pointFloor {ι : Type*} (raw price : ι → ℝ^2 → ℝ) (i : ι) (x : ℝ^2) : ℝ := by
  classical exact if x ∈ quadrant then max (raw i x) (price i x) else raw i x

/-- A valid input already pays for the observation and is unchanged everywhere. -/
theorem pointFloor_eq {ι : Type*} {raw price : ι → ℝ^2 → ℝ}
    (valid : ∀ i, ∀ x ∈ quadrant, price i x ≤ raw i x) : pointFloor raw price = raw := by
  funext i x
  by_cases hx : x ∈ quadrant
  · simp [pointFloor, hx, max_eq_left (valid i x hx)]
  · simp [pointFloor, hx]

/-- Every observation includes its physical contribution. -/
theorem le_pointFloor {ι : Type*} (raw price : ι → ℝ^2 → ℝ) (i : ι) {x : ℝ^2}
    (hx : x ∈ quadrant) : price i x ≤ pointFloor raw price i x := by
  simpa only [pointFloor, ite_eq_left hx] using le_max_right (raw i x) (price i x)

/-- Pay for the gradient in the one-point forcing before taking any segment maximum. -/
def withGradientFloor (bf : ForcingBudget) : ForcingBudget :=
  { bf with
    strainFreeGradient := pointFloor bf.strainFreeGradient
      (fun k ↦ bn.velocityEnvelope v e bf (gradientComponent k)) }

/-- Pay for the planar velocity before it enters either a product or a quotient. -/
def withVelocityFloor (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget) :
    FiniteRankNonlinearBudget :=
  { bw with
    velocity := pointFloor bw.velocity (fun l ↦ bn.velocityEnvelope v e bf (planarComponent l)) }

/-- A gradient table already covering the physical price is unchanged as a whole record. -/
theorem withGradientFloor_eq (bf : ForcingBudget)
    (paid : ∀ k, ∀ x ∈ quadrant, bn.velocityEnvelope v e bf (gradientComponent k) x ≤
      bf.strainFreeGradient k x) : bn.withGradientFloor v e bf = bf := by
  simp only [withGradientFloor, pointFloor_eq paid]

/-- A valid planar table, including all its untested entries, survives completion. -/
theorem withVelocityFloor_eq (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (paid : ∀ l, ∀ x ∈ quadrant, bn.velocityEnvelope v e bf (planarComponent l) x ≤
      bw.velocity l x) : bn.withVelocityFloor v e bf bw = bw := by
  simp only [withVelocityFloor, pointFloor_eq paid]

/-- The bound of `|δ(ψ₁ Ũ_g)|` for the gradient quantity `g = gradientComponent k`: the better of
the endpoint values and the Hölder bound of `ψ₁ U_{A,g}` plus the product estimate of
`ψ₁ U_{FM,g}`. -/
def weightedGradientIncrement (fixed : PoissonLegPrice) (bf : ForcingBudget) (k : Fin 3)
    (x z : ℝ^2) : ℝ :=
  min (bf.strainFreeGradient k x * holderWeight 0 x + bf.strainFreeGradient k z * holderWeight 0 z)
    (remainderPathBound v fixed (gradientComponent k) x z +
      productBound (bn.finiteModeIncrement v e (gradientComponent k) x z)
        (bn.finiteModeValue v e (gradientComponent k) x)
        (bn.finiteModeValue v e (gradientComponent k) z)
        |holderWeight 0 x - holderWeight 0 z| (holderWeight 0 x) (holderWeight 0 z))

/-- The bound of `|Ũ_g(x) - Ũ_g(z)|` for `g = gradientComponent k`: the endpoint values, or
`δ(ψ₁ Ũ_g)/ψ₁(x) + |ψ₁ Ũ_g(z)| |ψ₁(x)⁻¹ - ψ₁(z)⁻¹|`. -/
def gradientIncrement (fixed : PoissonLegPrice) (bf : ForcingBudget) (k : Fin 3) (x z : ℝ^2) : ℝ :=
  min (bf.strainFreeGradient k x + bf.strainFreeGradient k z)
    (bn.weightedGradientIncrement v e fixed bf k x z / holderWeight 0 x +
      bf.strainFreeGradient k z * holderWeight 0 z *
        |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹|)

/-- The bound of `|Ũ(x) - Ũ(z)|` (`l = 0`) and `|Ṽ(x) - Ṽ(z)|` (`l = 1`): the endpoint values, or
the mean value theorem on the segment with `DŨ = (Ũ_x, U_y)`, `DṼ = (V_x, -Ũ_x)` and the segment
maxima of the gradient tables. -/
def strainFreeIncrement (bw : FiniteRankNonlinearBudget) (l : Fin 2) (x z : ℝ^2) : ℝ :=
  min (bw.velocity l x + bw.velocity l z)
    (![|x 0 - z 0| * bn.gradientMax 0 x z + |x 1 - z 1| * bn.gradientMax 2 x z,
      |x 0 - z 0| * bn.gradientMax 1 x z + |x 1 - z 1| * bn.gradientMax 0 x z] l)

/-- The bound of `|U(x) - U(z)|` (`l = 0`) and `|V(x) - V(z)|` (`l = 1`) of the combined velocity:
the strain-free increment plus the linear strain `a |x_l - z_l|`. -/
def velocityIncrementEnvelope (P : FrozenProfile) (bw : FiniteRankNonlinearBudget) (l : Fin 2)
    (x z : ℝ^2) : ℝ :=
  bn.strainFreeIncrement bw l x z + P.strainBound * |x l - z l|

/-- **The stretching envelope** of `μ_{h,j} g_j |δ(N_{W₁,j} ψⱼ)|`, Part I (D.14c), with
`|c - Ũ_x| ≤ a + |Ũ_x|`, `|3c + Ũ_x| ≤ 3a + |Ũ_x|` and the gradient tables and increments. -/
def stretchEnvelope (P : FrozenProfile) (bf : ForcingBudget) (j : Fin 3) (x z : ℝ^2)
    (fixed : PoissonLegPrice := P.poissonLegPrice A) : ℝ :=
  ![P.strainBound * energyThreshold,
    (P.strainBound + bf.strainFreeGradient 0 x) * energyThreshold +
        holderFactor 1 x z * bn.gradientIncrement v e fixed bf 0 x z * holderValue 1 z +
      (holderFactor 1 x z / holderFactor 2 x z * bf.strainFreeGradient 1 x * energyThreshold +
        holderFactor 1 x z * bn.gradientIncrement v e fixed bf 1 x z * holderValue 2 z),
    (3 * P.strainBound + bf.strainFreeGradient 0 x) * energyThreshold +
        holderFactor 2 x z * bn.gradientIncrement v e fixed bf 0 x z * holderValue 2 z +
      (holderFactor 2 x z / holderFactor 1 x z * bf.strainFreeGradient 2 x * energyThreshold +
        holderFactor 2 x z * bn.gradientIncrement v e fixed bf 2 x z * holderValue 1 z)] j

/-- The bound of `|δT_A|` for the strain-free transport rate `T_A = Ũ·∇ψⱼ/ψⱼ = T_{uA} + T_{uR}`:
the better of the product estimate of `Ũ_l ∂_lψⱼ/ψⱼ` with the strain-free increments and of the
factorized form `(ψ_u U_{A,l}) ∂_lψⱼ/(ψⱼ ψ_u) + U_{FM,l} ∂_lψⱼ/ψⱼ` of Supplementary material I
(8.46). -/
def transportRateIncrement (fixed : PoissonLegPrice) (bf : ForcingBudget)
    (bw : FiniteRankNonlinearBudget) (j : Fin 3)
    (x z : ℝ^2) : ℝ :=
  min (∑ l, productBound (bn.strainFreeIncrement bw l x z) (bw.velocity l x) (bw.velocity l z)
      |weightRateCoefficient j l x - weightRateCoefficient j l z|
      |weightRateCoefficient j l x| |weightRateCoefficient j l z|)
    (∑ l, (productBound (remainderPathBound v fixed (planarComponent l) x z)
        (bf.remainderValue (planarComponent l) x) (bf.remainderValue (planarComponent l) z)
        |remainderRateCoefficient j l x - remainderRateCoefficient j l z|
        |remainderRateCoefficient j l x| |remainderRateCoefficient j l z| +
      productBound (bn.finiteModeIncrement v e (planarComponent l) x z)
        (bn.finiteModeValue v e (planarComponent l) x)
        (bn.finiteModeValue v e (planarComponent l) z)
        |weightRateCoefficient j l x - weightRateCoefficient j l z|
        |weightRateCoefficient j l x| |weightRateCoefficient j l z|))

/-- **The transport envelope** of `μ_{h,j} |δ(T_{d,N}(ψⱼ) W₁ⱼ ψⱼ) gⱼ|`, Part I (D.14b), for
`T_{d,N}(ψⱼ) = U_x(0) K_j + T_A` with `K_j = (x ∂ₓψⱼ - y ∂ᵧψⱼ)/ψⱼ`:
`(|T_A(x)| + a max_p |K_j(p)|) E_* + B_j δT_A R_j(z) + B_j a |δK_j| min_p R_j(p)`
(Supplementary material I (8.49) with the smaller endpoint value). -/
def transportEnvelope (P : FrozenProfile) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (j : Fin 3) (x z : ℝ^2)
    (fixed : PoissonLegPrice := P.poissonLegPrice A) : ℝ :=
  (∑ l, bw.velocity l x * |weightRateCoefficient j l x| +
      P.strainBound * max |strainWeightRate j x| |strainWeightRate j z|) * energyThreshold +
    holderFactor j x z * bn.transportRateIncrement v e fixed bf bw j x z * holderValue j z +
    holderFactor j x z * (P.strainBound * |strainWeightRate j x - strainWeightRate j z|) *
      min (holderValue j x) (holderValue j z)

/-- The bounds of the velocity factors of `B_op(Ũ, Ŵ₂)ⱼ ψⱼ` at a point (Part I (D.14e)):
`|Ũ| ψ_u`, `|Ṽ| ψ_u`, `(0, |Ũ_x|, |U_y|)ⱼ ψ₁`, `(0, |V_x|, |Ũ_x|)ⱼ ψ₁`. -/
def velocityFactorValue (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget) (j : Fin 3)
    (y : ℝ^2) : Fin 4 → ℝ :=
  ![bw.velocity 0 y * velocityHolderWeight y, bw.velocity 1 y * velocityHolderWeight y,
    ![0, bf.strainFreeGradient 0 y, bf.strainFreeGradient 2 y] j * holderWeight 0 y,
    ![0, bf.strainFreeGradient 1 y, bf.strainFreeGradient 0 y] j * holderWeight 0 y]

/-- The bounds of the increments of the velocity factors. -/
def velocityFactorIncrement (fixed : PoissonLegPrice) (bf : ForcingBudget)
    (bw : FiniteRankNonlinearBudget) (j : Fin 3)
    (x z : ℝ^2) : Fin 4 → ℝ :=
  ![productBound (bn.strainFreeIncrement bw 0 x z) (bw.velocity 0 x) (bw.velocity 0 z)
      |velocityHolderWeight x - velocityHolderWeight z| (velocityHolderWeight x)
      (velocityHolderWeight z),
    productBound (bn.strainFreeIncrement bw 1 x z) (bw.velocity 1 x) (bw.velocity 1 z)
      |velocityHolderWeight x - velocityHolderWeight z| (velocityHolderWeight x)
      (velocityHolderWeight z),
    ![0, bn.weightedGradientIncrement v e fixed bf 0 x z,
      bn.weightedGradientIncrement v e fixed bf 2 x z] j,
    ![0, bn.weightedGradientIncrement v e fixed bf 1 x z,
      bn.weightedGradientIncrement v e fixed bf 0 x z] j]

/-- The bounds of the state factors of `B_op(Ũ, Ŵ₂)ⱼ ψⱼ` at a point: `(ψⱼ/ψ_u) |∂ₓŴ₂ⱼ|`,
`(ψⱼ/ψ_u) |∂ᵧŴ₂ⱼ|`, `(ψⱼ/ψ₁) |η̂₂|`, `|(0, -1, 1)ⱼ| (ψⱼ/ψ₁) |ξ̂₂|`, from the finite-rank tables. -/
def stateFactorValue (bw : FiniteRankNonlinearBudget) (j : Fin 3) (y : ℝ^2) : Fin 4 → ℝ :=
  ![holderWeight j y / velocityHolderWeight y * bw.rangeDeriv j 0 y,
    holderWeight j y / velocityHolderWeight y * bw.rangeDeriv j 1 y,
    holderWeight j y / holderWeight 0 y * bw.range 1 y,
    |![0, -1, 1] j| * (holderWeight j y / holderWeight 0 y) * bw.range 2 y]

/-- The bounds of the increments of the state factors: the product estimate of the explicit
weight ratio and the component of `Ŵ₂` or its derivative, whose increment is at most
`|x - z|` times the segment maximum of the derivative budget of the next order. -/
def stateFactorIncrement (bw : FiniteRankNonlinearBudget) (j : Fin 3) (x z : ℝ^2) :
    Fin 4 → ℝ :=
  ![productBound
      |holderWeight j x / velocityHolderWeight x - holderWeight j z / velocityHolderWeight z|
      (holderWeight j x / velocityHolderWeight x) (holderWeight j z / velocityHolderWeight z)
      (‖x - z‖ * bn.derivativeMax j 1 x z) (bw.rangeDeriv j 0 x) (bw.rangeDeriv j 0 z),
    productBound
      |holderWeight j x / velocityHolderWeight x - holderWeight j z / velocityHolderWeight z|
      (holderWeight j x / velocityHolderWeight x) (holderWeight j z / velocityHolderWeight z)
      (‖x - z‖ * bn.derivativeMax j 1 x z) (bw.rangeDeriv j 1 x) (bw.rangeDeriv j 1 z),
    productBound |holderWeight j x / holderWeight 0 x - holderWeight j z / holderWeight 0 z|
      (holderWeight j x / holderWeight 0 x) (holderWeight j z / holderWeight 0 z)
      (‖x - z‖ * bn.derivativeMax 1 0 x z) (bw.range 1 x) (bw.range 1 z),
    |![0, -1, 1] j| *
      productBound |holderWeight j x / holderWeight 0 x - holderWeight j z / holderWeight 0 z|
        (holderWeight j x / holderWeight 0 x) (holderWeight j z / holderWeight 0 z)
        (‖x - z‖ * bn.derivativeMax 2 0 x z) (bw.range 2 x) (bw.range 2 z)]

/-- **The finite-rank envelope** of `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)|`, Part I (D.14d)-(D.14e):
`B_j (Σ_q productBound(velocity factor q, state factor q) + a δ(Ŵ_{2,M,j} ψⱼ))`. -/
def finiteRankEnvelope (P : FrozenProfile) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (j : Fin 3) (x z : ℝ^2)
    (fixed : PoissonLegPrice := P.poissonLegPrice A) : ℝ :=
  holderFactor j x z *
    (∑ q, productBound (bn.velocityFactorIncrement v e fixed bf bw j x z q)
        (velocityFactorValue bf bw j x q) (velocityFactorValue bf bw j z q)
        (bn.stateFactorIncrement bw j x z q) (stateFactorValue bw j x q)
        (stateFactorValue bw j z q) +
      P.strainBound * bn.strainFlowIncrement j x z)

/-- Use the three analytic nonlinear costs and the componentwise velocity increment at the
same ordered pair. Only the budget for the residual edge is independently supplied. -/
def holderPieces (P : FrozenProfile) (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (residual : Fin 3 → ℝ^2 → ℝ^2 → ℝ) : NonlinearHolderBudget where
  transport j x z := bn.transportEnvelope v e P bf bw j x z
  stretch j x z := bn.stretchEnvelope v e P bf j x z
  finiteRank j x z := bn.finiteRankEnvelope v e P bf bw j x z
  residualPair := residual
  velocityIncrement x z := WithLp.toLp 2 fun axis ↦
    max 0 (bn.velocityIncrementEnvelope P bw axis x z)

end NonlinearTableBudget

open PDE.Analysis.Approximation in
open Classical in
/-- Complete the quotient on the open quadrant using its fixed height and all stopped
derivative prices on this coordinate ray. Outside the quadrant the candidate is untouched. -/
def ForcingBudget.withRayPrice (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget) :
    ForcingBudget where
  __ := bf
  strainFreeRatio axis x :=
    if x ∈ quadrant then
      closedPrice (bf.strainFreeRatio axis x) (insert (bw.velocity axis x / x axis)
        {p | RayAverageBound (fun t ↦ bf.strainFreeGradient 0 (PDE.coordinateLine axis x t))
          (x axis) p})
    else bf.strainFreeRatio axis x

open PDE.Analysis.Approximation in
/-- No minimizing mesh is needed to use the completed quotient. -/
theorem ForcingBudget.closedRay_withRayPrice (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (axis : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant) : ClosedRayBound
      (fun t ↦ bf.strainFreeGradient 0 (PDE.coordinateLine axis x t)) (x axis)
      (bw.velocity axis x / x axis) ((bf.withRayPrice bw).strainFreeRatio axis x) := by
  simpa only [withRayPrice, ite_eq_left hx] using closedRayBound_closedPrice
    (fun t ↦ bf.strainFreeGradient 0 (PDE.coordinateLine axis x t)) (x axis)
    (bw.velocity axis x / x axis) (bf.strainFreeRatio axis x)

open PDE.Analysis.Approximation in
/-- A raw entry which passes either old test is unchanged, including outside the test domain. -/
theorem ForcingBudget.withRayPrice_eq (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (paid : ∀ x ∈ quadrant, ∀ axis : Fin 2,
      bw.velocity axis x / x axis ≤ bf.strainFreeRatio axis x ∨
      RayAverageBound (fun t ↦ bf.strainFreeGradient 0 (PDE.coordinateLine axis x t))
        (x axis) (bf.strainFreeRatio axis x)) : bf.withRayPrice bw = bf := by
  classical
  have eq : (bf.withRayPrice bw).strainFreeRatio = bf.strainFreeRatio := by
    funext axis x
    by_cases hx : x ∈ quadrant
    · simp only [withRayPrice, ite_eq_left hx]
      apply closedPrice_eq
      intro value lower
      apply ClosedRayBound.of_test (paid x hx axis) value
      · exact lower (Set.mem_insert _ _)
      · exact fun p hp ↦ lower (Set.mem_insert_of_mem _ hp)
    · simp only [withRayPrice, ite_eq_right hx]
  change { bf with strainFreeRatio := (bf.withRayPrice bw).strainFreeRatio } = bf
  rw [eq]

/-- The time integral of the one-point strain flow and the two segment maxima.
The velocity and quotient allowances entering the regional tests are derived separately. -/
structure NonlinearPointInputs (D : FiniteRankData)
    (st : SpaceTimeBudget D)
    (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (bn : NonlinearTableBudget) : Prop where
  /-- At every point of the quadrant the table `strainFlow` is nonnegative and dominates
  `∑_m c_m E_* ∫₀^∞ |Ŵ_M(F̂_m(τ))ⱼ(x)| dτ`, the coefficient-weighted time integrals of the strain
  flow `cⱼ F - x ∂ₓF + y ∂ᵧF - D²ⱼF(0) f_{χ,j}`, `c = (1, 1, 3)`, of the modes. This bounds
  `|Ŵ_{2,j,M}|` of Part I (5.110b), with (5.89) and (5.90). The paper prints no table. -/
  strainFlow_ge : ∀ j, ∀ x ∈ quadrant,
    ∑ m, ENNReal.ofReal (st.coefficient m * energyThreshold) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |strainFlowScalar j ((D.solution m τ).component j) x| ≤
      ENNReal.ofReal (bw.strainFlow j x) ∧ 0 ≤ bw.strainFlow j x
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table `gradientMax`
  bounds the three gradient tables of the combined velocity at every point of the segment from `x`
  to `z`. No equation of the paper: the increments of `Ũ` and `Ṽ` are bounded by the mean value
  theorem with these maxima. -/
  gradientMax_ge : ∀ k, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    ∀ y ∈ segment ℝ x z, bf.strainFreeGradient k y ≤ bn.gradientMax k x z
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table `derivativeMax`
  bounds, at every point of the segment from `x` to `z`, `E_* ∑_m c_m` times the time-integrated
  derivative budgets of the modes of orders one and two: the bounds of `∇Ŵ₂` and `∇²Ŵ₂` of the
  second line of Part I (5.90). The paper prints no table. -/
  derivativeMax_ge : ∀ j n, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    ∀ y ∈ segment ℝ x z,
      energyThreshold * ∑ m, st.coefficient m * st.derivative m j (![1, 2] n) y ≤
        bn.derivativeMax j n x z

/-- For arbitrary, possibly scaled tables, also check the two local velocity envelopes. -/
structure NonlinearEnvelopeInputs (P : FrozenProfile) (D : FiniteRankData)
    (v : VelocityBudget D.approx) (e : PoissonErrorBudget v) (st : SpaceTimeBudget D)
    (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget)
    (bn : NonlinearTableBudget) : Prop
    extends NonlinearPointInputs D st bf bw bn where
  /-- On each axis, the physical full quotient fits every direct and stopped derivative price. -/
  transportRatio_ge : ∀ x ∈ quadrant, ∀ axis : Fin 2, PDE.Analysis.Approximation.ClosedRayBound
    (fun t ↦ P.strainBound + bf.strainFreeGradient 0 (PDE.coordinateLine axis x t)) (x axis)
    (P.strainBound + bw.velocity axis x / x axis) (bf.transportRatio axis x)
  /-- A fixed direct height and all stopped derivative prices dominate the physical quotient.
  The nominal budget supplies this comparison by construction. -/
  strainFreeRatio_ge : ∀ x ∈ quadrant, ∀ axis : Fin 2, PDE.Analysis.Approximation.ClosedRayBound
    (fun t ↦ bf.strainFreeGradient 0 (PDE.coordinateLine axis x t)) (x axis)
    (bw.velocity axis x / x axis) (bf.strainFreeRatio axis x)
  /-- At every point of the quadrant the tables of `|U_x - U_x(0)|`, `|V_x|` and `|U_y|` dominate
  the velocity envelope: the bound `(c_f E_* + C_ε̄,f)/ρ_f` of the remainder `U_A` and the bound of
  the finite-mode part `U_FM`, from the modes of the approximation with the bounds of their
  functionals, the velocity of `ε̄₂` and the velocity of the finite-rank part. Part I (5.93) and
  (5.96). The paper prints no table. -/
  strainFreeGradient_ge : ∀ k, ∀ x ∈ quadrant,
    bn.velocityEnvelope v e bf (gradientComponent k) x ≤ bf.strainFreeGradient k x
  /-- At every point of the quadrant the tables of the strain-free velocity `|Ũ|` and `|Ṽ|` dominate
  the same velocity envelope for `u` and `v`. Part I (5.93) and (5.96). The paper prints no
  table. -/
  velocity_ge : ∀ l, ∀ x ∈ quadrant,
    bn.velocityEnvelope v e bf (planarComponent l) x ≤ bw.velocity l x

/-- Point and envelope comparisons, followed by four checks for an arbitrary pair budget.
The cylinder uses this general form for its scaled nominal budget. -/
structure NonlinearTableCertificates (P : FrozenProfile) (D : FiniteRankData)
    (v : VelocityBudget D.approx) (e : PoissonErrorBudget v) (st : SpaceTimeBudget D)
    (bf : ForcingBudget) (bw : FiniteRankNonlinearBudget) (bh : NonlinearHolderBudget)
    (bn : NonlinearTableBudget) : Prop where
  /-- The pointwise and velocity envelope comparisons used by the two-point bounds. -/
  toNonlinearEnvelopeInputs : NonlinearEnvelopeInputs P D v e st bf bw bn
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the tables of
  `|U(x) - U(z)|` and `|V(x) - V(z)|` dominate the bound of the strain-free increment plus
  `a |x_l - z_l|`. The increments enter the damping `d_{gᵢ,U}` of Part I (D.16); Supplementary
  material I (8.69). The paper prints no table. -/
  velocityIncrement_ge : ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z → ∀ l,
    bn.velocityIncrementEnvelope P bw l x z ≤ bh.velocityIncrement x z l
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the stretching table
  dominates the bound of `μ_{h,j} gⱼ |δ(N_{W₁,j} ψⱼ)|` from the gradient tables of the combined
  velocity and their increments. Part I (D.14c), with `ψⱼ/φ_{M,j}`,
  `φ_{M,j} = max(φⱼ, μ_{g,j} φ_{g,j})`, in place of the ratios `ψ₂/φ₂`, `ψ₂/φ₃` that (D.14c) prints.
  The paper prints no table. -/
  holderStretch_ge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    bn.stretchEnvelope v e P bf j x z ≤ bh.stretch j x z
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the transport table
  dominates the bound of `μ_{h,j} |δ(T_{d,N}(ψⱼ) W₁ⱼ ψⱼ) gⱼ|`, with `T_{d,N}(ψⱼ)` split into the
  part of the linear strain `U_x(0)` and the part of the strain-free velocity. Part I (D.14b) and
  (5.118); Supplementary material I, (8.48) and (8.49). The paper prints no table. -/
  holderTransport_ge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    bn.transportEnvelope v e P bf bw j x z ≤ bh.transport j x z
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the finite-rank table
  dominates the bound of `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)|`: the products of the weighted velocity
  factors with the weighted factors of `Ŵ₂`, and `|U_x(0)|` times the difference of `ψⱼ Ŵ_{2,j,M}`.
  Part I (D.14d) and (D.14e); Supplementary material I, Section 8.5.3. The paper prints no table. -/
  holderFiniteRank_ge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    bn.finiteRankEnvelope v e P bf bw j x z ≤ bh.finiteRank j x z

variable {P : FrozenProfile} {D : FiniteRankData} {v : VelocityBudget D.approx}
  {e : PoissonErrorBudget v} {st : SpaceTimeBudget D} {bf : ForcingBudget}
  {bw : FiniteRankNonlinearBudget} {bn : NonlinearTableBudget} {raw : NonlinearHolderBudget}

/-- The nominal pair prices satisfy all four individual comparisons needed by the trajectory
estimates. The independent checks are unchanged. -/
theorem NonlinearEnvelopeInputs.holderPieces (checked : NonlinearEnvelopeInputs P D v e st bf bw bn)
    (residual : Fin 3 → ℝ^2 → ℝ^2 → ℝ) :
    NonlinearTableCertificates P D v e st bf bw (bn.holderPieces v e P bf bw residual) bn where
  toNonlinearEnvelopeInputs := checked
  velocityIncrement_ge _ _ _ _ _ _ _ := le_max_right _ _
  holderStretch_ge _ _ _ _ _ _ _ := le_rfl
  holderTransport_ge _ _ _ _ _ _ _ := le_rfl
  holderFiniteRank_ge _ _ _ _ _ _ _ := le_rfl

/-- Every old allocation covers the nominal total at the same pair, for each component.
The gap modulus is monotone in the magnitudes of the velocity increments. -/
theorem NonlinearTableCertificates.holderPieces_bound_le
    (old : NonlinearTableCertificates P D v e st bf bw raw bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (order : x 0 ≤ z 0) (distinct : x ≠ z) :
    (bn.holderPieces v e P bf bw raw.residualPair).bound j x z ≤ raw.bound j x z := by
  let pieces := bn.holderPieces v e P bf bw raw.residualPair
  let magnitudes : ℝ^2 := WithLp.toLp 2 fun axis ↦ |raw.velocityIncrement x z axis|
  have coordinate (axis : Fin 2) : |pieces.velocityIncrement x z axis| ≤ magnitudes axis := by
    change |max 0 (bn.velocityIncrementEnvelope P bw axis x z)| ≤ |raw.velocityIncrement x z axis|
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((old.velocityIncrement_ge x hx z hz order distinct axis).trans
      (le_abs_self _))
  have gap := holderGapRateModulus_le_of_abs_le j (x - z) (coordinate 0) (coordinate 1)
  have paid : holderGapRateModulus j (x - z) (pieces.velocityIncrement x z) ≤
      holderGapRateModulus j (x - z) (raw.velocityIncrement x z) := by
    simpa [holderGapRateModulus, magnitudes] using gap
  exact add_le_add (add_le_add (old.holderTransport_ge j x hx z hz order distinct)
    (mul_le_mul_of_nonneg_right paid energyThreshold_nonneg)) (add_le_add_left
      (add_le_add (old.holderStretch_ge j x hx z hz order distinct)
        (old.holderFiniteRank_ge j x hx z hz order distinct)) _)

section

variable {P : FrozenProfile} {D : FiniteRankData} {v : VelocityBudget D.approx}
  {e : PoissonErrorBudget v} {st : SpaceTimeBudget D} {bf : ForcingBudget}
  {bw : FiniteRankNonlinearBudget} {bh : NonlinearHolderBudget} {bn : NonlinearTableBudget}
  (self : NonlinearTableCertificates P D v e st bf bw bh bn)

@[inherit_doc NonlinearEnvelopeInputs.strainFreeGradient_ge]
abbrev NonlinearTableCertificates.strainFreeGradient_ge :=
  self.toNonlinearEnvelopeInputs.strainFreeGradient_ge

@[inherit_doc NonlinearEnvelopeInputs.strainFreeRatio_ge]
abbrev NonlinearTableCertificates.strainFreeRatio_ge :=
  self.toNonlinearEnvelopeInputs.strainFreeRatio_ge

@[inherit_doc NonlinearEnvelopeInputs.transportRatio_ge]
abbrev NonlinearTableCertificates.transportRatio_ge :=
  self.toNonlinearEnvelopeInputs.transportRatio_ge

@[inherit_doc NonlinearEnvelopeInputs.velocity_ge]
abbrev NonlinearTableCertificates.velocity_ge :=
  self.toNonlinearEnvelopeInputs.velocity_ge

@[inherit_doc NonlinearPointInputs.strainFlow_ge]
abbrev NonlinearTableCertificates.strainFlow_ge :=
  self.toNonlinearEnvelopeInputs.toNonlinearPointInputs.strainFlow_ge

@[inherit_doc NonlinearPointInputs.gradientMax_ge]
abbrev NonlinearTableCertificates.gradientMax_ge :=
  self.toNonlinearEnvelopeInputs.toNonlinearPointInputs.gradientMax_ge

@[inherit_doc NonlinearPointInputs.derivativeMax_ge]
abbrev NonlinearTableCertificates.derivativeMax_ge :=
  self.toNonlinearEnvelopeInputs.toNonlinearPointInputs.derivativeMax_ge

end

end Boussinesq.BoundaryBlowup
