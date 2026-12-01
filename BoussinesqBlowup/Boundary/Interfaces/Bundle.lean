/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.BoxCertificates
public import BoussinesqBlowup.Boundary.Interfaces.LocalEvolution
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearBudget
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes
public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget

/-!
# The hypotheses of the boundary blowup theorems

## Motivation

What exactly do the theorems of this folder assume about the approximate profile, about the
finite-rank data and about the numbers that Chen and Hou compute? (question `bb-assumed`)

## The idea

The hypotheses are four structures. `FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`) has the
qualitative properties of the profile `P`. `FiniteRankData.Spec` has the qualitative properties of
the finite-rank data `D` and of the tables. `VelocityEstimates` has Part II, Lemma 2.3 and the two
bounds of Part I that rest on it: bounds, with tables as constants, for every vorticity of a
class. `NumericalBounds` has the inequalities of Part I, Appendix D and of Part II: each field is
an inequality between numbers or an inequality between tables at every point or pair of points.
The numbers and tables are the fields of `Budgets D`. They are parameters: a theorem holds for
every choice of them that satisfies the hypotheses.

The fields of `NumericalBounds` are of five kinds.

* The families of Part II and of Part I, Appendix D: the scalar inequalities (`scalar`), the
  weighted bounds of the local residual and of the Poisson error (`residual`) and the bounds of
  the approximate space-time solutions of the modes (`spaceTimeBounds`), with the relation
  `coefficient_ge` between the coefficient budgets.
* The final inequalities (D.4), (D.6), (D.10), (D.16) and the links (D.2), (D.3), (D.5), (D.7),
  (D.9), (D.12), (D.13) and the first line of (D.15) between their tables and the operators of
  Part I, Section 5, on the box `[0, Y]²` and on its pairs at distance below the separation
  (`box`), with the far-field inequalities of the points beyond the box (`farField`), of the
  separated pairs (`separatedPair`) and of the pairs beyond the inner box `[0, Y₂]²` (`farPair`),
  Supplementary material I, Section 8. Here `Y = B.boxEdge` and `Y₂ = B.innerEdge`.
* The other links: the finite-rank nonlinearity (D.3, lines 5-7) and the pieces of the nonlinear
  Hölder forcing (D.14) on the box pairs, the separated pairs and the far pairs; the strain
  budgets of (D.17) and
  (5.81); the localized norms of the Poisson error (Part II, Section 4.7); the local residuals of
  the modes (Part I (5.86), Part II, Section 3.6).
* The nonlinear tables as formulas (`nonlinearTables`): the time integrals of the velocity
  quantities and of the strain flow of the modes, segment maxima of tables, and the comparisons of
  the tables of the ratios, the gradient and the strain-free velocity of the combined velocity and
  of the pieces of the nonlinear Hölder forcing with the formulas of Supplementary material I,
  Sections 8.1-8.5.
* Comparisons between tables: the localized Poisson-error bounds against the forcing table of
  `u_A(ε̄₁)`; the coefficient-weighted budgets of the initial mismatches, local residuals and jumps
  of the modes against the tables of the local residual operator, pointwise in the decaying
  weights and as a number in the Hölder seminorms; the Hölder budget of the local residual
  against its piece of the nonlinear Hölder forcing; and the coefficient-weighted derivative
  budgets of the modes against the tables of `Ŵ₂` and of its partial derivatives. Finally, one
  point of the profile vorticity above `200 E_*`, which with
  `ScalarInequalities.vorticityRate_add_lt` gives the physical blowup.

## Main results

* `Budgets`: the numbers and tables that the inequalities compare (definition).
* `FiniteRankData.Spec`: the qualitative hypotheses on the finite-rank data and the tables: the
  tables of the whole quadrant are the glued tables (`stability_eq`), the regularity of the
  velocity approximation at the origin, the separated representation and the structure of the
  approximate space-time solutions, and measurability and boundedness of some tables (definition).
* `VelocityEstimates`: the velocity remainder bounds of Part II, Lemma 2.3 (`velocity`), the
  coefficient table of the velocity remainder under `E₃`, Part I (5.60)-(5.61)
  (`velocityRemainder`), and the table of the nonlocal parts of the decaying-weight bad terms under
  `E₃`, Part I (5.102) (`nonlocalBound`) (definition).
* `NumericalBounds`: the numerical inequalities (definition).
* `Certificates`: the three together. The analysis takes its inputs beyond `P.Spec` from it, for
  **all** profiles, data and budgets.
* `Certificates.spaceTime`, `Certificates.strain`, `Certificates.localEvolution`: the qualitative
  part and the bounds of a family, put together.

## Relations

`Certificates.inequality`, `Certificates.decayingWeight`, `Certificates.growingWeight`,
`Certificates.holderLinear` and `Certificates.nonlinearHolder` (`Stability/FarFieldGlue.lean`)
derive the final inequalities and the links on the whole quadrant from the box and the far-field
fields. The far-field limits (D.11) are not fields: they follow from (D.4), (D.10), the links and
the decay of the profile (`FarFieldCertificates.farField_grow`). The coefficient budgets are
nonnegative by `coefficient_ge` and the scalar inequalities (`Certificates.coefficient_nonneg`).
With the nonlinear tables the nonlinear bounds of the bootstrap are a theorem
(`SplitHistory.IsSplit.nonlinearBounded`). The headline statements
(`BoussinesqBlowup/Boundary/Statement.lean`, `EulerBlowup/Boundary/Statement.lean`) take `P.Spec`,
`D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B` as their hypotheses.

## What stays open

No field of `VelocityEstimates` or `NumericalBounds` is proved here for a profile: the theorems of
the folder are implications. The proof of the velocity estimates in Part II, Section 4, with the
sharp Hölder estimates of Part I, Section 3, is not formalized.
`Interfaces/ScalarConsistency.lean` proves that the scalar inequalities can hold together, for the
printed rates.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

set_option linter.missingDocs true

/-- The budgets of all certificate families and links, the stability rate `λ` and the strain
damping `λ̄_{c_ω}`. -/
structure Budgets (D : FiniteRankData) where
  /-- The stability rate `λ > 0` of the final inequalities. -/
  rate : ℝ
  /-- The damping `λ̄_{c_ω}` of the strain of the strain mode, Part I, Appendix D.1. -/
  strainDamping : ℝ
  /-- The scalar budgets. -/
  scalar : ScalarBudget
  /-- The residual budgets. -/
  residual : ResidualBudget
  /-- The velocity budgets. -/
  velocity : VelocityBudget D.approx
  /-- The space-time budgets. -/
  spaceTime : SpaceTimeBudget D
  /-- The coefficient tables of the final inequalities on the whole quadrant. -/
  stability : StabilityTables
  /-- The coefficient tables of the final inequalities on the box `[0, Y]²`, `Y = boxEdge`, and on
  its pairs at distance below the separation of `separatedPair`. -/
  box : StabilityTables
  /-- The numbers of the far-field certificate of the points beyond the box. -/
  farField : FarFieldBudget
  /-- The numbers and tables of the separated pairs, Supplementary material I, Section 8.8. -/
  separatedPair : SeparatedPairBudget
  /-- The numbers of the pairs beyond the inner box `[0, Y₂]²`, `Y₂ = innerEdge`, Supplementary
  material I, Section 8.7. -/
  farPair : FarPairBudget
  /-- The tables of the forcing of the modified system (5.103), shared by the decaying-weight,
  growing-weight and strain links. -/
  forcing : ForcingBudget
  /-- The localized norms of the Poisson error for the regions of the velocity budget. -/
  poissonError : PoissonErrorBudget velocity
  /-- The budgets of the local residuals of the modes. -/
  localEvolution : LocalEvolutionBudget D
  /-- The tables of the inputs of the finite-rank nonlinearity `N_{Ŵ₂}`. -/
  finiteRankNonlinear : FiniteRankNonlinearBudget
  /-- The tables of the pieces of the nonlinear Hölder forcing (D.14). -/
  nonlinearHolder : NonlinearHolderBudget
  /-- The tables of the finite-mode velocity and the segment maxima of the nonlinear tables. -/
  nonlinearTables : NonlinearTableBudget
  /-- The edge `Y` of the box `[0, Y]²` on which the final inequalities are checked cell by cell;
  beyond it the far-field inequalities apply. For the mesh of the paper it is the last knot
  `y_{N-1} > 10^{15}`, Supplementary material I, Section 8. The analysis uses no property of this
  number. -/
  boxEdge : ℝ
  /-- The edge `Y₂` of the inner box `[0, Y₂]²` of the separated pairs, Supplementary material I,
  Sections 8.7 and 8.8. For the mesh of the paper it is the knot `y_{N₂-1} > 10^{12}` with
  `N₂ = 730`, (8.4). The analysis uses no property of this number. -/
  innerEdge : ℝ

/-- The coefficient-weighted budget `∑_m c_m E_* (initial_m + local residual_m + jump_m)` of the
local residual operator `R_loc` in the norm `n` of the component `j`: the bound of
`FiniteRankData.modeNorm_localResidualOperator_le_of_bounds` at the bootstrap threshold. The bundle
uses it for the Hölder seminorms (`n = 2`, `NumericalBounds.holderResidualOperator_ge`), whose
charge in (D.16) is a number on every pair; the weighted sup norms of `R_loc` enter through the
pointwise `residualOperatorEnvelope`. -/
def Budgets.residualOperatorBound {D : FiniteRankData} (B : Budgets D) (n j : Fin 3) : ℝ≥0∞ :=
  ∑ m, ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold) *
    (ENNReal.ofReal (B.spaceTime.initial m n j) + ENNReal.ofReal (B.localEvolution.residual m n j) +
      ENNReal.ofReal (B.spaceTime.jump m n j))

/-- The pointwise coefficient-weighted budget
`∑_m c_m E_* (|F̂_m(0) - F̄_m|(x) + ∫₀^∞ |R_loc(F̂_m)(t)|(x) dt + |J_m|(x))` of the component `j` of
the local residual operator `R_loc` at the point `x`, from the order-zero tables of the local
evolution budget: the bound of `FiniteRankData.abs_localResidualOperator_le_of_bounds` at the
bootstrap threshold, Part I (5.89) with the point kept. -/
def Budgets.residualOperatorEnvelope {D : FiniteRankData} (B : Budgets D) (j : Fin 3)
    (x : ℝ^2) : ℝ≥0∞ :=
  ∑ m, ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold) *
    (ENNReal.ofReal (B.localEvolution.initialDerivative m j 0 x) +
      ENNReal.ofReal (B.localEvolution.derivative m j 0 x) +
      ENNReal.ofReal (B.localEvolution.jumpDerivative m j 0 x))

/-- **The structural hypotheses on the finite-rank data**: what the analysis needs of the velocity
approximation, of the approximate space-time solutions and of the tables, beyond numerical
inequalities. They are qualitative properties of the chosen data, as `FrozenProfile.Spec` is for
the profile: the regularity of the velocity approximation at the origin, the separated
representation of the approximate space-time solutions, and the definition of the tables of the
whole quadrant as the glued tables. None of them compares numbers. -/
structure FiniteRankData.Spec (D : FiniteRankData) (P : FrozenProfile) (B : Budgets D) :
    Prop where
  /-- The coefficient tables of the final inequalities on the whole quadrant are the tables of the
  box glued with the bound formulas beyond the box and beyond its close pairs. This is a definition,
  not an inequality: it records how the verification of Supplementary material I, Section 8 covers
  the quadrant. -/
  stability_eq : B.stability = B.box.glue P B.residual B.forcing D.approx B.velocity
    B.boxEdge B.innerEdge B.farField B.separatedPair B.farPair
  /-- The ranges of the modes of the velocity approximation vanish to third order at the origin
  and the mode fields are `C²` up to the boundary. -/
  approximation : D.approx.IsRegular P
  /-- The approximate space-time solutions have a separated representation with `C³` spatial
  states and coefficients with one jump at the stopping time. -/
  separated : D.HasSeparatedModes
  /-- The structure of the approximate space-time solutions, Part I (4.22): vanishing orders,
  symmetry, regularity, support, stream functions and dependence on time. -/
  spaceTimeSpec : SpaceTimeSpec P D B.spaceTime
  /-- The integrands of the linear strain budgets are almost everywhere measurable. -/
  strainSpec : StrainSpec P B.forcing
  /-- The local residuals of the modes are separated in time, and the initial mismatches and the
  jumps are twice continuously differentiable on the quadrant. -/
  localEvolutionSpec : LocalEvolutionSpec P D
  /-- The tables of the strain-free gradient `(|U_x - U_x(0)|, |V_x|, |U_y|)` of the combined
  velocity, the quantities of Part I (5.107), are bounded on the box `[0, Y]²` of the quadrant.
  With the far-field inequalities, which bound them by numbers beyond the box, the velocity gradient
  stays bounded while `E₄ < E_*`: the continuation criterion of local well-posedness, Part I (4.60).
  The papers do not state this boundedness. -/
  strainFreeGradient_bounded : ∃ M : ℝ, ∀ j, ∀ x ∈ quadrant, x 0 ≤ B.boxEdge →
    x 1 ≤ B.boxEdge → B.forcing.strainFreeGradient j x ≤ M

/-- **The velocity estimates**: Part II, Lemma 2.3 for the velocity approximation of `D` with the
tables of `B`, and the two bounds of Part I that rest on it. These hypotheses are not inequalities
between numbers or tables: each is a bound, with a table as its constant, for every vorticity of a
class. In the papers they are proved in Part II, Section 4, from computed integrals of the kernels
and the sharp Hölder estimates of Part I, Section 3. That proof is not part of this library, so
the estimates are hypotheses of their own, apart from the numerical bounds. The second and the
third field follow from the first for tables that are large enough
(`VelocityEstimates.of_velocity`, `Stability/RemainderTables.lean`); they are fields because a
smaller table of the nonlocal part can be certified as one functional. -/
structure VelocityEstimates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop where
  /-- The velocity remainder bounds of Part II, Lemma 2.3, with the bounds of the functionals,
  Part I (5.65)-(5.66). -/
  velocity : VelocityCertificates D.approx B.velocity
  /-- For every vorticity `ω₁` with `E₃ ≤ E`, odd in `x₁` and with a half-plane stream function, the
  weighted remainder of the finite-rank velocity approximation is at most the coefficient table of
  the forcing budget times `E`: `|ρ_f u_A(ω₁)_f| ≤ c_f E` at every point of the quadrant, for the
  five velocity quantities. Part I (5.60)-(5.61), from Part II, Lemma 2.3. The paper prints no
  table. -/
  velocityRemainder : D.approx.IsRemainderBound B.forcing.vorticityVelocity
  /-- For every vorticity `ω₁` with `E₃ ≤ E`, odd in `x₁` and with a half-plane stream function, the
  action of its velocity remainder on the profile in the `i`-th bad term, times the decaying weight,
  is at most the table of the forcing budget times `E`: `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ ≤ Uᵢ E` at every
  point of the quadrant. These are the nonlocal terms of Part I (5.102) and (D.2), bounded as one
  linear functional of `ω₁` for each component. The link (D.2) takes the smaller of the per-term
  bound and the bound with this table at each point (`FrozenProfile.decayLinearBound`), so the table
  matters only where it is the smaller one. The paper prints no table. -/
  nonlocalBound : P.IsNonlocalBound D.approx B.forcing.vorticityNonlocal

/-- **The numerical bounds** of Chen and Hou's proof for the profile `P`, the finite-rank data `D`
and the budgets `B`: one field per family of inequalities of Part I, Appendix D and of Part II,
the relation between the coefficient budgets of the velocity and space-time families, and the
comparisons between tables. Every field is an inequality between numbers or an inequality between
tables at every point or pair of points; no field speaks of an arbitrary function. The edge of the
box of the mesh is `B.boxEdge` and the edge of the inner box of the separated pairs is
`B.innerEdge`. -/
structure NumericalBounds (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop where
  /-- The scalar inequalities of Part I, Appendix D.1. -/
  scalar : ScalarCertificates P B.rate B.strainDamping B.scalar
  /-- The weighted bounds of the local residual of the profile and of the Poisson error. -/
  residual : ResidualCertificates P D.approx B.residual
  /-- The bounds of the approximate space-time solutions, Part I (4.20) and Part II, Section 3. -/
  spaceTimeBounds : SpaceTimeBounds P D B.strainDamping B.spaceTime
  /-- The coefficient budgets `c_m` of the modes dominate the constants that the analysis proves for
  the coefficients under `E₄ < E_*`: for a functional of the velocity approximation the constant
  `cᵢ` of `VelocityCertificates.functional_le`, which is nonnegative; for the strain mode `μ₅`; for
  the nonlinear modes the coefficients `γ_k` of the scalar inequalities. The `c_m` are the constants
  of `|b_m| ≤ c_m E_*`, Part I (5.88), and enter (D.18) (`SpaceTimeBounds.finiteRankPart_lt`).
  The paper prints `μ₅ = 76`, Part I (5.81), and the coefficients `5 μ₆`, `10 μ₆` of the nonlinear
  modes, (5.82); the budgets of the nonlinear modes may be smaller, down to `γ_k`. -/
  coefficient_ge : (∀ i, 0 ≤ B.velocity.functional i ∧
      B.velocity.functional i ≤ B.spaceTime.coefficient (.inl (some i))) ∧
    (vorticityStrainScale : ℝ) ≤ B.spaceTime.coefficient (.inl none) ∧
    ∀ k, B.scalar.nonlinearMode k ≤ B.spaceTime.coefficient (.inr k)
  /-- The final inequalities (D.4), (D.6), (D.10), (D.16) and the links (D.2), (D.3), (D.5), (D.7),
  (D.9), (D.12), (D.13), (D.15) of their tables, on the box `[0, Y]²` and on its ordered pairs at
  distance below the separation `ρ`. Part I, Appendix D.1. For the mesh of the paper `Y` is the last
  knot `y_{N-1} > 10^{15}` and `ρ = R₁ = 5000`, Supplementary material I (8.4). -/
  box : BoxCertificates P B.residual B.forcing D.approx B.velocity B.rate B.box B.boxEdge
    B.separatedPair.separation
  /-- The one-point final inequalities (D.4), (D.6), (D.10) beyond the box, from finitely many
  far-field numbers. Supplementary material I, Section 8.6. The paper prints their limits (D.11) and
  no values. -/
  farField : FarFieldCertificates P B.residual B.forcing B.farField B.rate B.boxEdge
  /-- The two-point final inequality (D.16) on the pairs at distance at least `ρ` with one point in
  the inner box `[0, Y₂]²`. Supplementary material I, Section 8.8. The paper takes `ρ = R₁ = 5000`
  and `Y₂ = y_{N₂-1}` with `N₂ = 730`, (8.4). -/
  separatedPair : SeparatedPairCertificates P D.approx B.velocity B.separatedPair B.rate
    B.boxEdge B.innerEdge
  /-- The two-point final inequality (D.16) on the pairs with both points outside the inner box
  `[0, Y₂]²`. Supplementary material I, Section 8.7. The paper prints `y_{N₂-1} > 10^{12}`,
  Section 8, case (b). -/
  farPair : FarPairCertificates P D.approx B.velocity B.farPair B.rate B.innerEdge
  /-- The tables of the forcing budget are nonnegative at every point of the quadrant. The papers do
  not state it: each table bounds an absolute value. -/
  forcing_nonneg : B.forcing.Nonneg
  /-- The parameters `γ₁`, `γ₂` of the velocity control are at most `1/τ₁` and `g₁(0, 1)/τ₁`. Then
  the control of Part II, Lemma 2.3 with the weight `φ₁` is at most `E₁`, by
  `[ω₁ ψ₁]_{C_x^{1/2}} ≤ τ₁ E₁` and `[ω₁ ψ₁]_{C_y^{1/2}} ≤ τ₁ g₁(0, 1)⁻¹ E₁`, Part I (5.26). The
  paper prints `τ₁ = 5`, Part I (C.5). -/
  velocityGamma_le : B.velocity.gamma 0 ≤ 1 / holderCoupling ∧
    B.velocity.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling
  /-- At every point of the quadrant the table of `|N_{Ŵ₂,i} φᵢ|` dominates the bound of the
  finite-rank nonlinearity from the tables of its inputs. Part I (D.3), lines 5-7. The paper prints
  no table. -/
  finiteRankNonlinear : FiniteRankNonlinearCertificates P B.forcing B.finiteRankNonlinear
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the box at distance below the
  separation, the sum of the tables of the pieces of the nonlinear two-point forcing, with the bound
  of the gap-rate change, is at most the nonlinear two-point table of the box. Part I (D.14a). The
  paper prints no table. -/
  nonlinearHolder_box : ∀ j x z, IsBoxPair B.boxEdge B.separatedPair.separation x z →
    x 0 ≤ z 0 → x ≠ z → B.nonlinearHolder.bound j x z ≤ B.box.nonlinearHolder j x z
  /-- For every ordered separated pair (distance at least the separation, one point in the inner
  box), the same sum is at most `μ_{h,j} gⱼ(x - z) (N(x) + N(z)) + Θⱼ E_*`, from the per-point table
  `N` and the bound `Θⱼ` of the gap-rate change. Part I (D.15), second and third lines;
  Supplementary material I, Section 8.8. The paper prints no table. -/
  nonlinearHolder_separated : ∀ j x z,
    IsSeparatedPair B.separatedPair.separation B.innerEdge x z → x 0 ≤ z 0 → x ≠ z →
      B.nonlinearHolder.bound j x z ≤
        separatedNonlinearHolder B.separatedPair.nonlinearPoint B.separatedPair.gapModulus j x z
  /-- For every ordered pair of distinct points outside the inner box, the same sum is at most the
  far-pair number of the component. Part I, the remark after (D.14); Supplementary material I,
  Section 8.7.4. The paper prints no value. -/
  nonlinearHolder_far : ∀ j x z, x ∈ farRegion B.innerEdge →
    z ∈ farRegion B.innerEdge → x 0 ≤ z 0 → x ≠ z →
      B.nonlinearHolder.bound j x z ≤ B.farPair.nonlinear j
  /-- The budgets `Γ_k`, `N_k` and `N_{Ŵ₂,ode}` of the four strain inequalities dominate the
  integrals that bound the forcing of the strain functionals, and the part of `c_ω(ω₁)` near the
  origin is at most `(μ₅ - μ₅₁) E₄`. Part I, Appendix D.1.3 with (D.17), and (5.81). The paper
  prints `μ₅ = 76` and `μ₅₁ = 61`, Part I (C.5). -/
  strainBounds : StrainBounds P D B.strainDamping B.scalar B.residual B.spaceTime B.forcing
  /-- The localized norms of the remainder `ε̄₁` of the Poisson error of the profile that the
  velocity estimates read: sup norms on the regions, Hölder seminorms on the singular regions and on
  the half-plane, the functionals of the velocity approximation, the strain `u_x(ε̄)(0)` and
  `ε̄_xy(0)`. Part II, Lemma 2.3 and Section 4.7; Part I (5.94). The paper prints no values. -/
  poissonError : PoissonErrorCertificates P D.approx B.velocity B.poissonError
  /-- The time integrals of the local residuals of the approximate space-time solutions of the
  modes, their initial mismatches and their stopping jumps are within budgets, in the norms of the
  energy, in the axis norm and pointwise with derivatives up to order two. Part I (5.86) and (5.89);
  Part II, (3.36) and Section 3.6. The paper prints the resulting bounds of `R_loc`, Part I,
  Section 5.8, for example `|R_loc,1 φ₁| ≤ 0.008 E₄` for `|x| ≤ 10⁴`. -/
  localEvolutionBounds : LocalEvolutionBounds P D B.localEvolution
  /-- At every point of the quadrant and for each velocity quantity, the forcing table of the
  Poisson-error velocity dominates the localized bound of `ρ_f u_A(ε̄₁)_f`: the sum over the regions
  of the localized sup constants times the norms of `ε̄₁` on the regions, plus the singular constant
  times the Hölder control on the singular region. The table is the coefficient `C_ε̄` of Part I
  (5.95); the localized bound is that of Part II, Lemma 2.3 and Section 4.7. The paper prints no
  table. -/
  poissonVelocity_ge : ∀ f, ∀ x ∈ quadrant,
    ∑ j, ENNReal.ofReal (B.velocity.localSup f j x) * ENNReal.ofReal (B.poissonError.region j x) +
        ENNReal.ofReal (B.velocity.localSupSingular f x) *
          ENNReal.ofReal (B.poissonError.singular x) ≤
      ENNReal.ofReal (B.forcing.poissonVelocity f x)
  /-- At every point of the quadrant the table of `|R_loc,j φⱼ|` dominates the pointwise
  coefficient-weighted budget of `R_loc` times the decaying weight:
  `φⱼ(x) ∑_m c_m E_* (initial_m + local residual_m + jump_m)(x)`, from the order-zero tables of the
  initial mismatches, of the time-integrated local residuals and of the stopping jumps of the modes.
  Part I (5.89), first line, and (5.101). The paper prints regional bounds of `|φᵢ R_loc,i|`,
  Part I, Section 5.8 and Figure 13: `0.008 E₄` and `0.009 E₄` for `|x| ≤ 10⁴`, up to `0.016 E₄`
  beyond. The comparison is pointwise because the table is multiplied by the ratios `φ_{g,j}/φⱼ` and
  `φ₄/φ₁` in the growing-weight and axis links and in the far-field certificate, which grow like
  `|x|^{11/48}` and `|x|^{1/3}` on the far region, and is divided by `φⱼ` and integrated against
  `f_*` in the strain budgets, an integral that diverges for a vorticity table bounded below by a
  positive number. Beyond the supports of the modes the budget consists of the action of the mode
  velocities and strains on the profile, `u(ψ̂_m)·∇W̄` and `c_ω(ω̂_m) W̄` with their gradient and
  strain analogues for `η` and `ξ`, and of the initial mismatches with the ranges of the modes;
  these decay with the profile. So the tables can stay finite after the weight ratios and integrals
  above, provided the budget decays (for the strain integrals faster than `|x|^{-1/6}`); a table
  padded by a positive constant still fails those links. -/
  residualOperator_ge : ∀ j, ∀ x ∈ quadrant,
    ENNReal.ofReal (decayWeight j x) * B.residualOperatorEnvelope j x ≤
      ENNReal.ofReal (B.forcing.residualOperator j x)
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the nonnegative table of
  the residual-operator piece of the nonlinear two-point forcing dominates `μ_{h,j}` times the
  coefficient-weighted budget of `R_loc` in the Hölder seminorm,
  `μ_{h,j} ∑_m c_m E_* (initial_m + local residual_m + jump_m)`. This is the term with `R_loc,i ψᵢ`
  in Part I (D.14a), with (5.89). The paper prints `μ_h = τ₁⁻¹ (1, μ₁, μ₂)` with `τ₁ = 5`,
  `μ₁ = 0.668`, `μ₂ = 1.336`, Part I (C.5), and no table. -/
  holderResidualOperator_ge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    ENNReal.ofReal (holderScale j) * B.residualOperatorBound 2 j ≤
        ENNReal.ofReal (B.nonlinearHolder.residualOperator j x z) ∧
      0 ≤ B.nonlinearHolder.residualOperator j x z
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table of the
  local-residual piece of the nonlinear two-point forcing dominates `μ_{h,j}` times the Hölder
  budget of the local residual of the profile. This is the term with `F̄_loc,i ψᵢ` in Part I
  (D.14a); the residual is estimated in Part II, Appendix C.4. The paper prints no value of this
  seminorm. -/
  holderLocalResidual_ge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    (holderScale j : ℝ) * max (B.residual.holder j) 0 ≤ B.nonlinearHolder.localResidual j x z
  /-- At every point of the quadrant the tables of `|Ŵ₂ⱼ|` and of `|∂ₗŴ₂ⱼ|` dominate `E_* ∑_m c_m`
  times the time-integrated budgets of the modes (order `0`) and of the same coordinate derivative.
  Part I (5.89), second line. The paper states the bound for `k + ℓ ≤ 5` and verifies
  `|Ŵ_{2,i}| < 100 E_*`, (D.18); it prints no table. The table of `|∂ₗŴ₂ⱼ|` is compared with the
  budget of the same coordinate derivative, not of the full gradient: in (D.3) it is multiplied by
  the velocity table and the decaying weight `φⱼ`, which grows like `|x₁|^{-1/2}` at the axis, where
  `∂ᵧF̂_{m,j}` vanishes and the full gradient does not. A gradient floor there would make the
  finite-rank nonlinear table unbounded near the axis. Since the modes are supported in `[0, L₂]²`,
  the tables can be chosen zero beyond that square, and the directional tables can be chosen to
  vanish at the axis where the derivative does. -/
  range_ge : ∀ j, ∀ x ∈ quadrant,
    energyThreshold * ∑ m, B.spaceTime.coefficient m * B.spaceTime.derivative m j 0 x ≤
        B.finiteRankNonlinear.range j x ∧
      ∀ l, energyThreshold *
          ∑ m, B.spaceTime.coefficient m * B.spaceTime.partialDerivative m j l x ≤
        B.finiteRankNonlinear.rangeDeriv j l x
  /-- The vorticity of the profile exceeds `200 E_*` in absolute value at some point of the upper
  half-plane. A solution that stays within `200 E_*` of the profile, Part I (5.123), then keeps its
  vorticity away from zero there, which makes the physical vorticity unbounded at the blowup time.
  The papers do not display this inequality. -/
  profilePoint : ∃ x ∈ upperHalfPlane, 200 * (energyThreshold : ℝ) < |P.vorticity x|
  /-- Each table of the nonlinear terms is bounded by a formula of the paper in certified
  quantities: time integrals over the approximate space-time solutions, maxima of tables on
  segments, and comparisons of the tables of the combined velocity and of the pieces of the
  two-point forcing (D.14) with the formulas. Part I (5.92), (5.95), (5.109) and (D.14);
  Supplementary material I, Sections 8.1, 8.2 and 8.5. The paper prints no tables. -/
  nonlinearTables : NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
    B.finiteRankNonlinear B.nonlinearHolder B.nonlinearTables

/-- **The certificate bundle**: the structural hypotheses `D.Spec P B` on the finite-rank data, the
velocity estimates `VelocityEstimates P D B` and the numerical bounds `NumericalBounds P D B`. The
analysis takes all its inputs beyond `P.Spec` from this bundle; its fields are the fields of the
three parts. -/
structure Certificates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop
    extends D.Spec P B, VelocityEstimates P D B, NumericalBounds P D B

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The space-time family of the bundle: its structural part and its bounds. -/
theorem Certificates.spaceTime (C : Certificates P D B) :
    SpaceTimeCertificates P D B.strainDamping B.spaceTime :=
  ⟨C.spaceTimeSpec, C.spaceTimeBounds⟩

/-- The strain family of the bundle: its structural part and its bounds. -/
theorem Certificates.strain (C : Certificates P D B) :
    StrainCertificates P D B.strainDamping B.scalar B.residual B.spaceTime B.forcing :=
  ⟨C.strainSpec, C.strainBounds⟩

/-- The local-evolution family of the bundle: its structural part and its bounds. -/
theorem Certificates.localEvolution (C : Certificates P D B) :
    LocalEvolutionCertificates P D B.localEvolution :=
  ⟨C.localEvolutionSpec, C.localEvolutionBounds⟩

end Boussinesq.BoundaryBlowup
