/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.JetFlow
public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import BoussinesqBlowup.Boundary.Interfaces.Profile
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import BoussinesqBlowup.Boundary.Interfaces.VelocityModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The linearized operator and the finite-rank decomposition

## Motivation

The theorems speak of a split `W = W₁ + Ŵ₂` and take hypotheses on approximate solutions of the
linearized equation. What are the linearized operator, the modes and the finite-rank part `Ŵ₂`?
(question `bb-assumed`)

## The idea

Chen and Hou linearize the rescaled equations around the profile (Part I (2.16)-(2.22) and
(4.8)-(4.10)) and split the perturbation as `W = W₁ + Ŵ₂` (Part I Sections 4.2.3-4.2.4). The
linearized operator `𝓛` is a transport part with damping plus terms that are nonlocal in the
vorticity. The nonlocal terms are approximated by an operator of finite rank: finitely many
linear functionals of the vorticity, each multiplied by a fixed function, its range. Two more
modes carry the quadratic jets of the nonlinear terms at the origin: the vorticity direction is
one mode, and the two temperature-gradient directions evolve together as the other. For each mode an
approximate solution `F̂_m` of `∂_t G = 𝓛 G` from the range of the mode is given as data, and
`Ŵ₂` is the Duhamel sum of these solutions with the functionals of the perturbation as
coefficients. The definitions are:

* `linearizedOperator P W ψ` is `𝓛 W` of Part I (4.10), with the exact velocity `ū` and the exact
  rate `c̄_ω` of the profile, the velocity `ũ` of `W` taken from its stream function `ψ`, and
  `c_ω = u_x(0)` by the perturbation normalization (2.19);
* `strainRange P` is `f̄_{c_ω} = (f̄_{c_ω,1}, f̄_{c_ω,2}, f̄_{c_ω,3})` of Part I (4.9), the range of
  `𝓚₁` of (4.11), and `modeRange P A i` is the range `F̄ᵢ` of `𝓚₂` of (4.13) for the `i`-th
  functional of a velocity approximation `A`, Part I (4.16);
* `VelocityApproximation.IsRegular A P` says that the mode ranges vanish to third order at the
  origin and the mode fields are `C²` up to the boundary, the regularity that the near-origin
  Taylor arguments of Part I, Lemma 4.7 and Section 5.8 use;
* `nonlinearRange k` is `F̄_{χ,k} = f_{χ,k} e_k` and `nonlinearFunctional P W k` is
  `a_{nl,k}(W)` of Part I (4.11), (4.17) and (4.18);
* `nonlinearModeRange k` is the range of the nonlinear mode `k`: `F̄_{χ,1}` and
  `(0, f_{χ,2}, f_{χ,3})`, the two modes into which Part I, Appendix C.2.1 combines the three
  directions;
* `FiniteRankData` carries a velocity approximation and approximate space-time solutions `F̂_m`
  of `∂_t G = 𝓛 G` from the ranges, one for each linear and each nonlinear mode, each a numerical
  part stopped at `T_m` plus an analytic correction, with the stream functions of their vorticity
  components;
* `FiniteRankData.duhamelSum D b t` is the Duhamel sum `∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` of the modes
  with any coefficient functions `b`;
* `finiteRankPart P D W₁ W t` is `Ŵ₂(t)` of Part I (4.19) and `IsFiniteRankSplit P D W W₁` says
  that `W = W₁ + Ŵ₂` as states for all `t ≥ 0`, a linear Volterra equation for `W₁` given `W`;
* `evolutionResidual P F Ψ t` is `(∂_t - 𝓛) F(t)` for a space-time field `F` with stream
  functions `Ψ`, the residual of Part I (4.20) away from the stopping time.

The velocity approximation and the space-time solutions are data: the analysis holds for any
data that satisfy the hypotheses of the bundle, and Part I, Appendix C.2 and Part II, Section 3
describe the choice of the authors.

## Main results

* `FrozenProfile.strainRange`, `FrozenProfile.modeRange`, `nonlinearCutoff`, `nonlinearRange`:
  the ranges of the strain mode, of the modes of the velocity approximation and of the three
  nonlinear modes (definitions).
* `FrozenProfile.linearizedOperator`, `FrozenProfile.nonlinearFunctional`,
  `FrozenProfile.evolutionResidual`: the operator `𝓛`, the functionals `a_{nl,k}` and the residual
  `(∂_t - 𝓛) F` (definitions).
* `VelocityApproximation.IsRegular`: the regularity at the origin of a velocity approximation
  (definition; fields `range_vanishes`, `mode_contDiffOn`).
* `nonlinearGroup`, `nonlinearModeRange`: the two nonlinear modes of Part I, Appendix C.2.1, the
  first direction alone and the last two together, and their ranges (definitions).
  `sum_smul_nonlinearModeRange`: if the coefficients of the last two directions agree, the
  combination of the ranges of the two modes is that of the three directions.
* `FiniteRankData`, with `FiniteRankData.Mode`, `FiniteRankData.solution`,
  `FiniteRankData.linearFunctional`, `FiniteRankData.range`, `FiniteRankData.coefficient`: the
  data of the decomposition and the solution, functional, range and coefficient of a mode
  (definitions).
* `PerturbationState.firstCorrection`, `secondCorrection`, `FiniteRankData.raw`,
  `FiniteRankData.rawStream`, `FiniteRankData.tail`, `FiniteRankData.tailStream`: the two
  corrections of Part II (3.13) and (3.34), and the numerical part and the tail of a mode with
  their stream functions, built from the stored computed part and amplitudes (definitions).
* `FiniteRankData.numericalStream`: the numerical stream function of a mode, the correction (3.14)
  of the stored computed one plus the stream of the tail (definition).
* `FiniteRankData.amplitudeForcing`: the forcing `F_m(t)` of the equations (3.21) of the
  amplitudes, the jets at the origin of the residual of the numerical part, (3.22) (definition).
* `FiniteRankData.duhamelAmplitude`: the amplitudes by Duhamel's formula (3.33), with the flow
  `e^{tM}` of `Interfaces/JetFlow.lean` (definition).
* `duhamel`, `FiniteRankData.duhamelSum`, `finiteRankPart`, `IsFiniteRankSplit`: the Duhamel
  terms, the finite-rank part `Ŵ₂` and the split (definitions).
* `FrozenProfile.transportTerm_eqOn`, `FrozenProfile.strainRange_eqOn`,
  `FrozenProfile.linearizedOperator_eqOn`: on the open upper half-plane these objects are given
  by ordinary derivatives (all profiles and states). `duhamel_zero`,
  `FiniteRankData.duhamelSum_zero`: the Duhamel terms vanish at time zero.

## Relations

The profile `FrozenProfile` is defined in `Interfaces/Profile.lean`, the velocity approximation
`VelocityApproximation`, `strainFreeVelocity` and `streamStrain` in `Interfaces/Velocity.lean`,
the states in `Interfaces/Perturbation.lean` and `strainAtOrigin` in `Interfaces/Norms.lean`.

`Interfaces/Statements.lean` states Theorem 4 with `IsFiniteRankSplit`. The field
`FiniteRankData.Spec.modes` of `Interfaces/Bundle.lean` asks the modes of `FiniteRankData.approx`
and the kernels of its functionals to be those of the stored parameters
`FiniteRankData.velocityModes`
(`Interfaces/VelocityModes.lean`), and `Stability/VelocityModes.lean` proves
`VelocityApproximation.IsRegular` for them (`FiniteRankData.Spec.approximation`);
`Interfaces/Certificates.lean`, `Interfaces/LocalEvolution.lean` and
`Interfaces/SeparatedModes.lean` state the hypotheses on the solutions of the modes. The folder
`FiniteRank/` proves that the split exists and is unique (`exists_finiteRank_split`,
`IsFiniteRankSplit.unique`, `FiniteRank/Split.lean`) and the evolution of `W₁` and `Ŵ₂`.
About 150 modules use `FiniteRankData`.

## What stays open

This module has definitions and the identities above. No finite-rank data are constructed: the
data of the authors are not part of this library.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE (advectiveDerivative advectiveDerivativeWithin laplacian partialDerivWithin)

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The range `f̄_{c_ω}` of the strain mode `𝓚₁ = c_ω(ω) f̄_{c_ω}` of Part I (4.9) and (4.11):
`f̄_{c_ω,1} = ω̄ - x ω̄_x + y ω̄_y`, `f̄_{c_ω,2} = θ̄_x - x θ̄_xx + y θ̄_xy` and
`f̄_{c_ω,3} = 3 θ̄_y - x θ̄_xy + y θ̄_yy`, with the derivatives within the closed upper
half-plane. -/
def strainRange : PerturbationState where
  omega x := P.vorticity x - x 0 * partialDerivWithin 0 P.vorticity {y | 0 ≤ y 1} x +
    x 1 * partialDerivWithin 1 P.vorticity {y | 0 ≤ y 1} x
  eta x := P.state.eta x - x 0 * partialDerivWithin 0 P.state.eta {y | 0 ≤ y 1} x +
    x 1 * partialDerivWithin 1 P.state.eta {y | 0 ≤ y 1} x
  xi x := 3 * P.state.xi x - x 0 * partialDerivWithin 0 P.state.xi {y | 0 ≤ y 1} x +
    x 1 * partialDerivWithin 1 P.state.xi {y | 0 ≤ y 1} x

/-- The range `F̄ᵢ` of Part I (4.13) and (4.16) of the `i`-th functional of the velocity
approximation `A`: with `U = (Uᵤ, U_v)`, `U_x = (U_{ux}, U_{vx})` and `U_y = (U_{uy}, -U_{ux})`
the fields of the mode, `F̄ᵢ = (-U·∇ω̄, -U_x·∇θ̄ - U·∇θ̄_x, -U_y·∇θ̄ - U·∇θ̄_y)`. This is the sign
of (4.13); Appendix C.2.1 takes the opposite sign for the initial data of label 2, the first far
mode, and of its functional, so data stored in that convention change sign. -/
def modeRange (A : VelocityApproximation) (i : Fin A.rank) : PerturbationState where
  omega x := -transportTerm (A.mode i .u) (A.mode i .v) P.vorticity x
  eta x := -(A.mode i .ux x * P.state.eta x + A.mode i .vx x * P.state.xi x) -
    transportTerm (A.mode i .u) (A.mode i .v) P.state.eta x
  xi x := -(A.mode i .uy x * P.state.eta x - A.mode i .ux x * P.state.xi x) -
    transportTerm (A.mode i .u) (A.mode i .v) P.state.xi x

/-- The linearized operator `𝓛 W` of Part I (4.10) around the profile, for a state `W` whose
vorticity component has the stream function `ψ`. With `ũ = strainFreeVelocity ψ` and
`c_ω = u_x(0) = streamStrain ψ`:
`𝓛₁ = -(c̄_l x + ū)·∇ω + c̄_ω ω + η - ũ·∇ω̄ + c_ω f̄_{c_ω,1}`,
`𝓛₂ = -(c̄_l x + ū)·∇η + (2 c̄_ω - ū_x) η - v̄_x ξ - ũ_x·∇θ̄ - ũ·∇θ̄_x + c_ω f̄_{c_ω,2}`,
`𝓛₃ = -(c̄_l x + ū)·∇ξ + (2 c̄_ω + ū_x) ξ - ū_y η - ũ_y·∇θ̄ - ũ·∇θ̄_y + c_ω f̄_{c_ω,3}`,
where `ũ_x = (ũ_x, ṽ_x)` and `ũ_y = (ũ_y, -ũ_x)`. All derivatives, of the profile and of `W`, are
taken within the closed upper half-plane. -/
def linearizedOperator (W : PerturbationState) (ψ : ℝ^2 → ℝ) : PerturbationState where
  omega x :=
    -advectiveDerivativeWithin P.transport W.omega {y | 0 ≤ y 1} x +
        P.vorticityRate * W.omega x + W.eta x -
      transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.vorticity x +
      streamStrain ψ * P.strainRange.omega x
  eta x :=
    -advectiveDerivativeWithin P.transport W.eta {y | 0 ≤ y 1} x +
        (2 * P.vorticityRate - P.velocityDeriv 0 0 x) * W.eta x -
      P.velocityDeriv 0 1 x * W.xi x -
      (strainFreeVelocity ψ .ux x * P.state.eta x + strainFreeVelocity ψ .vx x * P.state.xi x) -
      transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.eta x +
      streamStrain ψ * P.strainRange.eta x
  xi x :=
    -advectiveDerivativeWithin P.transport W.xi {y | 0 ≤ y 1} x +
        (2 * P.vorticityRate + P.velocityDeriv 0 0 x) * W.xi x -
      P.velocityDeriv 1 0 x * W.eta x -
      (strainFreeVelocity ψ .uy x * P.state.eta x - strainFreeVelocity ψ .ux x * P.state.xi x) -
      transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.xi x +
      streamStrain ψ * P.strainRange.xi x

/-! ### The operators on the open upper half-plane -/

section Interior

variable {P}

/-- On the open upper half-plane the transport term uses ordinary derivatives. Proof: the closed
half-plane is a neighbourhood of every interior point. -/
theorem transportTerm_eqOn (Uu Uv f : ℝ^2 → ℝ) :
    Set.EqOn (transportTerm Uu Uv f)
      (fun x ↦ Uu x * (∂[(0 : Fin 2)] f) x + Uv x * (∂[(1 : Fin 2)] f) x) upperHalfPlane :=
  fun x hx ↦ by
    have h := closedUpperHalfPlane_mem_nhds_of_mem hx
    simp only [transportTerm, PDE.partialDerivWithin_of_mem_nhds _ h]

variable (P)

/-- On the open upper half-plane `f̄_{c_ω}` is given by ordinary derivatives. Proof: the first and
second derivatives within the closed half-plane are the ordinary ones on the open half-plane. -/
theorem strainRange_eqOn :
    Set.EqOn P.strainRange.omega (fun x ↦ P.vorticity x - x 0 * (∂[(0 : Fin 2)] P.vorticity) x +
        x 1 * (∂[(1 : Fin 2)] P.vorticity) x) upperHalfPlane ∧
      Set.EqOn P.strainRange.eta (fun x ↦ (∂[(0 : Fin 2)] P.temperature) x -
          x 0 * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) x +
        x 1 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) x) upperHalfPlane ∧
      Set.EqOn P.strainRange.xi (fun x ↦ 3 * (∂[(1 : Fin 2)] P.temperature) x -
          x 0 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) x +
        x 1 * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) x) upperHalfPlane := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have h1 := PDE.eqOn_partialDerivWithin (f := P.vorticity) isOpen_upperHalfPlane hs
  have hT := PDE.eqOn_partialDerivWithin (f := P.temperature) isOpen_upperHalfPlane hs
  have h2 := PDE.eqOn_partialDerivWithin_partialDerivWithin (f := P.temperature)
    isOpen_upperHalfPlane hs
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [strainRange, h1 0 hx, h1 1 hx]
  · simp only [strainRange, state, PerturbationState.ofScalars, hT 0 hx, h2 0 0 hx, h2 0 1 hx]
  · simp only [strainRange, state, PerturbationState.ofScalars, hT 1 hx, h2 1 0 hx, h2 1 1 hx]

/-- On the open upper half-plane the components of `𝓛 W` are given by ordinary derivatives. The
operator is defined with derivatives within the closed half-plane, so that it has values on the
boundary; in the interior the two agree. -/
theorem linearizedOperator_eqOn (W : PerturbationState) (ψ : ℝ^2 → ℝ) :
    Set.EqOn (P.linearizedOperator W ψ).omega (fun x ↦
        -advectiveDerivative P.transport W.omega x + P.vorticityRate * W.omega x + W.eta x -
          (strainFreeVelocity ψ .u x * (∂[(0 : Fin 2)] P.vorticity) x +
            strainFreeVelocity ψ .v x * (∂[(1 : Fin 2)] P.vorticity) x) +
          streamStrain ψ * P.strainRange.omega x) upperHalfPlane ∧
      Set.EqOn (P.linearizedOperator W ψ).eta (fun x ↦
        -advectiveDerivative P.transport W.eta x +
            (2 * P.vorticityRate - P.velocityDeriv 0 0 x) * W.eta x -
          P.velocityDeriv 0 1 x * W.xi x -
          (strainFreeVelocity ψ .ux x * (∂[(0 : Fin 2)] P.temperature) x +
            strainFreeVelocity ψ .vx x * (∂[(1 : Fin 2)] P.temperature) x) -
          (strainFreeVelocity ψ .u x * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) x +
            strainFreeVelocity ψ .v x * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) x) +
          streamStrain ψ * P.strainRange.eta x) upperHalfPlane ∧
      Set.EqOn (P.linearizedOperator W ψ).xi (fun x ↦
        -advectiveDerivative P.transport W.xi x +
            (2 * P.vorticityRate + P.velocityDeriv 0 0 x) * W.xi x -
          P.velocityDeriv 1 0 x * W.eta x -
          (strainFreeVelocity ψ .uy x * (∂[(0 : Fin 2)] P.temperature) x -
            strainFreeVelocity ψ .ux x * (∂[(1 : Fin 2)] P.temperature) x) -
          (strainFreeVelocity ψ .u x * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) x +
            strainFreeVelocity ψ .v x * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) x) +
          streamStrain ψ * P.strainRange.xi x) upperHalfPlane := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have hT := PDE.eqOn_partialDerivWithin (f := P.temperature) isOpen_upperHalfPlane hs
  have h2 := PDE.eqOn_partialDeriv_partialDerivWithin (f := P.temperature)
    isOpen_upperHalfPlane hs
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [linearizedOperator,
      PDE.advectiveDerivativeWithin_of_mem_nhds _ (closedUpperHalfPlane_mem_nhds_of_mem hx),
      transportTerm_eqOn _ _ _ hx]
  · simp only [linearizedOperator,
      PDE.advectiveDerivativeWithin_of_mem_nhds _ (closedUpperHalfPlane_mem_nhds_of_mem hx),
      transportTerm_eqOn _ _ _ hx, state, PerturbationState.ofScalars, hT 0 hx, hT 1 hx,
      h2 0 0 hx, h2 0 1 hx]
  · simp only [linearizedOperator,
      PDE.advectiveDerivativeWithin_of_mem_nhds _ (closedUpperHalfPlane_mem_nhds_of_mem hx),
      transportTerm_eqOn _ _ _ hx, state, PerturbationState.ofScalars, hT 0 hx, hT 1 hx,
      h2 1 0 hx, h2 1 1 hx]

end Interior

/-- The nonlinear functionals `a_{nl}(W)` of Part I (4.17)-(4.18): `c_ω ω_xy(0) + ∂_xy F̄₁(0)`,
`c_ω η_xy(0) + ∂_xy F̄₂(0)` and `c_ω ξ_xx(0) + ∂_xx F̄₃(0)`, with `c_ω = c_ω(ω)` by the
perturbation normalization (2.19). -/
def nonlinearFunctional (W : PerturbationState) : Fin 3 → ℝ :=
  ![strainAtOrigin W.omega * mixedDerivAtOrigin W.omega + mixedDerivAtOrigin P.residual.omega,
    strainAtOrigin W.omega * mixedDerivAtOrigin W.eta + mixedDerivAtOrigin P.residual.eta,
    strainAtOrigin W.omega * xxDerivAtOrigin W.xi + xxDerivAtOrigin P.residual.xi]

/-- The residual `(∂_t - 𝓛) F(t)` of a space-time field `F` whose vorticity components have the
stream functions `Ψ`, Part I (4.20) away from the stopping time. -/
def evolutionResidual (F : ℝ → PerturbationState) (Ψ : ℝ → ℝ^2 → ℝ) (t : ℝ) :
    PerturbationState where
  omega x := deriv (fun s ↦ (F s).omega x) t - (P.linearizedOperator (F t) (Ψ t)).omega x
  eta x := deriv (fun s ↦ (F s).eta x) t - (P.linearizedOperator (F t) (Ψ t)).eta x
  xi x := deriv (fun s ↦ (F s).xi x) t - (P.linearizedOperator (F t) (Ψ t)).xi x

end FrozenProfile

/-- The regularity at the origin of a velocity approximation `A` that the near-origin Taylor
arguments of Part I, Lemma 4.7 and Section 5.8 use: the ranges `F̄ᵢ = B_op(modeᵢ, W̄)` of its modes
vanish to third order at the origin (Part I (4.40), (4.55a), (4.55b)), and its mode fields are
`C²` on the closed upper half-plane, so that the interior second derivatives of the fields
converge at the origin; cubic size alone does not give these limits (`x₁ x₂² sin(1/x₂)`). The
cubic vanishing of the ranges holds for the approximation with the strain part subtracted from
the modes (Part I (4.40)), not for the approximation without it. -/
structure VelocityApproximation.IsRegular (A : VelocityApproximation) (P : FrozenProfile) :
    Prop where
  /-- Every component of the range `F̄ᵢ` of every mode vanishes to third order at the origin
  from the open upper half-plane: `F̄ᵢ(x) = O(|x|³)`. Part I (4.55b), from (4.55a) and the form
  (4.40)-(4.41) of the approximation. -/
  range_vanishes : ∀ i j,
    (P.modeRange A i).component j =O[nhdsWithin 0 upperHalfPlane] fun x ↦ ‖x‖ ^ 3
  /-- Every field of every mode is `C²` on the closed upper half-plane. In Part I, Section 4.4.2 the
  mode fields are smooth: polynomials times smooth cutoffs. -/
  mode_contDiffOn : ∀ i f, ContDiffOn ℝ 2 (A.mode i f) {x | 0 ≤ x 1}

/-- The cutoff `χ_NF = κ(x₁; 2, 10) κ(x₂; 2, 10)` of the nonlinear modes, Part I (C.9b). -/
def nonlinearCutoff (x : ℝ^2) : ℝ :=
  nearCutoff (nonlinearCutoffScale 0) (nonlinearCutoffScale 1) (x 0) *
    nearCutoff (nonlinearCutoffScale 0) (nonlinearCutoffScale 1) (x 1)

/-- The range `F̄_{χ,k} = f_{χ,k} e_k` of the `k`-th jet direction of the nonlinear modes, Part I
(4.11) and (4.18): `f_{χ,1} = Δ((x y³/6) χ_NF)`, `f_{χ,2} = x y χ_NF` and `f_{χ,3} = (x²/2) χ_NF`.
There are two nonlinear modes: the first has the range of direction 0, the second the sum of the
ranges of directions 1 and 2 (`nonlinearGroup`, `nonlinearModeRange`). -/
def nonlinearRange : Fin 3 → PerturbationState :=
  ![⟨laplacian (fun x ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x), 0, 0⟩,
    ⟨0, fun x ↦ x 0 * x 1 * nonlinearCutoff x, 0⟩,
    ⟨0, 0, fun x ↦ x 0 ^ 2 / 2 * nonlinearCutoff x⟩]

/-- The nonlinear mode of the direction `j`: the first direction is the first mode, and the last
two form the second mode, Part I, Appendix C.2.1. -/
def nonlinearGroup : Fin 3 → Fin 2 :=
  ![0, 1, 1]

/-- The range of the nonlinear mode `k`: the sum of the directions `F̄_{χ,j}` with
`nonlinearGroup j = k`, written by components, since `F̄_{χ,j}` has only its `j`-th component.
The first range is `F̄_{χ,1}` and the second is `(0, f_{χ,2}, f_{χ,3})`, the initial datum of the
combined mode of Part I, Appendix C.2.1. -/
def nonlinearModeRange (k : Fin 2) : PerturbationState :=
  ⟨if nonlinearGroup 0 = k then (nonlinearRange 0).omega else 0,
    if nonlinearGroup 1 = k then (nonlinearRange 1).eta else 0,
    if nonlinearGroup 2 = k then (nonlinearRange 2).xi else 0⟩

/-- The first direction is the first mode. -/
@[simp] theorem nonlinearGroup_zero : nonlinearGroup 0 = 0 := rfl

/-- The second direction is the second mode. -/
@[simp] theorem nonlinearGroup_one : nonlinearGroup 1 = 1 := rfl

/-- The third direction is in the second mode. -/
@[simp] theorem nonlinearGroup_two : nonlinearGroup 2 = 1 := rfl

/-- The mode `k` contains the direction `k`: its coefficient is the functional `a_{nl,k}`. -/
@[simp] theorem nonlinearGroup_castSucc (k : Fin 2) : nonlinearGroup k.castSucc = k := by
  fin_cases k <;> rfl

/-- The `j`-th component of the range of the mode `k` is `f_{χ,j}` if the direction `j` is in the
mode and zero otherwise. -/
theorem nonlinearModeRange_component (k : Fin 2) (j : Fin 3) :
    (nonlinearModeRange k).component j =
      if nonlinearGroup j = k then (nonlinearRange j).component j else 0 := by
  fin_cases j <;> rfl

/-- A combination of the ranges of the modes has the components `c_{group j} f_{χ,j}`. -/
theorem sum_smul_nonlinearModeRange_component (c : Fin 2 → ℝ) (j : Fin 3) (x : ℝ^2) :
    (∑ k, c k • nonlinearModeRange k).component j x =
      c (nonlinearGroup j) * (nonlinearRange j).component j x := by
  rw [Fin.sum_univ_two]
  fin_cases j <;>
    simp [nonlinearModeRange, nonlinearGroup, nonlinearRange, PerturbationState.component]

/-- If the coefficients of the last two directions agree, `c₃ = c₂`, the combination of the ranges
of the two modes with the coefficients `c₁`, `c₂` is the combination of the three directions. -/
theorem sum_smul_nonlinearModeRange (c : Fin 3 → ℝ) (h : c 2 = c 1) :
    ∑ k : Fin 2, c k.castSucc • nonlinearModeRange k = ∑ j, c j • nonlinearRange j := by
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  ext x <;> simp [nonlinearModeRange, nonlinearGroup, nonlinearRange, h]

/-- Coefficients with `c₃ = c₂` are constant on the directions of each mode. -/
theorem apply_nonlinearGroup_castSucc {c : Fin 3 → ℝ} (h : c 2 = c 1) (j : Fin 3) :
    c (nonlinearGroup j).castSucc = c j := by
  fin_cases j <;> simp [nonlinearGroup, h]

/-- The first correction of a computed state, Part II (3.13): `ω - ω_x(0) χ₁₁`, `η - η_x(0) χ₂₁`,
`ξ`, with `χ₁₁ = -Δφ₁ = Δ((x y²/2) κ_* κ_*)` and `χ₂₁ = x κ_* κ_*` (3.17). The jets `ω_x(0)` and
`η_x(0)` are limits from the open upper half-plane. -/
def PerturbationState.firstCorrection (W : PerturbationState) : PerturbationState where
  omega x := W.omega x - xDerivAtOrigin W.omega * laplacian streamCorrector x
  eta x := W.eta x - xDerivAtOrigin W.eta * etaCorrector x
  xi := W.xi

/-- The second correction `a ∘ χ_·2 = (a₁ χ₁₂, a₂ χ₂₂, a₃ χ₃₂)` of Part II (3.17) and (3.34), with
`χ₁₂ = -Δφ₂ = Δ((x y³/6) κ_* κ_*)`, `χ₂₂ = x y κ_* κ_*` and `χ₃₂ = (x²/2) κ_* κ_*`. -/
def secondCorrection (a : Fin 3 → ℝ) : PerturbationState where
  omega x := a 0 * laplacian modeErrorCorrector x
  eta x := a 1 * (x 0 * x 1 * modeErrorCutoff x)
  xi x := a 2 * (x 0 ^ 2 / 2 * modeErrorCutoff x)

/-- The data of the finite-rank decomposition: a velocity approximation and, for every mode, an
approximate solution of `∂_t G = 𝓛 G` from the range of the mode, Part II Section 3. The modes are
the strain mode `none`, the functionals `some i` of the velocity approximation, and the two
nonlinear modes of Part I, Appendix C.2.1: `a_{nl,1}(W) F̄_{χ,1}` and the combined mode
`a_{nl,2}(W) (0, f_{χ,2}, f_{χ,3})`. For the Boussinesq perturbation
`η_xy(0) = ξ_xx(0) = θ_xxy(0)` and `∂_xy F̄₂(0) = ∂_xx F̄₃(0)`, so `a_{nl,2}(W) = a_{nl,3}(W)`, and
the nonlinear term `∑_k a_{nl,k}(W) F̄_{χ,k}` of Part I (4.11) has rank two. With the `30`
functionals of the authors' velocity approximation (`n₁ = n_lin = 31` linear modes in the labelling
of Part I, Appendix C.2.1), these are the `33` modes whose solutions Appendix C.2.1 evolves. For
the nonlinear mode `k` the certificates fix the jets `(ω_xy, η_xy, ξ_xx)` of its solution at the
origin at time zero to the sum of the coordinate vectors `e_j` with `nonlinearGroup j = k`
(`FiniteRankData.SeparatedSolution.jetKernel_zero_nonlinear`).

Each approximate solution has two parts with their stream functions: the numerical part `raw m`,
the first correction (3.13) of the stored computed part `computedRaw m`, used up to the stopping
time `T_m` and set to zero afterwards, and the analytic correction `tail m = a_m(t) ∘ χ_·2` (3.34)
with the stored amplitudes `amplitude m`, which is defined for all times (Part II Sections
3.3-3.5). Both are defined from the stored data, as Part II constructs them, and the amplitudes
are asked to be those of Duhamel's formula (3.33) (`SpaceTimeSpec.amplitude_eq`). The stopping
creates the jump `FiniteRankData.jump m = F̂_m(T_m) - F̂_m(T_m⁻)` of the whole solution,
including any jump of the correction, which enters the residual operator (Part I (4.20), Part II
(3.35)-(3.36)). The residuals of the modes are computed with numerical stream functions
`numericalStream m`, the correction (3.14) of the stored computed ones `computedNumericalStream m`
up to the stopping time plus the stream of the analytic correction (3.34), whose Poisson errors
`ε̂_m = ω̂_m + Δφ̂^N_m` Part I (5.85) carries (`FiniteRankData.modeError`). -/
structure FiniteRankData where
  /-- The velocity approximation, Part I Section 4.3 and Appendix C.2. -/
  approx : VelocityApproximation
  /-- The stored numbers of the velocity approximation, Part I Section 4.3 and Appendix C.2: the
  points and heights of the cutoffs, the widths of the singular regions and the radii of the far
  field, whose modes `VelocityModeParameters.mode` and kernels `VelocityModeParameters.kernel`
  the field `FiniteRankData.Spec.modes` asks to be those of `approx`. -/
  velocityModes : VelocityModeParameters
  /-- The computed numerical part of the approximate solution of each mode, before the first
  correction (3.13) of Part II, used on `[0, T_m)`, and at `T_m` for the jump of the amplitudes
  (`FiniteRankData.duhamelAmplitude`). -/
  computedRaw : Option (Fin approx.rank) ⊕ Fin 2 → ℝ → PerturbationState
  /-- The stream functions of the vorticity components of the computed numerical parts. -/
  computedRawStream : Option (Fin approx.rank) ⊕ Fin 2 → ℝ → ℝ^2 → ℝ
  /-- The amplitudes `a(t)` of the second correction `a ∘ χ_·2` of each mode, Part II (3.17) and
  (3.34); `SpaceTimeSpec.amplitude_eq` asks them to be given by Duhamel's formula (3.33)
  (`FiniteRankData.duhamelAmplitude`) at every `t ≥ 0`. -/
  amplitude : Option (Fin approx.rank) ⊕ Fin 2 → ℝ → Fin 3 → ℝ
  /-- The stopping times `T_m` of the numerical parts, Part II Section 3.5. -/
  stoppingTime : Option (Fin approx.rank) ⊕ Fin 2 → ℝ
  /-- The computed numerical stream functions `φ^N_{m,1}(t)` of the computed numerical parts,
  before the correction (3.14) of Part II, used on `[0, T_m)`; the stream functions with which the
  residuals are computed are `FiniteRankData.numericalStream`. -/
  computedNumericalStream : Option (Fin approx.rank) ⊕ Fin 2 → ℝ → ℝ^2 → ℝ

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The modes of the decomposition. -/
abbrev Mode : Type :=
  Option (Fin D.approx.rank) ⊕ Fin 2

/-- The numerical part of the approximate solution of a mode, the first correction (3.13) of the
computed part. The definition is irreducible: the proofs use only its defining equation. -/
@[irreducible] def raw (m : D.Mode) (t : ℝ) : PerturbationState :=
  (D.computedRaw m t).firstCorrection

/-- The stream function of the vorticity component of the numerical part: the stream of the
computed part plus `ω_x(0)` times the corrector `(x y²/2) κ_* κ_*`, since
`χ₁₁ = Δ((x y²/2) κ_* κ_*)`: the correction (3.14) of Part II for the exact stream of the computed
vorticity, whose `∂ₓΔ` at `0` is `-ω_x(0)`. The numerical stream, which Part II corrects in the
same way, is `numericalStream`. -/
@[irreducible] def rawStream (m : D.Mode) (t : ℝ) (x : ℝ^2) : ℝ :=
  D.computedRawStream m t x + xDerivAtOrigin (D.computedRaw m t).omega * streamCorrector x

/-- The analytic correction `a(t) ∘ χ_·2` of a mode, defined for all times, Part II (3.34). The
definition is irreducible: the proofs use only its defining equation. -/
@[irreducible] def tail (m : D.Mode) (t : ℝ) : PerturbationState :=
  secondCorrection (D.amplitude m t)

/-- The stream function of the vorticity component of the correction, `a₁(t) φ₂` with the first
amplitude `a₁ = a 0` and `φ₂ = -(x y³/6) κ_* κ_*`, Part II (3.34). -/
@[irreducible] def tailStream (m : D.Mode) (t : ℝ) (x : ℝ^2) : ℝ :=
  -(D.amplitude m t 0 * modeErrorCorrector x)

/-- The numerical stream function `φ̂^N_m(t)` of a mode, with which its residual is computed, Part I
(5.85): before the stopping time the computed numerical stream `φ^N_{m,1}` with the correction
(3.14) of Part II, `φ^N_{m,1} + ∂ₓΔφ^N_{m,1}(0) φ₁` with `φ₁ = -(x y²/2) κ_* κ_*`, which Part II
chooses so that `∂ₓΔ` of the corrected stream is zero at the origin (3.15), and zero afterwards,
plus the stream `a₁(t) φ₂` of the correction, Part II (3.34). As for `solution`, the numerical
part is zero from `t = T_m` on, where Part II drops it for `t > T_m`. The definition is
irreducible: the proofs use only its defining equation. -/
@[irreducible] def numericalStream (m : D.Mode) (t : ℝ) (x : ℝ^2) : ℝ :=
  (if t < D.stoppingTime m then
    D.computedNumericalStream m t x -
      xDerivAtOrigin (laplacian (D.computedNumericalStream m t)) * streamCorrector x
  else 0) + D.tailStream m t x

/-- The approximate space-time solution `F̂_m(t)` of a mode: the numerical part before the stopping
time plus the correction. Part II, Section 3.5 extends the numerical part by zero for `t > T_m`;
here it is zero from `t = T_m` on, which differs at the single time `T_m`. -/
def solution (m : D.Mode) (t : ℝ) : PerturbationState :=
  (if t < D.stoppingTime m then D.raw m t else 0) + D.tail m t

/-- The forcing `F_m(t)` of the equations `ȧ = M a - F` of the amplitudes, Part II (3.21)-(3.22):
before the stopping time the jets at the origin of the residual of the numerical part `Ŵ^{(1)}`,
`F = d/dt D²Ŵ^{(1)}(t, 0) - M D²Ŵ^{(1)}(t, 0) - c_ω(Ŵ^{(1)}(t)) (ω̄_xy(0), θ̄_xxy(0), θ̄_xxy(0))`,
with `M = FrozenProfile.jetMatrix` and `c_ω` the strain of the stream of the numerical part; after
the stopping time the numerical part is zero and so is `F` (Part II, Section 3.5, where the
extended forcing has the atom `-F_end(T) δ_T` at the stopping time, so that `a` jumps by
`F_end(T)` there). -/
def amplitudeForcing (P : FrozenProfile) (m : D.Mode) (t : ℝ) : Fin 3 → ℝ :=
  if t < D.stoppingTime m then
    deriv (fun s ↦ (D.raw m s).originJet) t - P.jetMatrix (D.raw m t).originJet -
      streamStrain (D.rawStream m t) • P.strainJet
  else 0

/-- The linear functional of a linear mode: `c_ω(ω)` for the strain mode and `aᵢ(ω)` for the
velocity approximation. -/
def linearFunctional : Option (Fin D.approx.rank) → (ℝ^2 → ℝ) → ℝ
  | none => strainAtOrigin
  | some i => D.approx.functional i

/-- The range of a mode: `f̄_{c_ω}`, `F̄ᵢ`, or for the nonlinear mode `k` the sum of the
directions `F̄_{χ,j}` of the mode (`nonlinearModeRange`). -/
def range (P : FrozenProfile) : D.Mode → PerturbationState
  | .inl none => P.strainRange
  | .inl (some i) => P.modeRange D.approx i
  | .inr k => nonlinearModeRange k

/-- The amplitudes of the second correction of a mode by Duhamel's formula, Part II (3.33):
`a(t) = e^{tM} (a(0) - ∫₀ᵗ e^{-sM} F(s) ds + 1_{t ≥ T} e^{-TM} F_end(T))` with the flow `e^{tM}`
of the jet equations (`FrozenProfile.jetFlow`), the initial amplitudes
`a(0) = D²F̄_m(0) - D²F̂_m^{(1)}(0)` of Part II, Section 3.5, the forcing `F = amplitudeForcing`,
which is zero after the stopping time `T`, and the jump `F_end(T) = D²Ŵ^{(1)}(T, 0)` of `a` at `T`,
from the atom `-F_end(T) δ_T` of the extended forcing `F 1_{t ≤ T} - F_end(T) δ_T` of Part II,
Section 3.5; here `F_end(T)` is the jet of the stored numerical part at `T`. Part II writes the
formula for the system diagonalized by (3.32); with `e^{tM}` it is the same function. -/
def duhamelAmplitude (P : FrozenProfile) (m : D.Mode) (t : ℝ) : Fin 3 → ℝ :=
  P.jetFlow t ((D.range P m).originJet - (D.computedRaw m 0).firstCorrection.originJet -
    (∫ s in (0 : ℝ)..t, P.jetFlow (-s) (D.amplitudeForcing P m s)) +
    if D.stoppingTime m ≤ t then
      P.jetFlow (-D.stoppingTime m) (D.raw m (D.stoppingTime m)).originJet
    else 0)

/-- The coefficient of a mode in `Ŵ₂`, Part I (4.19): the linear functionals act on the vorticity
of `W₁` and the nonlinear ones on the full perturbation `W`, `a_{nl,1}` for the first nonlinear
mode and `a_{nl,2}` for the combined one. -/
def coefficient (P : FrozenProfile) (W₁ W : PerturbationState) : D.Mode → ℝ
  | .inl m => D.linearFunctional m W₁.omega
  | .inr k => P.nonlinearFunctional W k.castSucc

end FiniteRankData

/-- The Duhamel term `∫₀ᵗ a(s) F(t - s) ds`, componentwise and pointwise. -/
def duhamel (a : ℝ → ℝ) (F : ℝ → PerturbationState) (t : ℝ) : PerturbationState where
  omega x := ∫ s in (0 : ℝ)..t, a s * (F (t - s)).omega x
  eta x := ∫ s in (0 : ℝ)..t, a s * (F (t - s)).eta x
  xi x := ∫ s in (0 : ℝ)..t, a s * (F (t - s)).xi x

/-- The Duhamel term vanishes at time zero. Proof: an integral over `[0, 0]` is zero. -/
theorem duhamel_zero (a : ℝ → ℝ) (F : ℝ → PerturbationState) : duhamel a F 0 = 0 := by
  ext x <;> simp [duhamel]

/-- The Duhamel sum `∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` of the approximate solutions of the modes with
the coefficient functions `b`: the finite-rank part of Part I (4.19) for 2D Boussinesq and of
(6.89) for 3D Euler, whose coefficients are different functionals of the same modes. -/
def FiniteRankData.duhamelSum (D : FiniteRankData) (b : D.Mode → ℝ → ℝ) (t : ℝ) :
    PerturbationState :=
  ∑ m, duhamel (b m) (D.solution m) t

/-- The Duhamel sum vanishes at time zero. Proof: `duhamel_zero` for each mode. -/
theorem FiniteRankData.duhamelSum_zero (D : FiniteRankData) (b : D.Mode → ℝ → ℝ) :
    D.duhamelSum b 0 = 0 := by
  simp [FiniteRankData.duhamelSum, duhamel_zero]

/-- The finite-rank part `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(W₁(s), W(s)) F̂_m(t - s) ds` of Part I (4.19): the
Duhamel sum with the coefficients `a_m(W₁(s), W(s))` of `FiniteRankData.coefficient`. -/
def finiteRankPart (P : FrozenProfile) (D : FiniteRankData)
    (W₁ W : ℝ → PerturbationState) (t : ℝ) : PerturbationState :=
  D.duhamelSum (fun m s ↦ D.coefficient P (W₁ s) (W s) m) t

/-- `W₁` is the energy component of the decomposition `W = W₁ + Ŵ₂` of Part I (4.21): for all
`t ≥ 0`, `W(t) = W₁(t) + Ŵ₂(t)` with `Ŵ₂` of (4.19), and the coefficients of the modes are
continuous in time. The second condition is a linear Volterra equation for `W₁` given `W`. It is
an equation of states, so of fields on the whole plane: the functionals `ℓ_l` of a velocity
approximation are linear maps of the whole vorticity field, and with an equation on the closed
upper half-plane only they would not be determined by `W`. On the closed upper half-plane it is
(4.21). The Duhamel integrals are Bochner integrals; the analysis must show that their integrands
are integrable before using their linearity. -/
structure IsFiniteRankSplit (P : FrozenProfile) (D : FiniteRankData)
    (W W₁ : ℝ → PerturbationState) : Prop where
  /-- The coefficients of the modes are continuous on `[0, ∞)`. -/
  continuousOn_coefficient : ∀ m : D.Mode,
    ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Set.Ici 0)
  /-- The decomposition `W = W₁ + Ŵ₂` of the states. -/
  eq_add : ∀ t, 0 ≤ t → W t = W₁ t + finiteRankPart P D W₁ W t

end Boussinesq.BoundaryBlowup
