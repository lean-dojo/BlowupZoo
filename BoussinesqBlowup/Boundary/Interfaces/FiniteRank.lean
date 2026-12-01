/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import BoussinesqBlowup.Boundary.Interfaces.Profile
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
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
linear functionals of the vorticity, each multiplied by a fixed function, its range. Three more
modes carry the quadratic jets of the nonlinear terms at the origin. For each mode an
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
* `FiniteRankData` carries a velocity approximation and approximate space-time solutions `F̂_m`
  of `∂_t G = 𝓛 G` from the ranges, one for each linear and each nonlinear mode, each a numerical
  part stopped at `T_m` plus an analytic correction, with the stream functions of their vorticity
  components;
* `FiniteRankData.duhamelSum D b t` is the Duhamel sum `∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` of the modes
  with any coefficient functions `b`;
* `finiteRankPart P D W₁ W t` is `Ŵ₂(t)` of Part I (4.19) and `IsFiniteRankSplit P D W W₁` says
  that `W = W₁ + Ŵ₂` for all `t ≥ 0`, a linear Volterra equation for `W₁` given `W`;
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
* `FiniteRankData`, with `FiniteRankData.Mode`, `FiniteRankData.solution`,
  `FiniteRankData.linearFunctional`, `FiniteRankData.range`, `FiniteRankData.coefficient`: the
  data of the decomposition and the solution, functional, range and coefficient of a mode
  (definitions).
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

`Interfaces/Statements.lean` states Theorem 4 with `IsFiniteRankSplit`. `Interfaces/Bundle.lean`
has `VelocityApproximation.IsRegular` as the field `FiniteRankData.Spec.approximation`, and
`Interfaces/Certificates.lean`, `Interfaces/LocalEvolution.lean` and
`Interfaces/SeparatedModes.lean` state the hypotheses on the solutions of the modes. The folder
`FiniteRank/` proves the split (`exists_finiteRank_split`, `FiniteRank/Split.lean`) and the
evolution of `W₁` and `Ŵ₂`. About 150 modules use `FiniteRankData`.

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
the fields of the mode, `F̄ᵢ = (-U·∇ω̄, -U_x·∇θ̄ - U·∇θ̄_x, -U_y·∇θ̄ - U·∇θ̄_y)`. -/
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
  /-- Every component of the range `F̄ᵢ` of every mode vanishes to third order at the origin:
  `F̄ᵢ(x) = O(|x|³)`. Part I (4.55b), from (4.55a) and the form (4.40)-(4.41) of the
  approximation. -/
  range_vanishes : ∀ i j, VanishesToOrder 3 ((P.modeRange A i).component j)
  /-- Every field of every mode is `C²` on the closed upper half-plane. In Part I, Section 4.4.2 the
  mode fields are smooth: polynomials times smooth cutoffs. -/
  mode_contDiffOn : ∀ i f, ContDiffOn ℝ 2 (A.mode i f) {x | 0 ≤ x 1}

/-- The cutoff `χ_NF = κ(x₁; 2, 10) κ(x₂; 2, 10)` of the nonlinear modes, Part I (C.9b). -/
def nonlinearCutoff (x : ℝ^2) : ℝ :=
  nearCutoff (nonlinearCutoffScale 0) (nonlinearCutoffScale 1) (x 0) *
    nearCutoff (nonlinearCutoffScale 0) (nonlinearCutoffScale 1) (x 1)

/-- The range `F̄_{χ,k} = f_{χ,k} e_k` of the `k`-th nonlinear mode, Part I (4.11) and (4.18):
`f_{χ,1} = Δ((x y³/6) χ_NF)`, `f_{χ,2} = x y χ_NF` and `f_{χ,3} = (x²/2) χ_NF`. -/
def nonlinearRange : Fin 3 → PerturbationState :=
  ![⟨laplacian (fun x ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x), 0, 0⟩,
    ⟨0, fun x ↦ x 0 * x 1 * nonlinearCutoff x, 0⟩,
    ⟨0, 0, fun x ↦ x 0 ^ 2 / 2 * nonlinearCutoff x⟩]

/-- The data of the finite-rank decomposition: a velocity approximation and, for every mode, an
approximate solution of `∂_t G = 𝓛 G` from the range of the mode, Part II Section 3. The modes are
the strain mode `none`, the functionals `some i` of the velocity approximation, and the three
nonlinear modes `a_{nl,k}(W) F̄_{χ,k}`, `k = 1, 2, 3`, of Part I (4.19) and (5.75)
(`n_{Ŵ₂} = n₁ + 3`): with the `30` functionals of the authors' velocity approximation
(`n₁ = n_lin = 31` linear modes in the labelling of Part I, Appendix C.2.1), these are `34` modes.
Appendix C.2.1 evolves `33` solutions: for the Boussinesq perturbation
`η_xy(0) = ξ_xx(0) = θ_xxy(0)` and `∂_xy F̄₂(0) = ∂_xx F̄₃(0)`, so `a_{nl,2}(W) = a_{nl,3}(W)`, and
one solution from `(0, f_{χ,2}, f_{χ,3})` serves both modes. The decomposition here keeps the two
modes with their own solutions and certificates, from `(0, f_{χ,2}, 0)` and `(0, 0, f_{χ,3})`, and
does not use the equality of the coefficients to merge their evolutions: for the nonlinear mode `k`
the certificates fix the jets `(ω_xy, η_xy, ξ_xx)` of its solution at the origin at time zero to the
coordinate vector `e_k` (`FiniteRankData.SeparatedSolution.jetKernel_zero_nonlinear`).

Each approximate solution has two parts with their stream functions: the numerical part `raw m`,
computed up to the stopping time `T_m` and set to zero afterwards, and the analytic correction
`tail m`, which is defined for all times (Part II Sections 3.3-3.5). The stopping creates the jump
`FiniteRankData.jump m = F̂_m(T_m) - F̂_m(T_m⁻)` of the whole solution, including any jump of the
correction, which enters the residual operator (Part I (4.20), Part II (3.35)-(3.36)). -/
structure FiniteRankData where
  /-- The velocity approximation, Part I Section 4.3 and Appendix C.2. -/
  approx : VelocityApproximation
  /-- The numerical part of the approximate solution of each mode, used on `[0, T_m)`. -/
  raw : Option (Fin approx.rank) ⊕ Fin 3 → ℝ → PerturbationState
  /-- The stream functions of the vorticity components of the numerical parts. -/
  rawStream : Option (Fin approx.rank) ⊕ Fin 3 → ℝ → ℝ^2 → ℝ
  /-- The analytic correction of each mode, defined for all times. -/
  tail : Option (Fin approx.rank) ⊕ Fin 3 → ℝ → PerturbationState
  /-- The stream functions of the vorticity components of the corrections. -/
  tailStream : Option (Fin approx.rank) ⊕ Fin 3 → ℝ → ℝ^2 → ℝ
  /-- The stopping times `T_m` of the numerical parts, Part II Section 3.5. -/
  stoppingTime : Option (Fin approx.rank) ⊕ Fin 3 → ℝ

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The modes of the decomposition. -/
abbrev Mode : Type :=
  Option (Fin D.approx.rank) ⊕ Fin 3

/-- The approximate space-time solution `F̂_m(t)` of a mode: the numerical part before the stopping
time plus the correction. -/
def solution (m : D.Mode) (t : ℝ) : PerturbationState :=
  (if t < D.stoppingTime m then D.raw m t else 0) + D.tail m t

/-- The linear functional of a linear mode: `c_ω(ω)` for the strain mode and `aᵢ(ω)` for the
velocity approximation. -/
def linearFunctional : Option (Fin D.approx.rank) → (ℝ^2 → ℝ) → ℝ
  | none => strainAtOrigin
  | some i => D.approx.functional i

/-- The range of a mode: `f̄_{c_ω}`, `F̄ᵢ` or `F̄_{χ,k}`. -/
def range (P : FrozenProfile) : D.Mode → PerturbationState
  | .inl none => P.strainRange
  | .inl (some i) => P.modeRange D.approx i
  | .inr k => nonlinearRange k

/-- The coefficient of a mode in `Ŵ₂`, Part I (4.19): the linear functionals act on the vorticity
of `W₁` and the nonlinear ones on the full perturbation `W`. -/
def coefficient (P : FrozenProfile) (W₁ W : PerturbationState) : D.Mode → ℝ
  | .inl m => D.linearFunctional m W₁.omega
  | .inr k => P.nonlinearFunctional W k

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
continuous in time. The second condition is a linear Volterra equation for `W₁` given `W`. The
Duhamel integrals are Bochner integrals; the analysis must show that their integrands are
integrable before using their linearity. -/
structure IsFiniteRankSplit (P : FrozenProfile) (D : FiniteRankData)
    (W W₁ : ℝ → PerturbationState) : Prop where
  /-- The coefficients of the modes are continuous on `[0, ∞)`. -/
  continuousOn_coefficient : ∀ m : D.Mode,
    ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Set.Ici 0)
  /-- The decomposition `W = W₁ + Ŵ₂` on the closed upper half-plane. -/
  eq_add : ∀ t, 0 ≤ t → ∀ (j : Fin 3) (x : ℝ^2), 0 ≤ x 1 →
    (W t).component j x = (W₁ t).component j x + (finiteRankPart P D W₁ W t).component j x

end Boussinesq.BoundaryBlowup
