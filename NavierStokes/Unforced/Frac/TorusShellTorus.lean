/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusShell
public import NavierStokes.Unforced.Torus.ShellTorus
public import NavierStokes.Unforced.Torus.Transplant
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.CoefCalculus
public import PDE.Analysis.Complex.Definitions

/-!
# On the torus the bilinear term with a transplanted test field factors through shell data

## Motivation

The linearized term on the torus, taken against a test field transplanted into the cell,
must be written as a source operator applied to shell data, as on `ℝ³`. This module proves
the factorization for the fractional equation, the proposition `FracTorusFactor`. It serves
the analogue with fractional dissipation of the comparison step of the torus chain
(question `unforced`).

## The idea

Let `σ² = simScale α μ` and `a = (σ²)^(1/4) toV (transplantField σ² φ)` for a test field `φ`
with support in the ball of radius `b`. Two elements of `V` are equal if their Fourier
coefficients are. The coefficient of the bilinear term is the fractional factor times the
projected coefficient of the advection of `a` and `z`. A lemma of the folder `Torus`
identifies that coefficient with the coefficient of the advected shell data of `z`, moved
into the cell, up to the factor `(σ²)⁻¹`. The coefficient of the source flow has the same
factor and projection. What remains is an identity between powers of `μ`:
`2 μ^(3/(4α)) (-½ (σ²)⁻¹) = -μ^(-1/(4α))`.

## Main results

* **all** `Breakdown.Periodic.fracTorusFactor`: for `α > 1`, if `FracTorusKernelAlgebra α`,
  `FracTorusForceAlgebra α` and `FracSourceOpExists α` hold, then for a test field `φ` with
  support in the ball of radius `b`, `0 < μ ≤ 1`, a shell scale `(simScale α μ, b)`, `τ > 0`
  and `z` in `V`,
  `2 μ^(3/(4α)) fracTorusKernel α (μτ) (a, z) = fracLambdaTorus α φ b μ τ (restrictTorus σ² b z)`
  with `a` as above (`FracTorusFactor α`).
* **general lemma** `Breakdown.Periodic.TorusShellTorus.Internal.scale_identity`: the identity
  between powers of `μ` written above.
* **all** `Breakdown.Periodic.TorusShellTorus.Internal.fracSourceOp_apply`: for `μ > 0` the
  source operator is the map of its definition, when `FracSourceOpExists α` holds.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusShell`. The coefficient lemma
`advCoef_transplant` is in `NavierStokes.Unforced.Torus.ShellTorus`, and the transplant
statements come from `NavierStokes.Unforced.Torus.Transplant`.
`Breakdown.Periodic.fracTorusChainEq` takes the proposition as a hypothesis.

## What stays open

Nothing inside the module. The three hypotheses are propositions that other modules prove.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace TorusShellTorus.Internal

theorem fracSourceOp_apply {α μ τ : ℝ} (hE : FracSourceOpExists α) (hμ : 0 < μ) (A : Freq.L2R) :
    fracSourceOp α μ τ A =
      fracTorusForce α (μ * τ) (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) := by
  unfold fracSourceOp
  rw [dite_eq_left (hE μ τ), (hE μ τ).choose_spec A, fracSourceFun, ite_eq_left hμ]

theorem scale_identity {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    2 * μ ^ (3 / (4 * α)) * (-(1 / 2) * (simScale α μ)⁻¹) = -μ ^ (-(1 / (4 * α))) := by
  unfold simScale
  rw [← Real.rpow_neg hμ.le]
  have h : μ ^ (3 / (4 * α)) * μ ^ (-(1 / α)) = μ ^ (-(1 / (4 * α))) := by
    rw [← Real.rpow_add hμ]
    congr 1
    field_simp
    ring
  calc 2 * μ ^ (3 / (4 * α)) * (-(1 / 2) * μ ^ (-(1 / α)))
      = -(μ ^ (3 / (4 * α)) * μ ^ (-(1 / α))) := by ring
    _ = -μ ^ (-(1 / (4 * α))) := by rw [h]

end TorusShellTorus.Internal

open ShellTorus.Internal TorusShellTorus.Internal

theorem fracTorusFactor (α : ℝ) (hα : 1 < α) (hK : FracTorusKernelAlgebra α)
    (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α) : FracTorusFactor α := by
  intro φ hφ b μ hμ _hμ1 hsh hsupp τ hτ z
  have hα0 : 0 < α := lt_trans one_pos hα
  have hs : 0 < μ * τ := mul_pos hμ hτ
  have hFS : FreqTrSeriesSpec := freqTrSeriesSpec coefDeriv
  apply coeff_injective
  intro k
  rw [fracLambdaTorus, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, coeff_neg_vec, Breakdown.Periodic.Internal.coeff_smul, Breakdown.Periodic.Internal.coeff_smul,
    fracSourceOp_apply hE hμ, hF.1, fracTorusForceCoef, ite_eq_left hs, hK.1, fracTorusKernelCoef, ite_eq_left hs,
    advCoef_transplant transplantSmooth hFS φ hφ b (simScale α μ) hsh hsupp z k,
    Breakdown.Periodic.Internal.divFree_smul, smul_smul, smul_smul, ← neg_smul, smul_smul]
  congr 1
  rw [← scale_identity hα0 hμ]
  ring

end Breakdown.Periodic
