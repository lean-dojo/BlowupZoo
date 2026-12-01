/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement

/-!
# Auxiliary statements for a model profile with a weak second derivative

Three facts link the coercive theorem for a model with a weak second derivative to the one for a
`C²` model, and they are stated here as propositions. The first,
`Breakdown.CoerciveWeak.WeakSecondDerivSymmetricHolds`, says that the weak second derivative
`HW σ y` of a model is a symmetric bilinear map for almost every `y`. The others concern
`vortGradMap` on the second derivative of a `C²` profile, and weights that stay admissible for the
zero flow when the speed bounds become `(1/2 + |frame|) ‖y‖`
(`Breakdown.CoerciveWeak.ZeroFlowAdmissibleHolds`).
`NavierStokes.Unforced.Cert.ExtendedCoerciveSecondDerivSymm`,
`NavierStokes.Unforced.Cert.ExtendedCoerciveVortGradMap` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveZeroFlow` prove them.

## Motivation

The coercive theorem for an extended certificate repeats the argument of the first form of a
certificate for a model profile whose second derivative exists only in the weak sense. Three
facts link the two settings. This module states them as propositions, each to be proved in a
module of its own. It serves the coercive estimate of a certificate (question `unforced`); the
chains coercive, cell and fractional reach it.

## The idea

The module is a statement module. The first proposition says that a weak second derivative is
symmetric almost everywhere; the energy identity needs it. The second says that the linear map
`vortGradMap`, applied to the second derivative of a twice continuously differentiable
profile, is the derivative of its vorticity; with it the hypotheses on weak data reduce to the
earlier ones when the profile has two derivatives. The third concerns the multiplier field,
which depends on the weights but not on the flow. If weights are admissible for some flow, then
they are admissible for the zero flow once the speed bound of each piece is replaced by
`(1/2 + |a|) |y|`, the bound of the drift `y/2 - a y^⊥` in the frame of rate `a`. So the
existence theorem for the multiplier field of the first form applies.

## Main results

The module has only definitions.

* **definition** `Breakdown.CoerciveWeak.WeakSecondDerivSymmetricHolds`: for every model `W`
  with weak second derivative `HW` (`IsWeakSecondDerivState W HW D`) and every time `σ`, for
  almost every `y` the bilinear map `HW σ y` is symmetric.
* **definition** `Breakdown.CoerciveWeak.VortGradMapSecondDerivFieldHolds`: for every `W` that
  is twice continuously differentiable in `(σ, y)`, `vortGradMap (∇²W(σ, y))` is the derivative
  at `y` of `curl W(σ, ·)`.
* **definition** `Breakdown.CoerciveWeak.zeroFlowWeights`: the piece weights `m` with the speed
  bound of each vorticity piece and each velocity piece replaced by `(1/2 + |frame|) |y|`.
* **definition** `Breakdown.CoerciveWeak.ZeroFlowAdmissibleHolds`: if `m` is admissible in the
  sense of `IsAdmissibleWeak` for some `W` and `HW`, then `zeroFlowWeights m` is admissible in
  the sense of `PieceWeights.IsAdmissible` for the flow that vanishes identically, with the
  same constants.

## Relations

The module uses `Breakdown.CoerciveWeak.IsWeakSecondDerivState` and
`Breakdown.CoerciveWeak.IsAdmissibleWeak` of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`.
The three propositions are proved by `Breakdown.CoerciveWeak.weakSecondDerivSymmetricHolds_proof`
(`NavierStokes.Unforced.Cert.ExtendedCoerciveSecondDerivSymm`),
`Breakdown.CoerciveWeak.vortGradMapSecondDerivFieldHolds_proof`
(`NavierStokes.Unforced.Cert.ExtendedCoerciveVortGradMap`) and
`Breakdown.CoerciveWeak.zeroFlowAdmissibleHolds_proof`
(`NavierStokes.Unforced.Cert.ExtendedCoerciveZeroFlow`). They are consumed by
`NavierStokes.Unforced.Cert.ExtendedCoerciveAssembly`
(`Breakdown.CoerciveWeak.pieceFieldExistsWeak_of_zeroFlow`) and by
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity`.

## What stays open

The module states propositions and proves none of them. A name that ends in `Holds` is a
statement; the proofs are in the modules named above.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

open PieceWeights

/-- The proposition that the weak second derivative of a model is symmetric almost everywhere. That
is, for every `W` with `IsWeakSecondDerivState W HW D` and every time `σ`, the bilinear map `HW σ y`
is symmetric for almost every `y`. -/
def WeakSecondDerivSymmetricHolds : Prop :=
  ∀ {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ},
    IsWeakSecondDerivState W HW D → ∀ σ : ℝ, ∀ᵐ y, ∀ a b : Space, HW σ y a b = HW σ y b a

def VortGradMapSecondDerivFieldHolds : Prop :=
  ∀ (W : ℝ → Space → Space), ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2) → ∀ (σ : ℝ) (y : Space),
    vortGradMap (secondDerivField W σ y) = fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) y

/-- The piece weights `m` with the speed bound of each vorticity piece and each velocity piece
replaced by `(1/2 + |frame|) |y|`. -/
def zeroFlowWeights {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) : PieceWeights C nE nM :=
  { m with
    epsP := fun β => { m.epsP β with speed := fun y => (1 / 2 + |(m.epsP β).frame|) * ‖y‖ }
    muP := fun β => { m.muP β with speed := fun y => (1 / 2 + |(m.muP β).frame|) * ‖y‖ } }

/-- The proposition that weights admissible for some flow stay admissible for the zero flow once
their speed bounds are replaced. That is, `IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio`
implies `PieceWeights.IsAdmissible` for `zeroFlowWeights m`, with the flow `fun _ _ => 0` and the
same `P`, `h`, `w` and constants. -/
def ZeroFlowAdmissibleHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    (zeroFlowWeights m).IsAdmissible P h w (fun _ _ => 0) w₀ epsSup epsGradSup ratio

end CoerciveWeak

end Breakdown
