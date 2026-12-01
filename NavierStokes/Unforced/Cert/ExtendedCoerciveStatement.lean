/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.ExtendedStatement
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefs

/-!
# The statements of the density inequality for smooth perturbations, weak second derivative

The density inequality for a smooth perturbation, the core of the coercive theorem for a model with
weak second derivative `HW`, is cut into five steps, stated here as propositions.
`Breakdown.CoerciveWeak.PieceEpsEstimateSmoothWeakHolds`, for example, says that the vorticity
pairing of `v` and `L v` on each vorticity piece of admissible weights satisfies
`IsSplitLowerBound`. Nothing is proved here: a name that ends in `Holds` is a statement.
`NavierStokes.Unforced.Cert.ExtendedCoerciveAssembly` composes the five, which are proved in modules
of their own such as `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`.

## Motivation

The coercive theorem for an extended certificate is proved for a model profile `W` with a
weak second derivative `HW`. Its core, the density inequality for a smooth perturbation, is
cut into five steps. This module states the five steps as propositions, so that each can be
proved in a module of its own. It serves the coercive estimate of a certificate (question
`unforced`); the chains coercive, cell and fractional reach it.

## The idea

The module is a statement module. Each proposition is the statement of the same name
without `Weak` in `NavierStokes.Unforced.Cert.CoerciveNodes`, with the second derivative of
the model replaced by `HW`: the hypothesis on the model is `IsWeakSecondDerivState W HW D`,
the weights are admissible in the sense of `IsAdmissibleWeak`, and the stretching form, the
rest term and the block term are the versions with `HW`. Throughout, `v` is a smooth
perturbation and `L v` is the linearized operator applied to `v` (`smoothRight P W v`).

## Main results

The module has only definitions of propositions.

* **definition** `Breakdown.CoerciveWeak.EnergyIdentitySmoothWeakHolds`: the integral over a
  period of `L v · (-Δv)` equals the integral of `|∇ω|² + |ω|²/4` plus the stretching form
  `stretchFormWith W HW v ∇v`, with `ω = curl v`.
* **definition** `Breakdown.CoerciveWeak.PiecePairingSplitSmoothWeakHolds`: for a multiplier
  field `M` of `v` and the solenoidal part `Q` of `L v`, the pairing `⟨L v, M⟩` is the
  integral of `L v · (-Δv)`, plus the vorticity pairings of `v` and `L v` over the vorticity
  pieces, plus the velocity pairings of `v` and `Q` over the velocity pieces.
* **definition** `Breakdown.CoerciveWeak.PieceEpsEstimateSmoothWeakHolds`: for each vorticity
  piece, the vorticity pairing of `v` and `L v` satisfies `IsSplitLowerBound` with
  `pieceEpsPos`, `pieceEpsRestModeWith` and `pieceEpsBlockWith`.
* **definition** `Breakdown.CoerciveWeak.PieceMuEstimateSmoothWeakHolds`: for each velocity
  piece, the velocity pairing of `v` and `Q`, minus `cμ` times the part of the seminorm of
  the piece, satisfies `IsSplitLowerBound` with `pieceMuPos`, `pieceMuRestMode` and
  `pieceMuBlock`.
* **definition** `Breakdown.CoerciveWeak.PieceDensitySmoothWeakHolds`: for periodic square
  integrable actuators `bᵢ`, numbers `κ` and a multiplier field `M` of `v`, the multiplier gap
  of the right side `L v + Σ κᵢ bᵢ` satisfies `IsSplitLowerBound` with `piecePos`,
  `pieceRestWith`, `pieceBlockWith` and `stretchFormWith`.

## Relations

The module uses `Breakdown.CoerciveWeak.IsWeakSecondDerivState`,
`Breakdown.CoerciveWeak.IsAdmissibleWeak` and the terms with `HW` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`, and `Breakdown.Coercive.IsSplitLowerBound`.
The propositions are proved in `NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMu` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensity`, and composed in
`NavierStokes.Unforced.Cert.ExtendedCoerciveAssembly`. Twenty-one modules import this module,
among them `NavierStokes.Unforced.CellReduction.ReductionStatements`.

## What stays open

The module states propositions and proves none of them. A name that ends in `Holds` is a
statement, not a proof.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

open PieceWeights

/-- The proposition that the integral over a period of `L v · (-Δv)` equals that of `|∇ω|² + |ω|²/4`
plus the stretching form `stretchFormWith W HW v ∇v`. Here `P > 0`, `W` is a model with weak second
derivative `HW` (`IsWeakSecondDerivState W HW D`), `v` is a smooth perturbation,
`L v = smoothRight P W v` and `ω = curl v`. -/
def EnergyIdentitySmoothWeakHolds : Prop :=
  ∀ (P : ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) (v : ℝ → Space → Space), 0 < P → IsWeakSecondDerivState W HW D →
    Coercive.IsSmoothPerturbation P v →
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (Coercive.smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)) =
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchFormWith W HW v (gradField v) σ y)

/-- The proposition that `periodPairing (L v) M` splits in three for a multiplier field `M` of a
smooth perturbation `v`, with `L v = smoothRight P W v`. It is the integral over a period of
`L v · (-Δv)`, plus the vorticity pairings `epsPairing` of `v` and `L v` over the vorticity pieces,
plus the velocity pairings `muPairing` of `v` and `Q` over the velocity pieces, with `Q` a
solenoidal part of `L v`. The weights are admissible (`IsAdmissibleWeak`) with a bounded `w`, and
the model satisfies `IsWeakSecondDerivState W HW D`. -/
def PiecePairingSplitSmoothWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, Coercive.IsSmoothPerturbation P v → ∀ M Q, m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      Coercive.IsSolenoidalPartOf (Coercive.smoothRight P W v) Q →
      periodPairing (Coercive.smoothRight P W v) M =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
            inner ℝ (Coercive.smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
          + ∑ β : Fin nE, Coercive.epsPairing (fun ι y => sgn (m.epsP β).modes ι * (m.epsP β).wt y) v
              (Coercive.smoothRight P W v)
          + ∑ β : Fin nM, Coercive.muPairing (fun ι y => sgn (m.muP β).modes ι * (m.muP β).wt y) v Q

/-- The proposition that the vorticity pairing of `v` and `L v` on each vorticity piece has a split
lower bound. That is, `IsSplitLowerBound` holds for `epsPairing` of the piece with `pieceEpsPos`,
`pieceEpsRestModeWith`, `pieceEpsBlockWith` and the zero function. Here the weights are admissible
(`IsAdmissibleWeak`) with a bounded `w`, the model satisfies `IsWeakSecondDerivState W HW D`, `v` is
a smooth perturbation and `L v = smoothRight P W v`. -/
def PieceEpsEstimateSmoothWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, Coercive.IsSmoothPerturbation P v → ∀ β : Fin nE,
      Coercive.IsSplitLowerBound
        (Coercive.epsPairing (fun ι y => sgn (m.epsP β).modes ι * (m.epsP β).wt y) v
          (Coercive.smoothRight P W v))
        (fun σ y ι => Coercive.pieceEpsPos m P (gradField v) β ι σ y)
        (fun σ y ι => pieceEpsRestModeWith m h W HW v (gradField v) (secondDerivField v) β ι σ y)
        (fun σ y => pieceEpsBlockWith m W HW v (gradField v) (secondDerivField v) β σ y) (fun _ _ => 0)

/-- The proposition that the velocity pairing of `v` and `Q` on each velocity piece, minus `cμ`
times the seminorm part of the piece, has a split lower bound. That is, `IsSplitLowerBound` holds
for `muPairing` of the piece minus `m.cμ * (pieceSeminormPart m P β v).toReal`, with `pieceMuPos`,
`pieceMuRestMode`, `pieceMuBlock` and the zero function. Here the weights are admissible
(`IsAdmissibleWeak`) with a bounded `w`, the model satisfies `IsWeakSecondDerivState W HW D`, `v` is
a smooth perturbation and `Q` is a solenoidal part of `smoothRight P W v`. -/
def PieceMuEstimateSmoothWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v, Coercive.IsSmoothPerturbation P v → ∀ Q, Coercive.IsSolenoidalPartOf (Coercive.smoothRight P W v) Q →
      ∀ β : Fin nM,
      Coercive.IsSplitLowerBound
        (Coercive.muPairing (fun ι y => sgn (m.muP β).modes ι * (m.muP β).wt y) v Q
          - m.cμ * (Coercive.pieceSeminormPart m P β v).toReal)
        (fun σ y ι => Coercive.pieceMuPos m P v β ι σ y)
        (fun σ y ι => Coercive.pieceMuRestMode m h W v (gradField v) β ι σ y)
        (fun σ y => Coercive.pieceMuBlock m W v (gradField v) β σ y) (fun _ _ => 0)

/-- The proposition that the multiplier gap of the right side `L v + Σ κᵢ bᵢ` has a split lower
bound, for a multiplier field `M` of a smooth perturbation `v`. That is, `IsSplitLowerBound` holds
for `PieceWeights.multiplierGap` with `piecePos`, `pieceRestWith`, `pieceBlockWith` and
`stretchFormWith`. Here `L v = smoothRight P W v`, the actuators `bᵢ` are measurable, periodic and
square integrable, `κ` is any tuple of numbers, the weights are admissible (`IsAdmissibleWeak`) with
a bounded `w`, and the model satisfies `IsWeakSecondDerivState W HW D`. -/
def PieceDensitySmoothWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ} (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v, Coercive.IsSmoothPerturbation P v → ∀ (κ : Fin k → ℝ) M,
      m.IsMultiplierField v (gradField v) (secondDerivField v) M →
      Coercive.IsSplitLowerBound (m.multiplierGap P w act v (gradField v) (secondDerivField v) κ
          (fun σ y => Coercive.smoothRight P W v σ y + ∑ i, κ i • act i σ y) M)
        (fun σ y ι => Coercive.piecePos m P v (gradField v) ι σ y)
        (fun σ y ι => pieceRestWith m h w W HW v (gradField v) (secondDerivField v) ι σ y)
        (fun σ y => pieceBlockWith m W HW v (gradField v) (secondDerivField v) σ y)
        (stretchFormWith W HW v (gradField v))

end CoerciveWeak

end Breakdown
