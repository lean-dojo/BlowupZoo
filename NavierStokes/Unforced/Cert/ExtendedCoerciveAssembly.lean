/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveNodes

/-!
# Assembly of the coercive theorem for a model with a weak second derivative

For a model profile with only a weak second derivative, we compose the steps of the coercive theorem
into the coercive clause of an extended certificate.
`Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceDataHolds` gives `ExtendedCoerciveClause d`
from `PieceMultiplierDensityWeakHolds`, weights with `IsAdmissibleWeak`,
`RowRestClause d m hs HW c t` and bounds on the constants.
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_of_nodes` gets the first hypothesis from
sixteen propositions of the proof, some of them implications.
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` supplies their proofs.

## Motivation

The coercive clause of an extended certificate is about a model profile whose second
derivative is only a weak field. This module composes the propositions of that case into the
density inequality for the multiplier field, and derives the coercive clause from data given
by pieces. It serves the coercive estimate of an extended certificate (question `unforced`),
in the chains coercive and cell.

## The idea

For a smooth perturbation the pairing with the multiplier field splits into the energy
identity, the terms weighted on the curls and the terms weighted on the velocities; their
estimates give a lower bound of the multiplier gap. Every perturbation is a limit of smooth
ones, and the bound passes to the limit. The absorption step turns it into the density
inequality. The multiplier field itself does not depend on the model, so its existence is
taken from the smooth case applied to the zero flow, with the speed bounds of the pieces
adjusted. Finally the density inequality, together with an inequality between integrated
densities (`RowRestClause`), gives the multiplier inequality with the row seminorm and hence
the coercive clause.

## Main results

* **all** `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceDataHolds`: given
  `PieceMultiplierDensityWeakHolds`. Let `d` be extended certificate data with nonnegative
  radii, bounded weight and measurable, periodic forcing fields of total norm at most
  `actuatorBound`. If the model has a weak second derivative `HW q` for every parameter, the
  weights `m q` satisfy `IsAdmissibleWeak` with common constants `c`, `cμ`, the clause
  `RowRestClause d m hs HW c t` holds, and the constant
  `√((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)/√c` is at most `d.coerciveL2` and
  `√(t/c) ≤ d.coercivePin`, then `ExtendedCoerciveClause d` holds.
* **all** `Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_of_nodes`: the proposition
  `PieceMultiplierDensityWeakHolds` from sixteen hypotheses: the propositions on modes and on
  the solenoidal part, the energy identity, the base density, the pairing split, the two
  estimates, the existence of the field, the smooth approximation, the passage to the limit
  and the absorption step, some of them as implications.
* **all** `Breakdown.CoerciveWeak.pieceFieldExistsWeak_of_zeroFlow`: from
  `PieceFieldExistsHolds` and `ZeroFlowAdmissibleHolds`, the multiplier field exists for
  weights that are admissible with a weak second derivative.

The module has eight further theorems that derive the propositions of the smooth case from
those of the weak case. No headline theorem uses them.

## Relations

The module uses `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak_of_nodes`,
`Breakdown.CoerciveWeak.rowMultiplierInequality_of_pieceDensity` and
`Breakdown.CoerciveWeak.extendedCoerciveClause_of_rowMultiplierInequality` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`, and the propositions of
`NavierStokes.Unforced.Cert.ExtendedCoerciveNodes`.
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` supplies the proofs and obtains
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` and
`Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData_proved`.

## What stays open

The coercive clause is derived from admissible weights and from `RowRestClause`, an
inequality between integrated densities that still quantifies over all perturbations. The
module does not prove that clause; in the library only the cell layer proves it, from a cell
system.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

open PieceWeights

/-- If `PieceFieldExistsHolds` and `ZeroFlowAdmissibleHolds` hold, the multiplier field exists for
weights that are admissible with a weak second derivative. This is the proposition
`PieceFieldExistsWeakHolds`. -/
theorem pieceFieldExistsWeak_of_zeroFlow (hF : Coercive.PieceFieldExistsHolds)
    (hZ : ZeroFlowAdmissibleHolds) : PieceFieldExistsWeakHolds := by
  intro C nE nM m P h w Γ W HW D w₀ epsSup epsGradSup ratio hm hwb v G H g hv
  exact hF (zeroFlowWeights m) P h w Γ (fun _ _ => 0) (hZ m P h w W HW hm) hwb v G H g hv

/-- Sixteen propositions of the coercive estimate imply `PieceMultiplierDensityWeakHolds`, the
density inequality for the multiplier field. They include the propositions on modes and on the
solenoidal part, the energy identity, the base density, the pairing split, the two estimates, the
existence of the field, the smooth approximation, the passage to the limit and the absorption step.
Two of the hypotheses, `hSmooth` and `hPass`, are implications between such propositions. -/
theorem pieceMultiplierDensityWeakHolds_of_nodes
    (p1 : Coercive.ModeSquareSumHolds) (d1 : Coercive.ModeDerivativeHolds)
    (r1 : Coercive.ModeRotationHolds) (l1 : Coercive.SolenoidalModeHolds)
    (hSP : Coercive.SmoothPerturbationIsPerturbationHolds)
    (hI1 : EnergyIdentitySmoothWeakHolds) (hBase : Coercive.BaseDensitySmoothHolds)
    (hSplit : PiecePairingSplitSmoothWeakHolds) (hEps : PieceEpsEstimateSmoothWeakHolds)
    (hMu : PieceMuEstimateSmoothWeakHolds)
    (hSmooth : PiecePairingSplitSmoothWeakHolds → EnergyIdentitySmoothWeakHolds →
      Coercive.BaseDensitySmoothHolds → PieceEpsEstimateSmoothWeakHolds →
      PieceMuEstimateSmoothWeakHolds → Coercive.SolenoidalModeHolds → PieceDensitySmoothWeakHolds)
    (hFieldSmooth : Coercive.PieceFieldExistsHolds) (hZero : ZeroFlowAdmissibleHolds)
    (hApprox : Coercive.SmoothApproximationHolds)
    (hPass : PieceDensitySmoothWeakHolds → Coercive.ModeSquareSumHolds → Coercive.ModeDerivativeHolds →
      Coercive.ModeRotationHolds → PieceFieldExistsWeakHolds → Coercive.SolenoidalModeHolds →
      Coercive.SmoothPerturbationIsPerturbationHolds → PieceDensityPassageWeakHolds)
    (hAbsorb : PieceAbsorbStepWeakHolds) : PieceMultiplierDensityWeakHolds :=
  pieceMultiplierDensityWeak_of_nodes (pieceFieldExistsWeak_of_zeroFlow hFieldSmooth hZero) hApprox
    (hPass (hSmooth hSplit hI1 hBase hEps hMu l1) p1 d1 r1
      (pieceFieldExistsWeak_of_zeroFlow hFieldSmooth hZero) l1 hSP) hAbsorb

section Extended

variable {k : ℕ}

/-- If `PieceMultiplierDensityWeakHolds` holds, admissible weights with
`RowRestClause d m hs HW c t` and two bounds on constants give `ExtendedCoerciveClause d`. Here `d`
is extended certificate data with nonnegative radii, bounded weight and measurable, periodic forcing
fields of total norm at most `actuatorBound`, the model has a weak second derivative `HW q` for
every parameter `q`, and the weights `m q` satisfy `IsAdmissibleWeak` with common constants `c`,
`cμ`. The bounds are `√((1 + epsSup + epsGradSup/√d.weight)²/c + ratio/cμ)/√c ≤ d.coerciveL2` and
`√(t/c) ≤ d.coercivePin`, with `t ≥ 0`. -/
theorem extendedCoerciveClause_of_pieceDataHolds (hD : PieceMultiplierDensityWeakHolds)
    {d : ExtendedCertificateData k}
    (hrad : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j)
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hnorm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (d.actuatorBound ^ 2))
    (HW : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : (Fin k → ℝ) → ℝ)
    (hmodel : ∀ q ∈ d.params, IsWeakSecondDerivState (d.model q) (HW q) (D q))
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t epsSup epsGradSup ratio : ℝ}
    (hc : ∀ q ∈ d.params, (m q).c = c) (hcμ : ∀ q ∈ d.params, (m q).cμ = cμ) (ht : 0 ≤ t)
    (hm : ∀ q ∈ d.params, IsAdmissibleWeak (m q) (d.period q) (hs q) d.weightFn (d.model q) (HW q)
      d.weight epsSup epsGradSup ratio)
    (hrest : RowRestClause d m hs HW c t)
    (hL2 : Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)
      / Real.sqrt c ≤ d.coerciveL2)
    (hPin : Real.sqrt (t / c) ≤ d.coercivePin) :
    ExtendedCoerciveClause d :=
  extendedCoerciveClause_of_rowMultiplierInequality
    (rowMultiplierInequality_of_pieceDensity hD hrad hwup hactm hactp
      (actuator_finite d hnorm) HW D hmodel m hs hc hcμ ht hm hrest) hL2 hPin

end Extended

end CoerciveWeak

end Breakdown
