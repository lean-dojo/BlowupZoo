module

public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.Interfaces.LocalEvolution

/-!
# The numerical stopped bracket for the residual edge

## Motivation
Which quantity does the two-point numerical residual test compare at the two sites?

## The idea
Retain each mode's initial and stopping atoms with its timed density. Subtract the action of
one velocity remainder formed from the assembled Poisson error before observing either site.

## Main results
* `FiniteRankData.tabulatedResidual` (all): the corrected sum for one observation history.

## Relations
`Certificates.holderResidualEdge` tests this field. `FiniteRankData.numericalBracket_edge`
identifies its increments with those of the exact local operator.

## What stays open
Identifying the mode brackets does not establish their cellwise prices.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData

variable (D : FiniteRankData) (P : FrozenProfile)

/-- The contribution of one mode to the local residual operator for a time density `G_m`: the
initial mismatch, the Duhamel integral of `G_m`, and the stopping jump with the right-continuous
indicator `1_{T_m ≤ t}` of `residualOperator`. With the local evolution residual of the mode it is
the bracket of the identity above; with the density `R^p_m` (`FrozenProfile.numericalResidual`) it
is the term of Part I (5.89)-(5.90), whose sum is `R_loc` plus the velocity of the Poisson errors
of the modes (`Stability/ModeErrors.lean`). -/
def localResidualTerm (a : D.Mode → ℝ → ℝ) (G : D.Mode → ℝ → PerturbationState) (m : D.Mode)
    (t : ℝ) : PerturbationState :=
  a m t • (D.solution m 0 - D.range P m) + duhamel (a m) (G m) t +
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • D.jump m else 0

/-- The assembled jet-corrected Poisson error `ε̂₁(t) = ∑_m ∫₀ᵗ a_m(s) ε̂_{m,1}(t - s) ds` of
Part I, Section 5.8, for coefficients `a_m`. -/
def modeErrorSum (D : FiniteRankData) (a : D.Mode → ℝ → ℝ) (t : ℝ) : ℝ^2 → ℝ :=
  ∑ m, streamDuhamel (a m) (D.modeErrorRemainder m) t

/-- The stream function `∑_m ∫₀ᵗ a_m(s) ψ_{ε̂,m}(t - s) ds` of the assembled jet-corrected Poisson
error. -/
def modeErrorSumStream (D : FiniteRankData) (a : D.Mode → ℝ → ℝ) (t : ℝ) : ℝ^2 → ℝ :=
  ∑ m, streamDuhamel (a m) (D.modeErrorRemainderStream m) t

/-- The numerical density with its initial and stopping atoms, less the profile action of
the velocity remainder of the assembled Poisson error. The two sites use this same history. -/
def tabulatedResidual (a : D.Mode → ℝ → ℝ) (t : ℝ) : PerturbationState :=
  (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t) -
    velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t)) 0 P.state

/-- Atom costs and total variation of the signed density after applying one fixed observation.
The two endpoint evaluations of a spatial increment belong inside the observation. -/
def residualObservationMass (D : FiniteRankData) (P : FrozenProfile)
    (c : D.Mode → ℝ) (obs : PerturbationState → ℝ) : ℝ :=
  ∑ m, c m * (|obs (D.solution m 0 - D.range P m)| + |obs (D.jump m)| +
    ∫ s in Set.Ioi (0 : ℝ), |obs (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)|)

end Boussinesq.BoundaryBlowup.FiniteRankData
