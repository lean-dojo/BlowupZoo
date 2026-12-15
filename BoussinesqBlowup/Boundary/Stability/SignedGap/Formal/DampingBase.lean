module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing

/-!
# Pricing a change of damping endpoint

## Motivation
Can the signed row use two complete estimates taken at different damping endpoints?

## The idea
Moving the smaller coefficient into the principal adds the difference times the observed
state to the forcing. Its energy cap pays for this difference without consuming the margin.

## Main results
* `FrozenProfile.signedHolderCost_le_of_damping_le` (all): comparison on one physical pair.
* `FrozenProfile.signedHolderRow_of_twoBases` (all): a common row from two complete prices.

* `FrozenProfile.signedHolderRow_of_mixedCandidates` (all): shared movement and remainder.

## Relations
Uses `FrozenProfile.signedHolderForcing`. The planar observation follows from
`holderScale_mul_abs_sub_le`; a restricted seminorm need only control this pair.

## What stays open
The cell bounds and the common lower bound for recovering a uniform forcing cap.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FrozenProfile

/-- The smaller frozen damping minimizes the combined signed price on this same history.
The gain in the principal pays for the change in forcing, not for a uniform forcing cap. -/
theorem signedHolderCost_le_of_damping_le (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    (x z : ℝ^2) (first second : Bool) {energy : ℝ}
    (observed : (holderScale j : ℝ) * |(W.component j x * holderWeight j x -
      W.component j z * holderWeight j z) * holderGap j (x - z)| ≤ energy) :
    let damp := fun base : Bool ↦ P.dampingCoefficient j (holderWeight j) (if base then x else z)
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let forcing := fun base ↦ P.signedHolderForcing A j base U W ψ R x z
    let price := fun base ↦ (damp base + movement) * energy + holderScale j * |forcing base|
    damp first ≤ damp second → price first ≤ price second := by
  intro damp movement forcing price order
  let value := (W.component j x * holderWeight j x - W.component j z * holderWeight j z) *
    holderGap j (x - z)
  change (holderScale j : ℝ) * |value| ≤ energy at observed
  have change : forcing first = forcing second + (damp second - damp first) * value := by
    cases first <;> cases second <;>
      dsimp [forcing, damp, value, signedHolderForcing, holderForcing, linearHolderForcing,
        holderNonlinearForcing] <;> ring
  have difference := sub_nonneg.mpr order
  have cost := mul_le_mul_of_nonneg_left (abs_add_le (forcing second)
    ((damp second - damp first) * value)) (holderScale_nonneg j)
  rw [← change, abs_mul, abs_of_nonneg difference, mul_add,
    mul_left_comm (holderScale j : ℝ) (damp second - damp first)] at cost
  have paid := mul_le_mul_of_nonneg_left observed difference
  dsimp only [price]
  linarith only [cost, paid]

/-- Take the cheaper of two complete bounds, even when they were obtained at different
endpoints. The resulting row uses only the frozen damping to select its base. -/
theorem signedHolderRow_of_twoBases (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    (x z : ℝ^2) (direct bin : Bool)
    {energy lower margin directPrice binPrice : ℝ} (hE : 0 ≤ energy)
    (observed : (holderScale j : ℝ) * |(W.component j x * holderWeight j x -
      W.component j z * holderWeight j z) * holderGap j (x - z)| ≤ energy) :
    let damp := fun base : Bool ↦ P.dampingCoefficient j (holderWeight j) (if base then x else z)
    let best : Bool := decide (damp true ≤ damp false)
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let cost := fun base ↦ (holderScale j : ℝ) * |P.signedHolderForcing A j base U W ψ R x z|
    let price := fun base ↦ (damp base + movement) * energy + cost base
    lower ≤ damp best + movement → price direct ≤ directPrice → price bin ≤ binPrice →
    min directPrice binPrice ≤ -(margin * energy) →
    P.SignedHolderRow A j best U W ψ R x z energy ((-lower - margin) * energy)
      (margin * energy) := by
  intro damp best movement cost price floor directBound binBound accepted
  have smallest (base : Bool) : damp best ≤ damp base := by
    by_cases order : damp true ≤ damp false
    · cases base <;> simpa only [best, decide_eq_true order] using
        (show damp true ≤ _ from by first | exact order | exact le_rfl)
    · cases base <;> simpa only [best, decide_eq_false order] using
        (show damp false ≤ _ from by first | exact le_of_not_ge order | exact le_rfl)
  have compare (base : Bool) : price best ≤ price base :=
    P.signedHolderCost_le_of_damping_le A j U W ψ R x z best base observed (smallest base)
  have paid := (le_min ((compare direct).trans directBound) ((compare bin).trans binBound)).trans
    accepted
  have net : P.holderDampingCoefficient j (if best then x else z) x z +
      P.holderGapCorrection j U x z = damp best + movement := by
    unfold holderDampingCoefficient holderGapCorrection
    dsimp [damp, movement]; ring
  change (damp best + movement) * energy + cost best ≤ _ at paid
  change cost best ≤ _ ∧ cost best ≤ _
  constructor
  · linarith only [paid, mul_le_mul_of_nonneg_right floor hE]
  · linarith only [paid, congrArg (· * energy) net]

/-- The physical row uses the minimum of two coefficient prices, plus a common movement
and remainder. A candidate combines its own damping with the increment at the opposite end. -/
theorem signedHolderRow_of_mixedCandidates (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    (x z : ℝ^2) (direct bin : Bool) {energy lower margin movementPrice otherPrice : ℝ}
    (hE : 0 < energy) (observed : (holderScale j : ℝ) * |(W.component j x * holderWeight j x -
      W.component j z * holderWeight j z) * holderGap j (x - z)| ≤ energy) :
    let weight := holderWeight j
    let state := fun y ↦ W.component j y * weight y
    let damp := P.dampingCoefficient j weight
    let gap := holderGap j (x - z)
    let endpoint := fun base : Bool ↦ if base then x else z
    let best := decide (damp x ≤ damp z)
    let coefficient := fun base : Bool ↦ (damp x - damp z) * gap * state (endpoint (!base))
    let other := (holderWeightTransport j U x * state x - holderWeightTransport j U z * state z +
      (R x * weight x - R z * weight z)) * gap
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let partialPrice := fun base ↦
      damp (endpoint base) + holderScale j * |coefficient base| / energy
    lower ≤ damp (endpoint best) + movement → movement ≤ movementPrice →
    holderScale j * |other| / energy ≤ otherPrice → ∀ directPrice binPrice : ℝ,
    partialPrice direct ≤ directPrice → partialPrice bin ≤ binPrice →
    margin ≤ -(movementPrice + min directPrice binPrice) - otherPrice →
    P.SignedHolderRow A j best U W ψ R x z energy ((-lower - margin) * energy)
      (margin * energy) := by
  intro weight state damp gap endpoint best coefficient other movement partialPrice floor hm ho
    directPrice binPrice hd hb accepted
  have full (base : Bool) {price : ℝ} (bound : partialPrice base ≤ price) :
      (damp (endpoint base) + movement) * energy +
        holderScale j * |P.signedHolderForcing A j base U W ψ R x z| ≤
        (movementPrice + price + otherPrice) * energy := by
    have split : P.signedHolderForcing A j base U W ψ R x z = coefficient base + other := by
      cases base <;> dsimp [signedHolderForcing, holderForcing, linearHolderForcing,
        holderNonlinearForcing, coefficient, other, endpoint, damp, gap, state, weight] <;> ring
    have tri := mul_le_mul_of_nonneg_left (abs_add_le (coefficient base) other)
      (holderScale_nonneg j)
    rw [← split, mul_add] at tri
    have hc : holderScale j * |coefficient base| / energy ≤ price - damp (endpoint base) := by
      dsimp only [partialPrice] at bound
      linarith only [bound]
    linarith only [tri, (div_le_iff₀ hE).mp hc, (div_le_iff₀ hE).mp ho,
      mul_le_mul_of_nonneg_right hm hE.le]
  apply P.signedHolderRow_of_twoBases A j U W ψ R x z direct bin hE.le observed floor
    (full direct hd) (full bin hb)
  rcases le_total directPrice binPrice with h | h
  · rw [min_eq_left h] at accepted
    exact (min_le_left ..).trans (by nlinarith only [mul_le_mul_of_nonneg_right accepted hE.le])
  · rw [min_eq_right h] at accepted
    exact (min_le_right ..).trans (by nlinarith only [mul_le_mul_of_nonneg_right accepted hE.le])

end Boussinesq.BoundaryBlowup.FrozenProfile
