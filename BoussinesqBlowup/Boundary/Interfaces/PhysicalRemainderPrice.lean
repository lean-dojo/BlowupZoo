module

public import BoussinesqBlowup.Boundary.Interfaces.ForcingBounds

/-!
# The least velocity remainder price

## Motivation
Must two independently computed upper bounds for the same velocity dominate one another?

## The idea
At one observation take the supremum of the weighted remainder divided by a positive energy
bound. Include zero. Any finite bound from Part II ensures this set is bounded above and handles
zero energy. Every sound pointwise upper price covers the supremum, whichever weight produced it.

## Main results
* `VelocityApproximation.physicalRemainderPrice_le` (all): a sound price covers the least price.
* `VelocityApproximation.IsRemainderBound.physical` (all): the least price bounds the remainder.
* `ForcingBudget.withPhysicalRemainder_eq` (all): a valid stored forcing price stays unchanged.

## Relations
`VelocityCertificates.isRemainderBound` supplies one finite bound. `Certificates.velocityRemainder`
uses the least price in the one-point linear forcing of both ordinary weights.

## What stays open
Bounds on a sum with the Poisson error do not give separate allocations for its summands.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Normalized observations of the weighted perturbation remainder, together with zero. -/
def VelocityApproximation.remainderSamples (A : VelocityApproximation) (f : VelocityComponent)
    (x : ℝ^2) : Set ℝ :=
  insert 0 {value | ∃ (state : PerturbationState) (stream : ℝ^2 → ℝ) (energy : ℝ),
    0 < energy ∧ IsTangentiallyOdd state.omega ∧ IsHalfPlaneStream state.omega stream ∧
    energy₃ state ≤ ENNReal.ofReal energy ∧
    value = |f.supWeight x * A.remainder state.omega stream f x| / energy}

/-- The least nonnegative price at this observation when a finite bound is available. -/
def VelocityApproximation.physicalRemainderPrice (A : VelocityApproximation)
    (f : VelocityComponent) (x : ℝ^2) : ℝ := max 0 (sSup (A.remainderSamples f x))

private theorem samples_le {A : VelocityApproximation} {f : VelocityComponent} {x : ℝ^2}
    {cap : ℝ} (hc : 0 ≤ cap) (bound : ∀ state stream energy, 0 < energy →
      IsTangentiallyOdd state.omega → IsHalfPlaneStream state.omega stream →
      energy₃ state ≤ ENNReal.ofReal energy →
      |f.supWeight x * A.remainder state.omega stream f x| ≤ cap * energy) :
    cap ∈ upperBounds (A.remainderSamples f x) := by
  rintro value (rfl | ⟨state, stream, energy, he, ho, hs, hE, rfl⟩)
  · exact hc
  · exact (div_le_iff₀ he).2 (bound state stream energy he ho hs hE)

/-- Any finite price on this component and point covers the least price there. Its proof may
use either output weight; it need not compare independently maximized tables. -/
theorem VelocityApproximation.physicalRemainderPrice_le {A : VelocityApproximation}
    {f : VelocityComponent} {x : ℝ^2} {cap : ℝ} (hc : 0 ≤ cap)
    (bound : ∀ (state : PerturbationState) stream energy, 0 < energy →
      IsTangentiallyOdd state.omega → IsHalfPlaneStream state.omega stream →
      energy₃ state ≤ ENNReal.ofReal energy →
      |f.supWeight x * A.remainder state.omega stream f x| ≤ cap * energy) :
    A.physicalRemainderPrice f x ≤ cap :=
  max_le hc (csSup_le ⟨0, Set.mem_insert _ _⟩ (samples_le hc bound))

/-- Intersect a weighted table with an unweighted-output table for the same perturbations.
Converting back to the prescribed output uses an upper, not a lower, weight endpoint. -/
theorem VelocityApproximation.physicalRemainderPrice_le_min {A : VelocityApproximation}
    {cost : VelocityComponent → ℝ^2 → ℝ} (weighted : A.IsRemainderBound cost)
    (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant) (hc : 0 ≤ cost f x)
    {height bare : ℝ} (hw : |f.supWeight x| ≤ height) (hb : 0 ≤ bare)
    (unweighted : ∀ (state : PerturbationState) stream energy, 0 < energy →
      IsTangentiallyOdd state.omega → IsHalfPlaneStream state.omega stream →
      energy₃ state ≤ ENNReal.ofReal energy →
      |A.remainder state.omega stream f x| ≤ bare * energy) :
    A.physicalRemainderPrice f x ≤ min (cost f x) (height * bare) := by
  apply le_min (physicalRemainderPrice_le hc fun W ψ E h ho hs hE ↦
    weighted W ψ E h.le ho hs hE x hx f)
  apply physicalRemainderPrice_le (mul_nonneg ((abs_nonneg _).trans hw) hb)
  intro state stream energy he ho hs hE
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hw (unweighted state stream energy he ho hs hE) (abs_nonneg _)
    ((abs_nonneg _).trans hw)

/-- A table of the velocity remainder stays one when it is enlarged on the quadrant. -/
theorem VelocityApproximation.IsRemainderBound.mono {A : VelocityApproximation}
    {c c' : VelocityComponent → ℝ^2 → ℝ} (hc : A.IsRemainderBound c)
    (h : ∀ x ∈ quadrant, ∀ f, c f x ≤ c' f x) : A.IsRemainderBound c' :=
  fun W₁ ψ₁ E hE0 hodd hψ hE x hx f ↦
    (hc W₁ ψ₁ E hE0 hodd hψ hE x hx f).trans (mul_le_mul_of_nonneg_right (h x hx f) hE0)

/-- A reference bound ensures boundedness of the ratios and covers the zero-energy case, so
the least physical price itself is admissible. -/
theorem VelocityApproximation.IsRemainderBound.physical {A : VelocityApproximation}
    {cost : VelocityComponent → ℝ^2 → ℝ} (bound : A.IsRemainderBound cost) :
    A.IsRemainderBound A.physicalRemainderPrice := by
  intro state stream energy he ho hs hE x hx f
  obtain rfl | hp := he.eq_or_lt
  · simpa only [mul_zero] using bound state stream 0 le_rfl ho hs hE x hx f
  have upper := samples_le (A := A) (x := x) (f := f) (le_max_left 0 (cost f x))
    (fun W ψ E h odd str energy_le ↦ (bound W ψ E h.le odd str energy_le x hx f).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le))
  apply (div_le_iff₀ hp).1
  apply le_trans _ (le_max_right _ _)
  exact le_csSup ⟨_, upper⟩ (Set.mem_insert_of_mem _ ⟨state, stream, energy, hp, ho, hs, hE, rfl⟩)

/-- Raise an optional forcing allowance only if the physical remainder requires it. Off the
quadrant there is no certificate, so retain the original entry. -/
def ForcingBudget.withPhysicalRemainder (raw : ForcingBudget) (A : VelocityApproximation) :
    ForcingBudget := by
  classical
  exact {raw with vorticityVelocity := fun f x ↦
    if x ∈ quadrant then max (raw.vorticityVelocity f x) (A.physicalRemainderPrice f x)
    else raw.vorticityVelocity f x}

/-- The completed table covers the least physical price on the observation domain. -/
theorem ForcingBudget.physicalRemainderPrice_le (raw : ForcingBudget) (A : VelocityApproximation)
    {x : ℝ^2} (hx : x ∈ quadrant) (f : VelocityComponent) :
    A.physicalRemainderPrice f x ≤ (raw.withPhysicalRemainder A).vorticityVelocity f x := by
  simpa only [withPhysicalRemainder, ite_eq_left hx] using
    le_max_right (raw.vorticityVelocity f x) (A.physicalRemainderPrice f x)

/-- Whenever the old allowance covers the least price, the entire old forcing budget is fixed,
including off the quadrant and in all other components. -/
theorem ForcingBudget.withPhysicalRemainder_eq (raw : ForcingBudget) {A : VelocityApproximation}
    (covers : ∀ x ∈ quadrant, ∀ f, A.physicalRemainderPrice f x ≤ raw.vorticityVelocity f x) :
    raw.withPhysicalRemainder A = raw := by
  have fixed : (raw.withPhysicalRemainder A).vorticityVelocity = raw.vorticityVelocity := by
    funext f x
    by_cases hx : x ∈ quadrant
    · simp [withPhysicalRemainder, hx, max_eq_left (covers x hx f)]
    · simp [withPhysicalRemainder, hx]
  change {raw with vorticityVelocity := (raw.withPhysicalRemainder A).vorticityVelocity} = raw
  rw [fixed]

end Boussinesq.BoundaryBlowup
