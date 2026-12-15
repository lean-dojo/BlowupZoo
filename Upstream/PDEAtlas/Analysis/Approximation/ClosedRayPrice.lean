module

public import Upstream.PDEAtlas.Analysis.Approximation.StoppedRay
import Mathlib.Tactic.Abel

/-!
# A quotient bounded by a direct height and stopped derivative prices

## Motivation
How do we use all valid prefix bounds without choosing a minimizing partition?

## The idea
A physical value is a lower bound of the set of sound prices. Take the supremum of these
lower bounds with the raw entry inserted. The direct price bounds that supremum from above.

## Main results
* `closedPrice_eq` (all): a valid old entry is unchanged.
* `closedPrice_le_of_mem` (all): the raw entry and one candidate give an upper bound.
* `ClosedRayBound.scale` (all): scale direct and prefix comparisons without a minimizing mesh.

## Relations
`RayAverageBound.scale` transports each individual partition. `RayAverageBound.abs_div_le`
shows that the quotient is a lower bound of all prefix prices.

## What stays open
An archive margin on a subsequent use of the completed quotient is a separate check.
-/

public section

namespace PDE.Analysis.Approximation

open Set

/-- Complete the raw entry by every value below all candidate prices. -/
noncomputable def closedPrice (raw : ℝ) (prices : Set ℝ) : ℝ :=
  sSup (insert raw (lowerBounds prices))

/-- One finite candidate suffices to bound the completion; there need not be a least one. -/
theorem le_closedPrice {raw value : ℝ} {prices : Set ℝ} (somePrice : prices.Nonempty)
    (paid : value ∈ lowerBounds prices) : value ≤ closedPrice raw prices :=
  le_csSup (somePrice.bddAbove_lowerBounds.insert raw) (mem_insert_of_mem _ paid)

/-- A ceiling for the raw entry and one candidate bounds the completion, even when no
candidate is least: every common lower bound lies below the chosen candidate. -/
theorem closedPrice_le_of_mem {raw price bound : ℝ} {prices : Set ℝ} (raw_le : raw ≤ bound)
    (member : price ∈ prices) (price_le : price ≤ bound) : closedPrice raw prices ≤ bound := by
  apply csSup_le (insert_nonempty _ _)
  rintro value (rfl | lower)
  · exact raw_le
  · exact (lower member).trans price_le

/-- A valid raw price is the greatest member of the defining set. -/
theorem closedPrice_eq {raw : ℝ} {prices : Set ℝ} (valid : ∀ value ∈ lowerBounds prices,
    value ≤ raw) : closedPrice raw prices = raw := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_insert _ _, ?_⟩
  rintro value (rfl | paid)
  · exact le_rfl
  · exact valid value paid

/-- Every value bounded by the direct height and all stopped-prefix prices fits this entry. -/
abbrev ClosedRayBound (cost : ℝ → ℝ) (point height entry : ℝ) : Prop :=
  ∀ value, value ≤ height → (∀ price, RayAverageBound cost point price → value ≤ price) →
    value ≤ entry

/-- The raw entry survives the old alternative even if no optimal partition exists. -/
theorem ClosedRayBound.of_test {cost : ℝ → ℝ} {point height entry : ℝ}
    (test : height ≤ entry ∨ RayAverageBound cost point entry) :
    ClosedRayBound cost point height entry := by
  intro value direct stopped
  exact test.elim direct.trans (stopped entry)

/-- The optimal lower-bound completion supplies the closed comparison at the observation. -/
theorem closedRayBound_closedPrice (cost : ℝ → ℝ) (point height raw : ℝ) :
    ClosedRayBound cost point height
      (closedPrice raw (insert height {price | RayAverageBound cost point price})) := by
  intro value direct stopped
  apply le_closedPrice (insert_nonempty _ _)
  rintro price (rfl | paid)
  · exact direct
  · exact stopped price paid

/-- Positive rescaling transports the whole comparison, even when the new direct or
derivative costs are below the scaled ones. -/
theorem ClosedRayBound.scale {cost next : ℝ → ℝ} {point height entry factor nextHeight : ℝ}
    (test : ClosedRayBound cost point height entry) (positive : 0 < factor)
    (direct : nextHeight ≤ factor * height) (slope : ∀ t, 0 < t → next t ≤ factor * cost t) :
    ClosedRayBound next point nextHeight (factor * entry) := by
  intro value one allStops
  rw [mul_comm, ← div_le_iff₀ positive]
  apply test
  · rw [div_le_iff₀ positive, mul_comm]; exact one.trans direct
  · intro price paid
    rw [div_le_iff₀ positive, mul_comm]
    exact allStops _ (paid.scale positive.le slope)

/-- Subtracting the shift from each tested slope gives the converse with the very same knots. -/
theorem RayAverageBound.const_add_iff {cost : ℝ → ℝ} {point extra price : ℝ} :
    RayAverageBound (fun t ↦ extra + cost t) point (extra + price) ↔
      RayAverageBound cost point price := by
  refine ⟨fun paid ↦ ?_, fun paid ↦ paid.const_add extra⟩
  simpa only [← add_assoc, neg_add_cancel, zero_add] using paid.const_add (-extra)

/-- Transport a completed real budget along any order isomorphism; prices need not attain
their infimum and may even have no lower bound. -/
theorem closedPrice_orderIso (order : ℝ ≃o ℝ) (raw : ℝ) {prices : Set ℝ}
    (existsPrice : prices.Nonempty) :
    closedPrice (order raw) (order '' prices) = order (closedPrice raw prices) := by
  unfold closedPrice
  rw [order.map_csSup' (insert_nonempty _ _) (existsPrice.bddAbove_lowerBounds.insert raw),
    image_insert_eq]
  congr 2
  ext value
  constructor
  · intro lower
    refine ⟨order.symm value, ?_, order.apply_symm_apply _⟩
    intro price hp
    exact (order.symm_apply_le).2 (lower (mem_image_of_mem _ hp))
  · rintro ⟨w, lower, rfl⟩ _ ⟨price, hp, rfl⟩
    exact order.monotone (lower hp)

/-- The shift is applied to the prices, not to an independently stored strain-free raw
entry.  This identity preserves a valid full entry without assuming a uniform strain bound. -/
theorem closedPrice_fullRay (cost : ℝ → ℝ) (point height extra raw : ℝ) :
    closedPrice raw (insert (extra + height)
      {p | RayAverageBound (fun t ↦ extra + cost t) point p}) =
      extra + closedPrice (raw - extra) (insert height {p | RayAverageBound cost point p}) := by
  let shift := OrderIso.addLeft extra
  have prices : insert (extra + height) {p | RayAverageBound (fun t ↦ extra + cost t) point p} =
      shift '' insert height {p | RayAverageBound cost point p} := by
    rw [image_insert_eq]
    congr 1
    ext value
    constructor
    · intro paid
      have cancel : extra + (value - extra) = value := by abel
      refine ⟨value - extra, (RayAverageBound.const_add_iff (extra := extra)).mp ?_, cancel⟩
      rwa [cancel]
    · rintro ⟨price, paid, rfl⟩
      exact RayAverageBound.const_add paid extra
  rw [prices]
  convert closedPrice_orderIso shift (raw - extra)
    (insert_nonempty height {p | RayAverageBound cost point p}) using 2
  · change raw = extra + (raw - extra)
    abel
  · rfl

end PDE.Analysis.Approximation
