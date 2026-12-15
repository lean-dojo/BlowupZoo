module

public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Separated

/-!
# The signed gap rate on an axis-parallel pair

## Motivation
What happens to damping when the transverse velocity separates two points at the same height?

## The idea
Subtract a dilation matching the longitudinal velocity. At a tied coordinate the
right derivative of the absolute value is the absolute transverse velocity. It
enters the gap rate with a minus sign, not as an unsigned cost.

## Main results
* `holderGapRate_of_transverse`: exact rate of a dilation and an increment supported on ties (all).
* `holderGapRate_horizontal`: the physical rate at a horizontal pair (all).
* `FrozenProfile.signedHolderRow_horizontal_iff`: both inequalities of the physical row (all).
* `signedGapChartProduct`: signed corner enclosure, including Jacobian entries crossing zero (all).

## Relations
`holderGapRate_smul_self` gives the longitudinal term in the signed (D.16) row.

## What stays open
This identity does not bound the endpoint forcing or identify a stored margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- A velocity increment supported on tied coordinates improves the dilation's signed rate
by exactly its gap modulus: only the one-sided derivatives at those ties change. -/
theorem holderGapRate_of_transverse (component : Fin 3) {gap : ℝ^2} (hne : gap ≠ 0)
    (dilation : ℝ) (transverse : ℝ^2) (hsupp : ∀ k, gap k ≠ 0 → transverse k = 0) :
    FrozenProfile.holderGapRate component gap (dilation • gap + transverse) =
      -(dilation / 2) - holderGapRateModulus component gap transverse := by
  rw [← holderGapRate_smul_self component hne dilation]
  let rate (k : Fin 2) (velocity : ℝ^2) := if gap k = 0 then |velocity k|
    else if 0 < gap k then velocity k else -velocity k
  have splitRate (k : Fin 2) : rate k (dilation • gap + transverse) =
      rate k (dilation • gap) + |transverse k| := by
    by_cases tie : gap k = 0
    · simp [rate, tie]
    · simp [rate, tie, hsupp k tie]
  unfold FrozenProfile.holderGapRate holderGapRateModulus
  dsimp only
  simp only [rate] at splitRate
  rw [splitRate 0, splitRate 1]
  simp only [div_neg_eq_neg_div]
  ring

/-- At distinct points on a horizontal line, the longitudinal secant pays the dilation term
and the transverse velocity difference contributes with its favorable sign, for every component. -/
theorem holderGapRate_horizontal (component : Fin 3) {gap : ℝ^2} (hx : gap 0 ≠ 0)
    (hy : gap 1 = 0) (velocity : ℝ^2) :
    FrozenProfile.holderGapRate component gap velocity = -(velocity 0 / gap 0 / 2) -
      holderGapRateModulus component gap !₂[0, velocity 1] := by
  have hne : gap ≠ 0 := fun heq ↦ hx (by simp [heq])
  have decomposed : (velocity 0 / gap 0) • gap + !₂[(0 : ℝ), velocity 1] = velocity := by
    ext index
    fin_cases index <;> simp [hy, hx]
  simpa only [decomposed] using holderGapRate_of_transverse component hne (velocity 0 / gap 0)
    !₂[(0 : ℝ), velocity 1] (by intro index hi; fin_cases index <;> simp_all)

/-- At either base of a horizontal pair the signed row keeps the full longitudinal secant
and the favorable transverse term, with exactly the same cap, energy and margin. The nominal
gap rate cancels between the principal damping and the correction. -/
theorem FrozenProfile.signedHolderRow_horizontal_iff (P : FrozenProfile) (A : VelocityApproximation)
    (component : Fin 3) (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState)
    (ψ R : ℝ^2 → ℝ) (x z : ℝ^2) (hx : (x - z) 0 ≠ 0) (hy : (x - z) 1 = 0)
    (energy cap margin : ℝ) :
    let velocity := P.numericalTransport x + U x - (P.numericalTransport z + U z)
    let cost := (holderScale component : ℝ) * |P.signedHolderForcing A component base U W ψ R x z|
    let damp := P.dampingCoefficient component (holderWeight component) (if base then x else z)
    let secant := velocity 0 / (x - z) 0
    let gain := holderGapRateModulus component (x - z) !₂[0, velocity 1]
    P.SignedHolderRow A component base U W ψ R x z energy cap margin ↔
      cost ≤ cap ∧ cost ≤ (-damp + secant / 2 + gain) * energy - margin := by
  intro velocity cost damp secant gain
  have net : -P.holderDampingCoefficient component (if base then x else z) x z -
      P.holderGapCorrection component U x z = -damp + secant / 2 + gain := by
    unfold FrozenProfile.holderDampingCoefficient FrozenProfile.holderGapCorrection
    dsimp only [damp]
    change -(_ + _) - (FrozenProfile.holderGapRate component (x - z) velocity - _) = _
    rw [holderGapRate_horizontal component hx hy velocity]
    dsimp only [secant, gain]
    ring
  unfold FrozenProfile.SignedHolderRow
  dsimp only
  rw [net]

/-- The gap factor in a signed Jacobian product is nonpositive. Its two extremal corner
candidates thus bound the product using only the lower Jacobian for an upper estimate and
the upper Jacobian for a lower estimate. The Jacobian interval may straddle zero. -/
theorem signedGapChartProduct (component : Fin 3) (k : Fin 2) (lo point hi direction : ℝ^2)
    (hlo : lo ≠ 0) (hpoint : point ≠ 0) (hl : ∀ i, |lo i| ≤ |point i|)
    (hu : ∀ i, |point i| ≤ |hi i|) {lower jac upper : ℝ} (hj₁ : lower ≤ jac) (hj₂ : jac ≤ upper) :
    let weight := fun s ↦ holderGapRateModulus component s direction
    let left := -(weight lo * |hi k|)
    let right := -(weight hi * |lo k|)
    let factor := -(weight point * |point k|)
    min (upper * left) (upper * right) ≤ jac * factor ∧
      jac * factor ≤ max (lower * left) (lower * right) := by
  intro weight left right factor
  have hp := holderGap_radicands_pos component hpoint
  have h₀ := holderGap_radicands_pos component hlo
  have mono₁ := holderGapRateModulus_antitone_on_bin component point lo direction h₀.1 h₀.2 hl
  have mono₂ := holderGapRateModulus_antitone_on_bin component hi point direction hp.1 hp.2 hu
  have wn (s : ℝ^2) : 0 ≤ weight s := holderGapRateModulus_nonneg component s direction
  have nonpos : factor ≤ 0 := neg_nonpos.mpr (mul_nonneg (wn point) (abs_nonneg _))
  have low : left ≤ factor := neg_le_neg (mul_le_mul mono₁ (hu k) (abs_nonneg _) (wn lo))
  have high : factor ≤ right := neg_le_neg (mul_le_mul mono₂ (hl k) (abs_nonneg _) (wn point))
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonpos_right hj₂ nonpos)
    rcases le_total 0 upper with pos | neg
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left low pos)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left high neg)
  · refine (mul_le_mul_of_nonpos_right hj₁ nonpos).trans ?_
    rcases le_total 0 lower with pos | neg
    · exact (mul_le_mul_of_nonneg_left high pos).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left low neg).trans (le_max_left ..)

end Boussinesq.BoundaryBlowup
