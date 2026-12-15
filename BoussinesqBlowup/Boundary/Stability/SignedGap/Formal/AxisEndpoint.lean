module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.DampingBase

/-!
# Paying the vorticity damping increment from the axis energy

## Motivation
When can a close pair use just the two undifferenced damping values?

## The idea
The axis term controls the weighted vorticity by the square root of its horizontal
coordinate. If the gap cancels this factor within the energy budget, the cheaper
endpoint pays the entire damping difference out of the spread of the two values.

## Main results
* `vorticity_partialPrice_le_max` (all): the two damping values bound the full coefficient price.
* `FrozenProfile.signedHolderRow_of_axis_endpoint` (family): the signed row for such pairs.

## Relations
Uses `abs_omega_mul_axisWeight_le`, `axisWeight_le_iff`, and
`FrozenProfile.signedHolderRow_of_mixedCandidates`. The latter retains the common forcing.

## What stays open
The physical movement, forcing and accepted margin in the compact cell tables.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- If the gap times the square root of the state endpoint's horizontal coordinate is at
most `√2`, the axis energy pays the entire change of coefficient at the cheaper base.
No smoothness or sign of the two coefficient values is needed. -/
theorem vorticity_partialPrice_le_max (W : PerturbationState) {energy : ℝ}
    (hE : 0 < energy) (state : energy₁ W ≤ ENNReal.ofReal energy) {point : ℝ^2}
    (hp : point ∈ quadrant) {gap first second : ℝ} (hg : 0 ≤ gap)
    (room : gap * √(point 0) ≤ √2) :
    min first second + holderScale 0 * |(first - second) * gap *
      (W.omega point * holderWeight 0 point)| / energy ≤ max first second := by
  have axis := abs_omega_mul_axisWeight_le state hE.le hp
  rw [abs_mul, abs_of_pos (axisWeight_pos hp)] at axis
  have weighted := (axisWeight_le_iff hp).mp axis
  have root : (0 : ℝ) < √2 := by positivity
  have scalar : (holderScale 0 : ℝ) * (holderCoupling / √2 * energy) * √2 = energy := by
    norm_num [holderScale, holderCoupling]; field_simp
  have endpoint : (holderScale 0 : ℝ) * gap * |W.omega point * holderWeight 0 point| ≤ energy := by
    rw [abs_mul, abs_of_pos (holderWeight_pos 0 (ne_zero_of_mem_quadrant hp))]
    calc _ ≤ holderScale 0 * gap * ((holderCoupling / √2 * energy) * √(point 0)) :=
             mul_le_mul_of_nonneg_left weighted (mul_nonneg (holderScale_nonneg 0) hg)
         _ = holderScale 0 * (holderCoupling / √2 * energy) * (gap * √(point 0)) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left room (mul_nonneg (holderScale_nonneg 0)
             (mul_nonneg (div_nonneg (by norm_num [holderCoupling]) root.le) hE.le))).trans_eq
             scalar
  have amount : (holderScale 0 : ℝ) * |(first - second) * gap *
      (W.omega point * holderWeight 0 point)| / energy ≤ |first - second| := by
    rw [div_le_iff₀ hE, abs_mul (a := (first - second) * gap), abs_mul (a := first - second),
      abs_of_nonneg hg]
    calc _ = |first - second| * (holderScale 0 * gap * |W.omega point * holderWeight 0 point|) :=
             by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left endpoint (abs_nonneg _)
  rcases le_total first second with order | order
  · rw [min_eq_left order, max_eq_right order]; rw [abs_of_nonpos (sub_nonpos.mpr order)] at amount
    linarith only [amount]
  · rw [min_eq_right order, max_eq_left order]; rw [abs_of_nonneg (sub_nonneg.mpr order)] at amount
    linarith only [amount]

/-- Use one common value bound instead of a Hölder estimate for the damping coefficient.
Either endpoint can carry the other state by the axis estimate, so the smaller damping
is a valid base for the full signed row with the original common remainder. -/
theorem FrozenProfile.signedHolderRow_of_axis_endpoint (P : FrozenProfile)
    (A : VelocityApproximation) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) {energy floor margin move rest : ℝ}
    (hE : 0 < energy) (hstate : energy₁ W ≤ ENNReal.ofReal energy) :
    let weight := holderWeight 0
    let state := fun p ↦ W.component 0 p * weight p
    let damp := P.dampingCoefficient 0 weight
    let best := decide (damp x ≤ damp z)
    let gap := holderGap 0 (x - z)
    let movement := holderGapRate 0 (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let other := (holderWeightTransport 0 U x * state x - holderWeightTransport 0 U z * state z +
      (R x * weight x - R z * weight z)) * gap
    gap * √(max (x 0) (z 0)) ≤ √2 →
    floor ≤ damp (if best then x else z) + movement → movement ≤ move →
    holderScale 0 * |other| / energy ≤ rest → margin ≤ -(move + max (damp x) (damp z)) - rest →
    P.SignedHolderRow A 0 best U W ψ R x z energy ((-floor - margin) * energy)
      (margin * energy) := by
  intro weight state damp best gap movement other room hfloor hm ho paid
  have hgap := holderGap_nonneg 0 (x - z)
  have seminorm : ENNReal.ofReal (holderScale 0) * weightedHolder 0 (W.component 0) ≤
      ENNReal.ofReal energy := by
    rw [show (holderScale 0 : ℝ) = 1 / holderCoupling by norm_num [holderScale, holderCoupling]]
    exact (mul_le_mul' le_rfl (le_max_left _ _)).trans ((le_max_right _ _).trans hstate)
  have obs : (holderScale 0 : ℝ) * |(state x - state z) * gap| ≤ energy := by
    rw [abs_mul, abs_of_nonneg hgap]
    exact holderScale_mul_abs_sub_le hE.le 0 seminorm hx hz
  have coeff (point : ℝ^2) (hp : point ∈ quadrant) (side : point 0 ≤ max (x 0) (z 0)) :=
    vorticity_partialPrice_le_max W hE hstate hp hgap
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt side) hgap).trans room)
      (first := damp x) (second := damp z)
  have bound : damp (if best then x else z) + holderScale 0 *
      |(damp x - damp z) * gap * state (if !best then x else z)| / energy ≤
        max (damp x) (damp z) := by
    by_cases order : damp x ≤ damp z
    · simpa only [best, decide_eq_true order, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        min_eq_left order, state, weight, gap, PerturbationState.component_zero] using
        coeff z hz (le_max_right ..)
    · simpa only [best, decide_eq_false order, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        min_eq_right (le_of_not_ge order), state, weight, gap, PerturbationState.component_zero]
        using coeff x hx (le_max_left ..)
  exact P.signedHolderRow_of_mixedCandidates A 0 U W ψ R x z best best hE obs hfloor hm ho
    _ _ bound bound (by simpa only [min_self] using paid)

end Boussinesq.BoundaryBlowup
