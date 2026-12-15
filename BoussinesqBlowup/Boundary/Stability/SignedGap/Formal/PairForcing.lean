module

public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability

/-!
# The forcing price in the signed vorticity row

## Motivation
Which finite-rank and origin-strain prices enter the forcing once the gap rate stays in damping?

## The idea
Split the corrected velocity at the two observations, not at two independently chosen histories.
The strain acts on both the energy remainder and the jet-corrected finite-rank field. The residual
has its own normalized price, whereas the quadratic terms gain a factor of the bootstrap energy.

## Main results
* `SplitHistory.vorticity_pairForcing_le` (all planar splits): the non-damping path price.

## Relations
Uses `SplitHistory.holderForcing_sub_modifiedBadTerm` and `NonlinearTableState.strainFreePart_eq`.
The result has the forcing units of `FrozenProfile.signedHolderRow_of_jointBin`.

## What stays open
The exact-weight directional bounds, the competing endpoint bound and the saved margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- At one bootstrap history, the two vorticity advections and the corrected mode jet have
one quadratic price. The assembled residual is independent and gets no extra energy factor. -/
theorem SplitHistory.vorticity_pairForcing_le {P : FrozenProfile} {D : FiniteRankData}
    (history : SplitHistory P D) (hP : P.Spec) {time : ℝ} {bw : FiniteRankNonlinearBudget}
    {bn : NonlinearTableBudget} {stream₂ : ℝ^2 → ℝ}
    (hsplit : IsSplitState P D.approx (history.remainder time) (history.perturbation time)
      (history.finiteRankPart time) (history.remainderStream time) (history.stream time))
    (split : NonlinearTableState bw bn (history.remainder time) (history.perturbation time)
      (history.finiteRankPart time) (history.remainderStream time) stream₂ (history.stream time))
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hne : x ≠ z)
    {linear nf transport origin first regular jet : ℝ} :
    let energy := (energyThreshold : ℝ)
    let approx := D.approx
    let state := history.remainder time
    let modes := history.finiteRankPart time
    let stream := history.stream time
    let stream₁ := history.remainderStream time
    let forcing := fun p ↦ history.holderForcing 0 p time
    let residual := fun p ↦ (P.localResidual approx).omega p -
      (P.localResidualOperator (history.residual time) modes).omega p
    let weight := holderWeight 0
    let gap := holderGap 0 (x - z)
    let scale := (holderScale 0 : ℝ)
    let edge := fun f : ℝ^2 → ℝ ↦ (f x * weight x - f z * weight z) * gap
    let vel := P.modifiedVelocity stream
    let strain := P.modifiedStrain stream
    let bad := (P.modifiedBadTerm approx state stream₁).omega
    let rate := holderWeightTransport 0 (velocityField vel)
    let adv := P.modifiedRemainder approx state.omega stream₁
    let fm := P.finiteModeVelocity approx state.omega stream₂
    |strain| ≤ origin * energy →
    scale * |edge bad| ≤ linear * energy → scale * |edge residual| ≤ nf * energy →
    scale * |edge (fun p ↦ rate p * state.omega p)| ≤ transport * energy ^ 2 →
    |edge (velocityTerm adv 0 modes).omega| ≤ first * energy ^ 2 →
    |edge (velocityTerm fm 0 modes).omega| ≤ regular * energy ^ 2 →
    |edge (strainFlowTerm modes).omega| ≤ jet * energy →
    scale * |(rate x * (state.omega x * weight x) - rate z * (state.omega z * weight z) +
      (forcing x * weight x - forcing z * weight z)) * gap| / energy ≤
      linear + nf + (transport + origin + scale * (first + regular + origin * jet)) * energy := by
  intro energy approx state modes stream stream₁ forcing residual weight gap scale edge vel
    strain bad rate adv fm hstrain hb hn ht ha hf hj
  have he : 0 < energy := energyThreshold_pos
  have hs : 0 ≤ scale := holderScale_nonneg 0
  have hstate : scale * |edge state.omega| ≤ energy := by
    rw [show scale * |edge state.omega| = holderFactor 0 x z *
        |state.omega x * weight x - state.omega z * weight z| by
      dsimp only [edge, holderFactor, scale, gap]
      rw [abs_mul, abs_of_nonneg (holderGap_nonneg _ _)]; ring]
    exact split.holderFactor_mul_abs_sub_le 0 hx hz hne
  have atPoint (p : ℝ^2) (hp : p ∈ quadrant) :
      forcing p = bad p + strain * state.omega p + (velocityTerm adv 0 modes).omega p +
        (velocityTerm fm 0 modes).omega p + strain * (strainFlowTerm modes).omega p +
          residual p := by
    have hv : forcing p - bad p = (stretchTerm vel strain state).omega p +
        (jetCorrectedVelocityTerm vel strain modes).omega p + residual p := by
      simpa only [residual, forcing, bad, PerturbationState.component_zero, sub_eq_add_neg,
        add_assoc] using
        history.holderForcing_sub_modifiedBadTerm hsplit hp 0
    rw [jetCorrectedVelocityTerm_eq_add_strainFlowTerm] at hv
    change forcing p - bad p = strain * state.omega p +
      ((velocityTerm (strainFreePart vel strain) 0 modes).omega p +
        strain * (strainFlowTerm modes).omega p) + residual p at hv
    have hadv : (velocityTerm (strainFreePart vel strain) 0 modes).omega p =
        (velocityTerm adv 0 modes).omega p + (velocityTerm fm 0 modes).omega p := by
      simp only [velocityTerm, transportTerm, zero_mul, add_zero]
      rw [split.strainFreePart_eq hP approx .u hp.2.le,
        split.strainFreePart_eq hP approx .v hp.2.le]
      dsimp [adv, fm]; ring
    linarith only [hv, hadv]
  let part := edge (fun p ↦ rate p * state.omega p)
  let mode := (strainFlowTerm modes).omega
  let ua := (velocityTerm adv 0 modes).omega
  let um := (velocityTerm fm 0 modes).omega
  have formula : edge forcing = edge bad + strain * edge state.omega + edge ua + edge um +
      strain * edge mode + edge residual := by
    dsimp only [edge, ua, um, mode]
    rw [atPoint x hx, atPoint z hz]; ring
  have react : scale * |strain * edge state.omega| ≤ origin * energy ^ 2 := by
    rw [abs_mul, mul_left_comm]
    convert mul_le_mul hstrain hstate (mul_nonneg hs (abs_nonneg _))
      ((abs_nonneg _).trans hstrain) using 1; ring
  have mixed : |strain * edge mode| ≤ origin * jet * energy ^ 2 := by
    rw [abs_mul]
    convert mul_le_mul hstrain hj (abs_nonneg _) ((abs_nonneg _).trans hstrain) using 1; ring
  have tri : |part + edge forcing| ≤ |part| +
      (|edge bad| + |strain * edge state.omega| + |edge ua| + |edge um| + |strain * edge mode| +
        |edge residual|) := by
    rw [formula]
    have combine {left right upperLeft upperRight : ℝ} (hl : |left| ≤ upperLeft)
        (hr : |right| ≤ upperRight) : |left + right| ≤ upperLeft + upperRight :=
      (abs_add_le _ _).trans (add_le_add hl hr)
    repeat' first | exact le_rfl | apply combine
  apply (div_le_iff₀ he).2
  have bound := mul_le_mul_of_nonneg_left tri hs
  simp only [mul_add] at bound
  rw [show (rate x * (state.omega x * weight x) - rate z * (state.omega z * weight z) +
      (forcing x * weight x - forcing z * weight z)) * gap = part + edge forcing by
    dsimp only [part, edge]; ring]
  have modesCost := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hf) mixed) hs
  dsimp only [mode, ua, um, part] at *
  linear_combination (norm := ring_nf) bound + hb + react + ht + hn + modesCost; norm_num

end Boussinesq.BoundaryBlowup
