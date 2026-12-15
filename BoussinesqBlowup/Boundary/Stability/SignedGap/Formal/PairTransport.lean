module

public import BoussinesqBlowup.Boundary.Stability.NonlinearTables

/-!
# Both prices for the strain transport at an ordered pair

## Motivation
Why may the nonlinear transport check take the smaller of its two strain prices?

## The idea
One endpoint pays the increment of the advective rate. The linear strain rate instead uses
the smaller endpoint height. Bound it either by an ordinary height or by a radius-weighted one.

## Main results
* `FrozenProfile.weightTransport_pairPrice_le` (all): both products bound the actual transport.

## Relations
Uses `holderScale_mul_abs_weightTransport_sub_le` for the transport part of (D.16).

## What stays open
The directional interval estimates and the remaining terms of the signed check are not proved.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- For the same stream and the same weighted state at both ends, the ordinary strain
increment and its radius-weighted increment give two prices for the same product. Their
minimum, not the product of separately minimized factors, bounds the transport contribution. -/
theorem FrozenProfile.weightTransport_pairPrice_le (P : FrozenProfile) (stream : ℝ^2 → ℝ)
    (state : PerturbationState) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hne : x ≠ z) {energy base adv plain refined cap radialCap : ℝ} (he : 0 ≤ energy)
    (ratio : ℝ^2 → ℝ) (hrad : 0 ≤ radialCap) (hrz : 0 ≤ ratio z) :
    let gap := holderGap j (x - z)
    let scale := (holderScale j : ℝ)
    let field := fun p ↦ state.component j p * holderWeight j p
    let radius := fun p : ℝ^2 ↦ Real.sqrt ‖p‖
    let strain := fun p ↦ P.modifiedStrain stream * strainWeightRate j p
    let free := weightRate (strainFreePart (P.modifiedVelocity stream) (P.modifiedStrain stream))
      (holderWeight j)
    let total := holderWeightTransport j (velocityField (P.modifiedVelocity stream))
    scale * gap * |field x - field z| ≤ energy →
    (∀ p ∈ ({x,z} : Set (ℝ^2)), |field p| ≤ ratio p * energy ∧
      ratio p ≤ cap ∧ ratio p ≤ radius p * radialCap) →
    |free x| + max |strain x| |strain z| ≤ base * energy →
    gap * |free x - free z| ≤ adv * energy →
    gap * |strain x - strain z| ≤ plain * energy →
    gap * |strain x - strain z| * min (radius x) (radius z) ≤ refined * energy →
    scale * gap * |total x * field x - total z * field z| ≤
      (base + scale * adv * ratio z + min (plain * cap) (refined * radialCap)) * energy ^ 2 := by
  intro gap scale field radius strain free total hfield hends hbase hadv hplain hrefined
  have hgap := holderGap_pos j (sub_ne_zero.mpr hne)
  have hs := holderScale_pos j
  have hsone : scale ≤ 1 := by fin_cases j <;> norm_num [scale, holderScale]
  obtain ⟨hfx, hpx, hwx⟩ := hends x (by simp)
  obtain ⟨hfz, hpz, hwz⟩ := hends z (by simp)
  let low := min |field x| |field z|
  have hl : 0 ≤ low := le_min (abs_nonneg _) (abs_nonneg _)
  have upper : low ≤ cap * energy :=
    (min_le_left _ _).trans (hfx.trans (mul_le_mul_of_nonneg_right hpx he))
  have weighted : low ≤ min (radius x) (radius z) * radialCap * energy := by
    rcases le_total (radius x) (radius z) with order | order
    · rw [min_eq_left order]
      exact (min_le_left _ _).trans (hfx.trans (mul_le_mul_of_nonneg_right hwx he))
    · rw [min_eq_right order]
      exact (min_le_right _ _).trans (hfz.trans (mul_le_mul_of_nonneg_right hwz he))
  let cost := gap * |strain x - strain z|
  have hc : 0 ≤ cost := mul_nonneg hgap.le (abs_nonneg _)
  have hcost : scale * gap * |strain x - strain z| * low ≤
      min (plain * cap) (refined * radialCap) * energy ^ 2 := by
    rw [min_mul_of_nonneg _ _ (sq_nonneg energy)]
    have slack : scale * gap * |strain x - strain z| * low ≤ cost * low := by
      calc _ = scale * (cost * low) := by dsimp [cost]; ring
           _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hc hl) hsone
    refine slack.trans (le_min ?_ ?_)
    · calc cost * low ≤ (plain * energy) * (cap * energy) :=
             mul_le_mul hplain upper hl (hc.trans hplain)
           _ = _ := by ring
    · calc cost * low ≤ cost * (min (radius x) (radius z) * radialCap * energy) :=
             mul_le_mul_of_nonneg_left weighted hc
           _ = (cost * min (radius x) (radius z)) * (radialCap * energy) := by ring
           _ ≤ (refined * energy) * (radialCap * energy) :=
             mul_le_mul_of_nonneg_right hrefined (mul_nonneg hrad he)
           _ = _ := by ring
  have first : (|free x| + max |strain x| |strain z|) * energy ≤ base * energy ^ 2 := by
    convert mul_le_mul_of_nonneg_right hbase he using 1; ring
  have second : scale * gap * |free x - free z| * (ratio z * energy) ≤
      scale * adv * ratio z * energy ^ 2 := by
    calc _ = scale * (gap * |free x - free z|) * (ratio z * energy) := by ring
         _ ≤ scale * (adv * energy) * (ratio z * energy) := by gcongr
         _ = _ := by ring
  rw [show total x = strain x + free x from P.holderWeightTransport_modifiedVelocity_eq stream j hx,
    show total z = strain z + free z from P.holderWeightTransport_modifiedVelocity_eq stream j hz]
  have price := holderScale_mul_abs_weightTransport_sub_le (mul_pos hs hgap) hfield hfz
    (le_refl low) (Tcx := strain x) (Tcz := strain z) (Tax := free x) (Taz := free z)
  exact price.trans (by linarith only [first, second, hcost])

end Boussinesq.BoundaryBlowup
