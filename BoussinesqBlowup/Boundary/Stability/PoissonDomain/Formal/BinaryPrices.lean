module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import Upstream.PDEAtlas.Analysis.Scalar.RadialRatio
import PDE.Spaces.Holder.DirectionalReflection
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Blowup.EnergyBound
import BoussinesqBlowup.Boundary.FiniteRank.Bounds
import BoussinesqBlowup.Boundary.Analysis.InitialData
import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds

/-!
# The two global Poisson domain witnesses

## Motivation

Do the two global error prices remain finite when one uses the printed weights?

## The idea

The elliptic weight is bounded by twice the computational weight. For a directional increment
one must also price the change of the weight ratio. The tangential zero trace bounds the field
at the smaller radius, exactly where the radial increment estimate needs it.

## Main results

* `poissonNorm_of_binary_bound` (all): the printed global elliptic supremum.
* `poissonHolder_of_binary_bound` (family): the printed directional seminorms for odd sources.
* `poissonHolder_of_closed_quadrant` (family): both printed prices from one-sided computations.

## Relations

Uses `sqrt_mul_abs_div_sub_div_le_of_radial_weights` and odd reflection at the axis.
Supplies the global estimates used in
`velocityControl_poissonErrorRemainder_lt_top` and `energy₃_poissonErrorRemainder_lt_top`.

## What stays open

The coarse global factor does not pay for regional prices in a signed margin.
`RegionalPrices` pays the sharper supremum factor before normalization; singular prices remain open.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common HolderSpace
open scoped ENNReal NNReal

/-- The elliptic weight of the computed Poisson error, at its exact binary parameters. -/
def binaryEllipticWeight (point : ℝ^2) : ℝ :=
  |point 0| ^ (-(1 / 2) : ℝ) * (‖point‖ ^ (-2 : ℝ) +
    binaryVorticityMiddleCoeff * ‖point‖ ^ (-(1 / 2) : ℝ)) +
    binaryVorticityTailCoeff * ‖point‖ ^ (binaryVorticityTail : ℝ)

/-- Convexity prices the printed tail by a mixture of the binary tail and the leading
power. The mixture is fixed by the exponents and is independent of the radius. -/
theorem binaryVorticityTail_chord {radius : ℝ} (hr : 0 < radius) :
    let part := ((binaryVorticityTail : ℝ) + 1 / 6) / ((binaryVorticityTail : ℝ) + 2)
    radius ^ (-(1 / 6) : ℝ) ≤ (1 - part) * radius ^ (binaryVorticityTail : ℝ) +
      part * radius ^ (-2 : ℝ) := by
  intro part
  have hp0 : 0 ≤ part := by norm_num [part, binaryVorticityTail]
  have hp1 : part ≤ 1 := by norm_num [part, binaryVorticityTail]
  have hpow := (convexOn_rpow_left hr).2 (Set.mem_univ (binaryVorticityTail : ℝ))
    (Set.mem_univ (-2 : ℝ)) (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 part)
  change radius ^ ((1-part) * (binaryVorticityTail : ℝ) + part * (-2)) ≤
    (1-part) * (radius ^ (binaryVorticityTail : ℝ)) + part * radius ^ (-2 : ℝ) at hpow
  have hex : (1-part) * (binaryVorticityTail : ℝ) + part * (-2) = -(1/6 : ℝ) := by
    norm_num [part, binaryVorticityTail]
  rw [hex] at hpow
  exact hpow

/-- On either side of the axis, the rounded elliptic weight loses at most the relative error of
its tail coefficient. Convexity in the exponent pays for the radial error at small radii. -/
theorem ellipticWeight_le_regional_price {point : ℝ^2} (hp : point 0 ≠ 0) :
    ellipticWeight point ≤ (regionalEllipticFactor : ℝ) * binaryEllipticWeight point := by
  let angular := |point 0| ^ (-(1 / 2) : ℝ)
  let lead := ‖point‖ ^ (-2 : ℝ)
  let mid := ‖point‖ ^ (-(1 / 2) : ℝ)
  let tail := ‖point‖ ^ (-(1 / 6) : ℝ)
  let machine := ‖point‖ ^ (binaryVorticityTail : ℝ)
  let part : ℝ := ((binaryVorticityTail : ℝ) + 1 / 6) / ((binaryVorticityTail : ℝ) + 2)
  have hc : |point 0| ≤ ‖point‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le point 0
  have hcoord := abs_pos.mpr hp
  have hr := hcoord.trans_le hc
  have ha : 0 ≤ angular := Real.rpow_nonneg (abs_nonneg _) _
  have hl : 0 ≤ lead := Real.rpow_nonneg hr.le _
  have hm : 0 ≤ machine := Real.rpow_nonneg hr.le _
  change angular * (lead + 6 / 10 * mid) + 3 / 10 * tail ≤ (regionalEllipticFactor : ℝ) *
    (angular * (lead + (binaryVorticityMiddleCoeff : ℝ) * mid) + binaryVorticityTailCoeff * machine)
  norm_num [regionalEllipticFactor, binaryVorticityMiddleCoeff, binaryVorticityTailCoeff]
  rcases le_total ‖point‖ 1 with hnear | hfar
  · have hunit : 1 ≤ angular := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hcoord
      (hc.trans hnear) (by norm_num)
    have hpow := binaryVorticityTail_chord hr
    change tail ≤ (1 - part) * machine + part * lead at hpow
    norm_num [part, binaryVorticityTail] at hpow
    linarith only [hpow, hm, hl, le_mul_of_one_le_left hl hunit]
  · have hpow : tail ≤ machine := Real.rpow_le_rpow_of_exponent_le hfar
      (by norm_num [binaryVorticityTail])
    linarith only [hpow, mul_nonneg ha hl]

/-- The older global domain factor follows from the sharper regional price. -/
theorem ellipticWeight_le_binary {point : ℝ^2} (hp : point ∈ quadrant) :
    ellipticWeight point ≤ poissonDomainFactor false * binaryEllipticWeight point := by
  refine (ellipticWeight_le_regional_price (show 0 < point 0 from hp.1).ne').trans ?_
  apply mul_le_mul_of_nonneg_right
  · norm_num [regionalEllipticFactor, binaryVorticityTailCoeff, poissonDomainFactor]
  · unfold binaryEllipticWeight
    norm_num [binaryVorticityMiddleCoeff, binaryVorticityTailCoeff]
    positivity

/-- A weighted supremum of the fixed error at the machine parameters supplies the printed
global domain price. No local budget is scaled. -/
theorem poissonNorm_of_binary_bound {field : ℝ^2 → ℝ} {price : ℝ} (hn : 0 ≤ price)
    (hb : weightedNorm field binaryEllipticWeight ≤ ENNReal.ofReal price) :
    weightedNorm field ellipticWeight ≤ ENNReal.ofReal (poissonDomainFactor false * price) := by
  change _ ≤ ENNReal.ofReal (2 * price)
  apply supNormOn_le_ofReal
  intro point hp
  have h := (enorm_le_weightedNorm (f := field) (ρ := binaryEllipticWeight) hp).trans hb
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hn, abs_mul] at h
  have hw : 0 ≤ binaryEllipticWeight point := by
    unfold binaryEllipticWeight
    norm_num [binaryVorticityMiddleCoeff, binaryVorticityTailCoeff]
    positivity
  rw [abs_of_nonneg hw] at h
  rw [abs_mul, abs_of_nonneg (show 0 ≤ ellipticWeight point by unfold ellipticWeight; positivity)]
  have hprice := ellipticWeight_le_binary hp
  change ellipticWeight point ≤ 2 * binaryEllipticWeight point at hprice
  linarith only [mul_le_mul_of_nonneg_left hprice (abs_nonneg (field point)), h]

/-- Radial vorticity Hölder weight with a variable last coefficient and power. -/
def radialPrice (coeff power radius : ℝ) : ℝ :=
  radius ^ (-2 : ℝ) + 1 / 2 * radius ^ (-(1 / 2) : ℝ) + coeff * radius ^ power

/-- The Hölder weight used to compute the two global directional seminorms. -/
def binaryHolderWeightZero (point : ℝ^2) : ℝ :=
  radialPrice binaryHolderTailCoeff binaryVorticityTail ‖point‖

private theorem radialPrice_pos {coeff power radius : ℝ} (hc : 0 ≤ coeff) (hr : 0 < radius) :
    0 < radialPrice coeff power radius := by unfold radialPrice; positivity

private theorem radialPrice_anti {coeff power : ℝ} (hc : 0 ≤ coeff) (he : power ≤ 0) :
    AntitoneOn (radialPrice coeff power) (Set.Ioi 0) := by
  intro small hs large _ hsr
  unfold radialPrice
  linarith only [Real.rpow_le_rpow_of_nonpos hs hsr (show (-2 : ℝ) ≤ 0 by norm_num),
    Real.rpow_le_rpow_of_nonpos hs hsr (show -(1 / 2 : ℝ) ≤ 0 by norm_num),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hsr he) hc]

private theorem radialPrice_mono {coeff power : ℝ} (hc : 0 ≤ coeff) (he : -2 ≤ power) :
    MonotoneOn (fun rad ↦ rad ^ 2 * radialPrice coeff power rad) (Set.Ioi 0) := by
  intro small hs large hr hsr
  unfold radialPrice
  linarith only [Analysis.quadratic_rpow_monoOn (show (-2 : ℝ) ≤ -2 by norm_num) hs hr hsr,
    Analysis.quadratic_rpow_monoOn (show (-2 : ℝ) ≤ -(1 / 2) by norm_num) hs hr hsr,
    mul_le_mul_of_nonneg_left (Analysis.quadratic_rpow_monoOn he hs hr hsr) hc]

private abbrev exactPrice := radialPrice (1 / 5) (-(1 / 6))
private abbrev machinePrice := radialPrice binaryHolderTailCoeff binaryVorticityTail

private theorem ratio_le_two {rad : ℝ} (hr : 0 < rad) : exactPrice rad / machinePrice rad ≤ 2 := by
  have hcoeff : 0 ≤ (binaryHolderTailCoeff : ℝ) := by norm_num [binaryHolderTailCoeff]
  rw [div_le_iff₀ (radialPrice_pos hcoeff hr)]
  dsimp [exactPrice, machinePrice, radialPrice]
  have hlead := Real.rpow_nonneg hr.le (-2 : ℝ)
  have hmid := Real.rpow_nonneg hr.le (-(1 / 2) : ℝ)
  have htail := Real.rpow_nonneg hr.le (binaryVorticityTail : ℝ)
  rcases le_total rad 1 with hsmall | hlarge
  · have h := Real.rpow_le_rpow_of_exponent_ge hr hsmall (show (-2 : ℝ) ≤ -(1 / 6) by norm_num)
    linarith only [h, hlead, hmid, mul_nonneg hcoeff htail]
  · have h := Real.rpow_le_rpow_of_exponent_le hlarge (show -(1 / 6 : ℝ) ≤ binaryVorticityTail by
      norm_num [binaryVorticityTail])
    norm_num [binaryHolderTailCoeff] at hlead ⊢
    linarith only [h, inv_nonneg.mpr hlead, hmid, htail]

private theorem ratio_increment {small large : ℝ} (hs : 0 < small) (hsr : small ≤ large) :
    Real.sqrt small *
        |exactPrice large / machinePrice large - exactPrice small / machinePrice small| ≤
      4 * Real.sqrt (large - small) := by
  convert Analysis.sqrt_mul_abs_div_sub_div_le_of_radial_weights (bound := 2) (by norm_num)
    (fun _ h ↦ ratio_le_two h) (fun _ h ↦ (radialPrice_pos (by norm_num) h).le)
    (fun _ h ↦ radialPrice_pos (by norm_num [binaryHolderTailCoeff]) h)
    (radialPrice_anti (by norm_num) (by norm_num))
    (radialPrice_anti (by norm_num [binaryHolderTailCoeff]) (by norm_num [binaryVorticityTail]))
    (radialPrice_mono (by norm_num) (by norm_num))
    (radialPrice_mono (by norm_num [binaryHolderTailCoeff]) (by norm_num [binaryVorticityTail]))
    hs hsr using 1; norm_num

/-- The two binary directional prices and the zero trace on the vertical axis give finite
printed directional prices. In the product difference, only the field at the smaller radius
needs the horizontal trace estimate. -/
theorem poissonHolder_of_binary_bound {field : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd field)
    {price : ℝ} (hn : 0 ≤ price) (hb : ∀ idx : Fin 2, directionalSeminorm idx (1 / 2)
      upperHalfPlane (fun point ↦ field point * binaryHolderWeightZero point) ≤
        ENNReal.ofReal price)
    (idx : Fin 2) : directionalSeminorm idx (1 / 2) upperHalfPlane
      (fun point ↦ field point * holderWeight 0 point) ≤
        ENNReal.ofReal (poissonDomainFactor true * price) := by
  rw [show (poissonDomainFactor true : ℝ) = 6 by
    norm_num [poissonDomainFactor]]
  let source := fun point ↦ field point * binaryHolderWeightZero point
  let ratio := fun point : ℝ^2 ↦ exactPrice ‖point‖ / machinePrice ‖point‖
  have hinc (dir : Fin 2) {x z : ℝ^2} (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane)
      (line : ∀ other ≠ dir, x other = z other) :
      |source x - source z| ≤ price * Real.sqrt |x dir - z dir| := by
    have ht := (hb dir).trans_lt ENNReal.ofReal_lt_top
    have h := dist_le_directionalSeminorm_mul (f := source) ht.ne hx hz line
    have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb dir)
    rw [ENNReal.toReal_ofReal hn] at hc
    rw [Real.dist_eq] at h
    change _ ≤ _ * |x dir - z dir| ^ (1 / 2 : ℝ) at h
    rw [← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  have haxis {z : ℝ^2} (hz : z ∈ upperHalfPlane) : |source z| ≤ price * Real.sqrt ‖z‖ := by
    let foot := !₂[(0 : ℝ), z 1]
    have hfoot : foot ∈ upperHalfPlane := by
      change 0 < foot 1
      simpa [foot] using (show 0 < z 1 from hz)
    have h := hinc 0 hz hfoot (by intro other hne; fin_cases other <;> simp_all [foot])
    have hzero := hodd.apply_eq_zero (x := foot) (by simp [foot]) (le_of_lt hfoot)
    have hsource : source foot = 0 := by simp [source, hzero]
    simp only [hsource, sub_zero] at h
    have hcoord : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    exact (by simpa [foot] using h : |source z| ≤ price * Real.sqrt |z 0|).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcoord) hn)
  have heq {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
      field x * holderWeight 0 x = source x * ratio x := by
    rw [holderWeight_zero_eq]
    change field x * exactPrice ‖x‖ =
      (field x * machinePrice ‖x‖) * (exactPrice ‖x‖ / machinePrice ‖x‖)
    field_simp [(radialPrice_pos (coeff := (binaryHolderTailCoeff : ℝ))
      (power := (binaryVorticityTail : ℝ))
      (by norm_num [binaryHolderTailCoeff]) (norm_pos_of_mem_upperHalfPlane hx)).ne']
  have hrow {x z : ℝ^2} (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane)
      (line : ∀ other ≠ idx, x other = z other) (horder : ‖z‖ ≤ ‖x‖) :
      |source x * ratio x - source z * ratio z| ≤ 6 * price * Real.sqrt |x idx - z idx| := by
    have hrad := norm_pos_of_mem_upperHalfPlane hx
    have hratio : |ratio x| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (radialPrice_pos (by norm_num) hrad).le
        (radialPrice_pos (by norm_num [binaryHolderTailCoeff]) hrad).le : 0 ≤ ratio x)]
      exact ratio_le_two hrad
    have hgap := ratio_increment (norm_pos_of_mem_upperHalfPlane hz) horder
    have hdist : ‖x‖ - ‖z‖ ≤ |x idx - z idx| := by
      simpa only [← Real.dist_eq, ← dist_eq_dist_apply line, dist_eq_norm] using
        norm_sub_norm_le x z
    have hdiff : source x * ratio x - source z * ratio z =
        (source x - source z) * ratio x + source z * (ratio x - ratio z) := by ring
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hfirst := mul_le_mul (hinc idx hx hz line) hratio (abs_nonneg _)
      (mul_nonneg hn (Real.sqrt_nonneg _))
    have hsecond := mul_le_mul_of_nonneg_right (haxis hz) (abs_nonneg (ratio x - ratio z))
    change Real.sqrt ‖z‖ * |ratio x - ratio z| ≤ _ at hgap
    linarith only [hfirst, hsecond, mul_le_mul_of_nonneg_left
      (hgap.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) (by norm_num))) hn]
  apply directionalSeminorm_le_iff.mpr
  intro x hx z hz line
  have h : |source x * ratio x - source z * ratio z| ≤ 6 * price * Real.sqrt |x idx - z idx| := by
    rcases le_total ‖z‖ ‖x‖ with h | h
    · exact hrow hx hz line h
    · simpa only [abs_sub_comm (source z * ratio z), abs_sub_comm (z idx)] using
        hrow hz hx (fun other hne ↦ (line other hne).symm) h
  simp only [heq hx, heq hz, edist_dist, Real.dist_eq]
  change _ ≤ _ * ENNReal.ofReal |x idx - z idx| ^ (1 / 2 : ℝ)
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hn)]
  exact ENNReal.ofReal_le_ofReal h

/-- Extend the checked closed quadrant by odd reflection before changing the radial weight.
Neither the vertical-axis trace nor the factor for a horizontal crossing is a numerical input. -/
theorem poissonHolder_of_closed_quadrant {field : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd field)
    {price : ℝ} (hn : 0 ≤ price) (hb : ∀ idx : Fin 2, directionalSeminorm idx (1 / 2)
      (upperHalfPlane ∩ {point | 0 ≤ point 0})
      (fun point ↦ field point * binaryHolderWeightZero point)
        ≤ ENNReal.ofReal price) (idx : Fin 2) : directionalSeminorm idx (1 / 2) upperHalfPlane
      (fun point ↦ field point * holderWeight 0 point) ≤
        ENNReal.ofReal (poissonDomainFactor true * (Real.sqrt 2 * price)) := by
  classical
  let source := fun point ↦ field point * binaryHolderWeightZero point
  let extended := upperHalfPlane.indicator source
  have hr (x : ℝ^2) : coordinateReflection 0 x ∈ upperHalfPlane ↔ x ∈ upperHalfPlane :=
    coordinateReflection_mem_coordinateUpperHalfSpace_iff_of_ne 0 1 (by decide) x
  have heq : Set.EqOn extended source upperHalfPlane := fun _ hx ↦ Set.indicator_of_mem hx _
  have ho : IsOddUnderCoordinateReflection 0 extended := by
    intro x
    by_cases hx : x ∈ upperHalfPlane
    · rw [heq ((hr x).2 hx), heq hx]
      simp [source, binaryHolderWeightZero, norm_coordinateReflection, hodd x (le_of_lt hx)]
    · simp [extended, hx, (hr x).not.mpr hx]
  let side := upperHalfPlane ∩ {point : ℝ^2 | 0 ≤ point 0}
  let inside := upperHalfPlane ∩ {point : ℝ^2 | 0 < point 0}
  have hside (dir : Fin 2) : directionalSeminorm dir (1 / 2) side extended ≤
      ENNReal.ofReal price :=
    (directionalSeminorm_congr (heq.mono Set.inter_subset_left)).le.trans (hb dir)
  have hinside (dir : Fin 2) : directionalSeminorm dir (1 / 2) inside extended ≤
      ENNReal.ofReal price := by
    apply le_trans _ (hside dir)
    exact directionalSeminorm_mono fun x hx ↦
      ⟨hx.1, show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from hx.2)⟩
  have haxis : (⨆ x ∈ inside, ‖extended x‖ₑ / ‖x 0‖ₑ ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal price := by
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    let foot := !₂[(0 : ℝ), x 1]
    have hfoot : foot ∈ side := by
      refine ⟨?_, by simp [foot]⟩
      change 0 < foot 1
      simpa [foot] using (show 0 < x 1 from hx.1)
    have hf : extended foot = 0 := ho.vanishesOnCoordinateHyperplane (x := foot)
      (show foot 0 = 0 by simp [foot])
    have hline : ∀ other ≠ (0 : Fin 2), x other = foot other := by
      intro other hne; fin_cases other <;> simp_all [foot]
    have hxside : x ∈ side := ⟨hx.1, show 0 ≤ x 0 from (show 0 < x 0 from hx.2).le⟩
    have h : edist (extended x) (extended foot) / edist (x 0) (foot 0) ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
        directionalSeminorm 0 (1 / 2) side extended := by
      unfold directionalSeminorm
      exact le_iSup_of_le x (le_iSup_of_le hxside (le_iSup_of_le foot (le_iSup_of_le hfoot
        (le_iSup_of_le hline le_rfl))))
    apply le_trans _ (hside 0)
    simpa only [hf, show foot 0 = 0 by simp [foot], edist_zero_right,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] using h
  have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hprice : price ≤ Real.sqrt 2 * price := le_mul_of_one_le_left hn hsqrt
  apply poissonHolder_of_binary_bound hodd (mul_nonneg (Real.sqrt_nonneg _) hn) _ idx
  intro dir
  change directionalSeminorm dir (1 / 2) upperHalfPlane source ≤ _
  rw [← directionalSeminorm_congr heq]
  by_cases hdir : dir = 0
  · subst dir
    apply (directionalSeminorm_le_max_of_odd (fun x hx ↦ (hr x).2 hx) ho (by norm_num)).trans
    apply max_le ((hinside 0).trans (ENNReal.ofReal_le_ofReal hprice))
    rw [two_rpow_eq_ofReal, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hfactor : (2 : ℝ) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = Real.sqrt 2 := by
      norm_num [Real.sqrt_eq_rpow]
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left haxis zero_le
  · rw [directionalSeminorm_eq_of_odd_of_ne hdir (fun x hx ↦ (hr x).2 hx) ho]
    exact (hinside dir).trans (ENNReal.ofReal_le_ofReal hprice)

end Boussinesq.BoundaryBlowup
