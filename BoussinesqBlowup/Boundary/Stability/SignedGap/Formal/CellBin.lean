module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.DirectionBin
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap

/-!
# The two-point margin on one angular bin

## Motivation

How does a joint bound at one ordered pair pay for the actual forcing in (D.16)?

## The idea

Split the physical forcing into the change of the damping coefficient and the remaining
forcing. Add damping and the first charge within the bin before taking the maximum.
Use the path bound alone if no finite endpoint bound exists, or the smaller of the two.

## Main results

* `FrozenProfile.signedHolderRow_of_netEndpoints` (all): both signs of the assembled source.
* `FrozenProfile.signedHolderRow_of_jointBin` (all): a signed row for either fixed base.
* `FrozenProfile.holderGapRate_le_of_two_paths` (all): the gap rate of the full transport.
* `coefficientGap_le_of_northeast_bin` (all): the two legs of the weighted damping increment.
* `coefficientGap_le_of_mixed_radii` (all): a horizontal-coordinate and a radial leg price.

## Relations

Produces `FrozenProfile.SignedHolderRow` for use by
`SplitHistory.IsSplit.energy_lt_of_ordered_physical_rows`.

## What stays open

The enclosure of each actual term on the December mesh and coverage of the unmasked bins.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FrozenProfile

/-- Price both signs of the entire forcing at the same total coefficient.
Both enclose the same observation; a lower coefficient bound supplies the uniform cap. -/
theorem signedHolderRow_of_netEndpoints (P : FrozenProfile) (A : VelocityApproximation)
    (j : Fin 3) (base : Bool) (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ)
    (x z : ℝ^2) {E margin lower positive negative : ℝ} (hE : 0 < E) :
    let weight := holderWeight j
    let state := fun y ↦ W.component j y * weight y
    let damp := P.dampingCoefficient j weight
    let p := if base then x else z
    let q := if base then z else x
    let gap := holderGap j (x - z)
    let coeff := (damp x - damp z) * gap * state q
    let other := (holderWeightTransport j U x * state x - holderWeightTransport j U z * state z +
      (R x * weight x - R z * weight z)) * gap
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let scale := (holderScale j : ℝ)
    lower ≤ damp p + movement →
    damp p + movement + scale * (coeff + other) / E ≤ positive →
    damp p + movement - scale * (coeff + other) / E ≤ negative →
    max positive negative ≤ -margin →
    P.SignedHolderRow A j base U W ψ R x z E ((-lower - margin) * E) (margin * E) := by
  intro weight state damp p q gap coeff other movement scale hlo hu hv hm
  have heq : P.signedHolderForcing A j base U W ψ R x z = coeff + other := by
    unfold signedHolderForcing holderForcing linearHolderForcing holderNonlinearForcing
    dsimp [coeff, other, damp, gap, state, weight, q]
    ring
  have hnet : P.holderDampingCoefficient j p x z + P.holderGapCorrection j U x z =
      damp p + movement := by
    unfold holderDampingCoefficient holderGapCorrection
    dsimp [damp, weight, movement]; ring
  have hcost : scale * |coeff + other| / E ≤ -((damp p + movement) + margin) := by
    rcases le_total 0 (coeff + other) with pos | neg
    · rw [abs_of_nonneg pos]
      linarith only [hu, (le_max_left positive negative).trans hm]
    · rw [abs_of_nonpos neg, mul_neg, neg_div]
      linarith only [hv, (le_max_right positive negative).trans hm]
  have hpaid := (div_le_iff₀ hE).mp hcost
  unfold SignedHolderRow
  rw [heq]
  constructor
  · exact hpaid.trans (mul_le_mul_of_nonneg_right (by linarith only [hlo]) hE.le)
  · convert hpaid using 1
    change (-P.holderDampingCoefficient j p x z - P.holderGapCorrection j U x z) * E -
      margin * E = _
    linear_combination -E * hnet

/-- At a fixed pair the coefficient increment and the other forcing use one base and one
history. A common angular bin pays for damping and increment before maximization.
With no finite raw endpoint bound only the path price enters; `some` recovers the two-price test. -/
theorem signedHolderRow_of_jointBin {ι : Type*} (bins : Finset ι) {bin : ι} (hin : bin ∈ bins)
    (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (U : ℝ^2 → ℝ^2) (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (x z : ℝ^2)
    (rate increment : ι → ℝ) {E margin direct path gapPrice lower : ℝ}
    (endpoints : Option ℝ) (hE : 0 < E) :
    let weight := holderWeight j
    let state := fun y ↦ W.component j y * weight y
    let damp := P.dampingCoefficient j weight
    let p := if base then x else z
    let q := if base then z else x
    let gap := holderGap j (x - z)
    let coeff := (damp x - damp z) * gap * state q
    let other := (holderWeightTransport j U x * state x - holderWeightTransport j U z * state z +
      (R x * weight x - R z * weight z)) * gap
    let movement := holderGapRate j (x - z)
      (P.numericalTransport x + U x - (P.numericalTransport z + U z))
    let scale := (holderScale j : ℝ)
    lower ≤ damp p + movement → movement ≤ gapPrice →
    damp p + scale * |coeff| / E ≤ direct → damp p ≤ rate bin →
    scale * |coeff| / E ≤ increment bin → scale * |other| / E ≤ path →
    (∀ cost ∈ endpoints, scale * |other| / E ≤ cost) →
    margin ≤ -(gapPrice + min direct (bins.sup' ⟨bin, hin⟩ (fun i ↦ rate i + increment i))) -
      endpoints.elim path (min path) →
    P.SignedHolderRow A j base U W ψ R x z E ((-lower - margin) * E) (margin * E) := by
  intro weight state damp p q gap coeff other movement scale hlo hgap hd hb hi hpath hend hrow
  have hbin := (add_le_add hb hi).trans
    (Finset.le_sup' (fun i ↦ rate i + increment i) hin)
  have hprice := le_min hd hbin
  have hrest : scale * |other| / E ≤ endpoints.elim path (min path) := by
    cases endpoints with
    | none => exact hpath
    | some cost => exact le_min hpath (hend cost rfl)
  have hcost : scale * |coeff + other| / E ≤ -((damp p + movement) + margin) := by
    have htri := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le coeff other) (holderScale_nonneg j)) hE.le
    change scale * |coeff + other| / E ≤ scale * (|coeff| + |other|) / E at htri
    rw [mul_add, add_div] at htri
    linarith only [htri, hgap, hprice, hrest, hrow]
  apply P.signedHolderRow_of_netEndpoints A j base U W ψ R x z hE hlo
    (positive := -margin) (negative := -margin)
  · have hs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self (coeff + other))
      (holderScale_nonneg j)) hE.le
    linarith only [hs, hcost]
  · have hs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs (coeff + other))
      (holderScale_nonneg j)) hE.le
    rw [mul_neg, neg_div] at hs
    linarith only [hs, hcost]
  · exact (max_self _).le

end Boussinesq.BoundaryBlowup.FrozenProfile

namespace Boussinesq.BoundaryBlowup

/-- A rectangular path of the full transport keeps the signs of its four velocity secants.
At a tied coordinate either orientation majorizes the right derivative of the gap weight. -/
theorem holderGapRate_le_of_signed_path (j : Fin 3) {h v : ℝ^2} (hh : h ≠ 0) (c : ℝ)
    (forward : Fin 2 → Bool) (leg cap : Fin 2 → Fin 2 → ℝ) :
    let sign := fun k ↦ if forward k then (1 : ℝ) else -1
    let kx := holderGapRateModulus j h !₂[(1 : ℝ), 0]
    let ky := holderGapRateModulus j h !₂[(0 : ℝ), 1]
    (∀ i, 0 ≤ sign i * h i) → (∀ i, v i = leg i 0 + leg i 1) →
    (∀ i k, -(if i = 0 then kx else ky) * sign i * leg i k ≤ cap i k) →
    FrozenProfile.holderGapRate j h (c • h + v) ≤
      -(c / 2) + (cap 0 0 + cap 0 1 + cap 1 0 + cap 1 1) := by
  intro sign kx ky hor hv hcap
  let rate := fun (a d : ℝ) ↦ if a = 0 then |d| else if 0 < a then d else -d
  have rewriteRate (u : ℝ^2) : FrozenProfile.holderGapRate j h u =
      -(kx * rate (h 0) (u 0) + ky * rate (h 1) (u 1)) := by
    unfold FrozenProfile.holderGapRate
    dsimp only
    rw [div_neg_eq_neg_div]
    congr 1
    simp [holderGapRateModulus, kx, ky, rate, div_eq_mul_inv]
    split_ifs <;> ring
  have orient (i : Fin 2) : rate (h i) ((c • h) i) + sign i * v i ≤
      rate (h i) ((c • h + v) i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ho := hor i
    by_cases hz : h i = 0
    · cases hs : forward i <;> simp [hz, rate, sign, hs, neg_le_abs, le_abs_self]
    · cases hs : forward i
      · have hn : h i < 0 := lt_of_le_of_ne (by simpa [sign, hs] using ho) hz
        simp [rate, hz, hn.not_gt, sign, hs]
      · have hp : 0 < h i := lt_of_le_of_ne (by simpa [sign, hs] using ho) (Ne.symm hz)
        simp [rate, hz, hp, sign, hs]
  have kpos (u : ℝ^2) : 0 ≤ holderGapRateModulus j h u := by
    have h₁ := holderGapCoeff_pos j 0
    have h₂ := holderGapCoeff_pos j 1
    have h₃ := holderGapCoeff_pos j 2
    unfold holderGapRateModulus
    positivity
  have bound := add_le_add (mul_le_mul_of_nonneg_left (orient 0) (kpos !₂[(1 : ℝ), 0]))
    (mul_le_mul_of_nonneg_left (orient 1) (kpos !₂[(0 : ℝ), 1]))
  change kx * _ + ky * _ ≤ kx * _ + ky * _ at bound
  have hhomo := holderGapRate_smul_self j hh c
  rw [rewriteRate] at hhomo ⊢
  have cost := add_le_add (add_le_add (add_le_add (hcap 0 0) (hcap 0 1)) (hcap 1 0)) (hcap 1 1)
  change -kx * sign 0 * _ + -kx * sign 0 * _ + -ky * sign 1 * _ + -ky * sign 1 * _ ≤ _ at cost
  rw [mul_add, mul_add, hv 0, hv 1] at bound
  linarith only [hhomo, bound, cost]

/-- A minimum over the two corners bounds the full transport on one ordered rectangle.
Both paths use the same numerical and perturbative velocity, including on a zero leg. -/
theorem FrozenProfile.holderGapRate_le_of_two_paths (P : FrozenProfile) (j : Fin 3)
    (U : ℝ^2 → ℝ^2) {x z : ℝ^2} (hne : x ≠ z) (forward : Fin 2 → Bool)
    (cap : Bool → Fin 2 → Fin 2 → ℝ) :
    let h := x - z
    let sign := fun i ↦ if forward i then (1 : ℝ) else -1
    let kx := holderGapRateModulus j h !₂[(1 : ℝ), 0]
    let ky := holderGapRateModulus j h !₂[(0 : ℝ), 1]
    let vel := fun y ↦ P.numericalVelocity y + U y
    let corner := fun route : Bool ↦ if route then !₂[z 0, x 1] else !₂[x 0, z 1]
    let leg := fun route (i k : Fin 2) ↦
      if (k == 0) == route then (vel x - vel (corner route)) i else (vel (corner route) - vel z) i
    let sum := fun route ↦ cap route 0 0 + cap route 0 1 + cap route 1 0 + cap route 1 1
    (∀ i, 0 ≤ sign i * h i) → (∀ route i k,
      -(if i = 0 then kx else ky) * sign i * leg route i k ≤ cap route i k) →
    holderGapRate j h (P.numericalTransport x + U x - (P.numericalTransport z + U z)) ≤
      -(P.spatialRate / 2) + min (sum true) (sum false) := by
  intro h sign kx ky vel corner leg sum hor hcap
  have net : P.numericalTransport x + U x - (P.numericalTransport z + U z) =
      P.spatialRate • h + (vel x - vel z) := by
    dsimp [numericalTransport, vel, h]; rw [smul_sub]; abel
  have path (route : Bool) : holderGapRate j h (P.spatialRate • h + (vel x - vel z)) ≤
      -(P.spatialRate / 2) + sum route := by
    apply holderGapRate_le_of_signed_path j (sub_ne_zero.mpr hne) _ forward (leg route) _ hor
    · intro i
      cases route <;> dsimp [leg, PiLp.sub_apply] <;> abel
    · exact hcap route
  rw [net, add_min]
  exact le_min (path true) (path false)

end Boussinesq.BoundaryBlowup

namespace Boussinesq.BoundaryBlowup

/-- Price each leg at its own factor, with the state taken at one common observed point.
The factors need not be strictly positive and neither leg length is divided out. -/
theorem coefficientGap_le_of_leg_weights (j : Fin 3) (d : ℝ^2 → ℝ) (W : PerturbationState)
    {x z corner point lower direction upper : ℝ^2} (hp : point ∈ quadrant)
    {scale energy rh rv ah av horizontal vertical : ℝ} (hs : 0 < scale) (hE : 0 < energy)
    (hstate : energy₁ W ≤ ENNReal.ofReal energy) (hrh : 0 ≤ rh) (hrv : 0 ≤ rv)
    (hh : 0 ≤ horizontal) (hv : 0 ≤ vertical)
    (hwh : holderWeight j point / decayWeight j point ≤ rh * ah)
    (hwv : holderWeight j point / decayWeight j point ≤ rv * av)
    (hleg : ah * |d x - d corner| ≤ horizontal * √|(x - z) 0|)
    (vleg : av * |d corner - d z| ≤ vertical * √|(x - z) 1|)
    (hd : x - z = scale • direction) (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) :
    (holderScale j : ℝ) * |(d x - d z) * holderGap j (x - z) *
        (W.component j point * holderWeight j point)| / energy ≤
      holderScale j * holderGap j lower *
        (rh * horizontal * √|upper 0| + rv * vertical * √|upper 1|) := by
  let ratio := holderWeight j point / decayWeight j point
  have hφ := decayWeight_pos j hp
  have hψ := holderWeight_pos j (ne_zero_of_mem_quadrant hp)
  have hr : 0 ≤ ratio := div_nonneg hψ.le hφ.le
  have pay {a r major inc root : ℝ} (h : ratio ≤ r * a) (hr' : 0 ≤ r)
      (bound : a * |inc| ≤ major * root) : ratio * |inc| ≤ r * major * root := by
    calc _ ≤ r * a * |inc| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
         _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bound hr'
  have legs := (mul_le_mul_of_nonneg_left (abs_sub_le (d x) (d corner) (d z)) hr).trans
    ((mul_add ..).le.trans (add_le_add (pay hwh hrh hleg) (pay hwv hrv vleg)))
  have bin : holderGap j (x - z) *
      (rh * horizontal * √|(x - z) 0| + rv * vertical * √|(x - z) 1|) ≤
      holderGap j lower * (rh * horizontal * √|upper 0| + rv * vertical * √|upper 1|) := by
    rw [hd]
    exact anisotropicWeight_sqrt_price_le_bin (holderGapCoeff_pos j) hs (mul_nonneg hrh hh)
      (mul_nonneg hrv hv) hne hl hu
  have joint := (mul_le_mul_of_nonneg_left legs (holderGap_nonneg j (x - z))).trans bin
  have state := abs_component_mul_decayWeight_le hstate hE.le hp j
  rw [abs_mul, abs_of_pos hφ] at state
  have scaled : |W.component j point * holderWeight j point| ≤ energy * ratio := by
    rw [abs_mul, abs_of_pos hψ]
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hφ).2 state) hψ.le).trans_eq (by
      dsimp [ratio]; ring)
  rw [div_le_iff₀ hE, abs_mul, abs_mul, abs_of_nonneg (holderGap_nonneg j _)]
  calc _ ≤ holderScale j * (|d x - d z| * holderGap j (x - z) * (energy * ratio)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scaled
             (mul_nonneg (abs_nonneg _) (holderGap_nonneg j _))) (holderScale_nonneg j)
       _ = holderScale j * (holderGap j (x - z) * (ratio * |d x - d z|)) * energy := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left joint
         (holderScale_nonneg j)) hE.le).trans_eq (by ring)

/-- For the state at `z`, the corner need not have radius `‖z‖`. Its first coordinate
is `z 0`, which suffices for the horizontal leg; only the vertical leg uses the radial ratio. -/
theorem coefficientGap_le_of_mixed_radii (j : Fin 3) (d : ℝ^2 → ℝ) (W : PerturbationState)
    {x z lower direction upper : ℝ^2} (hz : z ∈ quadrant)
    {scale energy rh rv horizontal vertical : ℝ} (hs : 0 < scale) (hE : 0 < energy)
    (hstate : energy₁ W ≤ ENNReal.ofReal energy) (hrh : 0 ≤ rh) (hrv : 0 ≤ rv)
    (hh : 0 ≤ horizontal) (hv : 0 ≤ vertical)
    (hwh : holderWeight j z / decayWeight j z ≤ rh * √(z 0))
    (hwv : holderWeight j z / decayWeight j z ≤ rv * √‖z‖)
    (hd : x - z = scale • direction) (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) :
    let corner := !₂[z 0, x 1]
    √‖corner‖ * |d x - d corner| ≤ horizontal * √|(x - z) 0| →
    √‖z‖ * |d corner - d z| ≤ vertical * √|(x - z) 1| →
    (holderScale j : ℝ) * |(d x - d z) * holderGap j (x - z) *
        (W.component j z * holderWeight j z)| / energy ≤
      holderScale j * holderGap j lower *
        (rh * horizontal * √|upper 0| + rv * vertical * √|upper 1|) := by
  intro corner hleg vleg
  have coord : z 0 ≤ ‖corner‖ := (le_abs_self (corner 0)).trans
    (EuclideanSpace.abs_apply_le_norm corner 0)
  exact coefficientGap_le_of_leg_weights j d W hz hs hE hstate hrh hrv hh hv
    (hwh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt coord) hrh)) hwv hleg vleg hd hne hl hu

/-- Price the coefficient increment on the path through the northeast corner. The horizontal
leg carries the corner radius; the vertical leg and the state carry the radius at `z`. -/
theorem coefficientGap_le_of_northeast_bin (j : Fin 3) (d : ℝ^2 → ℝ) (W : PerturbationState)
    {x z lower direction upper : ℝ^2} (hz : z ∈ quadrant) (hy : z 1 ≤ x 1)
    {scale energy ratio horizontal vertical : ℝ} (hs : 0 < scale) (hE : 0 < energy)
    (hstate : energy₁ W ≤ ENNReal.ofReal energy) (hr : 0 ≤ ratio)
    (hweight : holderWeight j z / decayWeight j z ≤ ratio * √‖z‖)
    (hh : 0 ≤ horizontal) (hv : 0 ≤ vertical) (hd : x - z = scale • direction)
    (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) :
    let corner := !₂[z 0, x 1]
    √‖corner‖ * |d x - d corner| ≤ horizontal * √|(x - z) 0| →
    √‖z‖ * |d corner - d z| ≤ vertical * √|(x - z) 1| →
    (holderScale j : ℝ) * |(d x - d z) * holderGap j (x - z) *
        (W.component j z * holderWeight j z)| / energy ≤
      holderScale j * ratio * holderGap j lower *
        (horizontal * √|upper 0| + vertical * √|upper 1|) := by
  intro corner hleg₁ hleg₂
  have norm_le : ‖z‖ ≤ ‖corner‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change z 0 ^ 2 + z 1 ^ 2 ≤ z 0 ^ 2 + x 1 ^ 2
    exact add_le_add le_rfl (pow_le_pow_left₀ hz.2.le hy _)
  have hcorner := hweight.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt norm_le) hr)
  exact (coefficientGap_le_of_leg_weights j d W hz hs hE hstate hr hr hh hv hcorner hweight
    hleg₁ hleg₂ hd hne hl hu).trans_eq (by ring)

end Boussinesq.BoundaryBlowup
