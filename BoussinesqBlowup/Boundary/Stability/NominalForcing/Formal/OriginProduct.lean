module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.MixedStretch
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.NumericalStream
public import BoussinesqBlowup.Boundary.Stability.FiniteRadius.Formal.BinaryGradientStretch
public import BoussinesqBlowup.Boundary.Stability.ResidualJet.Formal.AxisWeights
public import Upstream.PDEAtlas.Analysis.Calculus.FDeriv.CoordinateCaps
public import Upstream.PDEAtlas.Analysis.Scalar.ClippedParent
import BoussinesqBlowup.Boundary.FiniteRank.DuhamelVanishing
import BoussinesqBlowup.Boundary.Analysis.FarFieldCalculus
import BoussinesqBlowup.Boundary.Analysis.StrainBound
import PDE.Analysis.Calculus.CoordinatePaths

/-!
# The centered stretching product on the origin cell

## Motivation
Can the physical product be bounded without pricing the singular weighted velocity alone?

## The idea
The velocity increment contributes one radius. Integrating the horizontal derivative of the
range from the axis supplies another radius and one horizontal coordinate. Multiply these
three factors into each printed weight monomial before taking the supremum.

## Main results
* `mixed_stretch_le_radial_mass` (all): two cell-local Lipschitz constants price the joint product.
* `origin_child_gap_of_coordinate_caps` (all): four derivative caps pay at the paired child.
* `exists_numerical_stretch_price` (family): the two constants exist at every fixed history.

## Relations
Uses `axisJet_mul_power_le`, `strainFree_ux_eq_neg_increment`, the axis traces and zero jets
of the modes, and `SeparatedSolution.contDiff_sum_streamDuhamel_of_repr`.

## What stays open
The uniform numerical price of these derivatives and its comparison with the signed parent gap.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE Set Metric

private theorem horizontal_norm_le {point : ℝ^2} {s : ℝ} (hs : s ∈ Icc 0 (point 0)) :
    ‖coordinateLine 0 point s‖ ≤ ‖point‖ := by
  rw [norm_eq_sqrt_coord, norm_eq_sqrt_coord]
  apply Real.sqrt_le_sqrt
  simpa [coordinateLine] using add_le_add_right (pow_le_pow_left₀ hs.1 hs.2 2) (point 1 ^ 2)

private theorem radial_mass (index : Fin 3) (hi : index = 1 ∨ index = 2) {point : ℝ^2}
    (hp : point ∈ quadrant) {radius : ℝ} (hr : ‖point‖ ≤ radius) :
    point 0 * ‖point‖ ^ 2 * decayWeight index point ≤
      StretchBinary.mass (decayCoeff index) radius 1 (7 / 3) (22 / 7) := by
  have hx := (le_abs_self (point 0)).trans (EuclideanSpace.abs_apply_le_norm point 0)
  have term (ax rad : ℝ) := @axisJet_mul_power_le (point 0) ‖point‖ radius ax rad hp.1 hx hr
  have lead := term (-(1/2)) (-(5/2)) (by norm_num) (by norm_num)
  have next := term (-(1/2)) (-(3/2)) (by norm_num) (by norm_num)
  have mid := term (-(1/2)) (-(1/6)) (by norm_num) (by norm_num)
  have tail := term 0 (-(1/4)) (by norm_num) (by norm_num)
  have last := term 0 (1/7) (by norm_num) (by norm_num)
  norm_num at lead next mid tail last
  rcases hi with rfl | rfl <;>
    norm_num [decayWeight, StretchBinary.mass, decayCoeff, decayExponent, abs_of_pos hp.1,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> linarith only [lead, next, mid, tail, last]

/-- On a region containing the origin and the horizontal segment to the wall, two Lipschitz
constants bound the joint stretching product. Only its weight needs an upper radius. -/
theorem mixed_stretch_le_radial_mass {stream field : ℝ^2 → ℝ} (smooth : ContDiff ℝ 2 stream)
    (diff : Differentiable ℝ field) {radius : ℝ} (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {region : Set (ℝ^2)} {velLip rangeLip : NNReal}
    (velocity : LipschitzOnWith velLip (∂[0] (∂[1] stream)) region)
    (slope : LipschitzOnWith rangeLip (∂[0] field) region) (origin : 0 ∈ region)
    (jet : (∂[0] field) 0 = 0) {point : ℝ^2} (hp : point ∈ quadrant) (hr : ‖point‖ ≤ radius)
    (segment : ∀ s ∈ Icc 0 (point 0), coordinateLine 0 point s ∈ region)
    (trace : field (coordinateLine 0 point 0) = 0) :
    |strainFreeVelocity stream .ux point * field point| * decayWeight index point ≤
      velLip * (rangeLip : ℝ) *
        StretchBinary.mass (decayCoeff index) radius 1 (7 / 3) (22 / 7) := by
  have mem := segment (point 0) (right_mem_Icc.mpr hp.1.le)
  rw [coordinateLine_self] at mem
  have vel := velocity.dist_le_mul point mem 0 origin
  rw [Real.dist_eq, dist_zero_right] at vel
  have height := PDE.Analysis.abs_sub_le_of_partialDeriv_le_coordinateLine (f := field) 0 point
    (s := 0) (t := point 0) (A := rangeLip * ‖point‖) (fun _ _ ↦ diff _) (fun s hs ↦ by
      rw [uIcc_of_le hp.1.le] at hs
      have small := horizontal_norm_le hs
      have cmp := slope.dist_le_mul _ (segment s hs) 0 origin
      rw [Real.dist_eq, jet, sub_zero, dist_zero_right] at cmp
      exact cmp.trans (mul_le_mul_of_nonneg_left small rangeLip.coe_nonneg))
  rw [coordinateLine_self, trace, sub_zero, sub_zero, abs_of_pos hp.1] at height
  rw [abs_mul, strainFree_ux_eq_neg_increment smooth hp.2.le, abs_neg]
  calc _ ≤ ((velLip : ℝ) * ‖point‖ * (rangeLip * ‖point‖ * point 0)) * decayWeight index point :=
         mul_le_mul_of_nonneg_right (mul_le_mul vel height (abs_nonneg _) (by positivity))
           (decayWeight_nonneg index point)
       _ = (velLip * (rangeLip : ℝ)) * (point 0 * ‖point‖ ^ 2 * decayWeight index point) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (radial_mass index hi hp hr) (by positivity)

/-- The unweighted derivative columns of the numerical stream and range give a sound
replacement on the origin parent. Pay only its excess over the old reference, but include
the other physical velocity contributions before testing the signed child gap. -/
theorem origin_child_gap_of_coordinate_caps {ι : Type*} {children : Finset ι}
    (hc : children.Nonempty) (linear : ι → ℝ) {stream field : ℝ^2 → ℝ}
    (smooth : ContDiff ℝ 3 stream) (regular : ContDiff ℝ 2 field) (index : Fin 3)
    (hi : index = 1 ∨ index = 2) {region : Set (ℝ^2)} (conv : Convex ℝ region) (origin : 0 ∈ region)
    (vel range : Fin 2 → ℝ) {velLip rangeLip : NNReal}
    (vm : ∀ p ∈ region, ∀ j, ‖(∂[j] (∂[0] (∂[1] stream))) p‖ ≤ vel j)
    (gm : ∀ p ∈ region, ∀ j, ‖(∂[j] (∂[0] field)) p‖ ≤ range j)
    (lv : ∑ j, vel j ^ 2 ≤ (velLip : ℝ) ^ 2) (lg : ∑ j, range j ^ 2 ≤ (rangeLip : ℝ) ^ 2)
    (jet : (∂[0] field) 0 = 0) {point : ℝ^2} (hp : point ∈ quadrant) {radius : ℝ}
    (hr : ‖point‖ ≤ radius) (segment : ∀ s ∈ Icc 0 (point 0), coordinateLine 0 point s ∈ region)
    (trace : field (coordinateLine 0 point 0) = 0) {fixed scale reference lower target : ℝ}
    (hs : 0 ≤ scale) (old : lower ≤ children.inf' hc linear - fixed - scale * reference)
    {other cap : ℝ} (rest : other ≤ cap)
    (pay : scale * (cap + velLip * (rangeLip : ℝ) *
      StretchBinary.mass (decayCoeff index) radius 1 (7 / 3) (22 / 7) - reference) < lower - target)
    {child : ι} (member : child ∈ children) : target < linear child - fixed - scale *
      (other + |strainFreeVelocity stream .ux point * field point| * decayWeight index point) := by
  have vs : ContDiff ℝ 1 (∂[0] (∂[1] stream)) :=
    contDiff_partialDeriv_of_succ (m := 1) (contDiff_partialDeriv_of_succ (m := 2) smooth)
  have gs : ContDiff ℝ 1 (∂[0] field) := contDiff_partialDeriv_of_succ (m := 1) regular
  apply PDE.Analysis.child_gap_of_sound_price hc linear hs old _ pay member
  apply add_le_add rest
  exact mixed_stretch_le_radial_mass (smooth.of_le (by norm_num))
    (regular.differentiable (by norm_num)) index hi
    (PDE.Analysis.lipschitzOnWith_of_coordinate_caps conv (fun p _ ↦ vs.differentiable_one p)
      vel vm lv)
    (PDE.Analysis.lipschitzOnWith_of_coordinate_caps conv (fun p _ ↦ gs.differentiable_one p)
      range gm lg) origin jet hp hr segment trace

/-- Every fixed stopped numerical stream and range have a finite joint price on the whole
origin disk. The constants here depend on the history; no numerical margin is inferred. -/
theorem exists_numerical_stretch_price {P : FrozenProfile} {D : FiniteRankData} {damping : ℝ}
    {b : SpaceTimeBudget D} (cert : SpaceTimeCertificates P D damping b) (rep : D.SeparatedSolution)
    (fields : ∀ m k j, ContDiff ℝ 3 ((rep.field m k).component j))
    (streams : ∀ m k, ContDiff ℝ 3 (rep.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (component : Fin 3) (radius : ℝ) :
    let stream := ∑ m, streamDuhamel (a m) (D.numericalStream m) t
    let field := (D.duhamelSum a t).component component
    ∃ velLip rangeLip : NNReal, ∀ index : Fin 3, index = 1 ∨ index = 2 →
      ∀ point ∈ quadrant, ‖point‖ ≤ radius →
        |strainFreeVelocity stream .ux point * field point| * decayWeight index point ≤
          velLip * (rangeLip : ℝ) *
            StretchBinary.mass (decayCoeff index) radius 1 (7 / 3) (22 / 7) := by
  intro stream field
  have sr : ContDiff ℝ 3 stream :=
    rep.contDiff_sum_streamDuhamel_of_repr _ _ rep.numericalStream_eq streams ht hc
  have fr : ContDiff ℝ 3 field := by
    dsimp only [field]; rw [rep.duhamelSum_component_eq ht hc component]
    exact rep.contDiff_remainderField fields a t component
  have mr : ContDiff ℝ 1 (∂[0] (∂[1] stream)) :=
    contDiff_partialDeriv_of_succ (m := 1) (contDiff_partialDeriv_of_succ (m := 2) sr)
  have gr : ContDiff ℝ 2 (∂[0] field) := contDiff_partialDeriv_of_succ (m := 2) fr
  obtain ⟨velLip, vel⟩ := mr.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : ℝ^2) radius) (isCompact_closedBall ..)
  obtain ⟨rangeLip, slope⟩ := gr.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : ℝ^2) radius) (isCompact_closedBall ..)
  refine ⟨velLip, rangeLip, fun index hi point hp hr ↦ mixed_stretch_le_radial_mass
    (sr.of_le (by norm_num)) (fr.differentiable (by norm_num)) index hi vel slope ?_ ?_ hp hr ?_ ?_⟩
  · simpa using (norm_nonneg point).trans hr
  · exact rep.partialDeriv_duhamelSum_eq_zero ht hc component 0 fun m time htime ↦
      ((cert.vanishes m time component htime).eq_zero_of_two
        (((cert.regular m time component htime).1.differentiable (by norm_num)) 0)).2 0
  · exact fun _ hs ↦ mem_closedBall_zero_iff.mpr ((horizontal_norm_le hs).trans hr)
  · exact FiniteRankData.duhamelSum_component_eq_zero_of_forall ht component fun m time htime ↦
      cert.solution_component_eq_zero_of_axis m component htime (by simp [coordinateLine])
        (by simpa [coordinateLine] using hp.2.le)

end Boussinesq.BoundaryBlowup
