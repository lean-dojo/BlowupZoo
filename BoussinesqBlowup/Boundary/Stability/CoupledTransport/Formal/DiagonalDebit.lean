module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.FrozenStretch
public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.GradientMass
public import Upstream.PDEAtlas.Analysis.Integration.PolarDiskPrice
public import Upstream.PDEAtlas.Analysis.Integration.PowerMomentCells

/-!
# The angular deficit of doubled uncut transport

## Motivation
Where does the frozen strain cost more than twice the uncut transport enclosure?

## The idea
Subtract half the difference of the two velocity quotients from the strain. After this
remainder is paid, the additional price is supported near the diagonal, where the transport
angular factor is small. In the double-angle variable its graph is a triangle.

## Main results
* `uncut_frozen_le_doubled_add_wedge` (all): a pointwise allowance for the signed coefficient.
* `integral_uncutDiagonalExcess` (all): the weighted angular mass of the allowance is `1/24`.
* `lintegral_uncutDiagonal_le_disk` (family): the physical wedge mass inside a given radius.
* `uncut_strain_sub_wall_secants` (all): the mismatch costs two wall-segment curvature moments.

## Relations
Prices `uncut_transport_sub_stretch_eq` via the double-angle substitution
`PDE.Analysis.integral_quadrant_cos_sin_comp_cos_double`.

## What stays open
The same frozen profile must supply the quotient and remainder bounds on the affected rectangle.
-/

@[expose] public noncomputable section

open Set Real intervalIntegral MeasureTheory PDE PDE.Analysis
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The unpaid affine strain per unit half-difference of the two velocity quotients. -/
def uncutDiagonalExcess (tilt : ℝ) : ℝ := max 0 (|1 + 4 * tilt| - 8 * |tilt|)

/-- The doubled transport pays the full signed frozen coefficient except for the non-affine
strain remainder and a triangular angular debit. No regularity or sign of the field is needed. -/
theorem uncut_frozen_le_doubled_add_wedge (hor ver strain tilt : ℝ) :
    |(hor + ver) + 2 * tilt * (hor - ver) + strain| ≤
      2 * |hor + ver| + 4 * |tilt| * |hor - ver| + |strain - (hor - ver) / 2| +
        |hor - ver| / 2 * uncutDiagonalExcess tilt := by
  have excess := mul_le_mul_of_nonneg_right
    (le_max_right 0 (|1 + 4 * tilt| - 8 * |tilt|)) (abs_nonneg (hor - ver))
  calc
    _ = |((hor + ver) + (1 + 4 * tilt) * (hor - ver) / 2) + (strain - (hor - ver) / 2)| := by
      congr 1; ring
    _ ≤ |hor + ver| + |(1 + 4 * tilt) * (hor - ver) / 2| + |strain - (hor - ver) / 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      unfold uncutDiagonalExcess
      linarith only [excess, abs_nonneg (hor + ver)]

/-- In the natural angular measure of the uncut kernel the debit has mass `1/24`, not the
mass `1/2` of a uniform stretching charge. Integrate its two affine pieces in `cos (2θ)`. -/
theorem integral_uncutDiagonalExcess :
    (∫ θ in 0..π / 2, cos θ * sin θ * uncutDiagonalExcess (cos (2 * θ))) = 1 / 24 := by
  have cont : Continuous uncutDiagonalExcess := by unfold uncutDiagonalExcess; fun_prop
  rw [PDE.Analysis.integral_quadrant_cos_sin_comp_cos_double cont]
  have piece {lo hi slope height : ℝ} (order : lo ≤ hi)
      (h : ∀ t ∈ Icc lo hi, uncutDiagonalExcess t = height + slope * t) :
      (∫ t in lo..hi, uncutDiagonalExcess t) =
        (hi - lo) * height + slope * ((hi ^ 2 - lo ^ 2) / 2) := by
    rw [integral_congr (g := fun t ↦ height + slope * t) (fun t ht ↦ h t (uIcc_of_le order ▸ ht)),
      integral_add (f := fun _ : ℝ ↦ height) (g := fun t : ℝ ↦ slope * t)
        (continuous_const.intervalIntegrable ..)
        ((show Continuous (fun t : ℝ ↦ slope * t) by fun_prop).intervalIntegrable ..),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, smul_eq_mul]
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable _ (-(1/12:ℝ)))
      (cont.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (cont.intervalIntegrable (-(1/12:ℝ)) 0)
      (cont.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (cont.intervalIntegrable 0 (1/4:ℝ))
      (cont.intervalIntegrable _ _)]
  rw [piece (slope := 0) (height := 0) (by norm_num : (-1:ℝ) ≤ -(1/12:ℝ)) ?_,
    piece (slope := 12) (height := 1) (by norm_num : -(1/12:ℝ) ≤ 0) ?_,
    piece (slope := -4) (height := 1) (by norm_num : (0:ℝ) ≤ 1/4) ?_,
    piece (slope := 0) (height := 0) (by norm_num : (1/4:ℝ) ≤ 1) ?_]
  · norm_num
  all_goals
    rintro t ⟨lower, upper⟩
    simp only [uncutDiagonalExcess, abs, max_def]
    split_ifs <;> linarith

/-- With the actual inverse gradient weight, any measurable affected part of the quadrant
disk pays at most the cubic radial moment times `1/24` for a unit half-difference. -/
theorem lintegral_uncutDiagonal_le_disk {component : Fin 3} (hcomp : component ≠ 0)
    {cell : Set (ℝ^2)} (hm : MeasurableSet cell) {radius : ℝ} (hr : 0 ≤ radius)
    (hsub : ∀ pt ∈ cell, pt ∈ quadrant ∧ ‖pt‖ ≤ radius) :
    (∫⁻ pt in cell, ENNReal.ofReal ((strainWeight component pt)⁻¹ * |strainKernel pt| *
      uncutDiagonalExcess ((pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2))) ≤
        ENNReal.ofReal (radius ^ 3 / (72 * (decayCoeff component 0 : ℝ))) := by
  let coeff : ℝ := decayCoeff component 0
  have hc : 0 < coeff := by dsimp [coeff]; fin_cases component <;> norm_num [decayCoeff]
  let angle := fun θ ↦ cos θ * sin θ * uncutDiagonalExcess (cos (2 * θ))
  have cont : Continuous angle := by dsimp [angle, uncutDiagonalExcess]; fun_prop
  have sign (θ : ℝ) (hθ : θ ∈ Ioo 0 (π / 2)) : 0 ≤ angle θ := by
    have cc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have ss := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    exact mul_nonneg (mul_nonneg cc.le ss.le) (le_max_left ..)
  rw [← lintegral_indicator hm]
  apply (lintegral_le_polar_disk_price (power := 2) hr (by norm_num)
    (angle := fun θ ↦ coeff⁻¹ * angle θ) (continuous_const.mul cont)
    (fun θ ht ↦ mul_nonneg (inv_nonneg.mpr hc.le) (sign θ ht))
    (fun pt hp ↦ indicator_of_notMem (fun h ↦ hp (hsub pt h).1) _)
    (fun pt hp ↦ indicator_of_notMem (fun h ↦ hp.not_ge (hsub pt h).2) _) ?_).trans
  · apply ENNReal.ofReal_le_ofReal
    rw [intervalIntegral.integral_const_mul,
      show (∫ θ in 0..π / 2, angle θ) = 1 / 24 from integral_uncutDiagonalExcess]
    norm_num [coeff, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, Real.rpow_natCast]
    exact le_of_eq (by ring)
  · intro r hrpos θ hθ
    let pt : ℝ^2 := !₂[r * cos θ, r * sin θ]
    by_cases hmem : pt ∈ cell
    · rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul hrpos.1.le]
      apply ENNReal.ofReal_le_ofReal
      have hq := (hsub pt hmem).1
      have hn : ‖pt‖ = r := norm_polar_vec hrpos.1.le θ
      have hangle : (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2 = cos (2 * θ) := by
        rw [hn, cos_two_mul', div_eq_iff (pow_ne_zero _ hrpos.1.ne')]
        change (r * cos θ) ^ 2 - (r * sin θ) ^ 2 = _; ring
      have hkernel : |strainKernel pt| = (cos θ * sin θ) / r ^ 2 := by
        rw [strainKernel, hn,
          abs_of_nonneg (div_nonneg (mul_nonneg hq.1.le hq.2.le) (pow_nonneg hrpos.1.le 4))]
        change (r * cos θ * (r * sin θ)) / r ^ 4 = _
        field_simp
      change r * ((strainWeight component pt)⁻¹ * |strainKernel pt| *
        uncutDiagonalExcess _) ≤ _
      rw [hangle, hkernel, Real.rpow_two]
      have hw := inv_strainWeight_div_sq_le component hcomp hq
      rw [hn] at hw
      calc
        _ = r * ((strainWeight component pt)⁻¹ / r ^ 2 * angle θ) := by dsimp [angle]; ring
        _ ≤ r * (r / coeff * angle θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sign θ hθ)) hrpos.1.le
        _ = _ := by ring
    · rw [indicator_of_notMem hmem, mul_zero]; exact bot_le

/-- The strain not paid by half the difference of the two wall quotients is exactly the
difference of the horizontal and vertical curvature moments. A uniform cap on each wall
segment bounds this debit, with no additional cost for the affine velocity. -/
theorem uncut_strain_sub_wall_secants {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {hor horSlope horCurve ver verSlope verCurve : ℝ → ℝ}
    (horWall : hor 0 = 0) (verWall : ver 0 = 0) (divFree : verSlope y = -horSlope x)
    (hu : ContinuousOn hor (Icc 0 x)) (hux : ContinuousOn horSlope (Icc 0 x))
    (huxx : ContinuousOn horCurve (Icc 0 x)) (hv : ContinuousOn ver (Icc 0 y))
    (hvy : ContinuousOn verSlope (Icc 0 y)) (hvyy : ContinuousOn verCurve (Icc 0 y))
    (du : ∀ s ∈ Ioo 0 x, HasDerivAt hor (horSlope s) s)
    (dux : ∀ s ∈ Ioo 0 x, HasDerivAt horSlope (horCurve s) s)
    (dv : ∀ t ∈ Ioo 0 y, HasDerivAt ver (verSlope t) t)
    (dvy : ∀ t ∈ Ioo 0 y, HasDerivAt verSlope (verCurve t) t) :
    let debit := horSlope x - (hor x / x - ver y / y) / 2
    let first := ∫ s in 0..x, s * horCurve s
    let second := ∫ t in 0..y, t * verCurve t
    debit = first / (2 * x) - second / (2 * y) ∧
    ∀ {horCap verCap : ℝ}, (∀ s ∈ Icc 0 x, |horCurve s| ≤ horCap) →
      (∀ t ∈ Icc 0 y, |verCurve t| ≤ verCap) → |debit| ≤ (x * horCap + y * verCap) / 4 := by
  have oneLeg {len : ℝ} (hlen : 0 < len) {f g k : ℝ → ℝ} (wall : f 0 = 0)
      (hf : ContinuousOn f (Icc 0 len)) (hg : ContinuousOn g (Icc 0 len))
      (hk : ContinuousOn k (Icc 0 len)) (df : ∀ t ∈ Ioo 0 len, HasDerivAt f (g t) t)
      (dg : ∀ t ∈ Ioo 0 len, HasDerivAt g (k t) t) :
      g len - f len / len = (∫ t in 0..len, t * k t) / len := by
    simpa only [sub_zero, wall] using slope_sub_secant_eq_firstMoment hlen hf hg df dg
      (((continuousOn_id.sub continuousOn_const).mul hk).intervalIntegrable_of_Icc hlen.le)
  have huEq := oneLeg hx horWall hu hux huxx du dux
  have hvEq := oneLeg hy verWall hv hvy hvyy dv dvy
  rw [divFree] at hvEq
  dsimp only
  have signed : horSlope x - (hor x / x - ver y / y) / 2 =
      (∫ s in 0..x, s * horCurve s) / (2 * x) - (∫ t in 0..y, t * verCurve t) / (2 * y) := by
    rw [mul_comm 2 x, mul_comm 2 y, div_mul_eq_div_mul_one_div, div_mul_eq_div_mul_one_div,
      ← huEq, ← hvEq]
    ring
  refine ⟨signed, ?_⟩
  intro horCap verCap boundU boundV
  rw [signed]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_div, abs_of_pos (mul_pos (by norm_num) hx),
    abs_of_pos (mul_pos (by norm_num) hy)]
  have legBound {len cap price : ℝ} (hlen : 0 < len) (hp : |price| ≤ cap * len ^ 2 / 2) :
      |price| / (2 * len) ≤ len * cap / 4 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hp, show cap * len ^ 2 / 2 = len * cap / 4 * (2 * len) by ring]
  linarith only [legBound hx (abs_firstMoment_le hx.le huxx boundU),
    legBound hy (abs_firstMoment_le hy.le hvyy boundV)]

end Boussinesq.BoundaryBlowup
