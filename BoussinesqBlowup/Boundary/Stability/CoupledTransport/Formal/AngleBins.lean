module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.Square
public import BoussinesqBlowup.Boundary.Stability.WeightPowerSums
import BoussinesqBlowup.Boundary.Stability.StrainForcing
import PDE.Analysis.Convolution.FractionalEnergy.HeightIntegral
import PDE.FDeriv.Calculus

/-!
# Angular bins for the uncut exterior transport integral

## Motivation
How do the raw exterior velocity bins and the physical weight price the transport part of (D.17)?

## The idea
The two Cartesian derivatives of the kernel have different triple-angle factors. Bound each on
a closed bin, use a positive purely radial term of the growing weight and integrate from the
shorter mesh side. This charges every exterior arc, including those below the corner radius.

## Main results
* `partial_strainKernel_polar` (all): signed identities for the two kernel derivatives.
* `normalized_strainWeight_le_radial_term` (all): price one term of the actual weight.
* `normalized_strain_lintegral_le_angle_bins` (all): add mesh and sector prices for one component.

## Relations
Uses `PDE.Analysis.lintegral_le_polar_angle_bins` and `growWeight_eq_axialPowerSum`.

## What stays open
The fixed-table velocity caps, the mesh quadrature, and the other summands of (D.17) are not paid.
-/

@[expose] public noncomputable section

open Real Set MeasureTheory PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The coordinate derivatives of the uncut kernel have distinct triple-angle factors. -/
theorem partial_strainKernel_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π / 2)) :
    let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
    r ^ 3 * ∂[0] strainKernel y = -sin (3 * θ) ∧
      r ^ 3 * ∂[1] strainKernel y = cos (3 * θ) := by
  intro y
  have hc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hq : y ∈ quadrant := ⟨mul_pos hr hc, mul_pos hr hs⟩
  have hn : ‖y‖ = r := PDE.Analysis.norm_polar_vec hr.le θ
  have hadd := advectiveDerivative_id_strainKernel (ne_zero_of_mem_quadrant hq)
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two] at hadd
  change y 0 * ∂[0] strainKernel y + y 1 * ∂[1] strainKernel y = -2 * strainKernel y at hadd
  have hsub := coord_sub_coord_partial_strainKernel (ne_zero_of_mem_quadrant hq)
  rw [strainKernel, hn] at hadd
  rw [hn] at hsub
  change r * cos θ * _ + r * sin θ * _ = -2 * (r * cos θ * (r * sin θ) / r ^ 4) at hadd
  change r * cos θ * _ - r * sin θ * _ =
    -4 * (r * cos θ) * (r * sin θ) * ((r * cos θ) ^ 2 - (r * sin θ) ^ 2) / r ^ 6 at hsub
  field_simp at hadd hsub
  rw [sin_three_mul, cos_three_mul]
  constructor
  · apply (mul_right_inj' (show (2 : ℝ) * cos θ ≠ 0 by positivity)).1
    linear_combination hadd + hsub - (4 * cos θ * sin θ) * (sin_sq_add_cos_sq θ)
  · apply (mul_right_inj' (show (2 : ℝ) * sin θ ≠ 0 by positivity)).1
    linear_combination hadd - hsub - (4 * cos θ * sin θ) * (sin_sq_add_cos_sq θ)

/-- Bound the physical support function using the two raw velocity-over-radius caps. -/
theorem ForcingBudget.strainTransportBound_le_polar_raw {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {r θ U V : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π / 2)) :
    let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
    0 ≤ bf.transportRatio 0 y → 0 ≤ bf.transportRatio 1 y →
    0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y →
    bf.transportRatio 0 y * cos θ ≤ U → bf.transportRatio 1 y * sin θ ≤ V →
    r ^ 2 * bf.strainTransportBound k y ≤ U * |sin (3 * θ)| + V * |cos (3 * θ)| := by
  intro y hR hT hS hU hV
  obtain ⟨hx, hz⟩ := partial_strainKernel_polar hr hθ
  have hc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have ha : r ^ 3 * |∂[0] strainKernel y| = |sin (3 * θ)| := by
    simpa only [abs_mul, abs_of_pos (pow_pos hr 3), abs_neg] using congrArg abs hx
  have hb : r ^ 3 * |∂[1] strainKernel y| = |cos (3 * θ)| := by
    simpa only [abs_mul, abs_of_pos (pow_pos hr 3)] using congrArg abs hz
  have hbox := Analysis.boxStripSupport_le_box hR hT hS
    (y 0 * ∂[0] strainKernel y) (y 1 * ∂[1] strainKernel y)
  rw [ForcingBudget.strainTransportBound, ite_eq_right (not_lt.mpr hk)]
  refine (mul_le_mul_of_nonneg_left hbox (sq_nonneg r)).trans ?_
  calc _ = bf.transportRatio 0 y * cos θ * (r ^ 3 * |∂[0] strainKernel y|) +
        bf.transportRatio 1 y * sin θ * (r ^ 3 * |∂[1] strainKernel y|) := by
          simp only [abs_mul, show y 0 = r * cos θ from rfl, show y 1 = r * sin θ from rfl,
            abs_of_pos (mul_pos hr hc), abs_of_pos (mul_pos hr hs)]
          ring
       _ ≤ _ := by rw [ha, hb]; gcongr

open PDE.Analysis in
/-- Every positive purely radial term of the growing weight pays for the reciprocal
physical weight. The other terms remain nonnegative. -/
theorem normalized_strainWeight_le_radial_term (i : Fin 3) (j : Fin 5 ⊕ Fin 2)
    (hax : growTermAxial j = 0) (hq : 0 < growTermCoeff i j) {y : ℝ^2} (hy : y ∈ quadrant) :
    4 * energyThreshold / (π * strainWeight i y) ≤
      4 * energyThreshold / (π * growScale i * growTermCoeff i j) *
        ‖y‖ ^ (-growTermExponent i j) := by
  let p := growTermExponent i j
  let q := growTermCoeff i j
  have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hy)
  have hpow := rpow_pos_of_pos hr p
  have hμ := growScale_pos i
  have hs : q * ‖y‖ ^ p ≤ growWeight i y := by
    rw [growWeight_eq_axialPowerSum, axialPowerSum]
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j ↦ growTermCoeff i j * axialPower 0 (growTermAxial j) (growTermExponent i j) y)
      (fun j _ ↦ mul_nonneg (growTermCoeff_nonneg i j) (by unfold axialPower; positivity))
      (Finset.mem_univ j)
    simpa only [axialPower, hax, rpow_zero, one_mul, q, p] using h
  have hden := (mul_le_mul_of_nonneg_left hs hμ.le).trans (le_max_right (decayWeight i y) _)
  calc _ ≤ 4 * energyThreshold / (π * (growScale i * (q * ‖y‖ ^ p))) :=
             div_le_div_of_nonneg_left (by positivity [energyThreshold_pos])
               (mul_pos pi_pos (mul_pos hμ (mul_pos hq hpow)))
               (mul_le_mul_of_nonneg_left hden pi_pos.le)
       _ = _ := by rw [rpow_neg hr.le]; dsimp only [p, q]; ring

/-- For each positive radial weight power, add the measured mesh integral to a sum of
exterior sector prices for the transport part of (D.17). The mesh need not be square. -/
theorem normalized_strain_lintegral_le_angle_bins {ι : Type*} [Fintype ι]
    (b : Fin 3) (D : ℝ^2 → ℝ) {Y : ℝ} (hY : 0 < Y)
    (cell : Set (ℝ^2)) (hcell : MeasurableSet cell) (hin : boxRegion Y ⊆ cell)
    (l u H : ι → ℝ) (cover : Ioo 0 (π / 2) ⊆ ⋃ i, Icc (l i) (u i)) (hH : ∀ i, 0 ≤ H i)
    (j : Fin 5 ⊕ Fin 2) (hax : growTermAxial j = 0) (hq : 0 < growTermCoeff b j)
    (hp : 0 < growTermExponent b j) {mesh : ℝ≥0∞} :
    let p := growTermExponent b j
    let W := 4 * energyThreshold / (π * growScale b * growTermCoeff b j)
    let M := fun y ↦ 4 * energyThreshold / (π * strainWeight b y)
    (∫⁻ y in cell, ENNReal.ofReal (M y * D y)) ≤ mesh →
    (∀ r ∈ Ioi (0 : ℝ), ∀ i, ∀ θ ∈ Icc (l i) (u i), θ ∈ Ioo 0 (π / 2) →
      let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
      y ∈ quadrant \ cell → r ^ 2 * D y ≤ H i) →
    (∫⁻ y in quadrant, ENNReal.ofReal (M y * D y)) ≤ mesh +
      (∑ i, ENNReal.ofReal (W * H i) * ENNReal.ofReal (u i - l i)) *
        ENNReal.ofReal (Y ^ (-p) / p) := by
  intro p W M hmesh htail
  have hW : 0 ≤ W := div_nonneg (by positivity [energyThreshold_pos])
    (mul_nonneg (mul_nonneg pi_pos.le (growScale_pos b).le) hq.le)
  let F := fun y ↦ ENNReal.ofReal (M y * D y)
  let exterior := quadrant \ cell
  have hcover : quadrant ⊆ cell ∪ exterior := fun y hy ↦ (em (y ∈ cell)).elim Or.inl
    (fun hn ↦ Or.inr ⟨hy, hn⟩)
  apply (lintegral_mono_set (f := F) hcover).trans
    ((lintegral_union_le ..).trans (add_le_add hmesh ?_))
  have hm : MeasurableSet exterior := isOpen_quadrant.measurableSet.diff hcell
  rw [← lintegral_indicator hm]
  let g := (Ioi Y).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(p + 1))))
  have hprice := PDE.Analysis.lintegral_le_polar_angle_bins l u cover
    (fun i ↦ ENNReal.ofReal (W * H i)) g
    (by apply AEMeasurable.indicator _ measurableSet_Ioi; fun_prop) (exterior.indicator F)
    (fun y hy ↦ Set.indicator_of_notMem (fun (h : y ∈ exterior) ↦ hy h.1) _)
  have hmass : (∫⁻ r in Ioi (0 : ℝ), g r) = ENNReal.ofReal (Y ^ (-p) / p) := by
    rw [show (∫⁻ r in Ioi (0 : ℝ), g r) = _ from setLIntegral_indicator measurableSet_Ioi _,
      inter_eq_left.mpr (Ioi_subset_Ioi hY.le), lintegral_Ioi_ofReal_rpow_neg hp hY]
  refine (hprice ?_).trans_eq (congrArg (_ * ·) hmass)
  intro r hr i θ hi hθ
  let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
  change ENNReal.ofReal r * exterior.indicator F y ≤ _
  by_cases hy : y ∈ exterior
  · have hrp : 0 < r := hr
    have hfar := (mem_boxRegion_or_mem_farRegion (Y := Y) hy.1).resolve_left (fun h ↦ hy.2 (hin h))
    have hn : ‖y‖ = r := PDE.Analysis.norm_polar_vec hrp.le θ
    have hyR : Y < r := hn ▸ lt_norm_of_mem_farRegion hfar
    have hraw := htail r hr i θ hi hθ hy
    have hw : M y ≤ W * r ^ (-p) := hn ▸ normalized_strainWeight_le_radial_term b j hax hq hy.1
    have hM : 0 ≤ M y := div_nonneg (by positivity [energyThreshold_pos])
      (mul_nonneg pi_pos.le (strainWeight_pos _ hy.1).le)
    rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul hrp.le]
    change _ ≤ ENNReal.ofReal (W * H i) * (Ioi Y).indicator _ r
    rw [Set.indicator_of_mem hyR, ← ENNReal.ofReal_mul (mul_nonneg hW (hH i))]
    apply ENNReal.ofReal_le_ofReal
    calc r * (M y * D y) =
            (M y / r) * (r ^ 2 * D y) := by field_simp
         _ ≤ (M y / r) * H i := mul_le_mul_of_nonneg_left hraw (div_nonneg hM hrp.le)
         _ ≤ (W * r ^ (-p) / r) * H i := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hw hrp.le) (hH i)
         _ = _ := by rw [show -(p + 1) = -p - 1 by ring, rpow_sub_one hrp.ne']; ring
  · rw [Set.indicator_of_notMem hy, mul_zero]; exact zero_le

end Boussinesq.BoundaryBlowup
