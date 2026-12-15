module

public import BoussinesqBlowup.Boundary.Stability.StrainPairing
import PDE.FDeriv.Calculus
import PDE.FDeriv.Euclidean.NormSq

/-!
# Cell budgets for uncut transport

## Motivation
When can the uncorrected and corrected velocity estimates be used on different cells?

## The idea
Both estimates bound the same box-and-strip support. Integrate each on the cell before
choosing the smaller budget; subadditivity then covers the quadrant.

## Main results
* `ForcingBudget.uncutTransport_lintegral_le_cells` (all): a sufficient sum of cell integrals.
* `uncut_strain_split_eq_angular` (all): the exact angular integrand in the quadrant.
* `ForcingBudget.uncutTransport_lintegral_le_angular_cells` (all): comparison with raw caps.
* `lintegral_angular_split_le_subcell` (all): weighted area bound from subcell enclosures.

## Relations
Uses `advectiveDerivative_id_strainKernel` and `PDE.Analysis.boxStripSupport_le_split`.

## What stays open
The quotient bounds, weighted subcell enclosures, normalization and tail must match the data.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- Bounding the box and strip by its sum and difference components retains the homogeneous
identity of the uncut strain kernel. Either uncut component uses the same comparison. -/
theorem ForcingBudget.strainTransportBound_le_uncut_split {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {y : ℝ^2} (hy : y ≠ 0)
    (hR : 0 ≤ bf.transportRatio 0 y) (hT : 0 ≤ bf.transportRatio 1 y)
    (hS : 0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y) :
    bf.strainTransportBound k y ≤ (bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y) *
      |strainKernel y| + (bf.transportRatio 0 y + bf.transportRatio 1 y) *
        |y 0 * ∂[0] strainKernel y - y 1 * ∂[1] strainKernel y| / 2 := by
  have hid := advectiveDerivative_id_strainKernel hy
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two] at hid
  change y 0 * ∂[0] strainKernel y + y 1 * ∂[1] strainKernel y = -2 * strainKernel y at hid
  have hs := Analysis.boxStripSupport_le_split hR hT hS
    (y 0 * ∂[0] strainKernel y) (y 1 * ∂[1] strainKernel y)
  rw [hid, abs_mul, abs_neg, abs_two] at hs
  rw [ForcingBudget.strainTransportBound, ite_eq_right (not_lt.mpr hk)]
  linarith only [hs]

/-- For uncut transport in (D.17), integrate the raw and corrected estimates with the same
weight on each cell. Either estimate may be used there, including on the exterior cell. -/
theorem ForcingBudget.uncutTransport_lintegral_le_cells {ι : Type*} [Fintype ι]
    (bf : ForcingBudget) {k : Fin 4} (hk : 2 ≤ (k : ℕ)) (M : ℝ^2 → ℝ)
    (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    (raw split : ι → ℝ≥0∞) :
    let R := bf.transportRatio 0
    let T := bf.transportRatio 1
    let S := fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y
    let A := fun y : ℝ^2 ↦ y 0 * ∂[0] strainKernel y
    let B := fun y : ℝ^2 ↦ y 1 * ∂[1] strainKernel y
    (∀ i, ∀ᵐ y ∂volume.restrict (cell i), y ≠ 0 ∧ 0 ≤ M y ∧ 0 ≤ R y ∧ 0 ≤ T y ∧ 0 ≤ S y) →
    (∀ i, ∫⁻ y in cell i, ENNReal.ofReal (M y * (R y * |A y| + T y * |B y|)) ≤ raw i) →
    (∀ i, ∫⁻ y in cell i, ENNReal.ofReal (M y * (S y * |strainKernel y| +
      (R y + T y) * |A y - B y| / 2)) ≤ split i) →
    ∫⁻ y in quadrant, ENNReal.ofReal (M y * bf.strainTransportBound k y) ≤
      ∑ i, min (raw i) (split i) := by
  intro R T S A B hpos hraw hsplit
  apply (lintegral_mono_set cover).trans
  apply (lintegral_iUnion_le cell _).trans
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ ↦ le_min ((lintegral_mono_ae ?_).trans (hraw i))
    ((lintegral_mono_ae ?_).trans (hsplit i))
  all_goals
    filter_upwards [hpos i] with y hy
    obtain ⟨hy, hM, hR, hT, hS⟩ := hy
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hM
  · rw [ForcingBudget.strainTransportBound, ite_eq_right (not_lt.mpr hk)]
    exact Analysis.boxStripSupport_le_box hR hT hS (A y) (B y)
  · exact bf.strainTransportBound_le_uncut_split hk hy hR hT hS

/-- The difference of the two coordinate-weighted derivatives of the uncut strain kernel.
The numerator contributions cancel; only differentiation of the common radial factor remains. -/
theorem coord_sub_coord_partial_strainKernel {y : ℝ^2} (hy : y ≠ 0) :
    y 0 * ∂[0] strainKernel y - y 1 * ∂[1] strainKernel y =
      -4 * y 0 * y 1 * (y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 6 := by
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let radial := fun s : ℝ ↦ (s ^ 2)⁻¹
  have hd := ((hasDerivAt_pow 2 (‖y‖ ^ 2)).inv (pow_ne_zero _ (pow_ne_zero _ hr)))
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun z : ℝ^2 ↦ z i) y :=
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hrep : strainKernel = fun z : ℝ^2 ↦ radial (‖z‖ ^ 2) * (z 0 * z 1) := by
    funext z; simp only [strainKernel, radial, ← pow_mul, div_eq_inv_mul]
  rw [hrep, EuclideanLaplacian.partialDeriv_comp_norm_sq_mul 0 (F := radial)
    (q := fun z : ℝ^2 ↦ z 0 * z 1) hd.differentiableAt ((hc 0).mul (hc 1)),
    EuclideanLaplacian.partialDeriv_comp_norm_sq_mul 1 (F := radial) (q := fun z : ℝ^2 ↦ z 0 * z 1)
    hd.differentiableAt ((hc 0).mul (hc 1))]
  have hdr : deriv radial (‖y‖ ^ 2) = _ := hd.deriv
  rw [hdr]; dsimp only [radial]
  norm_num [partialDeriv_mul (hc 0) (hc 1), partialDeriv_coord,
    Fin.zero_ne_one, Ne.symm Fin.zero_ne_one]
  field_simp [hr]; ring

/-- In the quadrant the exact split has two angular factors. The area measure stays Cartesian. -/
theorem uncut_strain_split_eq_angular {y : ℝ^2} (hy : y ∈ quadrant) (sum radii : ℝ) :
    let cosine := y 0 / ‖y‖
    let sine := y 1 / ‖y‖
    sum * |strainKernel y| + radii * |y 0 * ∂[0] strainKernel y - y 1 * ∂[1] strainKernel y| / 2 =
      cosine * sine / ‖y‖ ^ 2 * (sum + 2 * radii * |2 * cosine ^ 2 - 1|) := by
  intro cosine sine
  obtain ⟨hx, hz⟩ := hy
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  have hr := norm_pos_iff.mpr hy
  have hs : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hdiff : y 0 ^ 2 - y 1 ^ 2 = ‖y‖ ^ 2 * (2 * cosine ^ 2 - 1) := by
    dsimp only [cosine]; field_simp; nlinarith [hs]
  rw [coord_sub_coord_partial_strainKernel hy, hdiff, strainKernel]
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hx, abs_of_pos hz, abs_of_pos hr]
  dsimp only [cosine, sine]; norm_num; field_simp; ring

/-- Compare absolute velocity caps to the fixed quotient radii before paying the raw cell cost.
The other cost uses the explicit angular integrand with the same radial weight. -/
theorem ForcingBudget.uncutTransport_lintegral_le_angular_cells {ι : Type*} [Fintype ι]
    (bf : ForcingBudget) {k : Fin 4} (hk : 2 ≤ (k : ℕ)) (M : ℝ^2 → ℝ)
    (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    (cap : Fin 2 → ℝ^2 → ℝ) (raw split : ι → ℝ≥0∞) :
    let R := bf.transportRatio 0
    let T := bf.transportRatio 1
    let S := fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y
    (∀ i, ∀ᵐ y ∂volume.restrict (cell i), y ∈ quadrant ∧ 0 ≤ M y ∧ 0 ≤ R y ∧ 0 ≤ T y ∧
      0 ≤ S y ∧ R y * y 0 ≤ cap 0 y ∧ T y * y 1 ≤ cap 1 y) →
    (∀ i, ∫⁻ y in cell i, ENNReal.ofReal (M y * (cap 0 y * |∂[0] strainKernel y| +
      cap 1 y * |∂[1] strainKernel y|)) ≤ raw i) →
    (∀ i, ∫⁻ y in cell i, ENNReal.ofReal (M y * ((y 0 / ‖y‖) * (y 1 / ‖y‖) / ‖y‖ ^ 2 *
      (S y + 2 * (R y + T y) * |2 * (y 0 / ‖y‖) ^ 2 - 1|))) ≤ split i) →
    ∫⁻ y in quadrant, ENNReal.ofReal (M y * bf.strainTransportBound k y) ≤
      ∑ i, min (raw i) (split i) := by
  intro R T S hpos hraw hsplit
  apply bf.uncutTransport_lintegral_le_cells hk M cell cover raw split
  · intro i
    filter_upwards [hpos i] with y hy
    exact ⟨fun h ↦ by have hn := hy.1.1; rw [h] at hn; exact lt_irrefl 0 hn,
      hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1⟩
  · intro i
    apply (lintegral_mono_ae ?_).trans (hraw i)
    filter_upwards [hpos i] with y hy
    obtain ⟨hy, hM, _, _, _, hU, hV⟩ := hy
    apply ENNReal.ofReal_le_ofReal; apply mul_le_mul_of_nonneg_left _ hM
    simp only [abs_mul, abs_of_pos hy.1, abs_of_pos hy.2, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hV (abs_nonneg _))
  · intro i
    apply (lintegral_mono_ae ?_).trans (hsplit i)
    filter_upwards [hpos i] with y hy
    rw [uncut_strain_split_eq_angular hy.1]

/-- A constant area bound from independent angle and radial enclosures on a subcell, even
when the cosine polynomial changes sign. No corner evaluation of a product is required. -/
theorem lintegral_angular_split_le_subcell (cell : Set (ℝ^2)) (M S D : ℝ^2 → ℝ)
    {lo hi top weight sumCap ratioCap : ℝ} (hlo : 0 ≤ lo)
    (hcell : ∀ᵐ y ∂volume.restrict cell, y ∈ quadrant ∧ lo ≤ y 0 / ‖y‖ ∧ y 0 / ‖y‖ ≤ hi ∧
      y 1 / ‖y‖ ≤ top ∧ 0 ≤ M y / ‖y‖ ^ 2 ∧ M y / ‖y‖ ^ 2 ≤ weight ∧
      0 ≤ S y ∧ S y ≤ sumCap ∧ 0 ≤ D y ∧ D y ≤ ratioCap) :
    ∫⁻ y in cell, ENNReal.ofReal (M y * ((y 0 / ‖y‖) * (y 1 / ‖y‖) / ‖y‖ ^ 2 *
      (S y + 2 * D y * |2 * (y 0 / ‖y‖) ^ 2 - 1|))) ≤
    ENNReal.ofReal (weight * (hi * top) * (sumCap + 2 * ratioCap *
      max |2 * lo ^ 2 - 1| |2 * hi ^ 2 - 1|)) * volume cell := by
  rw [← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hcell] with y hy
  obtain ⟨hy, hlow, hhigh, htop, hw, hweight, hs, hsum, hd, hratio⟩ := hy
  let c := y 0 / ‖y‖
  let s := y 1 / ‖y‖
  have hc : 0 ≤ c := hlo.trans hlow
  have hv : 0 ≤ s := div_nonneg hy.2.le (norm_nonneg _)
  have hW := hw.trans hweight
  have hH : 0 ≤ hi := hc.trans hhigh
  have hT : 0 ≤ top := hv.trans htop
  have hR := hd.trans hratio
  have hangle : |2 * c ^ 2 - 1| ≤ max |2 * lo ^ 2 - 1| |2 * hi ^ 2 - 1| :=
    abs_le_max_abs_abs (by linarith only [pow_le_pow_left₀ hlo hlow 2])
      (by linarith only [pow_le_pow_left₀ hc hhigh 2])
  apply ENNReal.ofReal_le_ofReal
  calc M y * (c * s / ‖y‖ ^ 2 * _) = (M y / ‖y‖ ^ 2) * (c * s) *
        (S y + 2 * D y * |2 * c ^ 2 - 1|) := by ring
    _ ≤ _ := by gcongr

end Boussinesq.BoundaryBlowup
