module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.FrozenCell
import BoussinesqBlowup.Boundary.Stability.StrainForcing
import BoussinesqBlowup.Boundary.Stability.WeightPowerSums
import PDE.Analysis.Calculus.AxialPowerBounds

/-!
# A finite first-cell price for the inverse gradient weight

## Motivation
Does the kernel mass require an extra numerical radial bound on a cell touching the origin?

## The idea
The first gradient weight term is at least its coefficient divided by the radius cubed.
After inversion and multiplication by the singular radial factor, one power of radius remains.

## Main results
* `inv_strainWeight_div_sq_le` (family): a radial cap for either gradient in the quadrant.
* `lintegral_gradient_cell_le_area` (family): the signed price with the actual inverse weight.

## Relations
Uses `decayWeight_eq_axialPowerSum` to supply the radial input of `lintegral_frozen_cell_le_area`.

## What stays open
This cap need not be sharp enough for the first-gradient margin in (D.17).
-/

@[expose] public noncomputable section

open Set MeasureTheory PDE PDE.Analysis
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- For either gradient component, the inverse strain weight divided by the radius squared is
at most the radius divided by the first coefficient. No lower cell radius is needed. -/
theorem inv_strainWeight_div_sq_le (component : Fin 3) (hcomp : component ≠ 0)
    {pt : ℝ^2} (hq : pt ∈ quadrant) :
    (strainWeight component pt)⁻¹ / ‖pt‖ ^ 2 ≤ ‖pt‖ / (decayCoeff component 0 : ℝ) := by
  have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hq)
  have hc : 0 < (decayCoeff component 0 : ℝ) := by fin_cases component <;> norm_num [decayCoeff]
  have hsum := Finset.single_le_sum
    (f := fun idx : Fin 5 ↦ (decayCoeff component idx : ℝ) *
      axialPower 0 (decayAxialExponent idx) (decayExponent component idx : ℝ) pt)
    (fun idx _ ↦ mul_nonneg (growTermCoeff_nonneg component (.inl idx))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
    (Finset.mem_univ (0 : Fin 5))
  have he : (decayExponent component 0 : ℝ) = -(5 / 2 : ℝ) := by
    fin_cases component <;> norm_num [decayExponent] at *
  have hp := axialPower_le_rpow_mul_axialPower 0 hr le_rfl (show pt 0 ≠ 0 from hq.1.ne')
    (a := 0) (b := -3) (c := -(1 / 2)) (e := -(5 / 2)) (by norm_num) (by norm_num)
  have hpow : (‖pt‖ ^ 3)⁻¹ ≤
      axialPower 0 (decayAxialExponent 0) (decayExponent component 0) pt := by
    rw [he]
    norm_num [axialPower, decayAxialExponent, Real.rpow_neg (norm_nonneg pt)] at hp ⊢
    exact hp
  have hweight : (decayCoeff component 0 : ℝ) / ‖pt‖ ^ 3 ≤ strainWeight component pt := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hpow hc.le).trans (hsum.trans ?_)
    rw [← axialPowerSum, ← decayWeight_eq_axialPowerSum]
    exact le_max_left _ _
  have hw := strainWeight_pos component hq
  field_simp [hw.ne', hr.ne', hc.ne'] at hweight ⊢
  nlinarith only [hweight]

/-- The signed uncut integral on a quadrant cell is priced by its area and outer radius, with
only two angular endpoint tests and no separate inverse-weight table, even on the origin cell
when the hypotheses hold almost everywhere. -/
theorem lintegral_gradient_cell_le_area (component : Fin 3) (hcomp : component ≠ 0)
    (cell : Set (ℝ^2)) (horizontal vertical stretching : ℝ^2 → ℝ)
    {cap hLo hHi vLo vHi sLo sHi lo hi top radius : ℝ} (hlo : 0 ≤ lo)
    (hcell : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant ∧ ‖pt‖ ≤ radius ∧
      pt 0 / ‖pt‖ ∈ Icc lo hi ∧ pt 1 / ‖pt‖ ≤ top ∧ horizontal pt ∈ Icc hLo hHi ∧
      vertical pt ∈ Icc vLo vHi ∧ stretching pt ∈ Icc sLo sHi)
    (hord : hLo ≤ hHi ∧ vLo ≤ vHi ∧ sLo ≤ sHi)
    (hprice : ∀ ang ∈ ({2 * lo ^ 2 - 1, 2 * hi ^ 2 - 1} : Set ℝ),
      |(1 + 2 * ang) * ((hLo + hHi) / 2) + (1 - 2 * ang) * ((vLo + vHi) / 2) +
        (sLo + sHi) / 2| + |1 + 2 * ang| * ((hHi - hLo) / 2) +
          |1 - 2 * ang| * ((vHi - vLo) / 2) + (sHi - sLo) / 2 ≤ cap) :
    ∫⁻ pt in cell, ENNReal.ofReal ((strainWeight component pt)⁻¹ *
      |horizontal pt * pt 0 * ∂[0] strainKernel pt + vertical pt * pt 1 * ∂[1] strainKernel pt -
        stretching pt * strainKernel pt|) ≤ ENNReal.ofReal cap *
        (ENNReal.ofReal (radius / (decayCoeff component 0 : ℝ) * (hi * top)) * volume cell) := by
  have deviation {lower upper val : ℝ} (ordered : lower ≤ upper)
      (hval : val ∈ ({lower, upper} : Set ℝ)) :
      |val - (lower + upper) / 2| ≤ (upper - lower) / 2 := by
    rcases (show val = lower ∨ val = upper by simpa using hval) with rfl | rfl <;>
      apply abs_le.mpr <;> constructor <;> linarith
  have hends : ∀ hor ∈ ({hLo, hHi} : Set ℝ), ∀ ver ∈ ({vLo, vHi} : Set ℝ),
      ∀ ang ∈ ({2 * lo ^ 2 - 1, 2 * hi ^ 2 - 1} : Set ℝ), ∀ str ∈ ({sLo, sHi} : Set ℝ),
        |(hor + ver) + 2 * ang * (hor - ver) + str| ≤ cap := by
    intro hor hhor ver hver ang hang str hstr
    let left := 1 + 2 * ang
    let right := 1 - 2 * ang
    let center := left * ((hLo + hHi) / 2) + right * ((vLo + vHi) / 2) + (sLo + sHi) / 2
    let dx := left * (hor - (hLo + hHi) / 2)
    let dy := right * (ver - (vLo + vHi) / 2)
    let ds := str - (sLo + sHi) / 2
    have hx : |dx| ≤ |left| * ((hHi - hLo) / 2) := by
      dsimp only [dx]; rw [abs_mul]; gcongr; exact deviation hord.1 hhor
    have hy : |dy| ≤ |right| * ((vHi - vLo) / 2) := by
      dsimp only [dy]; rw [abs_mul]; gcongr; exact deviation hord.2.1 hver
    have hs : |ds| ≤ (sHi - sLo) / 2 := deviation hord.2.2 hstr
    calc
      _ = |center + dx + dy + ds| := by congr 1; dsimp [center, dx, dy, ds, left, right]; ring
      _ ≤ |center| + |dx| + |dy| + |ds| := by
        linarith only [abs_add_le (center + dx + dy) ds, abs_add_le (center + dx) dy,
          abs_add_le center dx]
      _ ≤ cap := (add_le_add (add_le_add (add_le_add le_rfl hx) hy) hs).trans (hprice ang hang)
  apply lintegral_frozen_cell_le_area cell horizontal vertical stretching _ hlo _ hends
  filter_upwards [hcell] with pt hp
  obtain ⟨hq, hr, hh, hv, hvel⟩ := hp
  refine ⟨hq, hh, hv, ⟨div_nonneg (inv_nonneg.mpr (strainWeight_pos _ hq).le) (sq_nonneg _),
    (inv_strainWeight_div_sq_le component hcomp hq).trans ?_⟩, hvel⟩
  exact div_le_div_of_nonneg_right hr (growTermCoeff_nonneg component (.inl 0))

end Boussinesq.BoundaryBlowup
