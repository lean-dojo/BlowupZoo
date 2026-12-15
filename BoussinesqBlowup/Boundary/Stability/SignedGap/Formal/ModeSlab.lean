module

public import Upstream.PDEAtlas.Analysis.Integration.SymmetricTaylorMoments
public import BoussinesqBlowup.Boundary.Interfaces.Constants

/-!
# Stopped cubic prices for a mode on one time interval

## Motivation
Does a time-dependent coefficient invalidate the four cubic-in-time weights?

## The idea
Take absolute values before integrating. The four prices are the integrals of the absolute
centered Taylor monomials; odd terms do not disappear. A bounded history can change sign or
stop inside a slab without exceeding those prices.

## Main results
* `modeCubic_stopped_price` (all): a bounded history times the cubic costs at most the four
  positive moments of the full slab.

## Relations
Uses `PDE.Analysis.integral_abs_le_taylorMoments`; the coefficients may be the height or
horizontal slope of the corrected mode priced by `strainFlowTerm_omega_cellSlope`.

## What stays open
The derivative coefficient tables for each included slab, the outer corrections and the margin.
-/

public noncomputable section

open MeasureTheory Set

namespace Boussinesq.BoundaryBlowup

/-- On a stopped time slab the absolute integral of a corrected cubic times a bounded
history uses the same four positive prices as the full slab. Coefficients are derivatives
in normalized time, not divided differences with the factorial already applied. -/
theorem modeCubic_stopped_price (coeff price : Fin 4 → ℝ) (history : ℝ → ℝ)
    {left right height : ℝ} (hl : -((modeSlabMoment 0 : ℝ) / 2) ≤ left) (hlr : left ≤ right)
    (hr : right ≤ ((modeSlabMoment 0 : ℝ) / 2)) (hh : 0 ≤ height)
    (hc : ∀ i, |coeff i| ≤ price i) (hw : ∀ s ∈ Icc left right, |history s| ≤ height) :
    let term := fun (s : ℝ) (i : Fin 4) ↦ coeff i * (s ^ (i : ℕ) / (i : ℕ).factorial)
    let density := fun s ↦ history s * ∑ i, term s i
    IntervalIntegrable density volume left right →
    (∫ s in left..right, |density s|) ≤ ∑ i, (height * price i) * (modeSlabMoment i : ℝ) := by
  intro term density hg
  have moment (i : Fin 4) : 2 * ((modeSlabMoment 0 : ℝ) / 2) ^ ((i : ℕ) + 1) /
      ((i : ℕ) + 1 : ℝ) / (i : ℕ).factorial = (modeSlabMoment i : ℝ) := by
    fin_cases i <;> norm_num [modeSlabMoment, Nat.factorial]
  refine le_trans ?_ (le_of_eq (Finset.sum_congr rfl fun i _ ↦
    congrArg (fun k : ℝ ↦ (height * price i) * k) (moment i)))
  apply PDE.Analysis.integral_abs_le_taylorMoments (fun i : Fin 4 ↦ (i : ℕ)) hl hlr hr hg
    (fun i ↦ mul_nonneg hh ((abs_nonneg _).trans (hc i)))
  intro s hs
  change |history s * ∑ i, term s i| ≤ _
  rw [abs_mul]
  refine (mul_le_mul (hw s hs) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hh).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show |term s i| = |coeff i| * (|s| ^ (i : ℕ) / (i : ℕ).factorial) by
    simp [term, abs_mul, abs_div, abs_pow], mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc i) (by positivity)) hh

end Boussinesq.BoundaryBlowup
