module

public import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.EllipticPairing
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional
import Mathlib.Tactic

/-!
# The accumulated far coefficient on the source square

## Motivation
Which part of the evolution source contributes to the far coefficient in Part II §3.6?

## The idea
The first kernel starts at threshold zero, not at the first interpolation radius. The
successive square-ring differences are nonnegative in the quadrant and telescope before
integration. Their absolute masses partition one integral; their signed pairings can cancel.
The first tag can replace a block of raw cell prices by weighted prices of the same source.

## Main results
* `VelocityModeParameters.far_shell_masses` (all): the exact total absolute mass, and the
  signed integral bound from any table of upper prices for the individual signed pairings.
* `VelocityModeParameters.far_signed_le_tagged_cells` (all): the mixed coefficient from the
  raw and elliptic-weighted cell heights, with one normalization after summation.

## Relations
Uses `VelocityModeParameters.farKernel` and `VelocityModeParameters.integrableOn_mul_farKernel`.
The far coefficient, unlike the near observation, uses no improved quartic moment.

## What stays open
Binding the accumulated source heights and accepted kernel quadratures to physical cells.
-/

public section

open MeasureTheory

namespace Boussinesq.BoundaryBlowup

/-- The square of the last threshold contains all the source mass priced by the far modes.
The physical signed coefficient costs at most the sum of their absolute pairings, without
using the boundary or quartic modes. The two global truncated levels need not be integrable. -/
theorem VelocityModeParameters.far_shell_masses (p : VelocityModeParameters)
    (radii : p.HasIncreasingRadii) (active : 0 < p.farCount) {source : ℝ^2 → ℝ}
    (meas : AEStronglyMeasurable source (volume.restrict quadrant))
    (finite : weightedNorm source ellipticWeight < ⊤) :
    let weight := fun y : ℝ^2 ↦ if max (y 0) (y 1) < p.radius (Fin.last p.farCount)
      then (4 / Real.pi) * strainKernel y else 0
    (∑ i, ∫ y in quadrant, |source y * p.farKernel i y|) =
      (∫ y in quadrant, |source y| * weight y) ∧
    (∀ price : Fin p.farCount → ℝ, (∀ i, |∫ y in quadrant, source y * p.farKernel i y| ≤ price i) →
      |∫ y in quadrant, source y * weight y| ≤ ∑ i, price i) := by
  intro weight
  have pieces (i : Fin p.farCount) := p.integrableOn_mul_farKernel i meas finite
  have total (y : ℝ^2) (hy : y ∈ quadrant) : ∑ i, p.farKernel i y = weight y := by
    let level (j : Fin (p.farCount + 1)) :=
      truncatedStrainKernel (if j.val = 0 then 0 else p.radius j) y
    have form (i : Fin p.farCount) : p.farKernel i y = level i.succ - level i.castSucc := by
      simp only [farKernel, level, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Fin.val_castSucc]
    have telescope : ∑ i : Fin p.farCount, (level i.succ - level i.castSucc) =
        level (Fin.last p.farCount) - level 0 := by
      rw [Finset.sum_sub_distrib]
      linarith only [Fin.sum_univ_succ level, Fin.sum_univ_castSucc level]
    rw [Finset.sum_congr rfl (fun i _ ↦ form i), telescope]
    have origin : 0 ≤ max (y 0) (y 1) := hy.1.le.trans (le_max_left ..)
    simp only [level, Fin.val_last, ne_of_gt active, ite_false, Fin.val_zero, ite_true,
      truncatedStrainKernel, origin, weight]
    by_cases inside : max (y 0) (y 1) < p.radius (Fin.last p.farCount)
    · simp [inside, not_le.mpr inside]
    · simp [inside, le_of_not_gt inside]
  have pos (i : Fin p.farCount) (y : ℝ^2) (hy : y ∈ quadrant) : 0 ≤ p.farKernel i y := by
    have chain : (if i.val = 0 then 0 else p.radius i.castSucc) ≤ p.radius i.succ := by
      split_ifs
      · exact radii.pos.le.trans (radii.strictMono.monotone (Fin.zero_le _))
      · exact (radii.strictMono i.castSucc_lt_succ).le
    have kernel : 0 ≤ strainKernel y := div_nonneg (mul_nonneg hy.1.le hy.2.le) (by positivity)
    have upper : -(4 / Real.pi) * strainKernel y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity) kernel
    let start := if i.val = 0 then 0 else p.radius i.castSucc
    change 0 ≤ truncatedStrainKernel (p.radius i.succ) y - truncatedStrainKernel start y
    unfold truncatedStrainKernel
    by_cases hi : p.radius i.succ ≤ max (y 0) (y 1)
    · simp only [hi, ite_true, show start ≤ _ from chain.trans hi, sub_self, le_refl]
    · split_ifs <;> linarith
  have signed : (∫ y in quadrant, source y * weight y) =
      ∑ i, ∫ y in quadrant, source y * p.farKernel i y := by
    rw [← integral_finsetSum _ fun i _ ↦ pieces i]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_quadrant.measurableSet] with y hy
    rw [← total y hy, Finset.mul_sum]
  constructor
  · rw [← integral_finsetSum _ fun i _ ↦ (pieces i).abs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_quadrant.measurableSet] with y hy
    simp only [abs_mul, abs_of_nonneg (pos _ y hy), ← Finset.mul_sum, total y hy]
  · intro price cap
    rw [signed]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ cap i)

/-- The far mixed coefficient costs the raw cell heights times the unnormalized kernel
masses, except on marked cells of the first tag, which use the weighted height and inverse
weight together. Localize the same source to its support, integrate each selected price,
then telescope the tags. Overlapping cells may overpay; no disjointness is needed. -/
theorem VelocityModeParameters.far_signed_le_tagged_cells (p : VelocityModeParameters)
    (radii : p.HasIncreasingRadii) (active : 0 < p.farCount) {source : ℝ^2 → ℝ}
    (meas : AEStronglyMeasurable source (volume.restrict quadrant))
    (finite : weightedNorm source ellipticWeight < ⊤) {Cell : Type*} [Fintype Cell]
    (cell : Cell → Set (ℝ^2)) (near : Cell → Bool) (weight : ℝ^2 → ℝ)
    (raw weighted : Cell → ℝ) (mass : Fin p.farCount → Cell → ℝ)
    (support : ∀ᵐ y ∂volume.restrict quadrant, y ∉ ⋃ c, cell c → source y = 0)
    (raw₀ : ∀ c, 0 ≤ raw c) (weighted₀ : ∀ c, 0 ≤ weighted c)
    (mass₀ : ∀ i c, 0 ≤ mass i c)
    (rawCap : ∀ c, ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c), |source y| ≤ raw c)
    (weightedCap : ∀ c, near c = true → ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c),
      0 < weight y ∧ |source y| * weight y ≤ weighted c) :
    let useWeight := fun (i : Fin p.farCount) c ↦ i.val = 0 ∧ near c = true
    let height := fun i c ↦ if useWeight i c then weighted c else raw c
    (∀ i c, ∫⁻ y in cell c, ENNReal.ofReal (|Real.pi * p.farKernel i y| /
      (if useWeight i c then weight y else 1)) ∂volume.restrict quadrant ≤
      ENNReal.ofReal (mass i c)) →
    |∫ y in quadrant, source y * (if max (y 0) (y 1) < p.radius (Fin.last p.farCount)
      then (4 / Real.pi) * strainKernel y else 0)| ≤
      (∑ i, ∑ c, height i c * mass i c) / Real.pi := by
  intro useWeight height kernelCap
  have hheight (i c) : 0 ≤ height i c := by
    dsimp only [height]; split <;> first | exact weighted₀ c | exact raw₀ c
  rw [Finset.sum_div]
  apply (p.far_shell_masses radii active meas finite).2
  intro i
  let μ := volume.restrict quadrant
  let selected := fun c (y : ℝ^2) ↦ if useWeight i c then weight y else 1
  have bound (c) : ∀ᵐ y ∂μ.restrict (cell c),
      0 < selected c y ∧ |source y| * selected c y ≤ height i c := by
    by_cases use : useWeight i c
    · simpa [selected, height, use] using weightedCap c use.2
    · simpa [selected, height, use] using rawCap c
  have scaled (y) : source y * (Real.pi * p.farKernel i y) =
      Real.pi * (source y * p.farKernel i y) := by ring
  have hm := ((p.integrableOn_mul_farKernel i meas finite).const_mul Real.pi).aestronglyMeasurable
  have hc := (PDE.Analysis.integral_mul_of_cell_bounds μ cell Set.Subset.rfl
    (source := source) (kernel := fun y ↦ Real.pi * p.farKernel i y)
    (by simpa only [scaled] using hm.restrict) selected (height i) (mass i) (hheight i)
    bound (kernelCap i)).2
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [support] with y hy using fun hout ↦ by rw [hy hout, zero_mul]),
    Real.eNorm_eq_ofReal_abs] at hc
  have nonneg (c) : 0 ≤ height i c * mass i c := mul_nonneg (hheight i c) (mass₀ i c)
  simp_rw [← ENNReal.ofReal_mul (hheight i _)] at hc
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ nonneg c)] at hc
  have hr := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun c _ ↦ nonneg c)).mp hc
  simp_rw [scaled] at hr
  rw [integral_const_mul, abs_mul, abs_of_pos Real.pi_pos, mul_comm] at hr
  exact (le_div_iff₀ Real.pi_pos).2 hr

end Boussinesq.BoundaryBlowup
