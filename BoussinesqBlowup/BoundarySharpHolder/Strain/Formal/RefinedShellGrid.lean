module

public import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.FirstShellSquare
public import Upstream.PDEAtlas.Analysis.Integration.PairedGrid
import Mathlib.Tactic

/-!
# The weighted strain charge on a refined parent

## Motivation
How does the finite neighbor of a singular strain cell enter the full rectangular sum?

## The idea
Bound the kernel by its upper numerator and lower radius on ordinary children. Integrate
the bottom pair together; its second child pays for the whole pair. Then sum the remaining
cells, first horizontally, without spending the neighbor twice.

## Main results
* `strain_refinedCell_le` (all): the pointwise inverse-height price times the child area.
* `integrableOn_strain_originRectangle` (all): the leading weight makes the kernel integrable.
* `integral_strain_le_analyticSquare` (all): the analytic square price in real integral units.
* `strain_refinedParent_le` (all): one ordered sum covers the entire origin parent.

## Relations
Uses `lintegral_strain_le_secondChild` and `PDE.Analysis.setIntegral_le_grid_of_first_pair`.
The first tagged mode of `VelocityModeParameters.far_shell_masses` needs these charges.

## What stays open
The physical knots, interval inverse-weight prices, singular slot and its computed reduction.
-/

public noncomputable section

open MeasureTheory PDE.Analysis Set Finset

namespace Boussinesq.BoundaryBlowup

private theorem ae_quadrant_originRectangle (width height : ℝ) :
    ∀ᵐ pt ∂volume.restrict (coordinateRectangle 0 width 0 height), pt ∈ quadrant := by
  have off (k : Fin 2) : ∀ᵐ pt : ℝ^2, pt k ≠ 0 := by
    apply ae_iff.mpr; simpa only [not_not] using volume_coordinate_eq k 0
  filter_upwards [ae_restrict_mem (measurableSet_coordinateRectangle ..),
    ae_restrict_of_ae (off 0), ae_restrict_of_ae (off 1)] with pt mem h₀ h₁
  exact ⟨lt_of_le_of_ne mem.1.1 h₀.symm, lt_of_le_of_ne mem.2.1 h₁.symm⟩

/-- The leading elliptic weight removes the logarithmic pole of the bare kernel. Its rectangle
bound gives finite integral without assuming continuity through either axis. -/
theorem integrableOn_strain_originRectangle {invWeight : ℝ^2 → ℝ} (hm : Measurable invWeight)
    (hw : ∀ pt, 0 ≤ invWeight pt) (lead : ∀ pt ∈ quadrant, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2)
    {width height : ℝ} (hx : 0 ≤ width) (hy : 0 ≤ height) :
    IntegrableOn (fun pt ↦ 4 * strainKernel pt * invWeight pt)
      (coordinateRectangle 0 width 0 height) := by
  have hq := ae_quadrant_originRectangle width height
  have meas : Measurable (fun pt ↦ 4 * strainKernel pt * invWeight pt) := by
    unfold strainKernel; fun_prop
  refine ⟨meas.aestronglyMeasurable, ?_⟩
  have cost := lintegral_strain_le_firstRectangle hx hy Subset.rfl hq (hq.mono lead)
  apply lt_of_le_of_lt _ (cost.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_mono_ae
  filter_upwards [hq] with pt pos
  have nn : 0 ≤ 4 * strainKernel pt * invWeight pt := by
    unfold strainKernel; have := pos.1; have := pos.2; have := hw pt; positivity
  exact le_of_eq (by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg nn])

/-- The square price for the signed real integral used by a grid sum. The weight gives
integrability, and positivity off two null lines identifies the real and lower integrals. -/
theorem integral_strain_le_analyticSquare {invWeight : ℝ^2 → ℝ} (hm : Measurable invWeight)
    (hw : ∀ pt, 0 ≤ invWeight pt) (lead : ∀ pt ∈ quadrant, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2)
    {side : ℝ} (hs : 0 ≤ side) : (∫ pt in coordinateRectangle 0 side 0 side,
      4 * strainKernel pt * invWeight pt) ≤ 16 / 25 * (√2 * side) ^ (5 / 2 : ℝ) := by
  have hq := ae_quadrant_originRectangle side side
  have bound := lintegral_strain_le_analyticSquare hs Subset.rfl hq (hq.mono lead)
  have nonneg : ∀ᵐ pt ∂volume.restrict (coordinateRectangle 0 side 0 side),
      0 ≤ 4 * strainKernel pt * invWeight pt := by
    filter_upwards [hq] with pt pos
    unfold strainKernel; have := pos.1; have := pos.2; have := hw pt; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_strain_originRectangle hm hw lead hs hs)
    nonneg] at bound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound

/-- The inverse-weight height on a child not meeting the pole multiplies the *ordinary*
kernel maximum. The axes cause no extra term in its area. -/
theorem strain_refinedCell_le {l u b v height : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hu : l ≤ u) (hv : b ≤ v) (sep : 0 < l ^ 2 + b ^ 2) (hh : 0 ≤ height)
    {invWeight : ℝ^2 → ℝ} (bound : ∀ᵐ pt ∂volume.restrict (coordinateRectangle l u b v),
      invWeight pt ≤ height) (hint : IntegrableOn (fun pt ↦ 4 * strainKernel pt * invWeight pt)
        (coordinateRectangle l u b v)) :
    ∫ pt in coordinateRectangle l u b v, 4 * strainKernel pt * invWeight pt ≤
      4 * u * v / (l ^ 2 + b ^ 2) ^ 2 * height * (u - l) * (v - b) := by
  let top := 4 * u * v / (l ^ 2 + b ^ 2) ^ 2 * height
  calc
    _ ≤ ∫ _ in coordinateRectangle l u b v, top := by
      apply integral_mono_ae hint (continuousOn_const.integrableOn_compact
        (isCompact_coordinateRectangle ..))
      filter_upwards [ae_restrict_mem (measurableSet_coordinateRectangle ..), bound]
        with pt mem paid
      obtain ⟨hx, hy⟩ := mem_coordinateRectangle.mp mem
      have xpos := hl.trans hx.1
      have ypos := hb.trans hy.1
      have radial := add_le_add (pow_le_pow_left₀ hl hx.1 2) (pow_le_pow_left₀ hb hy.1 2)
      have normSq : ‖pt‖ ^ 4 = (pt 0 ^ 2 + pt 1 ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
      have major : 4 * pt 0 * pt 1 / (pt 0 ^ 2 + pt 1 ^ 2) ^ 2 ≤
          4 * u * v / (l ^ 2 + b ^ 2) ^ 2 := by
        have upos := hl.trans hu
        have vpos := hb.trans hv
        apply div_le_div₀ (by positivity) _ (pow_pos sep _) (pow_le_pow_left₀ sep.le radial 2)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) hy.2 ypos (by positivity)
      dsimp only [top, strainKernel]
      rw [normSq, ← mul_div_assoc, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left paid (by positivity)).trans
        (mul_le_mul_of_nonneg_right major hh)
    _ = _ := by
      rw [setIntegral_coordinateRectangle hu hv continuousOn_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; dsimp [top]; ring

/-- The full ordered sum on an origin parent, with an arbitrary nonnegative first-slot
charge. The second child can pay for both cells because the inverse weight has the
leading square-root bound there; every other child uses its own ordinary height. -/
theorem strain_refinedParent_le {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (cols rows : ℕ) {step first : ℝ} (hs : 0 < step) (hf : 0 ≤ first)
    (hx₀ : x 0 = 0) (hy₀ : y 0 = 0) (hx₁ : x 1 = step) (hx₂ : x 2 = 2 * step) (hy₁ : y 1 = step)
    (height : ℕ → ℕ → ℝ) (hpos : ∀ i j, 0 ≤ height i j)
    (neighbor : step ^ (5 / 2 : ℝ) / 2 ≤ height 1 0)
    {invWeight : ℝ^2 → ℝ} (hm : Measurable invWeight) (hw : ∀ pt, 0 ≤ invWeight pt)
    (lead : ∀ pt ∈ quadrant, invWeight pt ≤ √(pt 0) * ‖pt‖ ^ 2)
    (caps : ∀ i < 2 + cols, ∀ j < 1 + rows, 2 ≤ i ∨ 1 ≤ j →
      ∀ᵐ pt ∂volume.restrict (coordinateRectangle (x i) (x (i + 1)) (y j) (y (j + 1))),
        invWeight pt ≤ height i j) :
    let price := fun i j ↦ if i = 0 ∧ j = 0 then first else
      4 * x (i + 1) * y (j + 1) / (x i ^ 2 + y j ^ 2) ^ 2 * height i j *
        (x (i + 1) - x i) * (y (j + 1) - y j)
    (∫ pt in coordinateRectangle (x 0) (x (2 + cols)) (y 0) (y (1 + rows)),
      4 * strainKernel pt * invWeight pt) ≤
        ∑ j ∈ range (1 + rows), ∑ i ∈ range (2 + cols), price i j := by
  intro price
  have hint : IntegrableOn (fun pt ↦ 4 * strainKernel pt * invWeight pt)
      (coordinateRectangle (x 0) (x (2 + cols)) (y 0) (y (1 + rows))) := by
    rw [hx₀, hy₀]
    exact integrableOn_strain_originRectangle hm hw lead
      (hx₀ ▸ hx.monotone (Nat.zero_le _)) (hy₀ ▸ hy.monotone (Nat.zero_le _))
  apply setIntegral_le_grid_of_first_pair hx.monotone hy.monotone cols rows price hint
  · let cell := coordinateRectangle (x 0) (x 2) (y 0) (y 1)
    have hsub : cell ⊆ coordinateRectangle 0 (2 * step) 0 step := by simp [cell, hx₀, hy₀, hx₂, hy₁]
    have hq : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant := by
      simpa [cell, hx₀, hy₀] using ae_quadrant_originRectangle (x 2) (y 1)
    have si := hint.mono_set (coordinateRectangle_mono le_rfl
      (hx.monotone (show 2 ≤ 2 + cols by omega)) le_rfl (hy.monotone (show 1 ≤ 1 + rows by omega)))
    have nonneg : ∀ᵐ pt ∂volume.restrict cell, 0 ≤ 4 * strainKernel pt * invWeight pt := by
      filter_upwards [hq] with pt pos
      unfold strainKernel; have := pos.1; have := pos.2; have := hw pt; positivity
    have bound := lintegral_strain_le_secondChild hs.le hsub hq (hq.mono lead) neighbor
    rw [← ofReal_integral_eq_lintegral_ofReal si nonneg] at bound
    have posPrice : 0 ≤ 8 * height 1 0 := mul_nonneg (by norm_num) (hpos ..)
    have paid := (ENNReal.ofReal_le_ofReal_iff posPrice).mp bound
    apply paid.trans
    simp only [price, ↓reduceIte, Nat.reduceEqDiff, false_and, and_self, Nat.reduceAdd,
      Nat.zero_add, hy₀, hx₁, hx₂, hy₁, zero_pow, OfNat.ofNat_ne_zero, ne_eq,
      not_false_eq_true, add_zero, sub_zero]
    field_simp
    nlinarith [mul_nonneg hf (sq_nonneg (step ^ 2))]
  · intro i hi j hj rest
    have xnon : 0 ≤ x i := hx₀ ▸ hx.monotone (Nat.zero_le i)
    have ynon : 0 ≤ y j := hy₀ ▸ hy.monotone (Nat.zero_le j)
    have sep : 0 < x i ^ 2 + y j ^ 2 := by
      rcases rest with xi | yj
      · have xp := hx (show 0 < i by omega); rw [hx₀] at xp; positivity
      · have yp := hy (show 0 < j by omega); rw [hy₀] at yp; positivity
    have hn : ¬(i = 0 ∧ j = 0) := by omega
    rw [show price i j = _ from ite_eq_right hn]
    apply strain_refinedCell_le xnon ynon (hx.monotone i.le_succ) (hy.monotone j.le_succ) sep
      (hpos i j) (caps i hi j hj rest)
    exact hint.mono_set (coordinateRectangle_mono (hx.monotone (Nat.zero_le i))
      (hx.monotone (by omega)) (hy.monotone (Nat.zero_le j)) (hy.monotone (by omega)))

end Boussinesq.BoundaryBlowup
