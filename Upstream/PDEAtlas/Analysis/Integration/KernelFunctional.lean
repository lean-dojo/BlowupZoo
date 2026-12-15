module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Linear integration against a kernel

## Motivation

How can an integral functional act linearly on all sources without assigning the totalized
integral to sources outside its convergence domain?

## The idea

Integrate on the subspace of sources with integrable kernel product, then extend linearly.
On a finite cover, bound the product on each cell before summing its nonnegative integral.

## Main results

* `exists_linearMap_integral_mul` (all): an extension agreeing on every integrable product.
* `integral_mul_of_cell_bounds` (all): absolute convergence and a bound from weighted cell rows.
* `integral_pair_le_of_cell_bounds` (all): price the difference of two convergent pairings.
* `normalized_pair_le_of_corrected_pairings` (all): pay a signed correction once.
* `integral_product_difference_le_min_moments` (all): the cheaper of two moment prices.
* `norm_setIntegral_le_of_vanishes_off` (all): localization of a uniform norm bound.

## Relations

Uses `LinearMap.exists_extend` and `MeasureTheory.lintegral_iUnion_le`.

## What stays open

The extension outside the convergence domain is not specified or used.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PDE.Analysis

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Integration against `kernel` on its entire convergence domain admits a total linear
extension. Only the restriction to that domain is prescribed. -/
theorem exists_linearMap_integral_mul (kernel : α → ℝ) :
    ∃ pairing : (α → ℝ) →ₗ[ℝ] ℝ, ∀ source : α → ℝ,
      Integrable (fun y ↦ source y * kernel y) μ →
        pairing source = ∫ y, source y * kernel y ∂μ := by
  let domain : Submodule ℝ (α → ℝ) :=
    { carrier := {source | Integrable (fun y ↦ source y * kernel y) μ}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by simpa [add_mul, Pi.add_def] using hf.add hg
      smul_mem' := fun c {f} hf ↦ by simpa [mul_assoc] using hf.const_mul c }
  let integralMap : domain →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ y, f.val y * kernel y ∂μ
      map_add' := fun f g ↦ by simpa [add_mul] using integral_add f.property g.property
      map_smul' := fun c f ↦ by simp [mul_assoc, integral_const_mul] }
  obtain ⟨pairing, heq⟩ := integralMap.exists_extend
  exact ⟨pairing, fun f hf ↦ LinearMap.congr_fun heq ⟨f, hf⟩⟩

/-- Cell budgets for the absolute kernel divided by the cell's source weight imply both
absolute convergence and the bound for the signed integral. Disjointness is not required. -/
theorem integral_mul_of_cell_bounds {ι : Type*} [Fintype ι] {region : Set α}
    (cell : ι → Set α) (cover : region ⊆ ⋃ i, cell i) {source kernel : α → ℝ}
    (meas : AEStronglyMeasurable (fun y ↦ source y * kernel y) (μ.restrict region))
    (weight : ι → α → ℝ) (energy budget : ι → ℝ) (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂μ.restrict (cell i), 0 < weight i y ∧ |source y| * weight i y ≤ energy i)
    (hb : ∀ i, ∫⁻ y in cell i, ENNReal.ofReal (|kernel y| / weight i y) ∂μ ≤
      ENNReal.ofReal (budget i)) :
    IntegrableOn (fun y ↦ source y * kernel y) region μ ∧
      ‖∫ y in region, source y * kernel y ∂μ‖ₑ ≤ ∑ i, ENNReal.ofReal (energy i) *
        ENNReal.ofReal (budget i) := by
  have bound : ∫⁻ y in region, ‖source y * kernel y‖ₑ ∂μ ≤
      ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
    apply (lintegral_mono_set cover).trans
    apply (lintegral_iUnion_le cell _).trans
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    apply le_trans (b := ∫⁻ y in cell i, ENNReal.ofReal (energy i) *
      ENNReal.ofReal (|kernel y| / weight i y) ∂μ)
    · apply lintegral_mono_ae
      filter_upwards [hw i] with y hy
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (he i), abs_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_assoc', le_div_iff₀ hy.1, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hb i
  exact ⟨⟨meas, bound.trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩,
    (eNorm_integral_le_lintegral_eNorm _).trans bound⟩

/-- For two convergent pairings of the same source, price the difference kernel on each cell
before taking an absolute value. One coefficient may vanish for a one-point estimate. -/
theorem integral_pair_le_of_cell_bounds {ι : Type*} [Fintype ι] {region : Set α}
    {source left right : α → ℝ} (hl : IntegrableOn (fun y ↦ source y * left y) region μ)
    (hr : IntegrableOn (fun y ↦ source y * right y) region μ) (a b : ℝ)
    (cell : ι → Set α) (cover : region ⊆ ⋃ i, cell i) (weight : ι → α → ℝ)
    {energy budget : ι → ℝ} (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂μ.restrict (cell i), 0 < weight i y ∧ |source y| * weight i y ≤ energy i)
    (hb : ∀ i, ∫⁻ y in cell i, ENNReal.ofReal (|a * left y - b * right y| / weight i y) ∂μ ≤
      ENNReal.ofReal (budget i)) :
    ‖a * (∫ y in region, source y * left y ∂μ) - b * (∫ y in region, source y * right y ∂μ)‖ₑ ≤
      ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
  have eqv : (fun y ↦ source y * (a * left y - b * right y)) =
      fun y ↦ a * (source y * left y) - b * (source y * right y) := by funext y; ring
  have hm := ((hl.const_mul a).sub (hr.const_mul b)).aestronglyMeasurable
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hl.const_mul _) (hr.const_mul _),
    ← eqv]
  exact (integral_mul_of_cell_bounds μ cell cover (eqv ▸ hm) weight energy budget he hw hb).2

/-- Normalize a pair after removing a signed correction at each endpoint. Only the remaining
difference kernel is charged on the cells; the correction is paid once, at its own scale. -/
theorem normalized_pair_le_of_corrected_pairings {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) {Q : Set X} {ω K J : X → ℝ} {u v s t scale d : ℝ}
    (hs : 0 < scale) (hd : 0 < d) (ix : IntegrableOn (fun y ↦ ω y * K y) Q μ)
    (iz : IntegrableOn (fun y ↦ ω y * J y) Q μ)
    (rx : u + s / scale = ∫ y in Q, ω y * K y ∂μ)
    (rz : v + t / scale = ∫ y in Q, ω y * J y ∂μ)
    {corr : ℝ≥0∞} (hc : ENNReal.ofReal (|s - t| / (scale * d)) ≤ corr)
    (cell : ι → Set X) (cover : Q ⊆ ⋃ i, cell i) (weight : ι → X → ℝ)
    {energy budget : ι → ℝ} (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂μ.restrict (cell i), 0 < weight i y ∧ |ω y| * weight i y ≤ energy i)
    (hb : ∀ i, ∫⁻ y in cell i, ENNReal.ofReal (|(K y - J y) / d| / weight i y) ∂μ ≤
      ENNReal.ofReal (budget i)) : ENNReal.ofReal (|u - v| / d) ≤
      corr + ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
  have hcell := integral_pair_le_of_cell_bounds μ ix iz (1 / d) (1 / d) cell cover weight he hw
    (by simpa only [one_div, ← div_eq_inv_mul, ← sub_div] using hb)
  rw [← rx, ← rz] at hcell
  have hsplit : (u - v) / d = -((s - t) / (scale * d)) +
      ((1 / d) * (u + s / scale) - (1 / d) * (v + t / scale)) := by ring
  rw [← abs_of_pos hd, ← abs_div, ← Real.eNorm_eq_ofReal_abs, hsplit]
  apply (eNorm_add_le _ _).trans (add_le_add _ hcell)
  simpa only [eNorm_neg, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos (mul_pos hs hd)] using hc

/-- Subtract on the same integration domain before estimating. One term uses the difference
of the two sources; only the coefficient difference is charged against a pointwise envelope. -/
theorem integral_product_difference_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K A B F G E : X → ℝ} {L : ℝ}
    (hx : Integrable (fun s ↦ K s * A s * F s) μ)
    (hz : Integrable (fun s ↦ K s * B s * G s) μ)
    (hi : Integrable (fun s ↦ |K s * B s|) μ)
    (hj : Integrable (fun s ↦ |K s * (A s - B s)| * E s) μ)
    (hd : ∀ᵐ s ∂μ, |F s - G s| ≤ L) (he : ∀ᵐ s ∂μ, |F s| ≤ E s) :
    |(∫ s, K s * A s * F s ∂μ) - ∫ s, K s * B s * G s ∂μ| ≤
      L * (∫ s, |K s * B s| ∂μ) + ∫ s, |K s * (A s - B s)| * E s ∂μ := by
  rw [← integral_sub hx hz, ← integral_const_mul, ← integral_add (hi.const_mul L) hj]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hx.sub hz).norm
    ((hi.const_mul L).add hj) ?_)
  filter_upwards [hd, he] with s hs ht
  change |K s * A s * F s - K s * B s * G s| ≤ _
  rw [show K s * A s * F s - K s * B s * G s = K s * B s * (F s - G s) +
    K s * (A s - B s) * F s by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul, Pi.add_apply]
  calc
    _ ≤ |K s| * |B s| * L + |K s| * |A s - B s| * E s := by gcongr
    _ = _ := by ring

/-- A moving monomial may use the smaller of the common-source price and the separate endpoint
prices. Only the bare kernel and the two source moments need to be integrable. -/
theorem integral_product_difference_le_min_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K A B F G : X → ℝ} {a b c L : ℝ} (hL : 0 ≤ L) (hmA : AEStronglyMeasurable A μ)
    (hmB : AEStronglyMeasurable B μ) (hK : Integrable K μ)
    (hF : Integrable (fun s ↦ K s * F s) μ) (hG : Integrable (fun s ↦ K s * G s) μ)
    (ha : ∀ᵐ s ∂μ, |A s| ≤ a) (hb : ∀ᵐ s ∂μ, |B s| ≤ b)
    (hc : ∀ᵐ s ∂μ, |A s - B s| ≤ c) (hd : ∀ᵐ s ∂μ, |F s - G s| ≤ L) :
    |(∫ s, K s * A s * F s ∂μ) - ∫ s, K s * B s * G s ∂μ| ≤
      min (L * (b * ∫ s, |K s| ∂μ) + c * ∫ s, |K s * F s| ∂μ)
        (a * (∫ s, |K s * F s| ∂μ) + b * ∫ s, |K s * G s| ∂μ) := by
  have bound {Q P : X → ℝ} {M : ℝ} (hP : Integrable P μ) (hQ : AEStronglyMeasurable Q μ)
      (hM : ∀ᵐ s ∂μ, |Q s| ≤ M) : Integrable (fun s ↦ Q s * P s) μ ∧
        (∫ s, |Q s * P s| ∂μ) ≤ M * ∫ s, |P s| ∂μ := by
    have hi := hP.bdd_mul hQ hM
    refine ⟨hi, ?_⟩
    rw [← integral_const_mul]
    apply integral_mono_ae hi.abs (hP.abs.const_mul M)
    filter_upwards [hM] with s hs
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  obtain ⟨ix, ax⟩ := bound hF hmA ha
  obtain ⟨iz, az⟩ := bound hG hmB hb
  obtain ⟨ik, ak⟩ := bound hK hmB hb
  obtain ⟨ij, aj⟩ := bound hF (hmA.sub hmB) hc
  simp only [Pi.sub_apply] at ij aj
  have first := integral_product_difference_le (K := K) (A := A) (B := B) (F := F) (G := G)
    (E := fun s ↦ |F s|) (by simpa only [mul_left_comm, mul_assoc, mul_comm] using ix)
    (by simpa only [mul_left_comm, mul_assoc, mul_comm] using iz)
    (by simpa only [mul_comm] using ik.abs)
    (by simpa only [abs_mul, mul_left_comm, mul_assoc, mul_comm] using ij.abs) hd (.of_forall
      fun _ ↦ le_rfl)
  apply le_min
  · apply first.trans
    apply add_le_add (mul_le_mul_of_nonneg_left _ hL) _
    · simpa only [mul_comm] using ak
    · simpa only [abs_mul, mul_left_comm, mul_assoc, mul_comm] using aj
  · apply (abs_sub _ _).trans
    apply add_le_add (abs_integral_le_integral_abs.trans _) (abs_integral_le_integral_abs.trans _)
    · simpa only [mul_left_comm, mul_assoc, mul_comm] using ax
    · simpa only [mul_left_comm, mul_assoc, mul_comm] using az

/-- Bound a restricted integral by a uniform bound times the volume of an enclosing set.
Only vanishing off that set inside the integration domain is required. -/
theorem norm_setIntegral_le_of_vanishes_off {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {Ω D : Set X} (hΩ : MeasurableSet Ω)
    (hD : μ D < ⊤) {F : X → E} {C : ℝ} (hC : 0 ≤ C)
    (hoff : ∀ x ∈ Ω, x ∉ D → F x = 0) (hon : ∀ x ∈ Ω ∩ D, ‖F x‖ ≤ C) :
    ‖∫ x in Ω, F x ∂μ‖ ≤ C * μ.real D := by
  have hi : Ω ∩ D ⊆ D := inter_subset_right
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ (inter_subset_left (t := D)) (by
    intro x hx; exact hoff x hx.1 (fun h ↦ hx.2 ⟨hx.1, h⟩))]
  exact (norm_setIntegral_le_of_norm_le_const ((measure_mono hi).trans_lt hD) hon).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono hi hD.ne) hC)

end PDE.Analysis
