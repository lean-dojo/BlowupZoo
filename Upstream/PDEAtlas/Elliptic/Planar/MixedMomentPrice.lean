module

public import Upstream.PDEAtlas.Elliptic.Planar.MixedMomentCell
import Upstream.PDEAtlas.Elliptic.Planar.HessianMomentScale
import PDE.Analysis.Integration.Rectangle.Grid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Four-endpoint prices for the mixed active moment

## Motivation
How can one check an unsigned cell by rational endpoint arithmetic even across its sign ray?

## The idea
Away from the diagonal, take the absolute mixed difference of a rational primitive. Split
an overlapping rectangle into four such strips and a diagonal square. Only the latter has a
logarithm, which can be enclosed to any desired order by the odd-power logarithmic series.

## Main results
* `mixedActiveMass_fixed` (all): the single corner price on either side of the diagonal.
* `mixedActiveMass_crossing` (all): the exact strip and square decomposition.
* `mixedActiveMass_square_mem` (all): a rational enclosure for the square term.
* `mixedActiveMass_le_cellUpper` (all): one upper price for all four-endpoint configurations.

## Relations
Uses `setIntegral_abs_mixed_active_rectangle_endpoints` and `Real.log_div_le_sum_range_add`.

## What stays open
Neither the other moment densities nor the weighted assembly are priced by this one row.
-/

public noncomputable section

open MeasureTheory Set PDE PDE.Common PDE.Analysis

namespace PotentialTheory.Planar

/-- Unnormalized mass of the first active mixed moment on a closed cell. -/
def mixedActiveMass (a b c d : ℝ) : ℝ :=
  let K := hessianKernel 0 1
  ∫ z in coordinateRectangle a b c d, |K z + z 0 * partialDeriv 0 K z|

/-- The absolute mixed difference of the rational two-variable primitive. -/
def mixedActiveFixedPrice (a b c d : ℝ) : ℝ :=
  |cornerSum (fun p q ↦ -p ^ 2 / (2 * (p ^ 2 + q ^ 2))) a b c d|

/-- On a fixed-sign rectangle the signed primitive loses nothing after taking its absolute
value. A vertical null strip also has this price, even if it crosses the ray. -/
theorem mixedActiveMass_fixed {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) (away : 0 < a ∨ 0 < c) (side : b ≤ c ∨ d ≤ a ∨ a = b) :
    mixedActiveMass a b c d = mixedActiveFixedPrice a b c d := by
  let A := fun p q : ℝ ↦ -p ^ 2 / (2 * (p ^ 2 + q ^ 2))
  have h := setIntegral_abs_mixed_active_rectangle_endpoints ha hab hc hcd away
  change mixedActiveMass a b c d = 2 * ((A a _ - A a c) + (Real.log _ - Real.log _) / 4 +
    (A b d - A b _)) - (A a d - A a c) - (A b d - A b c) at h
  have nonneg : 0 ≤ mixedActiveMass a b c d := integral_nonneg (fun _ ↦ abs_nonneg _)
  change mixedActiveMass a b c d = |A b d - A a d - A b c + A a c|
  rw [← abs_of_nonneg nonneg, h]
  rcases side with above | below | rfl
  · simp only [max_eq_left (hab.trans above), max_eq_left above, min_eq_right hcd, sub_self,
      zero_div, add_zero, zero_add]; congr 1; ring
  · simp only [min_eq_left (below.trans (le_max_right ..)),
      min_eq_left ((below.trans hab).trans (le_max_right ..)), sub_self, zero_div, add_zero]
    rw [← abs_neg (A b d - A a d - A b c + A a c)]; congr 1; ring
  · simp only [sub_self, zero_div]; congr 1; ring

/-- The two triangular masses on a diagonal square sum rather than cancel. -/
theorem mixedActiveMass_square {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mixedActiveMass a b a b =
      ((Real.log b - Real.log a) - (b ^ 2 - a ^ 2) / (b ^ 2 + a ^ 2)) / 2 := by
  have hb := ha.trans_le hab
  have hD : 0 < a ^ 2 + b ^ 2 := by positivity
  have haa : 0 < a ^ 2 + a ^ 2 := by positivity
  have hbb : 0 < b ^ 2 + b ^ 2 := by positivity
  unfold mixedActiveMass
  rw [setIntegral_abs_mixed_active_rectangle_endpoints ha.le hab ha.le hab (.inl ha)]
  simp only [max_self, min_eq_right hab, max_eq_right hab, min_self, sub_self, zero_add, add_zero]
  rw [add_comm (b ^ 2) (a ^ 2)]
  field_simp [haa.ne', hbb.ne', hD.ne']; ring

/-- Cut out the common square. Either long outside strip is fixed-sign or has zero width;
both strips in the middle column already lie on one side of the sign ray. -/
theorem mixedActiveMass_crossing {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (away : 0 < a ∨ 0 < c) (overlap : max a c ≤ min b d) :
    let s := max a c
    let t := min b d
    mixedActiveMass a b c d = mixedActiveFixedPrice a s c d + mixedActiveFixedPrice t b c d +
      mixedActiveFixedPrice s t c s + mixedActiveFixedPrice s t t d + mixedActiveMass s t s t := by
  intro s t
  have has : a ≤ s := le_max_left ..
  have hcs : c ≤ s := le_max_right ..
  have htb : t ≤ b := min_le_left ..
  have htd : t ≤ d := min_le_right ..
  have hs : 0 < s := lt_max_iff.mpr away
  have ht := hs.trans_le overlap
  have hcd := hcs.trans (overlap.trans htd)
  have hf := (integrableOn_hessianKernel_moments_of_isCompact 0 1 0 0 0
    (isCompact_coordinateRectangle a b c d) (by
      intro h
      rcases away with hpos | hpos
      · exact hpos.not_ge (mem_coordinateRectangle.mp h).1.1
      · exact hpos.not_ge (mem_coordinateRectangle.mp h).2.1)).1
  let f := fun z : ℝ^2 ↦ |hessianKernel 0 1 z + z 0 * partialDeriv 0 (hessianKernel 0 1) z|
  change IntegrableOn f (coordinateRectangle a b c d) at hf
  have h₁ := setIntegral_coordinateRectangle_split_left has (overlap.trans htb) hf
  have h₂ := setIntegral_coordinateRectangle_split_left overlap htb
    (hf.mono_set (coordinateRectangle_mono has le_rfl le_rfl le_rfl))
  have h₃ := setIntegral_coordinateRectangle_split_right hcs (overlap.trans htd)
    (hf.mono_set (coordinateRectangle_mono has htb le_rfl le_rfl))
  have h₄ := setIntegral_coordinateRectangle_split_right overlap htd
    (hf.mono_set (coordinateRectangle_mono has htb hcs le_rfl))
  rw [← mixedActiveMass_fixed ha has hc hcd away (by
        rcases le_total a c with h | h
        · exact .inl (max_eq_right h).le
        · exact .inr (.inr (max_eq_left h).symm)),
    ← mixedActiveMass_fixed ht.le htb hc hcd (.inl ht) (by
        rcases le_total b d with h | h
        · exact .inr (.inr (min_eq_left h))
        · exact .inr (.inl (min_eq_right h).ge)),
    ← mixedActiveMass_fixed hs.le overlap hc hcs (.inl hs) (.inr (.inl le_rfl)),
    ← mixedActiveMass_fixed hs.le overlap ht.le htd (.inl hs) (.inl le_rfl)]
  unfold mixedActiveMass; dsimp only at *; linarith only [h₁, h₂, h₃, h₄]

/-- A rational lower and upper bound of arbitrary order. Their difference has only a
geometric tail; in particular at equal endpoints both bounds are zero for positive order. -/
theorem mixedActiveMass_square_mem {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    let u := (b ^ 2 - a ^ 2) / (b ^ 2 + a ^ 2)
    let lower := ((∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * i + 1)) - u) / 2
    mixedActiveMass a b a b ∈ Icc lower (lower + u ^ (2 * n + 1) / (2 * (1 - u ^ 2))) := by
  intro u lower
  have hb := ha.trans_le hab
  have hd : 0 < b ^ 2 + a ^ 2 := by positivity
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab 2)) hd.le
  have hu' : u < 1 := (div_lt_one hd).mpr (by nlinarith only [sq_pos_of_pos ha])
  have ratio : (1 + u) / (1 - u) = (b / a) ^ 2 := by
    apply (div_eq_iff (sub_pos.mpr hu').ne').mpr
    dsimp only [u]; field_simp [hd.ne', ha.ne']; ring
  have logRatio : 1 / 2 * Real.log ((1 + u) / (1 - u)) = Real.log b - Real.log a := by
    rw [ratio, Real.log_pow, Real.log_div hb.ne' ha.ne']; ring
  have h₁ := Real.sum_range_le_log_div hu hu' n
  have h₂ := Real.log_div_le_sum_range_add hu hu' n
  rw [logRatio] at h₁ h₂
  rw [mixedActiveMass_square ha hab]
  change ((Real.log b - Real.log a) - u) / 2 ∈ _
  constructor
  · dsimp only [lower]; linarith only [h₁]
  · dsimp only [lower]; rw [div_mul_eq_div_div, div_right_comm]; linarith only [h₂]

/-- A four-endpoint majorant involving only comparisons and field operations. It is rational
on rational endpoints, without evaluating the logarithm of a nearly degenerate square. -/
def mixedActiveCellUpper (n : ℕ) (a b c d : ℝ) : ℝ :=
  if b ≤ c ∨ d ≤ a then mixedActiveFixedPrice a b c d else
    let s := max a c
    let t := min b d
    let u := (t ^ 2 - s ^ 2) / (t ^ 2 + s ^ 2)
    mixedActiveFixedPrice a s c d + mixedActiveFixedPrice t b c d +
      mixedActiveFixedPrice s t c s + mixedActiveFixedPrice s t t d +
      (((∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * i + 1)) - u) / 2 +
        u ^ (2 * n + 1) / (2 * (1 - u ^ 2)))

/-- The unsigned mass is at most the cell price at every truncation order. The four strips
and square use the same rectangle, including when it touches one coordinate axis. -/
theorem mixedActiveMass_le_cellUpper {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) (away : 0 < a ∨ 0 < c) (n : ℕ) :
    mixedActiveMass a b c d ≤ mixedActiveCellUpper n a b c d := by
  unfold mixedActiveCellUpper
  split_ifs with h
  · exact (mixedActiveMass_fixed ha hab hc hcd away (h.imp_right Or.inl)).le
  · push Not at h
    have overlap := max_le (le_min hab h.2.le) (le_min h.1.le hcd)
    rw [mixedActiveMass_crossing ha hc away overlap]
    exact add_le_add_right (mixedActiveMass_square_mem (lt_max_iff.mpr away) overlap n).2 _

end PotentialTheory.Planar
