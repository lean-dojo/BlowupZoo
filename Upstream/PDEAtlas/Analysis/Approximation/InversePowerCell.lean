module

public import PDE.Analysis.Approximation.CellQuadrature
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.QuadrantVelocity

/-!
# A four-corner estimate for inverse powers on a cell

## Motivation
How accurately do four corner samples bound the mass of an inverse-power kernel?

## The idea
Differentiate the real component along each coordinate line twice. The pole distance bounds
both pure second derivatives, so the absolute trapezoid rule also applies to a kernel that
changes sign.

## Main results
* `inversePower_cell_trapezoid` (all): the absolute integral on a pole-separated rectangle.

## Relations
Uses `GreenFunction.hasDerivAt_re_mul_inv_pow_line` and `setIntegral_abs_le_trapezoid`.

## What stays open
A cell containing the pole needs a different estimate.
-/

public section

open MeasureTheory Set Complex

namespace PDE.Analysis.Approximation

/-- The absolute four-corner rule for a real component of any inverse complex monomial,
on a cell at distance at least `radius` from its pole. -/
theorem inversePower_cell_trapezoid (A : ℂ) (n : ℕ) {a b c d radius : ℝ}
    (hab : a < b) (hcd : c < d) (hr : 0 < radius)
    (hsep : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, radius ≤ ‖(u : ℂ) + (v : ℂ) * I‖) :
    let f := fun (u v : ℝ) ↦ (A * (((u : ℂ) + (v : ℂ) * I) ^ n)⁻¹).re
    let M := (n + 1 : ℕ) * (n : ℝ) * ‖A‖ / radius ^ (n + 2)
    ∫ p in Icc a b ×ˢ Icc c d, |f p.1 p.2| ≤
      (b - a) * (d - c) / 4 * (|f a c| + |f a d| + |f b c| + |f b d|) +
        (b - a) * (d - c) / 12 * ((b - a) ^ 2 * M + (d - c) ^ 2 * M) := by
  intro f M
  let field := fun (B : ℂ) (k : ℕ) (u v : ℝ) ↦ (B * (((u : ℂ) + (v : ℂ) * I) ^ k)⁻¹).re
  have nz (u) (hu : u ∈ Icc a b) (v) (hv : v ∈ Icc c d) : (u : ℂ) + v * I ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hsep u hu v hv))
  have dx (B : ℂ) (k : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      HasDerivAt (fun s ↦ field B k s v) (field (-(k : ℂ) * B) (k + 1) u v) u := by
    simpa only [field, mul_one, add_comm ((v : ℂ) * I)] using
      GreenFunction.hasDerivAt_re_mul_inv_pow_line B ((v : ℂ) * I) 1 k
        (by simpa [add_comm] using nz u hu v hv)
  have dy (B : ℂ) (k : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      HasDerivAt (field B k u) (field (-(k : ℂ) * B * I) (k + 1) u v) v := by
    exact GreenFunction.hasDerivAt_re_mul_inv_pow_line B u I k (nz u hu v hv)
  have bound (B : ℂ) (k : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      |field B k u v| ≤ ‖B‖ / radius ^ k := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le
      (hsep u hu v hv) k)
  apply setIntegral_abs_le_trapezoid (f := field A n) hab hcd
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : ℝ × ℝ ↦ (A * (((q.1 : ℂ) + (q.2 : ℂ) * I) ^ n)⁻¹).re) p
    fun_prop (disch := exact pow_ne_zero _ (nz _ hp.1 _ hp.2))
  · exact fun v hv u hu ↦ (dx A n u hu v hv).continuousAt.continuousWithinAt
  · exact fun v hv u hu ↦ dx A n u (Ioo_subset_Icc_self hu) v hv
  · exact fun v hv u hu ↦ dx _ _ u (Ioo_subset_Icc_self hu) v hv
  · intro v hv u hu
    simpa only [M, norm_mul, norm_neg, Complex.norm_natCast, mul_assoc] using
      bound (-((n + 1 : ℕ) : ℂ) * (-(n : ℂ) * A)) (n + 2) u (Ioo_subset_Icc_self hu) v hv
  · exact fun u hu v hv ↦ (dy A n u hu v hv).continuousAt.continuousWithinAt
  · exact fun u hu v hv ↦ dy A n u hu v (Ioo_subset_Icc_self hv)
  · exact fun u hu v hv ↦ dy _ _ u hu v (Ioo_subset_Icc_self hv)
  · intro u hu v hv
    simpa only [M, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I, mul_one,
      mul_assoc] using bound
      (-((n + 1 : ℕ) : ℂ) * (-(n : ℂ) * A * I) * I) (n + 2) u hu v (Ioo_subset_Icc_self hv)

end PDE.Analysis.Approximation
