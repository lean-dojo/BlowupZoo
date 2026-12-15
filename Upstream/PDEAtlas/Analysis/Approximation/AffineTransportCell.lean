module

public import PDE.Analysis.Approximation.CellBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Corrected affine transport on a rectangular jet

## Motivation
How do signed nodal samples of a transport operator bound its directional derivative on a cell?

## The idea
Differentiating a coordinate multiplier once adds its slope to the coefficient of the current
jet. The other factors just shift their derivative indices. Thus the signed values and the two
pure curvatures needed by rectangular interpolation all come from one corrected jet.

## Main results
* `IsRectJet.affineTransport` (all): the corrected jet loses one order of spatial regularity.
* `IsRectJet.abs_le_corner_price` (all): four signed samples and two pure curvature bounds
  price a jet entry on the closed cell, including cells adjacent to a knot.

## Relations
Uses `abs_le_of_abs_corner_le`; the first horizontal entry gives a corrected strain-flow slope.

## What stays open
The spatial spline data, temporal interpolation weights and the final numerical price.
-/

@[expose] public noncomputable section

open Set

namespace PDE.Analysis.Approximation

/-- The coordinate slices of a finite jet differentiate within this particular closed cell.
No regularity of an adjacent polynomial piece is required. -/
structure IsRectJet (field : ℕ → ℕ → ℝ → ℝ → ℝ) (left right bottom top : ℝ)
    (order : ℕ) : Prop where
  dx : ∀ i j, i + j < order → ∀ x ∈ Icc left right, ∀ y ∈ Icc bottom top,
    HasDerivWithinAt (fun z ↦ field i j z y) (field (i + 1) j x y) (Icc left right) x
  dy : ∀ i j, i + j < order → ∀ x ∈ Icc left right, ∀ y ∈ Icc bottom top,
    HasDerivWithinAt (field i j x) (field i (j + 1) x y) (Icc bottom top) y

/-- The rectangular jet of `mass * f + sx * x * ∂ₓf + sy * y * ∂ᵧf - κ * g`. -/
def affineTransportJet (mass sx sy κ : ℝ) (field correction : ℕ → ℕ → ℝ → ℝ → ℝ)
    (i j : ℕ) (x y : ℝ) : ℝ :=
  (mass + i * sx + j * sy) * field i j x y + sx * x * field (i + 1) j x y +
    sy * y * field i (j + 1) x y - κ * correction i j x y

/-- The product rule for each affine multiplier shifts the corresponding jet index. This
justifies the signed nodal formula before any absolute curvature upper bounds are taken. -/
theorem IsRectJet.affineTransport {field correction : ℕ → ℕ → ℝ → ℝ → ℝ}
    {left right bottom top : ℝ} {order : ℕ}
    (hf : IsRectJet field left right bottom top (order + 1))
    (hg : IsRectJet correction left right bottom top order) (mass sx sy κ : ℝ) :
    IsRectJet (affineTransportJet mass sx sy κ field correction) left right bottom top order := by
  constructor <;> intro i j hij x hx y hy
  · have hid := (hasDerivWithinAt_id x (Icc left right)).const_mul sx
    have h₀ := (hf.dx i j (by omega) x hx y hy).const_mul (mass + i * sx + j * sy)
    have h₁ := hid.mul (hf.dx (i + 1) j (by omega) x hx y hy)
    have h₂ := (hf.dx i (j + 1) (by omega) x hx y hy).const_mul (sy * y)
    apply (((h₀.add h₁).add h₂).sub ((hg.dx i j hij x hx y hy).const_mul κ)).congr_deriv
    simp only [affineTransportJet, Nat.cast_add_one, id_eq]; ring
  · have hid := (hasDerivWithinAt_id y (Icc bottom top)).const_mul sy
    have h₀ := (hf.dy i j (by omega) x hx y hy).const_mul (mass + i * sx + j * sy)
    have h₁ := (hf.dy (i + 1) j (by omega) x hx y hy).const_mul (sx * x)
    have h₂ := hid.mul (hf.dy i (j + 1) (by omega) x hx y hy)
    apply (((h₀.add h₁).add h₂).sub ((hg.dy i j hij x hx y hy).const_mul κ)).congr_deriv
    simp only [affineTransportJet, Nat.cast_add_one, id_eq]; ring

/-- Rectangular interpolation prices any entry with two orders to spare. The signed corner
values are used as they stand; only the two pure curvatures need cellwise absolute bounds. -/
theorem IsRectJet.abs_le_corner_price {field : ℕ → ℕ → ℝ → ℝ → ℝ}
    {left right bottom top cap curvX curvY x y : ℝ} {order i j : ℕ}
    (hf : IsRectJet field left right bottom top order) (hord : i + j + 2 ≤ order)
    (hcx : ∀ u ∈ Icc left right, ∀ v ∈ Icc bottom top, |field (i + 2) j u v| ≤ curvX)
    (hcy : ∀ u ∈ Icc left right, ∀ v ∈ Icc bottom top, |field i (j + 2) u v| ≤ curvY)
    (hll : |field i j left bottom| ≤ cap) (hlr : |field i j left top| ≤ cap)
    (hrl : |field i j right bottom| ≤ cap) (hrr : |field i j right top| ≤ cap)
    (hx : x ∈ Icc left right) (hy : y ∈ Icc bottom top) :
    |field i j x y| ≤ cap + curvX * (right - left) ^ 2 / 8 + curvY * (top - bottom) ^ 2 / 8 := by
  exact abs_le_of_abs_corner_le
    (fun v hv u hu ↦ (hf.dx i j (by omega) u hu v hv).continuousWithinAt)
    (fun v hv u hu ↦ (hf.dx i j (by omega) u (Ioo_subset_Icc_self hu) v hv).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2))
    (fun v hv u hu ↦ (hf.dx (i + 1) j (by omega) u (Ioo_subset_Icc_self hu) v hv).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)) (fun v hv u hu ↦ hcx u (Ioo_subset_Icc_self hu) v hv)
    (fun u hu v hv ↦ (hf.dy i j (by omega) u hu v hv).continuousWithinAt)
    (fun u hu v hv ↦ (hf.dy i j (by omega) u hu v (Ioo_subset_Icc_self hv)).hasDerivAt
      (Icc_mem_nhds hv.1 hv.2))
    (fun u hu v hv ↦ (hf.dy i (j + 1) (by omega) u hu v (Ioo_subset_Icc_self hv)).hasDerivAt
      (Icc_mem_nhds hv.1 hv.2)) (fun u hu v hv ↦ hcy u hu v (Ioo_subset_Icc_self hv))
    hll hlr hrl hrr hx hy

end PDE.Analysis.Approximation
