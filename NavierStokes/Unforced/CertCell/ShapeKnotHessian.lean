/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# Setting the second derivative to zero on a null set keeps the properties of the model

The second derivative of a field given by splines can jump where two polynomial pieces meet, so the
cell layer sets it to zero on the knot set. `Breakdown.CertCell.KnotZero.weakHessianState_zeroOn`
shows that `(W, zeroOn N HW)` keeps `CoerciveWeak.IsWeakSecondDerivState` with the bound `B` of
`(W, HW)`, if the points `y` with `planeOf y ∈ N` form a null set.
`Breakdown.CertCell.KnotZero.flipModel_zeroOn` keeps the flip invariance of the model when `N` is
mirror closed, and `Breakdown.CertCell.KnotZero.harmonicExpansion_zeroOn` keeps the harmonic
expansion for every `N`. `NavierStokes.Unforced.CertCell.ShapeJetScaled` uses the three.

## Motivation

A field given by splines is continuously differentiable, but its second derivative can jump
across the surfaces where two polynomial pieces meet (the knots). The cell layer therefore
uses a second derivative that is set to zero on the knot set. Does the model keep the
properties that the coercive theorem asks of a weak second derivative? This module proves that
it does, for any set of the half plane whose preimage in space has measure zero. It serves the
shape step of the cell layer (question `unforced`).

## The idea

A point `y` of space has the half plane coordinates `planeOf y = (√(y₀² + y₁²), y₂)`. For a
set `N` of the half plane, `zeroOn N HW` is the tensor field `HW` with the value `0` at the
points with `planeOf y ∈ N`. The set of these points is invariant under rotations about the
axis, so the Fourier modes of `zeroOn N HW` are those of `HW` off the set and `0` on it, and a
finite expansion in harmonics stays valid at every point. If `N` is closed under
`(r, z) ↦ (r, -z)`, the set is invariant under the flip, and the flip relation of the second
derivative survives. If the set has measure zero, the new field equals the old one almost
everywhere: it is still measurable, still a weak derivative of the gradient, and the pointwise
decay bound holds because `0` satisfies it.

## Main results

* **definition** `Breakdown.CertCell.KnotZero.IsMirrorClosed`: `N` contains `(r, z)` exactly
  when it contains `(r, -z)`.
* **all** `Breakdown.CertCell.KnotZero.flipModel_zeroOn`: if `N` is mirror closed and `(W, HW)`
  is a flip invariant model (`Bridge.IsFlipInvariantModel`), then so is `(W, zeroOn N HW)`.
* **all** `Breakdown.CertCell.KnotZero.harmonicExpansion_zeroOn`: if `(W, HW)` has a harmonic
  expansion over the finite set `S` (`Bridge.IsHarmonicExpansion`), then so has
  `(W, zeroOn N HW)`, for every set `N`.
* **all** `Breakdown.CertCell.KnotZero.weakHessianState_zeroOn`: if the set of points `y` with
  `planeOf y ∈ N` has measure zero and `(W, HW)` satisfies
  `CoerciveWeak.IsWeakSecondDerivState` with the bound `B`, then so does `(W, zeroOn N HW)`.
* **general lemma** `Breakdown.CertCell.KnotZero.modeHess_zeroOn`: `modeSecondDeriv ι (zeroOn N HW)`
  is `0` at the points with `planeOf y ∈ N` and `modeSecondDeriv ι HW` elsewhere.
* **general lemma** `Breakdown.CertCell.KnotZero.zeroOn_ae_eq`: under the measure zero hypothesis,
  `zeroOn N HW σ` and `HW σ` agree almost everywhere.

And 5 further lemmas: `planeOf` is invariant under `axialRot` and changes the sign of its
second coordinate under `flipPoint`; both maps fix the origin; almost no point lies over `N`.

## Relations

`Breakdown.CertCell.KnotZero.planeOf`, `Breakdown.CertCell.KnotZero.zeroOn` and
`Breakdown.CertCell.Bridge.IsHarmonicExpansion` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`,
`Breakdown.CertCell.Bridge.IsFlipInvariantModel` in
`NavierStokes.Unforced.CertCell.BridgeStatements`, and
`Breakdown.CoerciveWeak.IsWeakSecondDerivState` in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The three main theorems are used by
`Breakdown.CertCell.GivenShape.layerShapeFacts_of_scaled` in
`NavierStokes.Unforced.CertCell.ShapeJetScaled`, with `N` the knot set of the shape data;
`NavierStokes.Unforced.CertCell.ShapeKnots` uses the definition `IsMirrorClosed`.

## What stays open

The measure zero hypothesis is not proved here. For the knot set of shape data it is proved in
`NavierStokes.Unforced.CertCell.ShapeKnotsNull`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

open Classical

namespace Breakdown

namespace CertCell

namespace KnotZero

/-- A set `N` of points `(r, z)` is mirror closed if it contains `(r, z)` exactly when it contains
`(r, -z)`. -/
def IsMirrorClosed (N : Set (ℝ × ℝ)) : Prop := ∀ p : ℝ × ℝ, p ∈ N ↔ (p.1, -p.2) ∈ N

theorem planeOf_axialRot (φ : ℝ) (y : Space) : planeOf (axialRot φ y) = planeOf y := by
  have h0 : axialRot φ y 0 = Real.cos φ * y 0 - Real.sin φ * y 1 := by simp [axialRot, unitVector]
  have h1 : axialRot φ y 1 = Real.sin φ * y 0 + Real.cos φ * y 1 := by simp [axialRot, unitVector]
  have h2 : axialRot φ y 2 = y 2 := by simp [axialRot, unitVector]
  have e : (Real.cos φ * y 0 - Real.sin φ * y 1) ^ 2 + (Real.sin φ * y 0 + Real.cos φ * y 1) ^ 2 =
      (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by ring
  simp only [planeOf, h0, h1, h2, e, Real.sin_sq_add_cos_sq, one_mul]

theorem planeOf_flipPoint (y : Space) : planeOf (flipPoint y) = ((planeOf y).1, -(planeOf y).2) := by
  have h0 : flipPoint y 0 = y 0 := by simp [flipPoint, unitVector]
  have h1 : flipPoint y 1 = -y 1 := by simp [flipPoint, unitVector]
  have h2 : flipPoint y 2 = -y 2 := by simp [flipPoint, unitVector]
  simp only [planeOf, h0, h1, h2, neg_sq]

/-- `modeSecondDeriv ι (zeroOn N HW)` is `0` at the points with `planeOf y ∈ N` and
`modeSecondDeriv ι HW` elsewhere. -/
theorem modeHess_zeroOn (N : Set (ℝ × ℝ)) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeSecondDeriv ι (zeroOn N HW) σ y = if planeOf y ∈ N then 0 else modeSecondDeriv ι HW σ y := by
  by_cases hy : planeOf y ∈ N
  · rw [ite_eq_left hy]
    funext ijl
    simp [modeSecondDeriv, modeAverage, zeroOn, planeOf_axialRot, hy, axialRot_zero_vec]
  · rw [ite_eq_right hy]
    funext ijl
    simp [modeSecondDeriv, zeroOn, planeOf_axialRot, hy]

/-- If `N` is mirror closed and `(W, HW)` is a flip invariant model (`Bridge.IsFlipInvariantModel`),
then so is `(W, zeroOn N HW)`. -/
theorem flipModel_zeroOn {N : Set (ℝ × ℝ)} (hN : IsMirrorClosed N) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : Bridge.IsFlipInvariantModel W HW) :
    Bridge.IsFlipInvariantModel W (zeroOn N HW) where
  field_flip := h.field_flip
  hessian_flip σ y a b := by
    have hm : planeOf (flipPoint y) ∈ N ↔ planeOf y ∈ N := by
      rw [planeOf_flipPoint]
      exact (hN (planeOf y)).symm
    by_cases hy : planeOf y ∈ N
    · simp only [zeroOn, ite_eq_left hy, ite_eq_left (hm.mpr hy), zero_apply, flipPoint_zero]
    · simp only [zeroOn, ite_eq_right hy, ite_eq_right (mt hm.mp hy)]
      exact h.hessian_flip σ y a b

/-- If `(W, HW)` has a harmonic expansion over the finite set `S` (`Bridge.IsHarmonicExpansion`),
then so has `(W, zeroOn N HW)`, for every set `N`. -/
theorem harmonicExpansion_zeroOn (N : Set (ℝ × ℝ)) {S : Finset (ℤ × ℤ)} {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (h : Bridge.IsHarmonicExpansion S W HW) :
    Bridge.IsHarmonicExpansion S W (zeroOn N HW) where
  symmetric := h.symmetric
  field_span := h.field_span
  gradient_span := h.gradient_span
  hessian_span σ y i j l := by
    simp only [modeHess_zeroOn]
    by_cases hy : planeOf y ∈ N
    · simp [zeroOn, hy]
    · simp only [zeroOn, ite_eq_right hy]
      exact h.hessian_span σ y i j l

theorem ae_not_knot {N : Set (ℝ × ℝ)} (hnull : volume {y : Space | planeOf y ∈ N} = 0) :
    ∀ᵐ y : Space, planeOf y ∉ N :=
  ae_iff.mpr (by simpa using hnull)

/-- If the set of points `y` with `planeOf y ∈ N` has measure zero, then `zeroOn N HW σ` and `HW σ`
agree almost everywhere, for every `σ`. -/
theorem zeroOn_ae_eq {N : Set (ℝ × ℝ)} (hnull : volume {y : Space | planeOf y ∈ N} = 0)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) :
    (fun y => zeroOn N HW σ y) =ᵐ[volume] (fun y => HW σ y) := by
  filter_upwards [ae_not_knot hnull] with y hy
  simp [zeroOn, hy]

/-- If the set of points `y` with `planeOf y ∈ N` has measure zero, replacing `HW` by `zeroOn N HW`
keeps `CoerciveWeak.IsWeakSecondDerivState`. That is, if `(W, HW)` satisfies it with the bound `B`,
then so does `(W, zeroOn N HW)`. -/
theorem weakHessianState_zeroOn {N : Set (ℝ × ℝ)} (hnull : volume {y : Space | planeOf y ∈ N} = 0)
    {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (h : CoerciveWeak.IsWeakSecondDerivState W HW B) : CoerciveWeak.IsWeakSecondDerivState W (zeroOn N HW) B where
  smooth := h.smooth
  periodic := h.periodic
  divergence_free := h.divergence_free
  secondDeriv_measurable := by
    refine h.secondDeriv_measurable.congr ?_
    have e : {z : ℝ × Space | planeOf z.2 ∈ N} = Set.univ ×ˢ {y : Space | planeOf y ∈ N} := by
      ext z
      simp
    have h0 : volume {z : ℝ × Space | planeOf z.2 ∈ N} = 0 := by
      rw [e, Measure.volume_eq_prod, Measure.prod_prod, hnull, mul_zero]
    have h1 : ∀ᵐ z : ℝ × Space, planeOf z.2 ∉ N := ae_iff.mpr (by simpa using h0)
    filter_upwards [h1] with z hz
    simp [zeroOn, hz]
  secondDeriv_periodic σ y := by
    simp only [zeroOn]
    rw [h.secondDeriv_periodic]
  secondDeriv_weak σ j := by
    obtain ⟨h1, h2, h3⟩ := h.secondDeriv_weak σ j
    have hae : (fun y => (HW σ y).flip (unitVector j)) =ᵐ[volume]
        (fun y => (zeroOn N HW σ y).flip (unitVector j)) := by
      filter_upwards [zeroOn_ae_eq hnull HW σ] with y hy
      rw [hy]
    refine ⟨h1, h2.congr hae, fun φ hφ i => ?_⟩
    rw [← h3 φ hφ i]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]
  decay σ y := by
    obtain ⟨d1, d2, d3⟩ := h.decay σ y
    refine ⟨d1, d2, ?_⟩
    by_cases hy : planeOf y ∈ N
    · simp only [zeroOn, ite_eq_left hy, norm_zero]
      exact (norm_nonneg _).trans d3
    · simp only [zeroOn, ite_eq_right hy]
      exact d3

end KnotZero

end CertCell

end Breakdown
