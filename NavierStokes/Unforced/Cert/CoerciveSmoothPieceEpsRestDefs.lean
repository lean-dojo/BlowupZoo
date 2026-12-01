/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore
public import NavierStokes.Unforced.Cert.CoerciveField
public import NavierStokes.Unforced.Cert.CoerciveCurlEnergy
public import NavierStokes.Unforced.Cert.CoerciveStretch
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsFrequency

/-!
# The curl of the right side in a rotating frame: definitions and basic lemmas

The curl estimate of a piece works with the curl of the linearized equation in a frame that rotates
about the axis at a rate `a`. `Breakdown.Coercive.Internal.SmoothPieceEpsCore.frameRest` is the
field `(∇ω) u_a - (∇W) ω + (∇ curl W) v - (∇v) curl W + a e_φ(ω)`, with `ω = curl v`,
`e_φ(x) = (-x₂, x₁, 0)` and `u_a = W + ½ x - a e_φ(x)`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCoreModes` uses it, and the compression modules
pair the modes of its summands with those of `curl v` by
`Breakdown.Coercive.Internal.SmoothPieceEpsCore.restPart`.

## Motivation

The curl estimate of a piece works with the curl of the linearized equation in a frame that
rotates about the axis at the rate of the piece. This module defines the terms that remain
after the time derivative, the rotation and the Laplacian are removed, and the pairings of
their modes with the modes of `curl v`. It serves the coercive theorems (chains coercive and
cell; question `unforced`).

## The idea

Let `ω = curl v` (`vortField v`) and `e_φ(x) = (-x₂, x₁, 0)` (`axialPerp`). For a rate `a`,
the frame rest is
`frameRest a W v = (∇ω) u_a - (∇W) ω + (∇ curl W) v - (∇v) curl W + a e_φ(ω)` with
`u_a = W + ½ x - a e_φ(x)`. Its five summands have names: `transportRest`, `stretchRest`,
`vortTransportRest`, `vortStretchRest` and `rotationRest`. The mode `vortMode v ι` is the curl
of the mode of `∇v`; for a `C¹` field it is the mode of the field `curl v`. The pairing of
the mode `ι` with a field `Z` is `restPart = Re(i sgn_T(ι) wt ω_ι · conj Z_ι)`, and `restTerm`
is `restPart` for the frame rest.

## Main results

* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.axialPerp`, `Breakdown.vortField`
  (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortMode`: the vector `(-x₂, x₁, 0)`, the field
  `curl v`, and the curl of the mode of `∇v`.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.frameRest`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.transportRest`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.stretchRest`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortTransportRest`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortStretchRest`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.rotationRest`: the frame rest and its five
  summands.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.restPart`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.restTerm`: the pairings of one mode.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortMode_eq_modeVel`: for a `C¹`
  field `F`, `vortMode F ι` is the mode `ι` of `curl F`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortField_continuous`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortGrad_continuous`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.vortField_smooth`,
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.frameRest_continuous`: `curl W` and its
  gradient are continuous in `(σ, y)` for a `C²` field, `curl v` is smooth for a smooth field,
  and the frame rest of two `C²` fields is continuous.
* **general lemma** `Breakdown.cont_secondDerivField` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.continuous_slice_fderiv` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.axialPerp_continuous`: continuity of `∇²W`, of
  `∇F` for a `C¹` field, and of `e_φ`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.modeVel_sub'`,
  `Breakdown.cdot_add_right` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothPieceEpsCore.cdot_sub`: the mode of a difference of continuous
  fields, and the additivity of the product `x · conj z` in `z`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceEpsCore.edge_nonneg`,
  `Breakdown.abs_sgn_eq_ind` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): an edge sum
  of nonnegative families is nonnegative, and `|sgn_T(ι)| = ind(ι ∈ ±T)`.

The module has no further public declarations.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore`,
`NavierStokes.Unforced.Cert.CoerciveField`, `NavierStokes.Unforced.Cert.CoerciveCurlEnergy`,
`NavierStokes.Unforced.Cert.CoerciveStretch` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsFrequency`. The definitions are used by the
compression modules, by `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCoreModes`, which
proves that the frame rest is what remains of the curl of the right side, by
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwise` for mode weights, and by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`.

## What stays open

Nothing: the module has definitions and lemmas of continuity and algebra.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsCore

open Internal.PieceAbsorb

def axialPerp (x : Space) : Space := -(x 1) • unitVector 0 + x 0 • unitVector 1

def frameRest (a : ℝ) (W v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  fderiv ℝ (vortField v s) x (W s x + (1 / 2 : ℝ) • x - a • axialPerp x)
    - fderiv ℝ (W s) x (vortField v s x) + fderiv ℝ (vortField W s) x (v s x)
    - fderiv ℝ (v s) x (vortField W s x) + a • axialPerp (vortField v s x)

def vortMode (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : Fin 3 → ℂ :=
  curlOfGrad (modeGrad ι (gradField v) σ y)

def restTerm (T : Set (ℤ × ℤ)) (wt : Space → ℝ) (a : ℝ) (W v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : ℝ :=
  (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y)
    (modeVel ι (frameRest a W v) σ y)).re


def transportRest (a : ℝ) (W v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  fderiv ℝ (vortField v s) x (W s x + (1 / 2 : ℝ) • x - a • axialPerp x)

def stretchRest (W v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  fderiv ℝ (W s) x (vortField v s x)

def vortTransportRest (W v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  fderiv ℝ (vortField W s) x (v s x)

def vortStretchRest (W v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  fderiv ℝ (v s) x (vortField W s x)

def rotationRest (a : ℝ) (v : ℝ → Space → Space) : ℝ → Space → Space := fun s x =>
  a • axialPerp (vortField v s x)

def restPart (T : Set (ℤ × ℤ)) (wt : Space → ℝ) (v Z : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  (Complex.I * ((PieceWeights.sgn T ι * wt y : ℝ) : ℂ) * cdot (vortMode v ι σ y) (modeVel ι Z σ y)).re

theorem edge_nonneg (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X g : ℤ × ℤ → ℝ) (ι : ℤ × ℤ)
    (hX : ∀ α, 0 ≤ X α) (hg : ∀ κ, 0 ≤ g κ) : 0 ≤ edgeSum h T X g ι := by
  classical
  unfold edgeSum
  split_ifs
  · refine Finset.sum_nonneg fun β _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hX β) (hg _)
  · refine Finset.sum_nonneg fun β _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hX β) (hg _)
  · exact le_rfl

theorem vortField_continuous {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => vortField W z.1 z.2) :=
  Internal.SmoothPieceEps.curlLinear.continuous.comp (continuous_fderiv_slice hW)

theorem vortGrad_continuous {W : ℝ → Space → Space} (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (vortField W z.1) z.2) := by
  have e : (fun z : ℝ × Space => fderiv ℝ (vortField W z.1) z.2)
      = fun z => Internal.SmoothPieceEps.curlLinear.comp (fderiv ℝ (fun x => fderiv ℝ (W z.1) x) z.2) := by
    funext z
    exact vortGrad_eq hW z.1 z.2
  rw [e]
  exact continuous_const.clm_comp (cont_secondDerivField hW)

theorem axialPerp_continuous : Continuous axialPerp := by
  have c0 : Continuous (fun x : Space => x 0) := by fun_prop
  have c1 : Continuous (fun x : Space => x 1) := by fun_prop
  unfold axialPerp
  fun_prop

theorem modeVel_sub' {X₁ X₂ : ℝ → Space → Space} (h₁ : Continuous (fun z : ℝ × Space => X₁ z.1 z.2))
    (h₂ : Continuous (fun z : ℝ × Space => X₂ z.1 z.2)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    modeVel ι (X₁ - X₂) σ y = modeVel ι X₁ σ y - modeVel ι X₂ σ y := by
  have e : X₁ - X₂ = X₁ + (-1 : ℝ) • X₂ := by
    funext s x
    simp [sub_eq_add_neg]
  have h₃ : Continuous (fun z : ℝ × Space => ((-1 : ℝ) • X₂) z.1 z.2) := by
    show Continuous (fun z : ℝ × Space => (-1 : ℝ) • X₂ z.1 z.2)
    exact h₂.const_smul (-1 : ℝ)
  rw [e, Internal.Field.modeVel_add h₁ h₃, Internal.Field.modeVel_smul]
  funext i
  simp [sub_eq_add_neg]

theorem cdot_sub (x y z : Fin 3 → ℂ) : cdot x (y - z) = cdot x y - cdot x z := by
  unfold cdot
  simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem vortField_smooth {v : ℝ → Space → Space} (hv : ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => vortField v z.1 z.2) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    ContDiff.fderiv (m := ∞) (n := ∞) (f := fun (p : ℝ × Space) (x : Space) => v p.1 x) (g := fun p => p.2)
      (hv.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)
  exact Internal.SmoothPieceEps.curlLinear.contDiff.comp hg

theorem frameRest_continuous {a : ℝ} {W v : ℝ → Space → Space} (hv2 : ContDiff ℝ 2 (fun z : ℝ × Space => v z.1 z.2))
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => frameRest a W v z.1 z.2) := by
  have cv : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv2.continuous
  have cW : Continuous (fun z : ℝ × Space => W z.1 z.2) := hW.continuous
  have hx : Continuous (fun z : ℝ × Space => (1 / 2 : ℝ) • z.2) := by fun_prop
  have hp : Continuous (fun z : ℝ × Space => a • axialPerp z.2) :=
    (axialPerp_continuous.comp continuous_snd).const_smul a
  have c1 := (vortGrad_continuous hv2).clm_apply ((cW.add hx).sub hp)
  have c2 := (continuous_fderiv_slice hW).clm_apply (vortField_continuous hv2)
  have c3 := (vortGrad_continuous hW).clm_apply cv
  have c4 := (continuous_fderiv_slice hv2).clm_apply (vortField_continuous hW)
  have c5 := (axialPerp_continuous.comp (vortField_continuous hv2)).const_smul a
  exact (((c1.sub c2).add c3).sub c4).add c5

/-- For a field `F` of class `C¹` in `(σ, y)`, `vortMode F ι`, the curl of the mode `ι` of `∇F`, is
the mode `ι` of `curl F`. -/
theorem vortMode_eq_modeVel {F : ℝ → Space → Space} (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : vortMode F ι σ y = modeVel ι (vortField F) σ y := by
  have hc : Continuous (fun p : ℝ × ℝ => gradField F (σ + p.1) (axialRot p.2 y)) :=
    (continuous_slice_fderiv hF).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const))
  exact Internal.CurlEnergy.curlOfGrad_modeGrad_eq (z := (σ, y)) ι
    (ModeRotation.integrable_box_of_continuous hc)


end Internal.SmoothPieceEpsCore

end Coercive

end Breakdown
