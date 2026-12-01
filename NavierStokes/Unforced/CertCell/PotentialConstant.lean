/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeTraceStatements

/-!
# Two potentials of the same field differ by a constant

The pressure enters the cell layer through its gradient `Q`, and the data of a cell use a potential
of `Q` normalized by a gauge. `Breakdown.CertCell.SideTrace.potentialConstant` proves
`PotentialConstantHolds`: if `q` and `q'` are potentials of the same `Q` (`IsPotentialOf`), there is
a real `C` with `q' = q + C` almost everywhere. The proof mollifies the difference, whose weak
gradient is zero, and finds that every mollification is constant.
`Breakdown.CertCell.planeTraceFacts_closed` passes the theorem to
`Breakdown.CertCell.SideTrace.pressurePlaneFlip`.

## Motivation

The pressure enters the cell layer through its gradient `Q`. A potential `q` of `Q` is fixed
only up to a constant, and the data of a cell use a potential normalized by a gauge. To
compare two choices one needs that they differ by a constant almost everywhere. This module
proves it. It serves the match between the data of the cells and the pressure in the cell
layer (question `unforced`).

## The idea

`q` is a potential of `Q` if `q` is measurable, locally square integrable and has the weak
gradient `Q`. The difference `f` of two potentials of the same `Q` is locally integrable with
weak gradient zero. Mollify: for a smooth `ρ` with compact support the convolution `ρ * f`
is smooth and its derivative is the convolution with the derivative of `ρ`, which vanishes
because `y ↦ ρ(x - y)` is a test function. So `ρ * f` is constant. For a sequence of bumps
that shrink to a point, `ρ_n * f` tends to `f` almost everywhere, and the constants converge.
Hence `f` equals a constant almost everywhere.

## Main results

* **general lemma** `Breakdown.CertCell.SideTrace.potentialConstant`: the proposition
  `PotentialConstantHolds`: if `q` and `q'` are potentials of the same field `Q`
  (`IsPotentialOf`), there is a real `C` with `q' = q + C` almost everywhere.
* **general lemma**
  `Breakdown.CertCell.SideTrace.PotentialConstantInternal.ae_const_of_weak_grad_zero`: a locally
  integrable real function on space with `∫ ∂_j φ · f = 0` for all test functions `φ` and all `j`
  equals a constant almost everywhere.
* **general lemma** `Breakdown.CertCell.SideTrace.PotentialConstantInternal.conv_const`: under the
  same hypothesis the convolution of `f` with a smooth compactly supported `ρ` takes the
  same value at any two points.
* **general lemma** `Breakdown.CertCell.SideTrace.PotentialConstantInternal.conv_fderiv_zero`: the
  convolution of `f` with the derivative of `ρ` vanishes.
* **construction** `Breakdown.CertCell.SideTrace.PotentialConstantInternal.shrinkBump`: a
  sequence of bumps centred at the origin.

There are 2 further lemmas.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeTraceStatements` and
`IsPotentialOf` in `NavierStokes.Unforced.FracCell.StatementDefs`. The result is used in
`NavierStokes.Unforced.CertCell.CellLayerClosed`, where it is passed to
`Breakdown.CertCell.SideTrace.pressurePlaneFlip`.

The module uses the shared lemma `Breakdown.SteadyCert.loc_int` of
`NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

Nothing: the lemma is proved for all fields on `ℝ³` as stated. It does not mention the
equations.
-/

@[expose] public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

open CellCert.CellFormula SteadyCert

namespace PotentialConstantInternal

/-- If a locally integrable `f` on `ℝ³` has weak gradient zero, the convolution of the derivative of
a smooth compactly supported `ρ` with `f` vanishes everywhere. Weak gradient zero means
`∫ ∂_j φ · f = 0` for all smooth compactly supported `φ` and all `j`. -/
theorem conv_fderiv_zero {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {f : Space → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * f y = 0) (x : Space) :
    (fderiv ℝ ρ ⋆[(lsmul ℝ ℝ).precompL Space, volume] f) x = 0 := by
  apply clm_zero
  intro j
  have hint := (hc.fderiv (𝕜 := ℝ)).convolutionExists_left ((lsmul ℝ ℝ).precompL Space)
    (hρ.continuous_fderiv (by simp)) hf x
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  simp only [precompL_apply, lsmul_apply, smul_eq_mul]
  have hs := integral_sub_left_eq_self (μ := volume)
    (fun y => fderiv ℝ ρ (x - y) (unitVector j) * f y) x
  simp only [sub_sub_cancel] at hs
  rw [hs]
  have hφs : ContDiff ℝ ∞ (fun z => ρ (x - z)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun z => ρ (x - z)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hr : ∀ y, fderiv ℝ ρ (x - y) (unitVector j) = -(fderiv ℝ (fun z => ρ (x - z)) y (unitVector j)) := by
    intro y
    rw [shift_fderiv hρ, neg_neg]
  simp_rw [hr, neg_mul]
  rw [integral_neg, h0 _ hφs hφc j, neg_zero]

/-- If a locally integrable `f` on `ℝ³` has weak gradient zero, the convolution of a smooth
compactly supported `ρ` with `f` is constant. Weak gradient zero means `∫ ∂_j φ · f = 0` for all
smooth compactly supported `φ` and all `j`. -/
theorem conv_const {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {f : Space → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * f y = 0) (x y : Space) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) x = (ρ ⋆[lsmul ℝ ℝ, volume] f) y := by
  have hd : ∀ z, HasFDerivAt (ρ ⋆[lsmul ℝ ℝ, volume] f)
      ((fderiv ℝ ρ ⋆[(lsmul ℝ ℝ).precompL Space, volume] f) z) z :=
    fun z => hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hρ.of_le (by simp)) hf z
  refine is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt) (fun z => ?_) x y
  rw [(hd z).fderiv, conv_fderiv_zero hρ hc hf h0 z]

/-- A sequence of bumps centred at the origin of `ℝ³`: the bump `n` has inner radius `1/(n + 1)` and
outer radius `2/(n + 1)`. -/
def shrinkBump (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 * (1 / ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- A locally integrable real function `f` on `ℝ³` with `∫ ∂_j φ · f = 0` for all smooth compactly
supported `φ` and all `j` equals a constant almost everywhere. -/
theorem ae_const_of_weak_grad_zero {f : Space → ℝ} (hf : LocallyIntegrable f volume)
    (h0 : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * f y = 0) :
    ∃ C : ℝ, ∀ᵐ y, f y = C := by
  have htend : Tendsto (fun n => (shrinkBump n).rOut) atTop (𝓝 0) := by
    simpa [shrinkBump] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hK : ∀ᶠ n in atTop, (shrinkBump n).rOut ≤ 2 * (shrinkBump n).rIn :=
    Eventually.of_forall fun n => le_rfl
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) htend hK hf
  have hconst : ∀ n x, ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x
      = ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) 0 := fun n x =>
    conv_const (shrinkBump n).contDiff_normed (shrinkBump n).hasCompactSupport_normed hf h0 x 0
  have hlim' : ∀ᵐ x, Tendsto (fun n => ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) 0)
      atTop (𝓝 (f x)) := hlim.mono fun x hx => by
        rwa [show (fun i => ((shrinkBump i).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
          = fun n => ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f) 0 from funext fun n => hconst n x] at hx
  have : (ae (volume : Measure Space)).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨x₀, hx₀⟩ := hlim'.exists
  exact ⟨f x₀, hlim'.mono fun x hx => tendsto_nhds_unique hx hx₀⟩

end PotentialConstantInternal

open PotentialConstantInternal in
/-- The proposition `PotentialConstantHolds`. If `q` and `q'` are potentials of the same field `Q`
(`IsPotentialOf`), there is a real `C` with `q' = q + C` almost everywhere. -/
theorem potentialConstant : PotentialConstantHolds := by
  intro Q q q' hq hq'
  have hqi := SteadyCert.loc_int hq.1 hq.2.1
  have hqi' := SteadyCert.loc_int hq'.1 hq'.2.1
  obtain ⟨C, hC⟩ := ae_const_of_weak_grad_zero (hqi'.sub hqi) (fun φ hs hc j => by
    have hD : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDc : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) := hc.fderiv_apply (𝕜 := ℝ) _
    have i1 := hqi.integrable_smul_left_of_hasCompactSupport hD hDc
    have i2 := hqi'.integrable_smul_left_of_hasCompactSupport hD hDc
    simp only [smul_eq_mul] at i1 i2
    have e1 := hq.2.2 φ ⟨hs, hc⟩ j
    have e2 := hq'.2.2 φ ⟨hs, hc⟩ j
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub i2 i1, e1, e2, sub_self])
  exact ⟨C, hC.mono fun y hy => by simp only [Pi.sub_apply] at hy; linarith⟩

end SideTrace

end CertCell

end Breakdown
