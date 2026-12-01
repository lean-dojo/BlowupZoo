/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericPhysicalResidual.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Paper.GenericWaveSwitchIdentities

/-!
# Lemma 5.8: the residual of the approximate solution, for an arbitrary cutoff in time

## Motivation

The last bound of (5.48) in Lemma 5.8 of the paper (Subsection 5.6) estimates the residual
`R_V = R_P♮ + R_χ♮` of the approximate solution of a step:
`‖R_V‖ ≤ C_step λ² (λ^(-2P/3) + ‖χ' γ‖_∞)` in `C_t C^{1,1/2}`. The first term is the remainder of
the expansion at the depth `P`. The second comes from the derivative of the cutoff in time,
`R_χ = χ'(A₁ + C[A₁])`, which is (3.8), and it is small because the weight `γ`, the relative
size of the wave, is small while the cutoff varies. This is the bound that makes the residual
of the new parent small at the frequency of the next wave in Theorem 7.1. Does it hold for
the expansion of every smooth cutoff with values in `[0, 1]` that vanishes before the
activation time, as the paper states it? This module proves the identity for `R_V` and the
bound for such cutoffs. Neither main theorem uses this module.

## The idea

For the leading wave `χ A₁` the two terms that the cutoff leaves are `χ' A₁` and the
divergence correction of `χ' A₁`, and the correction of a multiple by a function of time is
that multiple of the correction. So their sum is `χ'(t)` times the fixed profile
`A₁ + C[A₁]`, and the residual is the reading of the remainder plus `χ'(t)` times the reading
of this profile. The remainder is bounded in the unweighted norm of order two by
`λ^(-5/4 - 2P/3)`, the profile in the weighted norm by `γ λ^(-5/4)`. Reading a profile in
`C^{1,1/2}` costs two Eulerian derivatives, each a power of `𝖣` times `λ^(3/2)`. With the size
`λ^(-5/4)` of the profiles this gives `λ^(7/4)`, which the statement rounds up to `λ²`. The
supremum of `|χ'| γ` over the active interval then multiplies the second term.

## Main results

The second and third declarations are in the namespace
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData`; their full names are too long
for one line, so the last two components are shown.

* **definition** `TorusEuler.PaperWaveCutoff.derivativeSize`: the number `‖χ' γ‖_∞`, the
  supremum over `[t₀, T]` of `|χ'(t)| γ(t)`.
* **family** `PhysicalApproximationData.residual_eq_graph_tail_add_paperCutoff`: for the
  expansion whose leading input is that of a cutoff `χ` and a localized seed, the residual at a
  time `t` of `[0, T]` is the reading of the remainder `R_P` plus `χ'(t)` times the reading of
  `A₁ + C[A₁]`.
* **family** `PhysicalApproximationData.residual_holder_of_paperCutoff`: if the remainder has
  norm of order two at most `Ctail λ^(-5/4 - 2P/3)` and the profile `A₁ + C[A₁]` has scaled
  derivatives up to the order two at most `γ(t) Cprimary D^p λ^(-5/4)` on `[t₀, T]`, then at
  every time of `[0, T]` the residual is of class `C^{1,1/2}` with norm at most
  `Cstep λ² (λ^(-2P/3) + ‖χ' γ‖_∞)`, for every number `Cstep` above two explicit budgets.

## Relations

The identity for the two switch terms is
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff_switch_eval`
(`Euler.Torus.Paper.GenericWaveSwitchIdentities`), and the profile `A₁ + C[A₁]` is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.activationPrimary`. The bound is
`PhysicalApproximationData.residual_holder_of_measuredTail_and_primary`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`), which is stated for any factor of time in
front of the profile; the working proof applies it to the switch of the library
(`PhysicalApproximationData.residual_holder_of_actualLaterGraph`).
`Euler.Torus.Paper.PhysicalLaterStep` uses the bound of this module to state Lemmas 5.8, 5.9
and 5.10 together for every cutoff.

## What stays open

The bound for the remainder, which is Theorem 5.6, the bound for the profile `A₁ + C[A₁]`
and the bounds for the coefficients of the parent are hypotheses here. The constant `Cstep`
is any number above the two budgets `hTailCap` and `hPrimaryCap` of the statement. Nothing is
said about the size of `‖χ' γ‖_∞`; for a later wave it is (6.8) and (7.10) of the paper.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

namespace PaperWaveCutoff

variable {t₀ T : ℝ}

/-- The exact supremum of the weighted activation derivative: `χ.derivativeSize γ` is the
supremum over `t` in `[t₀, T]` of `|χ'(t)| γ(t)`, the number `‖χ' γ‖_∞` of (5.48). -/
def derivativeSize (χ : PaperWaveCutoff t₀ T) (γ : ℝ → ℝ) : ℝ :=
  ⨆ t : Icc t₀ T, |χ.derivative t| * γ t

/-- For `T > 0`, `0 ≤ t₀ ≤ T` and a weight `γ` that is continuous and nonnegative on `[t₀, T]`,
the number `χ.derivativeSize γ` is nonnegative and bounds `|χ'(t)| γ(t)` at every time of
`[t₀, T]`. The supremum is finite because `χ'` and `γ` are continuous on the compact interval. -/
theorem derivativeSize_bounds (χ : PaperWaveCutoff t₀ T) (hT : 0 < T)
    (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hNonneg : ∀ t ∈ Icc t₀ T, 0 ≤ γ t) :
    0 ≤ χ.derivativeSize γ ∧ ∀ t ∈ Icc t₀ T, |χ.derivative t| * γ t ≤ χ.derivativeSize γ := by
  have hD := (χ.derivative_smooth hT).continuousOn.mono (Icc_subset_Icc_left ht₀)
  have hCompact := isCompact_Icc.image_of_continuousOn (hD.abs.mul hγ)
  have hBound : BddAbove (Set.range fun t : Icc t₀ T => |χ.derivative t| * γ t) := by
    apply hCompact.bddAbove.mono
    rintro _ ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  have hPoint (t : ℝ) (ht : t ∈ Icc t₀ T) : |χ.derivative t| * γ t ≤ χ.derivativeSize γ :=
    le_ciSup hBound (⟨t, ht⟩ : Icc t₀ T)
  exact ⟨(mul_nonneg (abs_nonneg _) (hNonneg t₀ ⟨le_rfl, htT⟩)).trans
    (hPoint t₀ ⟨le_rfl, htT⟩), hPoint⟩

end PaperWaveCutoff

namespace HierarchyTwistedProfile.PhysicalApproximationData

open LocalizedAmplitude

variable {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {q : Pressure}
  {depth : ℕ} {hT : 0 < T} {g : ParentGeometry hT U X k}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "InvLabel" => (fun t => X t 0)
local notation "M" => (fun t a => fderiv ℝ (U t) (X 0 t a))
local notation "K" => (fun t a => labelWaveVector X 0 a k t)

private theorem paperCutoffSwitch_slice_eq
    (b : PhysicalApproximationData g q depth)
    {t₀ ell D C r h : ℝ} {center : ℝ → Vec3}
    (w : SeedOn M K center t₀ T ell D C) (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    (hLeading : b.leading = PhysicalLeadingInput.ofPaperCutoff g w reg χ hX hU hper hodd hAmp)
    {t : ℝ} (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    slice (b.leading.leadingSwitch + b.leading.completionSwitch) t a s =
      χ.derivative t • activationPrimary (h := h) w g.inverse t a s := by
  change b.leading.leadingSwitch.val.val.val (t, a, s) +
    b.leading.completionSwitch.val.val.val (t, a, s) = _
  rw [hLeading]
  exact PhysicalLeadingInput.ofPaperCutoff_switch_eval g w reg χ hX hU hper hodd hAmp ht a s

/-- The actual residual is the hierarchy remainder and the exact cutoff derivative
times the unswitched leading velocity plus completion. Let `b` be the data of an expansion
over a parent `U` with flow `X`, where `U` is smooth, periodic and odd, and let the leading
input of `b` be the one of a cutoff `χ` and a localized seed `w` with an amplitude that is even
in the label (`PhysicalLeadingInput.ofPaperCutoff`). Then at every time `t` of `[0, T]` the
residual of the approximate solution is the reading of the remainder `R_P` plus `χ'(t)` times
the reading of the profile `A₁ + C[A₁]` (`activationPrimary`). This is the formula
`R_V = R_P♮ + R_χ♮` of (5.46) with `R_χ = χ'(A₁ + C[A₁])` of (3.8). It follows from
`residual_eq_graph_tail_add_switch` and `PhysicalLeadingInput.ofPaperCutoff_switch_eval`. -/
theorem residual_eq_graph_tail_add_paperCutoff
    (b : PhysicalApproximationData g q depth)
    {t₀ ell D C r h : ℝ} {center : ℝ → Vec3}
    (w : SeedOn M K center t₀ T ell D C) (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    (hLeading : b.leading = PhysicalLeadingInput.ofPaperCutoff g w reg χ hX hU hper hodd hAmp)
    {t : ℝ} (ht : t ∈ I) :
    b.residual t = graphRead InvLabel (b.operators.remainder b.profiles depth) t +
      χ.derivative t • transportedProfile InvLabel k (activationPrimary (h := h) w g.inverse) t := by
  rw [b.residual_eq_graph_tail_add_switch]
  congr 1
  funext x
  exact b.paperCutoffSwitch_slice_eq w reg χ hX hU hper hodd hAmp hLeading ht _ _

/-- Lemma 5.8's residual estimate for any smooth closed-slab cutoff,
using the actual level tail and unswitched two-jet estimate.

Let `b`, `χ` and the seed `w` be as in `residual_eq_graph_tail_add_paperCutoff`. Let
`D, freq, L ≥ 1`, `ell⁻¹ ≤ D^a`, `h = freq^(-1/2)`, `|k| ≤ D · freq`, and let the weighted label
derivatives up to the order two of the inverse deformation be at most `L D`. Assume that the
remainder of the expansion has unweighted norm of order two at most
`Ctail · freq^(-5/4 - 2 depth/3)`, that `γ` is continuous and nonnegative on `[t₀, T]`, and
that on `[t₀, T]` the scaled derivatives up to the order two of `A₁ + C[A₁]` at the time `t`
are at most `γ(t) · Cprimary D^p freq^(-5/4)`. Let `Cstep` be at least the two budgets
`hTailCap` and `hPrimaryCap`. Then at every time `t` of `[0, T]` the residual is of class
`C^{1,1/2}` and
`‖R_V(t)‖ ≤ Cstep · freq² (freq^(-2 depth/3) + χ.derivativeSize γ)` in the `C^{1,1/2}` norm.

This is the last bound of (5.48). In Theorem 7.1 the depth makes the first term small and
the gain of the wave makes the second term small. The proof is
`residual_holder_of_measuredTail_and_primary` with the factor `χ'` and its supremum
`derivativeSize_bounds`. -/
theorem residual_holder_of_paperCutoff
    (b : PhysicalApproximationData g q depth)
    {t₀ ell D C r h freq L Ctail Cprimary Cstep : ℝ} {a p : ℕ} {center : ℝ → Vec3}
    (w : SeedOn M K center t₀ T ell D C) (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    (hLeading : b.leading = PhysicalLeadingInput.ofPaperCutoff g w reg χ hX hU hper hodd hAmp)
    (hD : 1 ≤ D) (hf : 1 ≤ freq) (hL : 1 ≤ L) (hCt : 0 ≤ Ctail) (hCp : 0 ≤ Cprimary)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hCoframe : ∀ t ∈ I, ∀ j ≤ (2 : ℕ), ∀ a,
      ell ^ j * ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ (X t 0) (X 0 t x)) a‖ ≤ L * D)
    (hTail : unweightedSeminorm False ell h 2 hT (b.operators.remainder b.profiles depth) ≤
      Ctail * freq ^ hierarchyOscExponent (depth + 1))
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hPrimary : ∀ t ∈ Icc t₀ T, PhaseJetBound 2
      (γ t * (Cprimary * D ^ p * freq ^ (-5 / 4 : ℝ)))
      (scaledPhaseProfile ell h (activationPrimary (h := h) w g.inverse t)))
    (hγ₀ : ∀ t ∈ Icc t₀ T, 0 ≤ γ t)
    (hTailCap : 6 * ((((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) *
      ((4 : ℝ) ^ (2 : ℕ) * Ctail) * D ^ ((max a 1 + 1) * 2)) ≤ Cstep)
    (hPrimaryCap : 6 * ((((3 : ℝ) * 2 ^ (2 : ℕ) * (2 * L)) ^ (2 : ℕ)) *
      Cprimary * D ^ ((max a 1 + 1) * 2 + p)) ≤ Cstep) :
    ∀ t ∈ I, SpatialHolderHalf 1 (b.residual t) ∧ spatialHolderHalfNorm 1 (b.residual t) ≤
      Cstep * freq ^ (2 : ℝ) * (freq ^ (-2 * (depth : ℝ) / 3) + χ.derivativeSize γ) := by
  obtain ⟨hS, hSwitch⟩ := χ.derivativeSize_bounds hT reg.nonneg_start reg.start_lt_end.le hγ hγ₀
  have hReg (t : ℝ) (ht : t ∈ Icc t₀ T) (hσ : χ.derivative t ≠ 0) :
      ContDiff ℝ ∞ (Function.uncurry (activationPrimary (h := h) w g.inverse t)) := by
    let F := b.leading.leadingSwitch + b.leading.completionSwitch
    have hEq := b.paperCutoffSwitch_slice_eq w reg χ hX hU hper hodd hAmp hLeading
      ⟨reg.nonneg_start.trans ht.1, ht.2⟩
    have he : Function.uncurry (activationPrimary (h := h) w g.inverse t) =
        fun z => (χ.derivative t)⁻¹ • slice F t z.1 z.2 := by
      funext z
      change activationPrimary (h := h) w g.inverse t z.1 z.2 =
        (χ.derivative t)⁻¹ • slice F t z.1 z.2
      rw [hEq, smul_smul, inv_mul_cancel₀ hσ, one_smul]
    rw [he]
    exact (contDiff_slice F ⟨reg.nonneg_start.trans ht.1, ht.2⟩).const_smul (χ.derivative t)⁻¹
  exact b.residual_holder_of_measuredTail_and_primary hX hU hper reg.envelope_pos reg.phase_pos hD
    hf hL hCt hCp hS hLabel hWidth hCarrier hCoframe hTail hReg hPrimary hγ₀ hSwitch
    (fun _ ht hpre => χ.derivative_zero_before hT ht hpre)
    (fun _ ht => b.residual_eq_graph_tail_add_paperCutoff w reg χ hX hU hper hodd hAmp hLeading ht)
    hTailCap hPrimaryCap

end HierarchyTwistedProfile.PhysicalApproximationData

end

end TorusEuler
