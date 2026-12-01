/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import NavierStokes.Unforced.FreqTr.StatementsBilinFormula
public import PDE.Analysis.Complex.Definitions

/-!
# The bilinear term of a smooth field of class `H¹` is the heat flow of its advection term

The bilinear term is defined by duality, and for a smooth divergence-free field `f` of class `H¹`
with `f` and `∇f` bounded it is the expected expression `K τ (f, f) = -e^{τΔ} P (f·∇)f`. This is
`Breakdown.Freq.bilinH1Formula`: if `BilinExists`, `H1Consistency` and `FieldOpRealized` hold, then
`bilinX τ (embedX f) (embedX f) = -heatDivFree τ ((f·∇)f)` for every such `f` and `τ > 0`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.bilinH1Formula_holds`, which
`NavierStokes.Unforced.Uniqueness.Space` uses.

## Motivation

For a smooth divergence-free field `f`, is the abstract bilinear term `K τ (f, f)` the expected
expression `-e^{τΔ} P (f·∇)f`? The identity links the mild formulation on the Fourier side to
the equation in physical space. The proof that a mild solution from a test field is a smooth
solution needs it (`Breakdown.MildRegular`, step 3 of the chain; question `unforced`). Every
headline chain reaches the module.

## The idea

Test against `ψ`. By the definition of the bilinear term the left side is `-T(f, f, Φ)` with
`Φ = phiX τ ψ`, where `T` is the trilinear form of the symbol of `f`. The consistency statement
`H1Consistency` says that the velocity and the derivatives of the symbol `embedX f` are `f` and
`∂ⱼf` almost everywhere, so `T(f, f, w) = ∫ (f·∇)f · w`. The advection term is in `L²` because
`f` is bounded and `∇f` is in `L²`. The adjoint identity
`⟨heatDivFree τ g, ψ⟩ = ⟨g, phiX τ ψ⟩` finishes the proof.

## Main results

* **all** `Breakdown.Freq.bilinH1Formula`: let `f` be smooth and divergence free, with `f` and
  its first derivatives in `L²` (`IsH1Field`) and with `f` and `∇f` bounded. Then for every
  `τ > 0`, `bilinX τ (embedX f) (embedX f) = -heatDivFree τ ((f·∇)f)`. Hypotheses: `BilinExists`,
  `H1Consistency` and `FieldOpRealized`; `TrilinearBound` is not used.

The other twelve declarations are private.

## Relations

The statement `Breakdown.Freq.BilinH1Formula` is defined in
`NavierStokes.Unforced.FreqTr.StatementsBilinFormula`, and `Breakdown.Freq.H1Consistency` is
proved in `NavierStokes.Unforced.FreqTr.H1Consistency`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.bilinH1Formula_holds`, and `NavierStokes.Unforced.Uniqueness.Space` passes it to
`Breakdown.SmoothFlow.mildRegular_of_freq`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses. The
formula is for bounded smooth fields of class `H¹` with both arguments equal.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.BilinH1

private def freqTrRealIsometry : L2C ≃ₗᵢ[ℝ] L2C :=
  { freqTrL2.toLinearEquiv.restrictScalars ℝ with norm_map' := freqTrL2.norm_map }

theorem inner_freqTrR (a b : L2C) :
    inner ℝ (freqTrR a) b = inner ℝ a (freqTrInvR b) :=
  freqTrRealIsometry.inner_map_eq_flip a b

private theorem heatDivFree_inner (h3 : FieldOpRealized) {τ : ℝ} (hτ : 0 < τ) (g : L2R) (ψ : X) :
    inner ℝ (heatDivFree τ g) ψ = inner ℝ g (phiX τ ψ) := by
  set M := fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) with hMdef
  have hM : ∀ f : L2C, (M f : Space → Coef) =ᵐ[volume] fun ξ => phiFactor τ ξ • f ξ := by
    intro f
    have hc : Continuous (fun ξ : Space => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) := by
      unfold phiFactor; fun_prop
    have := fieldOp_id_ae h3 hc.aestronglyMeasurable (norm_phiFactor_smul_le hτ) f
    simpa using this
  have hsa : ∀ a b : L2C, inner ℝ (M a) b = inner ℝ a (M b) := by
    intro a b
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM a, hM b] with x ha hb
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right]
  have hproj : ∀ w : L2C, inner ℝ (projX w) ψ = inner ℝ w (ψ : L2C) := fun w =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ψ w
  show inner ℝ (projX (M (freqTrR (complexify g)))) ψ = inner ℝ g (realPart (freqTrInvR (M ψ)))
  rw [hproj, hsa, inner_freqTrR, inner_complexify]

theorem advectionAt_eq_sum (f : Space → Space) (x : Space) :
    advectionAt f x = ∑ j : Fin 3, f x j • partialField f j x := by
  unfold advectionAt partialField
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (f x)]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul]
  simp [unitVector]

theorem advection_memLp {f : Space → Space} (hf : IsH1Field f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) :
    MemLp (fun x => advectionAt f x) 2 volume := by
  obtain ⟨C, hC⟩ := hb
  have hcont : Continuous f := hf.1.continuous
  have hco : ∀ j : Fin 3, MemLp (fun x => f x j) ⊤ volume := by
    intro j
    refine memLp_top_of_bound (C := C)
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _ |>.comp hcont)).aestronglyMeasurable ?_
    filter_upwards with x
    exact (PiLp.norm_apply_le (f x) j).trans (hC x).1
  have hs : MemLp (fun x => ∑ j : Fin 3, f x j • partialField f j x) 2 volume :=
    memLp_finsetSum Finset.univ (fun j _ => (hco j).smul (hf.2.2.2 j))
  simpa only [advectionAt_eq_sum] using hs

end Internal.BilinH1

open Internal.BilinH1 in
/-- If four statements of the model hold, then `BilinH1Formula` holds:
`bilinX τ (embedX f) (embedX f) = -heatDivFree τ ((f·∇)f)` for every `τ > 0`. Here `f` is smooth and
divergence free, with `f` and its first derivatives in `L²` (`IsH1Field`) and with `f` and `∇f`
bounded. The four are `BilinExists`, `H1Consistency`, `FieldOpRealized` and `TrilinearBound`, and
the proof does not use the last. -/
theorem bilinH1Formula (h1 : BilinExists) (h2 : H1Consistency) (h3 : FieldOpRealized)
    (_h4 : TrilinearBound) : BilinH1Formula := by
  intro f hf hb τ hτ
  apply ext_inner_right ℝ
  intro ψ
  obtain ⟨_, hv, hp⟩ := h2 f hf
  have hA := toLpOrZero_ae (advection_memLp hf hb)
  rw [Internal.bilinX_spec h1 hτ, inner_neg_left, heatDivFree_inner h3 hτ, bilinForm,
    MeasureTheory.L2.inner_def]
  have ht : trilinear (embedX f) (embedX f) (phiX τ ψ : Space → Space) =
      ∫ x, inner ℝ ((toLpOrZero 2 (fun x => advectionAt f x) : Space → Space) x)
        ((phiX τ ψ : Space → Space) x) := by
    unfold trilinear
    apply integral_congr_ae
    filter_upwards [hv, ae_all_iff.2 hp, hA] with x hx hpx hax
    rw [hax, advectionAt_eq_sum, sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx, hpx j, real_inner_smul_left]
  rw [ht]
  ring

end Breakdown.Freq
