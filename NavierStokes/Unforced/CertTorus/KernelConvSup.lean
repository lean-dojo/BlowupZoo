/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral

/-!
# The convolution of the Leray kernel with a bounded tensor, bounded by `τ^{-1/2}`

For `τ > 0`, the convolution of the Leray kernel with a measurable tensor `F` bounded by `A` is
bounded at every point by `C τ^{-1/2} A`. `Breakdown.FarField.kernelConvSup_of_l1` proves this
proposition, `KernelConvSup`, from the `L¹` bound `KernelL1Bound` of the kernel: each of the 27
terms is at most the `L¹` norm of a kernel component times `A`.
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, and `KernelConvSup` is a
hypothesis of four theorems on the Duhamel formula and of
`Breakdown.FarField.farFieldDecay_of_parts`.

## Motivation

In the integral equation of a profile the kernel is convolved with the tensor `W ⊗ W` of a
bounded field, and the result is integrated over `τ` in `(0, ∞)` with the weight
`(1 + τ)⁻¹`. The integral converges at `τ = 0` because the convolution is bounded by a
constant times `τ^{-1/2}` times the supremum of the tensor. This is the proposition
`KernelConvSup`. It serves the integral equation of an orbit and the decay of the far field
in the proof that a weak profile gives a profile, on the way from a cell system to the
statement on the torus (question `unforced`).

## The idea

Each component of `kernelConv τ F (y)` is a sum of nine integrals of a kernel component
against a component of `F`, and each such integral is at most the `L¹` norm of the kernel
times the supremum `A` of `F`. The `L¹` norm is at most `C τ^{-1/2}`. Three components with
nine terms each give the constant `27 C`.

## Main results

* **general lemma** `Breakdown.FarField.kernelConvSup_of_l1`: `KernelL1Bound` (and
  `LerayKernelMeasurable`) implies `KernelConvSup`: there is `C` such that for `τ > 0`, a
  measurable tensor `F` with `‖F z‖ ≤ A` for all `z`, and every `y`,
  `‖kernelConv τ F y‖ ≤ C τ^{-1/2} A`.

The module has no other declaration.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatements`. The
hypothesis is proved in `NavierStokes.Unforced.CertTorus.KernelL1Bound`. The theorem is used
in `NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, which states
`Breakdown.FarField.kernelConvSup_holds`; this is a hypothesis of four theorems on the
Duhamel formula and of `Breakdown.FarField.farFieldDecay_of_parts`.

## What stays open

Nothing: the implication is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

/-- `KernelL1Bound` and `LerayKernelMeasurable` imply `KernelConvSup`. The conclusion says that
there is `C` such that `‖kernelConv τ F y‖ ≤ C * τ ^ (-(1 / 2)) * A` for `τ > 0`, every measurable
tensor `F` with `‖F z‖ ≤ A` for all `z`, and every `y`. The first hypothesis says that
`lerayKernel i j k τ` is integrable with `∫ x, |lerayKernel i j k τ x| ≤ C * τ ^ (-(1 / 2))` for
`τ > 0`. -/
theorem kernelConvSup_of_l1 : KernelL1Bound → LerayKernelMeasurable → KernelConvSup := by
  intro hL1 _
  obtain ⟨C, hC⟩ := hL1
  refine ⟨27 * C, ?_⟩
  intro τ hτ F _ A hA y
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA 0)
  have hFjk : ∀ z j k, |F z j k| ≤ A := fun z j k =>
    le_trans (le_trans (norm_le_pi_norm (F z j) k) (norm_le_pi_norm (F z) j)) (hA z)
  have hcoord : ∀ i : Fin 3,
      ‖∫ z, ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k‖ ≤
        9 * (C * τ ^ (-(1 / 2 : ℝ))) * A := by
    intro i
    have hint : ∀ j k : Fin 3, Integrable (fun z => |lerayKernel i j k τ (y - z)| * A) := by
      intro j k
      exact (((hC i j k τ hτ).1.comp_sub_left y).abs).mul_const A
    have hbound : ∀ z, ‖∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k‖ ≤
        ∑ j : Fin 3, ∑ k : Fin 3, |lerayKernel i j k τ (y - z)| * A := by
      intro z
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hFjk z j k) (abs_nonneg _)
    have hgi : Integrable (fun z => ∑ j : Fin 3, ∑ k : Fin 3, |lerayKernel i j k τ (y - z)| * A) :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
    refine le_trans (norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall hbound)) ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    have hterm : ∀ j k : Fin 3, ∫ z, |lerayKernel i j k τ (y - z)| * A ≤
        C * τ ^ (-(1 / 2 : ℝ)) * A := by
      intro j k
      rw [integral_mul_const]
      have he : ∫ z, |lerayKernel i j k τ (y - z)| = ∫ x, |lerayKernel i j k τ x| :=
        integral_sub_left_eq_self (fun x => |lerayKernel i j k τ x|) volume y
      rw [he]
      exact mul_le_mul_of_nonneg_right (hC i j k τ hτ).2 hA0
    calc ∑ j : Fin 3, ∫ z, ∑ k : Fin 3, |lerayKernel i j k τ (y - z)| * A
        = ∑ j : Fin 3, ∑ k : Fin 3, ∫ z, |lerayKernel i j k τ (y - z)| * A := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact integral_finsetSum _ fun k _ => hint j k
      _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, C * τ ^ (-(1 / 2 : ℝ)) * A :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
      _ = 9 * (C * τ ^ (-(1 / 2 : ℝ))) * A := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  unfold kernelConv
  calc ‖∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k) •
        unitVector i‖
      ≤ ∑ i : Fin 3, ‖(∫ z, ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y - z) * F z j k) •
        unitVector i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, 9 * (C * τ ^ (-(1 / 2 : ℝ))) * A := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hu : ‖unitVector i‖ = 1 := by
          simp [unitVector]
        rw [hu, mul_one]
        exact hcoord i
    _ = 27 * C * τ ^ (-(1 / 2 : ℝ)) * A := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Breakdown.FarField
