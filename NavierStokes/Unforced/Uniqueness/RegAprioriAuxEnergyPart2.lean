/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxNonlin
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The nonlinear term of the `Ḣ¹` energy inequality

## Motivation

The energy inequality at the level of `Ḣ¹` has the nonlinear term `∫ |ξ|² |f| |N(f)| dξ`. How is
it bounded by the `Ḣ¹` and `Ḣ²` norms? The bound serves the a priori estimate of the regularity
step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

`f` is the Fourier transform of a real divergence-free field and `N(f)` is the Fourier transform
of the projected advection term, a sum of convolutions of components of `f` times `ξ`. So
`|N(f)(ξ)|` is at most a constant times `|ξ| (|f| ∗ |f|)(ξ)`. Since `|ξ| ≤ |η| + |ξ - η|`, one
has `|ξ| (h ∗ h)(ξ) ≤ 2 ((|·| h) ∗ h)(ξ)`. Young's inequality
`∫ v (g ∗ h) ≤ ‖v‖_{L²} ‖g‖_{L²} ‖h‖_{L¹}` with `v = |ξ|² |f|`, `g = |ξ| |f|`, `h = |f|`, and the
bound `‖f‖_{L¹} ≤ C ‖f‖^{1/2}_{Ḣ¹} ‖f‖^{1/2}_{Ḣ²}` give the exponents `3/2` and `3/2`.

## Main results

* **general lemma** `Breakdown.SmoothFlow.lintegral_mul_conv_le`: for nonnegative functions `v`,
  `g`, `h` on `ℝ³` that are measurable up to null sets,
  `∫ v(ξ) ∫ g(η) h(ξ - η) dη dξ ≤ ‖v‖_{L²} ‖g‖_{L²} ‖h‖_{L¹}`.
* **general lemma** `Breakdown.SmoothFlow.ofReal_norm_mul_lintegral_le`: for such an `h` and every
  `ξ`, `|ξ| ∫ h(η) h(ξ - η) dη ≤ 2 ∫ |η| h(η) h(ξ - η) dη`.
* **all** `Breakdown.SmoothFlow.lintegral_weight_mul_nonlinSymbol_le`: there is a constant `C`
  such that for every measurable solenoidal symbol `f` with `‖f‖_{H³}` finite,
  `∫ |ξ|² |f(ξ)| |N(f)(ξ)| dξ ≤ C ‖f‖^{3/2}_{Ḣ¹} ‖f‖^{3/2}_{Ḣ²}`.

## Relations

Uses `Breakdown.SmoothFlow.freqL1_le_supBound` of
`NavierStokes.Unforced.Uniqueness.RegToolkitAuxSupBound` and the bound of the nonlinear symbol of
`NavierStokes.Unforced.Uniqueness.RegPersistAuxNonlin`. The last theorem is used by
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergy` and by
`NavierStokes.Unforced.Frac.RegPowerDissipation`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. The last one gives the existence
of the constant `C`, not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private lemma aemeasurable_sub_comp {h : Space → ℝ≥0∞} (hh : AEMeasurable h volume) :
    AEMeasurable (fun p : Space × Space => h (p.1 - p.2)) (volume.prod volume) :=
  hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)

private lemma aemeasurable_sub_left_comp {h : Space → ℝ≥0∞} (hh : AEMeasurable h volume) (ξ : Space) :
    AEMeasurable (fun η : Space => h (ξ - η)) volume :=
  hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume ξ)

/-- For nonnegative functions `v`, `g`, `h` on `ℝ³` that are measurable up to null sets,
`∫ v(ξ) ∫ g(η) h(ξ - η) dη dξ ≤ ‖v‖_{L²} ‖g‖_{L²} ‖h‖_{L¹}`. -/
theorem lintegral_mul_conv_le {v g h : Space → ℝ≥0∞} (hv : AEMeasurable v volume)
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ ξ, v ξ * ∫⁻ η, g η * h (ξ - η) ≤
      (∫⁻ ξ, v ξ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ η, g η ^ 2) ^ (1 / 2 : ℝ) * ∫⁻ ξ, h ξ := by
  have hd := aemeasurable_sub_comp hh
  have hA : AEMeasurable (fun p : Space × Space => v p.1 * h (p.1 - p.2) ^ (1 / 2 : ℝ))
      (volume.prod volume) := hv.comp_fst.mul (hd.pow_const _)
  have hB : AEMeasurable (fun p : Space × Space => g p.2 * h (p.1 - p.2) ^ (1 / 2 : ℝ))
      (volume.prod volume) := hg.comp_snd.mul (hd.pow_const _)
  have e1 : ∫⁻ ξ, v ξ * ∫⁻ η, g η * h (ξ - η) =
      ∫⁻ p : Space × Space, v p.1 * h (p.1 - p.2) ^ (1 / 2 : ℝ) *
        (g p.2 * h (p.1 - p.2) ^ (1 / 2 : ℝ)) ∂(volume.prod volume) := by
    rw [lintegral_prod (fun p : Space × Space => v p.1 * h (p.1 - p.2) ^ (1 / 2 : ℝ) *
        (g p.2 * h (p.1 - p.2) ^ (1 / 2 : ℝ))) (by exact hA.mul hB)]
    refine lintegral_congr fun ξ => ?_
    dsimp only
    rw [← lintegral_const_mul'' (v ξ) (f := fun η => g η * h (ξ - η))
      (by exact hg.mul (aemeasurable_sub_left_comp hh ξ))]
    refine lintegral_congr fun η => ?_
    rw [show v ξ * h (ξ - η) ^ (1 / 2 : ℝ) * (g η * h (ξ - η) ^ (1 / 2 : ℝ)) =
      v ξ * (g η * (h (ξ - η) ^ (1 / 2 : ℝ) * h (ξ - η) ^ (1 / 2 : ℝ))) by ring, rpow_half_mul_rpow_half]
  have e2 : ∫⁻ p : Space × Space, (v p.1 * h (p.1 - p.2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂(volume.prod volume) =
      (∫⁻ ξ, v ξ ^ 2) * ∫⁻ ξ, h ξ := by
    simp_rw [mul_rpow_half_rpow_two]
    rw [lintegral_prod (fun p : Space × Space => v p.1 ^ 2 * h (p.1 - p.2))
      (by exact (hv.comp_fst.pow_const 2).mul hd), ← lintegral_mul_const'' _ (hv.pow_const 2)]
    refine lintegral_congr fun ξ => ?_
    dsimp only
    rw [lintegral_const_mul'' _ (aemeasurable_sub_left_comp hh ξ), lintegral_sub_left_eq_self]
  have e3 : ∫⁻ p : Space × Space, (g p.2 * h (p.1 - p.2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂(volume.prod volume) =
      (∫⁻ η, g η ^ 2) * ∫⁻ ξ, h ξ := by
    simp_rw [mul_rpow_half_rpow_two]
    rw [lintegral_prod_symm (fun p : Space × Space => g p.2 ^ 2 * h (p.1 - p.2))
      (by exact (hg.comp_snd.pow_const 2).mul hd), ← lintegral_mul_const'' _ (hg.pow_const 2)]
    refine lintegral_congr fun η => ?_
    dsimp only
    rw [lintegral_const_mul'' _ (f := fun x => h (x - η)) (by exact (hh.comp_quasiMeasurePreserving (measurePreserving_sub_right volume η).quasiMeasurePreserving)),
      lintegral_sub_right_eq_self]
  rw [e1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hA hB).trans (le_of_eq ?_)
  beta_reduce
  rw [e2, e3, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc (∫⁻ ξ, v ξ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ ξ, h ξ) ^ (1 / 2 : ℝ) *
        ((∫⁻ η, g η ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ ξ, h ξ) ^ (1 / 2 : ℝ))
      = (∫⁻ ξ, v ξ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ η, g η ^ 2) ^ (1 / 2 : ℝ) *
          ((∫⁻ ξ, h ξ) ^ (1 / 2 : ℝ) * (∫⁻ ξ, h ξ) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [rpow_half_mul_rpow_half]

/-- For a nonnegative function `h` on `ℝ³` that is measurable up to a null set and every `ξ`,
`|ξ| ∫ h(η) h(ξ - η) dη ≤ 2 ∫ |η| h(η) h(ξ - η) dη`. -/
theorem ofReal_norm_mul_lintegral_le {h : Space → ℝ≥0∞} (hh : AEMeasurable h volume) (ξ : Space) :
    ENNReal.ofReal ‖ξ‖ * ∫⁻ η, h η * h (ξ - η) ≤
      2 * ∫⁻ η, ENNReal.ofReal ‖η‖ * h η * h (ξ - η) := by
  have hs := aemeasurable_sub_left_comp hh ξ
  have hm : AEMeasurable (fun η : Space => ENNReal.ofReal ‖η‖ * h η * h (ξ - η)) volume :=
    (continuous_norm.measurable.ennreal_ofReal.aemeasurable.mul hh).mul hs
  calc ENNReal.ofReal ‖ξ‖ * ∫⁻ η, h η * h (ξ - η)
      = ∫⁻ η, ENNReal.ofReal ‖ξ‖ * (h η * h (ξ - η)) := (lintegral_const_mul'' _ (hh.mul hs)).symm
    _ ≤ ∫⁻ η, (ENNReal.ofReal ‖η‖ * h η * h (ξ - η) +
          ENNReal.ofReal ‖ξ - η‖ * h (ξ - η) * h (ξ - (ξ - η))) := by
        refine lintegral_mono fun η => ?_
        rw [sub_sub_cancel]
        calc ENNReal.ofReal ‖ξ‖ * (h η * h (ξ - η))
            ≤ (ENNReal.ofReal ‖η‖ + ENNReal.ofReal ‖ξ - η‖) * (h η * h (ξ - η)) := by
              gcongr
              rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (norm_le_norm_add_norm_sub' ξ η)
          _ = _ := by ring
    _ = (∫⁻ η, ENNReal.ofReal ‖η‖ * h η * h (ξ - η)) +
          ∫⁻ η, ENNReal.ofReal ‖ξ - η‖ * h (ξ - η) * h (ξ - (ξ - η)) := lintegral_add_left' hm _
    _ = 2 * ∫⁻ η, ENNReal.ofReal ‖η‖ * h η * h (ξ - η) := by
        rw [lintegral_sub_left_eq_self (fun η => ENNReal.ofReal ‖η‖ * h η * h (ξ - η)) ξ, two_mul]

/-- There is `C` with `∫ |ξ|² |f(ξ)| |N(f)(ξ)| dξ ≤ C ‖f‖^{3/2}_{Ḣ¹} ‖f‖^{3/2}_{Ḣ²}` for every
solenoidal symbol `f` with `‖f‖_{H³}` finite. Here `N(f)` is `nonlinSymbol f`, and `f` is measurable
up to a null set. -/
theorem lintegral_weight_mul_nonlinSymbol_le : ∃ C : ℝ, ∀ f : Space → Coef,
    AEStronglyMeasurable f volume → IsSolenoidalSymbol f → hsNormSq 3 f < ⊤ →
      ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖f ξ‖ₑ * ‖nonlinSymbol f ξ‖ₑ) ≤
        ENNReal.ofReal C * homNormSq 1 f ^ (3 / 4 : ℝ) * homNormSq 2 f ^ (3 / 4 : ℝ) := by
  obtain ⟨C0, hC0⟩ := enorm_nonlinSymbol_le
  obtain ⟨CA, hCA⟩ := Breakdown.SmoothFlow.freqL1_le_supBound
  refine ⟨2 * max C0 0 * max CA 0, fun f hf hsol h3 => ?_⟩
  have hh : AEMeasurable (fun η => ‖f η‖ₑ) volume := hf.eNorm
  have hv : AEMeasurable (fun ξ : Space => ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ) volume :=
    (continuous_norm.pow _).measurable.ennreal_ofReal.aemeasurable.mul hh
  have hg : AEMeasurable (fun η : Space => ENNReal.ofReal ‖η‖ * ‖f η‖ₑ) volume :=
    continuous_norm.measurable.ennreal_ofReal.aemeasurable.mul hh
  have hpt : ∀ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖f ξ‖ₑ * ‖nonlinSymbol f ξ‖ₑ) ≤
      ENNReal.ofReal (2 * max C0 0) * ((ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ) *
        ∫⁻ η, (ENNReal.ofReal ‖η‖ * ‖f η‖ₑ) * ‖f (ξ - η)‖ₑ) := by
    intro ξ
    have h1 := hC0 f hf hsol h3 ξ
    have h2 := ofReal_norm_mul_lintegral_le hh ξ
    have h0 : ENNReal.ofReal (C0 * ‖ξ‖) ≤ ENNReal.ofReal (max C0 0) * ENNReal.ofReal ‖ξ‖ := by
      rw [← ENNReal.ofReal_mul (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖f ξ‖ₑ * ‖nonlinSymbol f ξ‖ₑ)
        ≤ ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖f ξ‖ₑ * (ENNReal.ofReal (max C0 0) * ENNReal.ofReal ‖ξ‖ *
            ∫⁻ η, ‖f η‖ₑ * ‖f (ξ - η)‖ₑ)) := by
          gcongr; exact h1.trans (by gcongr)
      _ = ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ * ENNReal.ofReal (max C0 0) *
            (ENNReal.ofReal ‖ξ‖ * ∫⁻ η, ‖f η‖ₑ * ‖f (ξ - η)‖ₑ) := by ring
      _ ≤ ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ * ENNReal.ofReal (max C0 0) *
            (2 * ∫⁻ η, ENNReal.ofReal ‖η‖ * ‖f η‖ₑ * ‖f (ξ - η)‖ₑ) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  have hv2 : ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ) ^ 2 = homNormSq 2 f := by
    unfold homNormSq
    refine lintegral_congr fun ξ => ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  have hg2 : ∫⁻ η, (ENNReal.ofReal ‖η‖ * ‖f η‖ₑ) ^ 2 = homNormSq 1 f := by
    unfold homNormSq
    refine lintegral_congr fun η => ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hW := hCA f
  calc ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * (‖f ξ‖ₑ * ‖nonlinSymbol f ξ‖ₑ)
      ≤ ∫⁻ ξ, ENNReal.ofReal (2 * max C0 0) * ((ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ) *
          ∫⁻ η, (ENNReal.ofReal ‖η‖ * ‖f η‖ₑ) * ‖f (ξ - η)‖ₑ) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * max C0 0) * ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ (2 * 1)) * ‖f ξ‖ₑ) *
          ∫⁻ η, (ENNReal.ofReal ‖η‖ * ‖f η‖ₑ) * ‖f (ξ - η)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * max C0 0) * (homNormSq 2 f ^ (1 / 2 : ℝ) * homNormSq 1 f ^ (1 / 2 : ℝ) *
          freqL1Norm f) := by
        gcongr
        refine (lintegral_mul_conv_le hv hg hh).trans (le_of_eq ?_)
        rw [hv2, hg2]; rfl
    _ ≤ ENNReal.ofReal (2 * max C0 0) * (homNormSq 2 f ^ (1 / 2 : ℝ) * homNormSq 1 f ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (max CA 0) * homNormSq 1 f ^ (1 / 4 : ℝ) * homNormSq 2 f ^ (1 / 4 : ℝ))) := by
        gcongr
        refine hW.trans ?_
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (2 * max C0 0) * ENNReal.ofReal (max CA 0) *
          (homNormSq 1 f ^ (1 / 2 : ℝ) * homNormSq 1 f ^ (1 / 4 : ℝ)) *
          (homNormSq 2 f ^ (1 / 2 : ℝ) * homNormSq 2 f ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by
        rw [rpow_half_mul_rpow_quarter, rpow_half_mul_rpow_quarter, ← ENNReal.ofReal_mul (by positivity)]

end Breakdown.SmoothFlow
