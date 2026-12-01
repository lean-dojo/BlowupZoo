/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure
public import NavierStokes.Unforced.Cert.CoerciveSmoothDensityMeasure

/-!
# The negative parts of the split density converge along a smooth approximation

If real functions converge in `L¹` over one period and `ℝ³`, then the integrals of their negative
parts converge. `Breakdown.Coercive.Internal.DensityPassage.negPart_tendsto` states it for
measurable `Jₙ` and `J₀` with `∫∫ |J₀|` finite and `∫∫ |Jₙ - J₀| → 0`, and
`Breakdown.Coercive.Internal.DensityPassage.tsum_negPart_tendsto` for a family summed over the
modes. `NavierStokes.Unforced.Cert.CoerciveDensityPassage` applies them to the stretch form and to
the rest terms, whose negative parts form the negative side of the split lower bound.

## Motivation

In the limit passage the negative side of the split lower bound must converge, not only stay
bounded, because it stands on the larger side of the inequality. This module proves the
general statement: if functions converge in `L¹` over a period and space, the integrals of
their negative parts converge; it serves the coercive chain and the cell chain (question
`unforced`).

## The idea

For real numbers, `(-a)⁺ ≤ (-b)⁺ + |a - b|`. So if `∫∫ |Jₙ - J₀| → 0` and `∫∫ |J₀|` is finite,
then `∫∫ (-J₀)⁺` is finite, and `∫∫ (-Jₙ)⁺` is squeezed between `∫∫ (-J₀)⁺ - ∫∫ |Jₙ - J₀|` and
`∫∫ (-J₀)⁺ + ∫∫ |Jₙ - J₀|`, so it converges to `∫∫ (-J₀)⁺`. The same holds for a family indexed
by the modes, with the sum over the modes inside the integral. For this case the squeeze is
stated as a sandwich lemma for integrals of nonnegative functions: if `Aₙ ≤ A₀ + Eₙ` and
`A₀ ≤ Aₙ + Eₙ` with `∫∫ A₀` finite and `∫∫ Eₙ → 0`, then `∫∫ Aₙ → ∫∫ A₀`.

## Main results

All integrals are over one period and `ℝ³`.

* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.negPart_tendsto`: for measurable
  `Jₙ`, `J₀` with `∫∫ |J₀|` finite and `∫∫ |Jₙ - J₀| → 0`, the integral `∫∫ (-J₀)⁺` is finite and
  `∫∫ (-Jₙ)⁺` converges to it.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.tsum_negPart_tendsto`: the same for
  `Σ_ι (-Rₙ ι)⁺`, when `∫∫ Σ_ι |R₀ ι|` is finite and `∫∫ Σ_ι |Rₙ ι - R₀ ι| → 0`.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.lintegral_tendsto_of_sandwich`: the
  sandwich lemma above.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.splitRight_integral_eq`: the
  integral of `splitRight` with the block term zero is the integral of `Σ_ι (-R ι)⁺` plus the
  integral of `(-J)⁺`.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.iterated_lintegral_add_right`: the
  iterated integral of a sum is the sum of the iterated integrals, when the second summand is
  measurable.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.periodL2_sub_of`: the difference of
  two measurable fields that are square integrable over a period is square integrable.

## Relations

`Breakdown.Coercive.splitRight` is defined in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage` applies `tsum_negPart_tendsto` to the rest
terms and `negPart_tendsto` to the stretch form, and combines them with
`splitRight_integral_eq`. `NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence`
and `NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` use the same lemmas for
piece weights.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.DensityPassage

open PairingSplitInternal (periodMeasure)

/-- For `f`, `g` with values in `[0, ∞]`, `∫₀¹ ∫ (f + g) = ∫₀¹ ∫ f + ∫₀¹ ∫ g`, when `g` is almost
everywhere measurable on `[0, 1] × ℝ³`. The integrals are iterated, first over `ℝ³` and then over
one period. -/
theorem iterated_lintegral_add_right (f : ℝ → Space → ℝ≥0∞) {g : ℝ → Space → ℝ≥0∞}
    (hg : AEMeasurable (fun z : ℝ × Space => g z.1 z.2) periodMeasure) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (f σ y + g σ y)) =
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, f σ y) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, g σ y := by
  have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), AEMeasurable (fun y => g σ y) volume := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with σ hσ
    exact ⟨fun y => hg.mk _ (σ, y), hg.measurable_mk.comp measurable_prodMk_left, hσ⟩
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (f σ y + g σ y))
      = ∫⁻ σ in Set.Icc (0 : ℝ) 1, ((∫⁻ y, f σ y) + ∫⁻ y, g σ y) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with σ hσ
        exact lintegral_add_right' _ hσ
    _ = _ := lintegral_add_right' _ hg.lintegral_prod_right'

/-- For measurable `Jₙ`, `J₀` with `∫∫ |J₀|` finite and `∫∫ |Jₙ - J₀| → 0`, the integral `∫∫ (-J₀)⁺`
is finite and `∫∫ (-Jₙ)⁺` converges to it. The integrals are over one period and `ℝ³`. -/
theorem negPart_tendsto {J : ℕ → ℝ → Space → ℝ} {J₀ : ℝ → Space → ℝ}
    (hm : ∀ n, AEMeasurable (fun z : ℝ × Space => J n z.1 z.2) periodMeasure)
    (hm₀ : AEMeasurable (fun z : ℝ × Space => J₀ z.1 z.2) periodMeasure)
    (hf : periodLIntegral (fun σ y => |J₀ σ y|) < ⊤)
    (hc : Tendsto (fun n => periodLIntegral (fun σ y => |J n σ y - J₀ σ y|)) atTop (𝓝 0)) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J₀ σ y)) < ⊤ ∧
      Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J n σ y)) atTop
        (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J₀ σ y))) := by
  set a := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J₀ σ y) with ha
  set e : ℕ → ℝ≥0∞ := fun n => periodLIntegral (fun σ y => |J n σ y - J₀ σ y|) with he
  have hmd : ∀ n, AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (|J n z.1 z.2 - J₀ z.1 z.2|))
      periodMeasure := fun n =>
    (continuous_abs.measurable.comp_aemeasurable ((hm n).sub hm₀)).ennreal_ofReal
  have hfin : a < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun σ => lintegral_mono fun y => ?_) hf
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have up : ∀ n, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J n σ y)) ≤ a + e n := fun n => by
    calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J n σ y))
        ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
            (ENNReal.ofReal (-J₀ σ y) + ENNReal.ofReal (|J n σ y - J₀ σ y|)) :=
          lintegral_mono fun σ => lintegral_mono fun y =>
            (ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (J n σ y - J₀ σ y)])).trans ENNReal.ofReal_add_le
      _ = a + e n := iterated_lintegral_add_right _ (hmd n)
  have low : ∀ n, a ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J n σ y)) + e n := fun n => by
    calc a ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
            (ENNReal.ofReal (-J n σ y) + ENNReal.ofReal (|J n σ y - J₀ σ y|)) :=
          lintegral_mono fun σ => lintegral_mono fun y =>
            (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (J n σ y - J₀ σ y)])).trans ENNReal.ofReal_add_le
      _ = _ := iterated_lintegral_add_right _ (hmd n)
  refine ⟨hfin, ?_⟩
  have hl : Tendsto (fun n => a - e n) atTop (𝓝 (a - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hc (Or.inl hfin.ne)
  have hu : Tendsto (fun n => a + e n) atTop (𝓝 (a + 0)) := tendsto_const_nhds.add hc
  rw [tsub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => tsub_le_iff_right.2 (low n)) up

theorem splitRight_integral_eq {R : ℝ → Space → ℤ × ℤ → ℝ} {J : ℝ → Space → ℝ}
    (hJ : AEMeasurable (fun z : ℝ × Space => J z.1 z.2) periodMeasure) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, splitRight R (fun _ _ => 0) J σ y) =
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-R σ y ι)) +
        ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J σ y) := by
  simp only [splitRight, neg_zero, ENNReal.ofReal_zero, add_zero]
  exact iterated_lintegral_add_right _ hJ.neg.ennreal_ofReal

/-- If `Aₙ ≤ A₀ + Eₙ` and `A₀ ≤ Aₙ + Eₙ` pointwise, `∫∫ A₀` is finite and `∫∫ Eₙ → 0`, then
`∫∫ Aₙ → ∫∫ A₀`. The functions have values in `[0, ∞]`, the `Eₙ` are measurable up to null sets, and
the integrals are over one period and `ℝ³`. -/
theorem lintegral_tendsto_of_sandwich {A : ℕ → ℝ → Space → ℝ≥0∞} {A₀ : ℝ → Space → ℝ≥0∞}
    {E : ℕ → ℝ → Space → ℝ≥0∞}
    (hE : ∀ n, AEMeasurable (fun z : ℝ × Space => E n z.1 z.2) periodMeasure)
    (hup : ∀ n σ y, A n σ y ≤ A₀ σ y + E n σ y) (hlow : ∀ n σ y, A₀ σ y ≤ A n σ y + E n σ y)
    (hfin : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A₀ σ y) < ⊤)
    (hc : Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, E n σ y) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A n σ y) atTop
      (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A₀ σ y)) := by
  set a := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A₀ σ y with ha
  set e : ℕ → ℝ≥0∞ := fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, E n σ y with he
  have up : ∀ n, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A n σ y) ≤ a + e n := fun n =>
    (lintegral_mono fun σ => lintegral_mono fun y => hup n σ y).trans_eq (iterated_lintegral_add_right _ (hE n))
  have low : ∀ n, a ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, A n σ y) + e n := fun n =>
    (lintegral_mono fun σ => lintegral_mono fun y => hlow n σ y).trans_eq (iterated_lintegral_add_right _ (hE n))
  have hl : Tendsto (fun n => a - e n) atTop (𝓝 (a - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hc (Or.inl hfin.ne)
  have hu : Tendsto (fun n => a + e n) atTop (𝓝 (a + 0)) := tendsto_const_nhds.add hc
  rw [tsub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => tsub_le_iff_right.2 (low n)) up

/-- If `∫∫ Σ_ι |R₀ ι|` is finite and `∫∫ Σ_ι |Rₙ ι - R₀ ι| → 0`, then `∫∫ Σ_ι (-R₀ ι)⁺` is finite
and `∫∫ Σ_ι (-Rₙ ι)⁺` converges to it. The sums are over the modes `ι` in `ℤ × ℤ`, the integrals are
over one period and `ℝ³`, and `Σ_ι |Rₙ ι - R₀ ι|` is assumed measurable up to a null set. -/
theorem tsum_negPart_tendsto {R : ℕ → ℝ → Space → ℤ × ℤ → ℝ} {R₀ : ℝ → Space → ℤ × ℤ → ℝ}
    (hm : ∀ n, AEMeasurable (fun z : ℝ × Space =>
      ∑' ι : ℤ × ℤ, ENNReal.ofReal (|R n z.1 z.2 ι - R₀ z.1 z.2 ι|)) periodMeasure)
    (hf : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (|R₀ σ y ι|)) < ⊤)
    (hc : Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ∑' ι : ℤ × ℤ, ENNReal.ofReal (|R n σ y ι - R₀ σ y ι|)) atTop (𝓝 0)) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-R₀ σ y ι)) < ⊤ ∧
      Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-R n σ y ι)) atTop
        (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-R₀ σ y ι))) := by
  have hfin : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-R₀ σ y ι)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun σ => lintegral_mono fun y =>
      tsum_le_tsum fun ι => ENNReal.ofReal_le_ofReal (neg_le_abs _)) hf
  refine ⟨hfin, lintegral_tendsto_of_sandwich hm (fun n σ y => ?_) (fun n σ y => ?_) hfin hc⟩
  · rw [← tsum_add]
    exact tsum_le_tsum fun ι =>
      (ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (R n σ y ι - R₀ σ y ι)])).trans ENNReal.ofReal_add_le
  · rw [← tsum_add]
    exact tsum_le_tsum fun ι =>
      (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (R n σ y ι - R₀ σ y ι)])).trans ENNReal.ofReal_add_le

theorem periodL2_sub_of {A B : ℝ → Space → Space}
    (hA : AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume)
    (hB : AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume)
    (hA2 : periodLIntegral (fun σ y => ‖A σ y‖ ^ 2) < ⊤)
    (hB2 : periodLIntegral (fun σ y => ‖B σ y‖ ^ 2) < ⊤) :
    periodLIntegral (fun σ y => ‖A σ y - B σ y‖ ^ 2) < ⊤ := by
  have h := PassageLimit.periodL2_add (B := fun σ y => -B σ y) hA hB.neg hA2 (by simpa using hB2)
  simpa [sub_eq_add_neg] using h

end Internal.DensityPassage

end Coercive

end Breakdown
