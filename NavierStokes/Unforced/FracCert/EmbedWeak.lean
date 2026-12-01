/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeldParts
public import NavierStokes.Unforced.Weak.SliceEmbedding
public import NavierStokes.Unforced.Weak.PairingVelocity
public import NavierStokes.Unforced.Weak.VelocityWeakGradient
public import NavierStokes.Unforced.Weak.ZeroGradient
public import NavierStokes.Unforced.Weak.GradientFreqTr
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.Complex.Definitions

/-!
# A divergence-free field in L⁶ with square integrable weak gradient is an element of Freq.X

## Motivation

The fixed point of the steady certificate produces a field in physical space: in `L⁶`, with
a weak gradient in `L²` and zero divergence. The weak rotating profile of the chain is an
element of the Hilbert space `Freq.X` on the Fourier side. This module embeds the first
kind of object into the second. It serves the analogue with fractional dissipation of the
step "a certificate gives a weak profile" (question `unforced`); the cell layer of the
unforced equations also reaches it.

## The idea

The pair `(v, G)` with the bound `C = ∫ |v|⁶ + ∫ |G|²` is a slice in the sense of the
folder `Weak` (`WeakProfile.IsSlice v G C`). The embedding theorem for slices of that folder
gives an element `U` of `Freq.X` whose velocity is `v` almost everywhere and whose partial
derivatives `partialX j U` are the columns `G eⱼ` almost everywhere. The operator norm of
`G(y)` is controlled by the sum of the squares of its entries, `‖L‖² ≤ 3 entrySq L`.

## Main results

* **all** `Breakdown.SteadyCert.embedWeak`: the proposition `EmbedWeakStatement`: if `v` is
  measurable and in `L⁶`, `G` is measurable with `entrySq (G y)` integrable, `G` is the
  weak gradient of `v` and the trace of `G` vanishes almost everywhere, then there is `U`
  in `Freq.X` with `Freq.velocity U = v` and `Freq.partialX j U = G eⱼ` almost everywhere.
  No hypothesis.
* and 5 further lemmas: the expansion of `L w` in the unit vectors, `‖L‖ ≤ ∑ᵢ ‖L eᵢ‖`,
  integrability of `‖G‖²`, and two inequalities for extended nonnegative numbers.

## Relations

`Breakdown.SteadyCert.EmbedWeakStatement` is defined in
`NavierStokes.Unforced.FracCert.StHeldParts`. The proof applies
`Breakdown.WeakProfile.sliceEmbedding_holds` with four results of the folder `Weak`.
`NavierStokes.Unforced.FracCert.Main` passes the result to
`Breakdown.SteadyCert.heldWeakProfile`. The lemma `norm_sq_le` is used in ten other modules,
among them `NavierStokes.Unforced.FracCell.LowEntry`.

The module uses the shared lemma `Breakdown.SteadyCert.norm_sq_le` of
`NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

Nothing: the statement is proved without hypotheses.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace EmbedWeak.Internal

theorem integrable_norm_sq {G : Space → (Space →L[ℝ] Space)} (hm : AEStronglyMeasurable G volume)
    (hG : Integrable (fun y => entrySq (G y))) : Integrable (fun y => ‖G y‖ ^ 2) := by
  refine (hG.const_mul 3).mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_sq_le (G y)

theorem le_ofReal_add {a b : ℝ≥0∞} (ha : a ≠ ⊤) : a ≤ ENNReal.ofReal (a.toReal + b.toReal) := by
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg)

theorem le_ofReal_add' {a b : ℝ≥0∞} (hb : b ≠ ⊤) : b ≤ ENNReal.ofReal (a.toReal + b.toReal) := by
  calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ENNReal.toReal_nonneg)

end EmbedWeak.Internal

open EmbedWeak.Internal in
theorem embedWeak : EmbedWeakStatement := by
  intro v G _ hv hGm hG hw hdiv
  have hG2 := integrable_norm_sq hGm hG
  have hGL : MemLp G 2 volume := (memLp_two_iff_integrable_sq_norm hGm).2 hG2
  have hv6 : MemLp v ((6 : ℕ) : ℝ≥0∞) volume := by simpa using hv
  have hvi : Integrable (fun y => ‖v y‖ ^ 6) := hv6.integrable_norm_pow (by norm_num)
  have hA : ∫⁻ y, ENNReal.ofReal (‖v y‖ ^ 6) ≠ ⊤ := hvi.lintegral_lt_top.ne
  have hB : ∫⁻ y, ENNReal.ofReal (‖G y‖ ^ 2) ≠ ⊤ := hG2.lintegral_lt_top.ne
  set C : ℝ := (∫⁻ y, ENNReal.ofReal (‖v y‖ ^ 6)).toReal + (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ 2)).toReal
  have hs : WeakProfile.IsSlice v G C :=
    { grad := ⟨hv.locallyIntegrable (by norm_num), hGL.locallyIntegrable (by norm_num),
        fun φ hφ i => by rw [hw φ hφ i, neg_neg]⟩
      div := by
        filter_upwards [hdiv] with y hy
        simpa [unitVector, EuclideanSpace.inner_single_right] using hy
      six := le_ofReal_add hA
      two := le_ofReal_add' hB }
  obtain ⟨x, h1, h2, -⟩ := WeakProfile.sliceEmbedding_holds WeakProfile.pairingVelocity_holds
    WeakProfile.velocityWeakGradient_holds WeakProfile.zeroGradientSix_holds
    WeakProfile.gradientFreqTr_holds v G C hs
  exact ⟨x, h1, fun j => h2 j⟩

end SteadyCert

end Breakdown
