/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas
public import PDE.Analysis.MeasureTheory.Measurability

/-!
# A measurable minorant for a function that need not be measurable

Every function `c ≥ 0` on a σ-finite measure space has a measurable `c' ≤ c` such that every
measurable `h ≤ c` satisfies `h ≤ c'` almost everywhere.
`Breakdown.CoerciveWeak.Internal.Minorant.lintegral_mul_minorant` shows that the lower integral of
`c f` equals the integral of `c' f` for every `f ≥ 0` that is measurable up to a null set and finite
almost everywhere. We need this for `vortGradSupWith HW`, a supremum over an uncountable family that
need not be measurable, with the minorant
`Breakdown.CoerciveWeak.Internal.Minorant.vortGradSupLower`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` use it.

## Motivation

For a model profile with a weak second derivative `HW`, one term of the vorticity estimate has
the coefficient `vortGradSupWith HW y`, the supremum over all times and all rotations about the
axis of the norm of the gradient of the vorticity. `HW` is given only up to null sets and the
supremum runs over an uncountable family, so this function of `y` need not be measurable. This
module replaces it by a measurable function that gives the same integrals. It serves the
coercive estimate of an extended certificate (question `unforced`), in the vorticity estimate
and in the passage to the limit.

## The idea

Let `c ≥ 0` be any function on a σ-finite measure space. There is a measurable `c' ≤ c` such
that every measurable `h ≤ c` satisfies `h ≤ c'` almost everywhere. For bounded `c` take an
integrable weight `ω > 0`, a measurable `e ≤ c ω` with the same lower integral as `c ω`, and
`c' = e/ω`; a measurable `h ≤ c` with `h > c'` on a set of positive measure would give a
larger integral. For general `c` take the supremum of the minorants of `min(c, n)`. It follows
that the lower integral of `c f` equals the integral of `c' f` for every measurable finite
`f ≥ 0`. The function `vortGradSupLower HW` is this minorant of `vortGradSupWith HW` for the
Lebesgue measure on `ℝ³`.

## Main results

* **definition** `Breakdown.CoerciveWeak.Internal.Minorant.minorant`: a function `c'` with
  these properties, taken by choice. The properties are
  `Breakdown.CoerciveWeak.Internal.Minorant.measurable_minorant`,
  `Breakdown.CoerciveWeak.Internal.Minorant.minorant_le` and
  `Breakdown.CoerciveWeak.Internal.Minorant.ae_le_minorant`.
* **general lemma** `Breakdown.CoerciveWeak.Internal.Minorant.lintegral_mul_minorant`: if `f ≥ 0` is
  measurable up to a null set and finite almost everywhere, then `∫ c f dμ = ∫ c' f dμ`, the
  left side being a lower integral.
* **definition** `Breakdown.CoerciveWeak.Internal.Minorant.realMinorant`: the same for a real
  function `c`. It is measurable and nonnegative, at most `c` when `c ≥ 0`, and at least every
  measurable `h ≤ c` almost everywhere
  (`Breakdown.CoerciveWeak.Internal.Minorant.ae_le_realMinorant`).
* **lemma**
  `Breakdown.CoerciveWeak.Internal.Minorant.lintegral_lintegral_add_ofReal_mul_realMinorant`:
  for `c ≥ 0` and families `A s`, `g s` that are measurable up to null sets for almost every
  `s`, the iterated integral of `A + (c g)⁺` equals that of `A + (c' g)⁺`.
* **definition** `Breakdown.CoerciveWeak.Internal.Minorant.vortGradSupLower`: the real minorant
  of `vortGradSupWith HW`. It is measurable, nonnegative and at most `vortGradSupWith HW`.
* **lemma**
  `Breakdown.CoerciveWeak.Internal.Minorant.setLIntegral_lintegral_add_ofReal_mul_vortGradSupLower`:
  over a set of times, the iterated integral of `A + (vortGradSupWith HW · g)⁺` equals that of
  `A + (vortGradSupLower HW · g)⁺`.

And 15 further lemmas.

## Relations

The module uses `Breakdown.CoerciveWeak.vortGradSupWith` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The minorant `vortGradSupLower` enters the
definition of the lowered block term in
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageBlockDefs`, and the lemmas are used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageDiff`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSymbolBound`.

The module uses the shared lemmas `PDE.Analysis.exists_ae_greatest_measurable_le` of
`PDE.Analysis.MeasureTheory.Measurability`, and `PDE.Analysis.ae_aemeasurable_slice` of
`PDE.Analysis.MeasureTheory.Product`.

## What stays open

Nothing: the lemmas on minorants hold for every σ-finite measure space as stated. The minorant
is defined by choice, and only its three properties are used.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.Minorant

section General

variable {α : Type*} [MeasurableSpace α]

/-- A measurable minorant `c'` of a function `c` with values in `[0, ∞]` on a σ-finite measure
space, taken by choice. It is measurable
(`Breakdown.CoerciveWeak.Internal.Minorant.measurable_minorant`), at most `c`
(`Breakdown.CoerciveWeak.Internal.Minorant.minorant_le`), and every measurable `h ≤ c` is at most
`c'` almost everywhere (`Breakdown.CoerciveWeak.Internal.Minorant.ae_le_minorant`). -/
def minorant (μ : Measure α) [SigmaFinite μ] (c : α → ℝ≥0∞) : α → ℝ≥0∞ :=
  Classical.choose (exists_ae_greatest_measurable_le μ c)

variable (μ : Measure α) [SigmaFinite μ]

theorem measurable_minorant (c : α → ℝ≥0∞) : Measurable (minorant μ c) :=
  (Classical.choose_spec (exists_ae_greatest_measurable_le μ c)).1

theorem minorant_le (c : α → ℝ≥0∞) : minorant μ c ≤ c :=
  (Classical.choose_spec (exists_ae_greatest_measurable_le μ c)).2.1

theorem ae_le_minorant {c h : α → ℝ≥0∞} (hh : Measurable h) (hhc : h ≤ c) :
    h ≤ᵐ[μ] minorant μ c :=
  (Classical.choose_spec (exists_ae_greatest_measurable_le μ c)).2.2 h hh hhc

theorem lintegral_mul_minorant_of_measurable (c : α → ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, f x ≠ ⊤) :
    ∫⁻ x, c x * f x ∂μ = ∫⁻ x, minorant μ c x * f x ∂μ := by
  refine le_antisymm ?_ (lintegral_mono fun x => mul_le_mul_left (minorant_le μ c x) _)
  obtain ⟨k, hkm, hkc, hint⟩ := exists_measurable_le_lintegral_eq μ (fun x => c x * f x)
  rw [hint]
  have hq : (fun x => k x / f x) ≤ c := fun x => ENNReal.div_le_of_le_mul (hkc x)
  have hae := ae_le_minorant μ (hkm.div hf) hq
  refine lintegral_mono_ae ?_
  filter_upwards [hae, hfin] with x hx hfx
  by_cases h0 : f x = 0
  · have : k x ≤ 0 := by simpa [h0] using hkc x
    exact this.trans zero_le
  · rw [← ENNReal.div_mul_cancel h0 hfx (b := k x)]
    exact mul_le_mul_left hx _

/-- If `f ≥ 0` is measurable up to a null set and finite almost everywhere, then
`∫ c f dμ = ∫ c' f dμ`, the left side being a lower integral. Here `c` is any function with values
in `[0, ∞]` and `c' = minorant μ c`. -/
theorem lintegral_mul_minorant (c : α → ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hfin : ∀ᵐ x ∂μ, f x ≠ ⊤) :
    ∫⁻ x, c x * f x ∂μ = ∫⁻ x, minorant μ c x * f x ∂μ := by
  have h1 : (fun x => c x * f x) =ᵐ[μ] fun x => c x * hf.mk f x :=
    hf.ae_eq_mk.mono fun x hx => by simp only [hx]
  have h2 : (fun x => minorant μ c x * f x) =ᵐ[μ] fun x => minorant μ c x * hf.mk f x :=
    hf.ae_eq_mk.mono fun x hx => by simp only [hx]
  have hfin' : ∀ᵐ x ∂μ, hf.mk f x ≠ ⊤ := by
    filter_upwards [hfin, hf.ae_eq_mk] with x hx hxe
    rwa [← hxe]
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2]
  exact lintegral_mul_minorant_of_measurable μ c hf.measurable_mk hfin'

/-- The measurable minorant of a real function `c` on a σ-finite measure space: `minorant μ` of the
positive part of `c`, as a real function. It is measurable and nonnegative, at most `c` when
`c ≥ 0`, and at least every measurable `h ≤ c` almost everywhere
(`Breakdown.CoerciveWeak.Internal.Minorant.ae_le_realMinorant`). -/
def realMinorant (c : α → ℝ) : α → ℝ :=
  fun x => (minorant μ (fun y => ENNReal.ofReal (c y)) x).toReal

theorem measurable_realMinorant (c : α → ℝ) : Measurable (realMinorant μ c) :=
  (measurable_minorant μ _).ennreal_toReal

theorem realMinorant_nonneg (c : α → ℝ) (x : α) : 0 ≤ realMinorant μ c x :=
  ENNReal.toReal_nonneg

theorem minorant_ofReal_ne_top (c : α → ℝ) (x : α) :
    minorant μ (fun y => ENNReal.ofReal (c y)) x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minorant_le μ _ x)

theorem ofReal_realMinorant (c : α → ℝ) (x : α) :
    ENNReal.ofReal (realMinorant μ c x) = minorant μ (fun y => ENNReal.ofReal (c y)) x :=
  ENNReal.ofReal_toReal (minorant_ofReal_ne_top μ c x)

theorem realMinorant_le {c : α → ℝ} (hc : ∀ x, 0 ≤ c x) (x : α) : realMinorant μ c x ≤ c x :=
  ENNReal.toReal_le_of_le_ofReal (hc x) (minorant_le μ _ x)

theorem ae_le_realMinorant {c h : α → ℝ} (hh : Measurable h) (hhc : ∀ x, h x ≤ c x) :
    ∀ᵐ x ∂μ, h x ≤ realMinorant μ c x := by
  have hae := ae_le_minorant μ (c := fun y => ENNReal.ofReal (c y))
    (ENNReal.measurable_ofReal.comp hh) fun x => ENNReal.ofReal_le_ofReal (hhc x)
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal (minorant_ofReal_ne_top μ c x)).1 hx

theorem lintegral_ofReal_mul_realMinorant {c : α → ℝ} (hc : ∀ x, 0 ≤ c x) {g : α → ℝ}
    (hg : AEMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (c x * g x) ∂μ = ∫⁻ x, ENNReal.ofReal (realMinorant μ c x * g x) ∂μ := by
  have e1 : (fun x => ENNReal.ofReal (c x * g x)) =
      fun x => ENNReal.ofReal (c x) * ENNReal.ofReal (g x) :=
    funext fun x => ENNReal.ofReal_mul (hc x)
  have e2 : (fun x => ENNReal.ofReal (realMinorant μ c x * g x)) =
      fun x => minorant μ (fun y => ENNReal.ofReal (c y)) x * ENNReal.ofReal (g x) :=
    funext fun x => by rw [ENNReal.ofReal_mul (realMinorant_nonneg μ c x), ofReal_realMinorant]
  rw [e1, e2]
  exact lintegral_mul_minorant μ _ (ENNReal.measurable_ofReal.comp_aemeasurable hg)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem lintegral_add_ofReal_mul_realMinorant {c : α → ℝ} (hc : ∀ x, 0 ≤ c x) {A : α → ℝ≥0∞}
    (hA : AEMeasurable A μ) {g : α → ℝ} (hg : AEMeasurable g μ) :
    ∫⁻ x, A x + ENNReal.ofReal (c x * g x) ∂μ
      = ∫⁻ x, A x + ENNReal.ofReal (realMinorant μ c x * g x) ∂μ := by
  rw [lintegral_add_left' hA, lintegral_add_left' hA, lintegral_ofReal_mul_realMinorant μ hc hg]

/-- For a real `c ≥ 0`, the iterated integral of `A + (c g)⁺` equals that of `A + (c' g)⁺`, where
`c' = realMinorant μ c`. Here the families `A s ≥ 0` and `g s` are measurable up to null sets for
almost every `s`, and the integrals are over `x` for `μ` and then over `s` for `ν`. -/
theorem lintegral_lintegral_add_ofReal_mul_realMinorant {β : Type*} [MeasurableSpace β]
    (ν : Measure β) {c : α → ℝ} (hc : ∀ x, 0 ≤ c x) {A : β → α → ℝ≥0∞} {g : β → α → ℝ}
    (hAg : ∀ᵐ s ∂ν, AEMeasurable (A s) μ ∧ AEMeasurable (g s) μ) :
    ∫⁻ s, ∫⁻ x, A s x + ENNReal.ofReal (c x * g s x) ∂μ ∂ν
      = ∫⁻ s, ∫⁻ x, A s x + ENNReal.ofReal (realMinorant μ c x * g s x) ∂μ ∂ν :=
  lintegral_congr_ae (hAg.mono fun _ hs => lintegral_add_ofReal_mul_realMinorant μ hc hs.1 hs.2)

end General

/-- The measurable minorant `realMinorant` of `vortGradSupWith HW` for the Lebesgue measure on `ℝ³`.
It is measurable, nonnegative and at most `vortGradSupWith HW`. -/
def vortGradSupLower (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Space → ℝ :=
  realMinorant volume (vortGradSupWith HW)

variable (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))

theorem measurable_vortGradSupLower : Measurable (vortGradSupLower HW) :=
  measurable_realMinorant volume _

theorem vortGradSupLower_nonneg (y : Space) : 0 ≤ vortGradSupLower HW y :=
  realMinorant_nonneg volume _ y

theorem vortGradSupLower_le (y : Space) : vortGradSupLower HW y ≤ vortGradSupWith HW y :=
  realMinorant_le volume (vortGradSupWith_nonneg HW) y

/-- Over a set `S` of times, the iterated integral of `A + (vortGradSupWith HW · g)⁺` equals that of
`A + (vortGradSupLower HW · g)⁺`. It assumes that `A σ ≥ 0` and `g σ` are measurable up to null sets
for almost every `σ` in `S`. -/
theorem setLIntegral_lintegral_add_ofReal_mul_vortGradSupLower {S : Set ℝ}
    {A : ℝ → Space → ℝ≥0∞} {g : ℝ → Space → ℝ}
    (hAg : ∀ᵐ σ ∂(volume.restrict S), AEMeasurable (A σ) ∧ AEMeasurable (g σ)) :
    ∫⁻ σ in S, ∫⁻ y, A σ y + ENNReal.ofReal (vortGradSupWith HW y * g σ y)
      = ∫⁻ σ in S, ∫⁻ y, A σ y + ENNReal.ofReal (vortGradSupLower HW y * g σ y) :=
  lintegral_lintegral_add_ofReal_mul_realMinorant volume _ (vortGradSupWith_nonneg HW) hAg

end Internal.Minorant

end CoerciveWeak

end Breakdown
