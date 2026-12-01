/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The velocity map from `X` to `L⁶` exists

## Motivation

The model defines `velocity : X → L⁶` as some continuous linear map that sends the symbol of
each test field to that field, if such a map exists, and as zero otherwise. Does it exist?
All statements about the velocity, and with them the trilinear form and the bilinear term,
depend on the answer. The module proves existence. It serves the realization of the equations
on the Fourier side (step 1 of the chain; question `unforced`). Every headline chain reaches
it.

## The idea

On the subspace `testSpan` every element is the symbol of a test field `φ`. Send it to `φ` in
`L⁶`. This is well defined: if two test fields have the same symbol, their difference `ψ` has
`‖∇ψ‖_{L²} = 0`, and the Sobolev inequality `‖ψ‖_{L⁶} ≤ S ‖∇ψ‖_{L²}` gives `ψ = 0` in `L⁶`. The
map is linear because the embedding is linear on test fields, and it is bounded by `S` by the
same inequality and the norm identity `‖embedX φ‖ = ‖∇φ‖_{L²}`. The subspace is dense in `X`
and `L⁶` is complete, so the map extends to a continuous linear map on `X`.

## Main results

* **all** `Breakdown.Freq.velocityExists`: if `TestDense`, `TestSpanSpec`, `EmbedLinear`,
  `EmbedNorm` and `GradSixDecay` hold, then there is a continuous linear map `V : X → L⁶` with
  `V (embedX φ) = φ` for every test field `φ` (`VelocityExists`).
* **general lemma** `Breakdown.isTestField_add` (in `NavierStokes.Unforced.Base.Realization`),
  `Breakdown.Freq.Internal.VelocityExists.isTestField_sub`, `Breakdown.isTestField_smul` (in
  `NavierStokes.Unforced.Base.Realization`): sums, differences and scalar multiples of test fields
  are test fields.

There are 5 further lemmas, four of them on `toLpOrZero`.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`; the Sobolev
inequality is `Breakdown.Freq.gradSixDecay`. `NavierStokes.Unforced.FreqTr.Realization` closes
the theorem as `Breakdown.Freq.velocity_holds`, which 12 modules use.
`NavierStokes.Unforced.Cert.SliceFieldsDivergence`, `NavierStokes.Unforced.Cert.SpaceModulus` and
`NavierStokes.Unforced.FracCert.MildAnnihilator` reuse a lemma.

The module uses the shared lemma `Breakdown.isDecayField_of_isTestField` of
`NavierStokes.Unforced.Base.Realization`.

The module uses the shared lemmas `PDE.Analysis.extend_subtypeL_apply` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.VelocityExists

theorem isTestField_sub {φ ψ : Space → Space} (hφ : IsTestField φ) (hψ : IsTestField ψ) :
    IsTestField (φ - ψ) := by
  refine ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, fun y => ?_⟩
  have e : fderiv ℝ (φ - ψ) y = fderiv ℝ φ y - fderiv ℝ ψ y :=
    fderiv_sub (diffAt_test hφ y) (diffAt_test hψ y)
  have a := hφ.2.2 y
  have b := hψ.2.2 y
  simp only [divergenceAt, e, sub_apply, PiLp.sub_apply,
    Finset.sum_sub_distrib] at a b ⊢
  rw [a, b, sub_zero]

theorem toLpOrZero_add {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Space → F} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    toLpOrZero p (f + g) = toLpOrZero p f + toLpOrZero p g := by
  rw [toLpOrZero_eq hf, toLpOrZero_eq hg, toLpOrZero_eq (hf.add hg), MemLp.toLp_add]

theorem toLpOrZero_sub {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Space → F} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    toLpOrZero p (f - g) = toLpOrZero p f - toLpOrZero p g := by
  rw [toLpOrZero_eq hf, toLpOrZero_eq hg, toLpOrZero_eq (hf.sub hg), MemLp.toLp_sub]

theorem toLpOrZero_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (c : ℝ) {f : Space → F} (hf : MemLp f p volume) :
    toLpOrZero p (c • f) = c • toLpOrZero p f := by
  rw [toLpOrZero_eq hf, toLpOrZero_eq (hf.const_smul c), MemLp.toLp_const_smul]

end Internal.VelocityExists

open Internal.VelocityExists in
/-- If `TestDense`, `TestSpanSpec`, `EmbedLinear`, `EmbedNorm` and `GradSixDecay` hold, then
`VelocityExists` holds. That is, there is a continuous linear map `V : X → L⁶` with
`V (embedX φ) = φ` for every test field `φ`. -/
theorem velocityExists (h1 : TestDense) (h2 : TestSpanSpec) (h3 : EmbedLinear) (h4 : EmbedNorm)
    (h5 : GradSixDecay) : VelocityExists := by
  obtain ⟨S, hS⟩ := h5
  have hmem : ∀ φ, IsTestField φ → MemLp φ 6 volume :=
    fun φ hφ => (hS φ (isDecayField_of_isTestField hφ)).1
  have hbd : ∀ f, IsDecayField f → ‖toLpOrZero 6 f‖ ≤ S * ‖embedX f‖ := fun f hf => by
    obtain ⟨hm, hb⟩ := hS f hf
    rw [toLpOrZero_eq hm, Lp.norm_toLp]
    rw [← h4 f hf, Real.sqrt_sq (norm_nonneg _)] at hb
    exact hb
  have heq : ∀ φ ψ, IsTestField φ → IsTestField ψ → embedX φ = embedX ψ →
      toLpOrZero 6 φ = toLpOrZero 6 ψ := by
    intro φ ψ hφ hψ h
    have hb := hbd _ (isDecayField_of_isTestField (isTestField_sub hφ hψ))
    rw [toLpOrZero_sub (hmem φ hφ) (hmem ψ hψ),
      h3.2.1 φ ψ (isDecayField_of_isTestField hφ) (isDecayField_of_isTestField hψ), h, sub_self,
      norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  choose g hg hge using h2
  have hadd : ∀ x y : testSpan, toLpOrZero 6 (g ((x + y : testSpan) : X) (x + y).2) =
      toLpOrZero 6 (g x x.2) + toLpOrZero 6 (g y y.2) := by
    intro x y
    have hx := hg x x.2
    have hy := hg y y.2
    rw [← toLpOrZero_add (hmem _ hx) (hmem _ hy)]
    apply heq _ _ (hg _ _) (isTestField_add hx hy)
    have e1 : embedX (g x x.2 + g y y.2) = embedX (g x x.2) + embedX (g y y.2) :=
      h3.1 _ _ (isDecayField_of_isTestField hx) (isDecayField_of_isTestField hy)
    exact (hge _ _).trans ((Submodule.coe_add x y).trans
      (e1.trans (congrArg₂ (· + ·) (hge x x.2) (hge y y.2))).symm)
  have hsmul : ∀ (c : ℝ) (x : testSpan), toLpOrZero 6 (g ((c • x : testSpan) : X) (c • x).2) =
      c • toLpOrZero 6 (g x x.2) := by
    intro c x
    have hx := hg x x.2
    rw [← toLpOrZero_smul c (hmem _ hx)]
    apply heq _ _ (hg _ _) (isTestField_smul c hx)
    have e1 : embedX (c • g x x.2) = c • embedX (g x x.2) :=
      h3.2.2 c _ (isDecayField_of_isTestField hx)
    exact (hge _ _).trans ((Submodule.coe_smul c x).trans
      (e1.trans (congrArg (c • ·) (hge x x.2))).symm)
  have hnorm : ∀ x : testSpan, ‖toLpOrZero 6 (g x x.2)‖ ≤ S * ‖x‖ := by
    intro x
    have hb := hbd _ (isDecayField_of_isTestField (hg x x.2))
    exact hb.trans_eq (congrArg (S * ·) (congrArg norm (hge x x.2)))
  let T₀ : testSpan →ₗ[ℝ] L6R :=
    { toFun := fun x => toLpOrZero 6 (g x x.2)
      map_add' := hadd
      map_smul' := hsmul }
  let T : testSpan →L[ℝ] L6R := T₀.mkContinuous S hnorm
  have hT : ∀ x, T x = toLpOrZero 6 (g x x.2) := fun x => rfl
  refine ⟨T.extend testSpan.subtypeL, fun φ hφ => ?_⟩
  have hm : embedX φ ∈ testSpan := Submodule.subset_span ⟨φ, hφ, rfl⟩
  rw [extend_subtypeL_apply testSpan h1 T _ hm, hT]
  exact heq _ _ (hg _ hm) hφ (hge _ hm)

end Breakdown.Freq
