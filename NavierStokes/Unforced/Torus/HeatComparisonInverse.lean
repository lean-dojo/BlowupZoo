/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import NavierStokes.Unforced.Torus.HeatComparisonProj
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The whole-space source heat flow as a Fourier integral

For a source `A` supported in a ball, `heatDivFree τ A` on `ℝ³` is a Fourier integral of the
densities whose lattice sums give the torus side. `Breakdown.Periodic.r3ValueFormula_of` proves it
from `HeatDivFreeFactor` and three properties of the realization: the velocity is almost everywhere
the real part of `∫ valueDensity τ A y ξ dξ`, the `j`-th derivative that of
`∫ gradDensity j τ A y ξ dξ`. `NavierStokes.Unforced.Torus.HeatComparison` passes it to
`Breakdown.Periodic.heatDivFreeComparison_of`.

## Motivation

The whole-space side of the source heat comparison in the torus chain (question `unforced`)
must be written as an integral of the density that appears in the lattice sum of the torus
side. This module proves: for a source `A` supported in a ball, the velocity and the gradient
of `heatDivFree τ A` are the real parts of the integrals of `valueDensity` and `gradDensity`,
the proposition `Breakdown.Periodic.R3ValueFormula`.

## The idea

By `HeatDivFreeFactor` the element `heatDivFree τ A` of `Freq.X` is `2π|ξ|` times an element
`g` with the values `G(ξ) = e^(-4π²τ|ξ|²) P_ξ Â(ξ)`. The transform `Â` is bounded by
`‖A‖_{L¹}`, so `G` and `2πi ξⱼ G` are bounded by Gaussians and lie in `L¹ ∩ L²`. The velocity
of `heatDivFree τ A` is the inverse Fourier transform of `g` (`Freq.VelocityInvertsHalfSsp`),
which for an integrable function is the integral `∫ e^(2πi ξ·y) G(ξ) dξ`
(`Freq.FreqTrInvL1L2`). The `j`-th derivative has the symbol `i ξⱼ/|ξ|` on `Freq.X`, which
turns `2π|ξ| G` into `2πi ξⱼ G`.

## Main results

* **all** `Breakdown.Periodic.r3ValueFormula_of`: for `τ > 0` and every `A` in `L²` that
  vanishes almost everywhere outside a ball, for almost every `y`, the velocity of
  `heatDivFree τ A` at `y` is the real part of `∫ valueDensity τ A y ξ dξ`, and its `j`-th
  partial derivative is the real part of `∫ gradDensity j τ A y ξ dξ`. Hypotheses:
  `HeatDivFreeFactor`, `Freq.FieldOpRealized`, `Freq.VelocityInvertsHalfSsp`,
  `Freq.FreqTrInvL1L2`.
* **general lemma** `Breakdown.Periodic.SourceInverse.Internal.toPhys_ae`: if `x` in `L²` agrees
  almost everywhere with an integrable function `F`, then `toPhys x` is almost everywhere
  `y ↦ Re ∫ e^(2πi ξ·y) F(ξ) dξ`.
* **general lemma** `Breakdown.Periodic.SourceInverse.Internal.memLp_of_expSq`: a measurable
  function bounded by `K e^(-c|ξ|²)` with `c > 0` is in `L¹` and in `L²`.
* **general lemma** `Breakdown.Periodic.SourceInverse.Internal.norm_source_le`,
  `Breakdown.Periodic.SourceInverse.Internal.norm_gradSource_le`: Gaussian bounds for `G` and
  for `2πi ξⱼ G`.
* **general lemma** `Breakdown.Periodic.SourceInverse.Internal.derivSymbol_smul`: the symbol of the
  `j`-th derivative times `2π|ξ|` is `2πi ξⱼ`.
* and 5 further lemmas.

## Relations

The proposition and the densities are defined in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`. `HeatDivFreeFactor` is proved by
`Breakdown.Periodic.heatDivFreeFactor`. `NavierStokes.Unforced.Torus.HeatComparison` passes
the result to `Breakdown.Periodic.heatDivFreeComparison_of`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusHeatCompareInverse` reuses the internal lemmas.

## What stays open

Nothing inside the module: the formula holds for every source with support in a ball, given
three properties of the whole-space realization that `NavierStokes.Unforced.Torus.Main`
supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.Periodic

namespace SourceInverse.Internal

open Freq

/-- A measurable function bounded by `K e^(-c|ξ|²)` with `c > 0` is in `L¹` and in `L²`. -/
theorem memLp_of_expSq {F : Space → PDE.Analysis.Coef} (hF : AEStronglyMeasurable F volume) {K c : ℝ}
    (hc : 0 < c) (hb : ∀ ξ, ‖F ξ‖ ≤ K * Real.exp (-(c * ‖ξ‖ ^ 2))) :
    MemLp F 1 volume ∧ MemLp F 2 volume := by
  refine ⟨memLp_one_iff_integrable.2 (Integrable.mono' ((integrable_exp_neg_sq hc).const_mul K) hF
    (Filter.Eventually.of_forall hb)), ?_⟩
  have hg : MemLp (fun ξ : Space => K * Real.exp (-(c * ‖ξ‖ ^ 2))) 2 volume := by
    have hm : AEStronglyMeasurable (fun ξ : Space => K * Real.exp (-(c * ‖ξ‖ ^ 2))) volume := by
      apply Continuous.aestronglyMeasurable; fun_prop
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    refine ((integrable_exp_neg_sq (by positivity : 0 < 2 * c)).const_mul (K ^ 2)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    rw [sq (Real.exp _), ← Real.exp_add]
    ring_nf
  exact hg.of_le hF (Filter.Eventually.of_forall fun ξ => (hb ξ).trans (Real.le_norm_self _))

theorem norm_freqTrVec_le (A : Space → Space) (ξ : Space) :
    ‖freqTrVec A ξ‖ ≤ ∫ x, ‖complexifyVec (A x)‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem heatFactor_eq {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Space) :
    Freq.heatFactor τ ξ = Real.exp (-((4 * π ^ 2 * τ) * ‖ξ‖ ^ 2)) := by
  unfold Freq.heatFactor
  rw [max_eq_left hτ]

theorem norm_source_le {τ : ℝ} (hτ : 0 ≤ τ) (A : Space → Space) (ξ : Space) :
    ‖Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ)‖ ≤
      (2 * ∫ x, ‖complexifyVec (A x)‖) * Real.exp (-((4 * π ^ 2 * τ) * ‖ξ‖ ^ 2)) := by
  rw [heatFactor_eq hτ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr
  exact (divFreeVec_norm_le _ _).trans (by gcongr; exact norm_freqTrVec_le _ _)

theorem norm_gradSource_le {τ : ℝ} (hτ : 0 < τ) (A : Space → Space) (j : Fin 3) (ξ : Space) :
    ‖(2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • (Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ))‖ ≤
      ((2 * ∫ x, ‖complexifyVec (A x)‖) * (1 + 2 / τ)) *
        Real.exp (-((2 * π ^ 2 * τ) * ‖ξ‖ ^ 2)) := by
  have hs : ‖(2 * π * Complex.I * ((ξ j : ℝ) : ℂ))‖ ≤ 2 * π * ‖ξ‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
    gcongr
    exact PiLp.norm_apply_le ξ j
  have hM : 0 ≤ 2 * ∫ x, ‖complexifyVec (A x)‖ := by
    have : 0 ≤ ∫ x, ‖complexifyVec (A x)‖ := integral_nonneg fun x => norm_nonneg _
    linarith
  rw [norm_smul]
  calc ‖(2 * π * Complex.I * ((ξ j : ℝ) : ℂ))‖ * ‖Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ)‖
      ≤ (2 * π * ‖ξ‖) * ((2 * ∫ x, ‖complexifyVec (A x)‖) *
          Real.exp (-((4 * π ^ 2 * τ) * ‖ξ‖ ^ 2))) :=
        mul_le_mul hs (norm_source_le hτ.le A ξ) (norm_nonneg _) (by positivity)
    _ = (2 * ∫ x, ‖complexifyVec (A x)‖) *
          (2 * π * ‖ξ‖ * Real.exp (-((4 * π ^ 2 * τ) * ‖ξ‖ ^ 2))) := by ring
    _ ≤ (2 * ∫ x, ‖complexifyVec (A x)‖) *
          ((1 + 2 / τ) * Real.exp (-((2 * π ^ 2 * τ) * ‖ξ‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (two_pi_mul_exp_neg_sq_le hτ _) hM
    _ = _ := by ring

/-- The symbol of the `j`-th derivative times `2π|ξ|` is `2πi ξⱼ`. -/
theorem derivSymbol_smul (j : Fin 3) (ξ : Space) (z : PDE.Analysis.Coef) :
    derivSymbol j ξ • ((2 * π * ‖ξ‖) • z) = (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • z := by
  rcases eq_or_ne ξ 0 with rfl | h
  · simp [derivSymbol]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  unfold derivSymbol
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  push_cast
  field_simp

/-- If `FreqTrInvL1L2` holds and `x` in `L²` agrees almost everywhere with an integrable `F`, then
`toPhys x` is a Fourier integral of `F`. Almost everywhere, `toPhys x` is
`y ↦ Re ∫ e^(2πi ξ·y) F(ξ) dξ`. -/
theorem toPhys_ae (h3 : FreqTrInvL1L2) {x : L2C} {F : Space → PDE.Analysis.Coef}
    (hx : (x : Space → PDE.Analysis.Coef) =ᵐ[volume] F) (h1 : MemLp F 1 volume) :
    (toPhys x : Space → Space) =ᵐ[volume] fun y => realVec (∫ ξ, expChar y ξ • F ξ) := by
  have h2 : MemLp F 2 volume := (Lp.memLp x).ae_eq hx
  have hx' : x = toLpOrZero 2 F :=
    Lp.ext (hx.trans (Freq.toLpOrZero_ae h2).symm)
  have hinv := h3 F h1 h2
  have hc := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) realVec
    (freqTrInvR x)
  filter_upwards [hc, hinv] with y e1 e2
  change (realVec.compLpL 2 volume (freqTrInvR x) : Space → Space) y = _
  rw [e1]
  change realVec ((freqTrL2.symm x : L2C) y) = _
  rw [hx', e2, Real.fourierInv_eq']
  congr 2
  funext ξ
  unfold expChar
  congr 2
  push_cast
  ring

end SourceInverse.Internal

open SourceInverse.Internal in
/-- If the four propositions named below hold, the source heat flow `Freq.heatDivFree τ A` on `ℝ³`
is the real part of a Fourier integral (`R3ValueFormula`). For `τ > 0` and every `A` in `L²` that
vanishes almost everywhere outside a ball, for almost every `y`, the velocity of
`Freq.heatDivFree τ A` at `y` is the real part of `∫ valueDensity τ A y ξ dξ`, and its `j`-th
partial derivative is the real part of `∫ gradDensity j τ A y ξ dξ`. The hypotheses are
`HeatDivFreeFactor`, `Freq.FieldOpRealized`, `Freq.VelocityInvertsHalfSsp` and `Freq.FreqTrInvL1L2`.
-/
theorem r3ValueFormula_of (hF : HeatDivFreeFactor) (h1 : Freq.FieldOpRealized)
    (h2 : Freq.VelocityInvertsHalfSsp) (h3 : Freq.FreqTrInvL1L2) : R3ValueFormula := by
  intro b' τ hτ A hA
  obtain ⟨g, hgG, hhl⟩ := hF b' τ hτ A hA
  set G : Space → PDE.Analysis.Coef := fun ξ => Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec (⇑A) ξ) with hGdef
  have hGm : AEStronglyMeasurable G volume := (Lp.aestronglyMeasurable (g : Freq.L2C)).congr hgG
  have hG1 := (memLp_of_expSq hGm (by positivity : 0 < 4 * π ^ 2 * τ)
    (norm_source_le hτ.le (⇑A))).1
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [h2 g _ hhl, toPhys_ae h3 hgG hG1] with y e1 e2
    rw [e1, e2]
    rfl
  · set Gj : Space → PDE.Analysis.Coef := fun ξ => (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • G ξ with hGjdef
    have hGjm : AEStronglyMeasurable Gj volume := by
      exact (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun ξ : Space => (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)))).smul hGm
    have hGj1 := (memLp_of_expSq hGjm (by positivity : 0 < 2 * π ^ 2 * τ)
      (norm_gradSource_le hτ (⇑A) j)).1
    have hx : (Freq.fieldOp id (fun ξ => Freq.cmul (Freq.derivSymbol j ξ))
        ((Freq.heatDivFree τ A : Freq.X) : Freq.L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume] Gj := by
      filter_upwards [Freq.symbol_ae h1 (Freq.derivSymbol j)
        (Freq.measurable_derivSymbol j)
        (Freq.norm_derivSymbol_le j) _, hhl, hgG] with ξ e1 e2 e3
      rw [e1, e2, e3, derivSymbol_smul]
    filter_upwards [toPhys_ae h3 hx hGj1] with y e1
    change (Freq.toPhys (Freq.fieldOp id (fun ξ => Freq.cmul (Freq.derivSymbol j ξ))
      ((Freq.heatDivFree τ A : Freq.X) : Freq.L2C)) : Space → Space) y = _
    rw [e1]
    congr 2
    funext ξ
    simp only [hGjdef, hGdef, gradDensity, valueDensity]
    exact smul_comm _ _ _

end Breakdown.Periodic
