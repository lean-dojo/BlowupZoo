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
public import PDE.Analysis.Complex.Numbers

/-!
# The derivatives read off from a symbol: agreement with the field and a bound by the norm

The operator `partialX j` multiplies a symbol by `i ξⱼ/|ξ|` and transforms back, so it stands for
the partial derivative `∂ⱼ` of the field. The main result is `Breakdown.Freq.partialDecayNorm`: if
`FieldOpRealized`, `GradCompatible` and `EmbedMem` hold, then `partialX j (embedX f) = ∂ⱼf` almost
everywhere for every decay field `f`, and `∑ⱼ ‖partialX j h‖² ≤ ‖h‖²` for every `h` in `X`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.partial_holds`, whose first
part goes to `Breakdown.Freq.advectionTrilinear` and whose second part goes to
`Breakdown.Freq.trilinearBound`.

## Motivation

The operator `partialX j` multiplies a symbol by `i ξⱼ/|ξ|` and transforms back; it stands for
the partial derivative `∂ⱼ` of the field. Two facts are needed. For the symbol of a decay field
it must give `∂ⱼf`. And on all of `X` the derivatives must be bounded in `L²` by the norm. The
module proves both. It serves the realization of the equations on the Fourier side (step 1 of
the chain; question `unforced`). Every headline chain reaches it.

## The idea

For the bound: the multipliers satisfy `∑ⱼ |i ξⱼ/|ξ||² = 1`, and the map back to physical
space does not increase the `L²` norm, so `∑ⱼ ‖partialX j h‖² ≤ ‖h‖²`. For the agreement: the
symbol of `f` is `∑ₖ (-i ξₖ/|ξ|) Gₖ` with `Gₖ = F(∂ₖf)`. Multiplying by `i ξⱼ/|ξ|` gives
`∑ₖ ξⱼ ξₖ Gₖ / |ξ|²`, and the compatibility `ξₖ Gⱼ = ξⱼ Gₖ` turns this into `Gⱼ`. The inverse
transform of `Gⱼ` is `∂ⱼf`.

## Main results

* **all** `Breakdown.Freq.partialDecayNorm`: if `FieldOpRealized`, `GradCompatible` and
  `EmbedMem` hold, then for every decay field `f` and every `j`, almost everywhere
  `partialX j (embedX f) = ∂ⱼf` (`PartialDecay`), and for every `h` in `X`,
  `∑ⱼ ‖partialX j h‖² ≤ ‖h‖²` (`PartialNormLe`).
* **all** `Breakdown.Freq.Internal.PartialDecay.partialDecay_of`,
  `Breakdown.Freq.Internal.PartialDecay.partialNormLe_of`: the two parts separately; the
  second needs only `FieldOpRealized`.
* **general lemma** `Breakdown.Freq.Internal.PartialDecay.norm_toPhys_le`: `‖toPhys F‖ ≤ ‖F‖`.
* **general lemma** `Breakdown.Freq.Internal.PartialDecay.sum_norm_derivSymbol_sq_le`:
  `∑ⱼ ‖derivSymbol j ξ‖² ≤ 1`.

There are 17 further lemmas.

## Relations

`NavierStokes.Unforced.FreqTr.GradCompat` and `NavierStokes.Unforced.FreqTr.EmbedMem` prove the
hypotheses. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.partial_holds`; the bound feeds `Breakdown.Freq.trilinearBound` and the
agreement feeds `Breakdown.Freq.advectionTrilinear`. `NavierStokes.Unforced.Cert.SliceFieldsSymbol`,
`NavierStokes.Unforced.Cert.SliceFieldsIsometry` and `NavierStokes.Unforced.Weak.GradientFreqTr`
reuse the lemmas.

The module uses the shared lemmas `Breakdown.Freq.symbol_ae` of
`NavierStokes.Unforced.FreqTr.Statements`, and `Breakdown.Freq.toPhys_freqTr_complexify` of
`NavierStokes.Unforced.FreqTr.Basic`.

The module uses the shared lemmas `PDE.Analysis.I_div_mul_sum_eq_of_proportional` of
`PDE.Analysis.Complex.Numbers`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.PartialDecay

theorem norm_derivSymbol (j : Fin 3) (ξ : Space) : ‖derivSymbol j ξ‖ = |ξ j| / ‖ξ‖ := by
  simp [derivSymbol, Complex.norm_I, Complex.norm_real]

theorem norm_gradSymbol (j : Fin 3) (ξ : Space) : ‖gradSymbol j ξ‖ = |ξ j| / ‖ξ‖ := by
  simp [gradSymbol, Complex.norm_I, Complex.norm_real]

/-- `‖toPhys F‖ ≤ ‖F‖`. -/
theorem norm_toPhys_le (F : L2C) : ‖toPhys F‖ ≤ ‖F‖ := by
  have hr : ‖realVec‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using norm_realVec_le z)
  have h2 : ‖freqTrInvR F‖ = ‖F‖ := LinearIsometryEquiv.norm_map freqTrL2.symm F
  calc ‖toPhys F‖ = ‖realVec.compLp (freqTrInvR F)‖ := rfl
    _ ≤ ‖realVec‖ * ‖freqTrInvR F‖ := ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ 1 * ‖freqTrInvR F‖ := by gcongr
    _ = ‖F‖ := by rw [one_mul, h2]

theorem integrable_norm_sq (f : L2C) : Integrable (fun ξ => ‖f ξ‖ ^ 2) volume :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

/-- `∑ⱼ ‖derivSymbol j ξ‖² ≤ 1`. -/
theorem sum_norm_derivSymbol_sq_le (ξ : Space) : ∑ j : Fin 3, ‖derivSymbol j ξ‖ ^ 2 ≤ 1 := by
  simp_rw [norm_derivSymbol, div_pow, sq_abs]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  exact div_self_le_one _

theorem partialNormLe_of (h1 : FieldOpRealized) : PartialNormLe := by
  intro h
  set T : Fin 3 → L2C := fun j => fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (h : L2C) with hT
  have hp : ∀ j, partialX j h = toPhys (T j) := fun j => rfl
  have hae : ∀ j, (T j : Space → Coef) =ᵐ[volume] fun ξ => derivSymbol j ξ • (h : L2C) ξ :=
    fun j => symbol_ae h1 _ (measurable_derivSymbol j)
      (fun ξ => by rw [norm_derivSymbol]; exact coord_div_le_one ξ j) _
  calc ∑ j : Fin 3, ‖partialX j h‖ ^ 2 ≤ ∑ j : Fin 3, ‖T j‖ ^ 2 := by
        gcongr with j
        rw [hp]
        exact norm_toPhys_le _
    _ = ∫ ξ, ∑ j : Fin 3, ‖(T j : Space → Coef) ξ‖ ^ 2 := by
        rw [integral_finsetSum _ (fun j _ => integrable_norm_sq (T j))]
        exact Finset.sum_congr rfl (fun j _ => l2_norm_sq _)
    _ ≤ ∫ ξ, ‖(h : L2C) ξ‖ ^ 2 := by
        apply integral_mono_ae (integrable_finsetSum _ (fun j _ => integrable_norm_sq (T j)))
          (integrable_norm_sq _)
        filter_upwards [ae_all_iff.2 hae] with ξ hξ
        simp_rw [hξ, norm_smul, mul_pow]
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (sum_norm_derivSymbol_sq_le ξ)
    _ = ‖(h : L2C)‖ ^ 2 := (l2_norm_sq _).symm
    _ = ‖h‖ ^ 2 := rfl

theorem partialDecay_of (h1 : FieldOpRealized) (h2 : GradCompatible) (h3 : EmbedMem) :
    PartialDecay := by
  intro f hf j
  set G : Fin 3 → L2C := fun k => gradHat f k with hG
  set S : Fin 3 → L2C := fun k => fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (G k) with hSdef
  have hof : ofGrad f = ∑ k, S k := rfl
  have hemb : (embedX f : L2C) = ofGrad f := by
    unfold embedX
    rw [dite_eq_left (h3 f hf)]
  have hS : ∀ k, (S k : Space → Coef) =ᵐ[volume] fun ξ => gradSymbol k ξ • (G k : Space → Coef) ξ :=
    fun k => symbol_ae h1 _ (measurable_gradSymbol k)
      (fun ξ => by rw [norm_gradSymbol]; exact coord_div_le_one ξ k) _
  have hsum : (ofGrad f : Space → Coef) =ᵐ[volume]
      fun ξ => ∑ k, gradSymbol k ξ • (G k : Space → Coef) ξ := by
    rw [hof, Fin.sum_univ_three]
    filter_upwards [Lp.coeFn_add (S 0 + S 1) (S 2), Lp.coeFn_add (S 0) (S 1), hS 0, hS 1, hS 2]
      with ξ e1 e2 e3 e4 e5
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, e5, Fin.sum_univ_three]
  have hT : (fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (ofGrad f) : Space → Coef) =ᵐ[volume]
      (G j : Space → Coef) := by
    filter_upwards [symbol_ae h1 _ (measurable_derivSymbol j)
        (fun ξ => by rw [norm_derivSymbol]; exact coord_div_le_one ξ j) (ofGrad f), hsum, Measure.ae_ne volume 0,
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => h2 f hf j k] with ξ ea eb hξ hc
    rw [ea, eb]
    ext i
    simp [Finset.sum_apply]
    have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
    have hn2 : ((‖ξ‖ : ℝ) : ℂ) ^ 2 = ∑ k, ((ξ k : ℝ) : ℂ) ^ 2 := by exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
    have hc' : ∀ a b : Fin 3, ((ξ b : ℝ) : ℂ) * ((G a : Space → Coef) ξ) i =
        ((ξ a : ℝ) : ℂ) * ((G b : Space → Coef) ξ) i := by
      intro a b
      have := congrArg (fun v : Coef => v i) (hc a b)
      simpa [Complex.real_smul] using this
    unfold derivSymbol gradSymbol
    exact I_div_mul_sum_eq_of_proportional (fun k => ((ξ k : ℝ) : ℂ)) (fun k => ((G k : Space → Coef) ξ) i) _ hn hn2 hc' j
  have heq : fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (ofGrad f) = G j := Lp.ext hT
  have hp : partialX j (embedX f) = toPhys (G j) := by
    show toPhys (fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (embedX f : L2C)) = _
    rw [hemb, heq]
  rw [hp]
  change (toPhys (freqTrR (complexify (toLpOrZero 2 (partialField f j)))) : Space → Space) =ᵐ[volume] _
  exact (toPhys_freqTr_complexify _).trans (toLpOrZero_coe (memLp_partialField hf j))

end Internal.PartialDecay

open Internal.PartialDecay

/-- If `FieldOpRealized`, `GradCompatible` and `EmbedMem` hold, then `PartialDecay` and
`PartialNormLe` hold. `PartialDecay` says that for every decay field `f` and every `j`, almost
everywhere `partialX j (embedX f) = ∂ⱼf`. `PartialNormLe` says that for every `h` in `X`,
`∑ⱼ ‖partialX j h‖² ≤ ‖h‖²`. -/
theorem partialDecayNorm (h1 : FieldOpRealized) (h2 : GradCompatible) (h3 : EmbedMem) :
    PartialDecay ∧ PartialNormLe :=
  ⟨partialDecay_of h1 h2 h3, partialNormLe_of h1⟩

end Breakdown.Freq
