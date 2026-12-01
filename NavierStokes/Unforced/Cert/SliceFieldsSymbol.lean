/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.PartialDecay
public import NavierStokes.Unforced.FreqTr.EmbedMem
public import PDE.Analysis.Complex.Definitions

/-!
# The multipliers `iξⱼ/|ξ|` on the space `X`

An element of `X` stores a field as `2π|ξ|` times its Fourier transform, so a partial derivative of
the field is the multiplier by `iξⱼ/|ξ|`, a Riesz transform.
`Breakdown.Cert.Internal.SliceFields.derivX` is this multiplier as an operator of `X`, with
`partialX j x = toPhys (derivX j x)`, `∑ⱼ ‖derivX j x‖² = ‖x‖²` and `∑ⱼ derivX j (derivX j k) = -k`.
`NavierStokes.Unforced.Cert.SliceFields` assembles the fields of a slice from these identities, and
`NavierStokes.Unforced.Cert.ReadingExists` and `NavierStokes.Unforced.Cert.SpaceModulus` use
`derivX` too.

## Motivation

An element of `X` stores a field as `2π|ξ|` times its Fourier transform. A partial
derivative of the field is then the multiplier `iξⱼ/|ξ|` (a Riesz transform). This module
defines that multiplier as an operator `derivX j` of `X` and proves the identities needed to
assemble the fields of a slice. It is a tool of the fixed point of a certificate
(question `unforced`), used in the chains certificate, coercive, cell and fractional.

## The idea

The operator `derivOp j` multiplies by the symbol `s(ξ) = iξⱼ/|ξ|`. The symbol satisfies
`conj s(-ξ) = s(ξ)` and is scalar, so `derivOp j` keeps the two conditions that define `Sig`
and restricts to `derivX j : X → X`. For `ξ ≠ 0`, `∑ⱼ |sⱼ(ξ)|² = 1` and `∑ⱼ sⱼ(ξ)² = -1`.
These give `∑ⱼ ‖derivX j x‖² = ‖x‖²` and `∑ⱼ derivX j (derivX j k) = -k`. The relation
`k̂ = 2π|ξ| x̂` between a gradient part and a second derivative part is kept by `derivX j`.

## Main results

* **definition** `Breakdown.Cert.Internal.SliceFields.derivOp`,
  `Breakdown.Cert.Internal.SliceFields.derivX`: the multiplier by `iξⱼ/|ξ|` on `L²(ℝ³; ℂ³)`,
  and its restriction to `X`.
* **general lemma** `Breakdown.Cert.Internal.SliceFields.derivOp_ae`,
  `Breakdown.Cert.Internal.SliceFields.derivX_ae`: the two operators act pointwise in `ξ`.
* **all** `Breakdown.Cert.Internal.SliceFields.derivOp_mem`: `derivOp j` maps `Sig` to `Sig`.
* **all** `Breakdown.Cert.Internal.SliceFields.partialX_eq`:
  `partialX j x = toPhys (derivX j x)`.
* **all** `Breakdown.Cert.Internal.SliceFields.sum_norm_derivX_sq`,
  `Breakdown.Cert.Internal.SliceFields.sum_derivX_derivX`: `∑ⱼ ‖derivX j x‖² = ‖x‖²` and
  `∑ⱼ derivX j (derivX j k) = -k`.
* **all** `Breakdown.Cert.Internal.SliceFields.halfSsp_derivX`: if `IsHalfSspOf x k`, then
  `IsHalfSspOf (derivX j x) (derivX j k)`.
* **general lemma** `Breakdown.Cert.Internal.SliceFields.sum_norm_derivSymbol_sq`,
  `Breakdown.Cert.Internal.SliceFields.sum_derivSymbol_mul_self`: the two identities of the
  symbols for `ξ ≠ 0`.

Four further lemmas are steps of these proofs.

## Relations

`Breakdown.Freq.derivSymbol`, `Breakdown.Freq.partialX` and `Breakdown.Freq.IsHalfSspOf` are
defined in `NavierStokes.Unforced.FreqTr.Basic`. The declarations are in the namespace
`Breakdown.Cert.Internal.SliceFields`, which this module shares with
`NavierStokes.Unforced.Cert.SliceFields`, its only importer. `derivX` is also used by
`NavierStokes.Unforced.Cert.ReadingExists`, `NavierStokes.Unforced.Cert.SliceReading` and
`NavierStokes.Unforced.Cert.SpaceModulus`.

## What stays open

Nothing: the identities are proved for all elements of `X`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Cert.Internal.SliceFields

open Freq Freq.Internal.PartialDecay

def derivOp (j : Fin 3) : L2C →L[ℝ] L2C := fieldOp id (fun ξ => cmul (derivSymbol j ξ))

theorem derivOp_ae (j : Fin 3) (f : L2C) :
    (derivOp j f : Space → Coef) =ᵐ[volume] fun ξ => derivSymbol j ξ • f ξ :=
  Freq.symbol_ae Breakdown.Freq.fieldOpRealized _ (Freq.measurable_derivSymbol j)
    (fun ξ => by rw [norm_derivSymbol]; exact coord_div_le_one ξ j) f

theorem star_derivSymbol_neg (j : Fin 3) (ξ : Space) :
    star (derivSymbol j (-ξ)) = derivSymbol j ξ := by
  simp [derivSymbol, Complex.conj_ofReal, Complex.conj_I]

/-- `derivOp j` maps `Sig` to `Sig`. -/
theorem derivOp_mem (j : Fin 3) {g : L2C} (hg : g ∈ Sig) : derivOp j g ∈ Sig := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hg
  rw [LinearMap.mem_ker] at h1 h2
  have hr : reflConj g = g := by
    simp only [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero] at h1
    exact h1
  have hl : fieldOp id longitudinal g = 0 := h2
  have hG : (g : Space → Coef) =ᵐ[volume] fun ξ => conjVec (g (-ξ)) := by
    have := Freq.reflConj_ae Breakdown.Freq.fieldOpRealized g
    rw [hr] at this
    exact this
  have hselfAdj : reflConj (derivOp j g) = derivOp j g := by
    apply Lp.ext
    filter_upwards [Freq.reflConj_ae Breakdown.Freq.fieldOpRealized (derivOp j g),
      ae_comp_neg (derivOp_ae j g), derivOp_ae j g, hG] with ξ ha hb hc hd
    rw [ha, hb, hc, hd]
    ext i
    simp [conjVec, ← star_derivSymbol_neg j ξ]
  have hlong : fieldOp id longitudinal (derivOp j g) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have h0 : (fieldOp id longitudinal g : Space → Coef) =ᵐ[volume] 0 := by
      rw [hl]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [Freq.longitudinal_ae Breakdown.Freq.fieldOpRealized (derivOp j g),
      Freq.longitudinal_ae Breakdown.Freq.fieldOpRealized g, derivOp_ae j g, h0]
      with ξ ha hb hc hd
    rw [hb] at hd
    rw [ha, hc, Pi.zero_apply, Freq.longitudinal_smul_comm, hd, Pi.zero_apply, smul_zero]
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker]
    show reflConj (derivOp j g) - derivOp j g = 0
    rw [hselfAdj, sub_self]
  · rw [LinearMap.mem_ker]
    exact hlong

def derivX (j : Fin 3) : X →L[ℝ] X := restrictX (derivOp j)

theorem derivX_coe (j : Fin 3) (x : X) : (derivX j x : L2C) = derivOp j x :=
  restrictX_coe (fun _ hg => derivOp_mem j hg) x

/-- `partialX j x = toPhys (derivX j x)`. -/
theorem partialX_eq (j : Fin 3) (x : X) : partialX j x = toPhys (derivX j x : L2C) := by
  rw [derivX_coe]
  rfl

theorem derivX_ae (j : Fin 3) (x : X) :
    ((derivX j x : X) : L2C) =ᵐ[volume] fun ξ => derivSymbol j ξ • (x : L2C) ξ := by
  rw [derivX_coe]
  exact derivOp_ae j _

theorem sum_norm_derivSymbol_sq {ξ : Space} (hξ : ξ ≠ 0) :
    ∑ j : Fin 3, ‖derivSymbol j ξ‖ ^ 2 = 1 := by
  simp_rw [norm_derivSymbol, div_pow, sq_abs]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))

theorem sum_norm_derivX_sq (x : X) : ∑ j : Fin 3, ‖derivX j x‖ ^ 2 = ‖x‖ ^ 2 := by
  calc ∑ j : Fin 3, ‖derivX j x‖ ^ 2 = ∑ j : Fin 3, ‖((derivX j x : X) : L2C)‖ ^ 2 := rfl
    _ = ∫ ξ, ∑ j : Fin 3, ‖((derivX j x : X) : L2C) ξ‖ ^ 2 := by
        rw [integral_finsetSum _ (fun j _ => integrable_norm_sq _)]
        exact Finset.sum_congr rfl (fun j _ => Freq.l2_norm_sq _)
    _ = ∫ ξ, ‖(x : L2C) ξ‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.2 fun j => derivX_ae j x, Measure.ae_ne volume 0] with ξ hξ h0
        simp only [hξ, norm_smul, mul_pow]
        rw [← Finset.sum_mul, sum_norm_derivSymbol_sq h0, one_mul]
    _ = ‖(x : L2C)‖ ^ 2 := (Freq.l2_norm_sq _).symm
    _ = ‖x‖ ^ 2 := rfl

/-- If `IsHalfSspOf x k`, then `IsHalfSspOf (derivX j x) (derivX j k)`. Here `IsHalfSspOf g h` says
that `h ξ = (2 * π * ‖ξ‖) • g ξ` for almost every `ξ`. -/
theorem halfSsp_derivX (j : Fin 3) {x k : X} (h : IsHalfSspOf x k) :
    IsHalfSspOf (derivX j x) (derivX j k) := by
  unfold IsHalfSspOf
  filter_upwards [derivX_ae j x, derivX_ae j k, h] with ξ h1 h2 h3
  rw [h2, h1, h3, smul_comm]

theorem derivSymbol_mul_self (j : Fin 3) (ξ : Space) :
    derivSymbol j ξ * derivSymbol j ξ = -(((ξ j : ℝ) : ℂ) ^ 2) / ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
  simp only [derivSymbol]
  calc Complex.I * ((ξ j : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ) * (Complex.I * ((ξ j : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ))
      = Complex.I ^ 2 * ((ξ j : ℝ) : ℂ) ^ 2 / ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem sum_derivSymbol_mul_self {ξ : Space} (hξ : ξ ≠ 0) :
    ∑ j : Fin 3, derivSymbol j ξ * derivSymbol j ξ = -1 := by
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have hn2 : ((‖ξ‖ : ℝ) : ℂ) ^ 2 = ∑ k, ((ξ k : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  simp only [derivSymbol_mul_self, neg_div]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← hn2, div_self (pow_ne_zero 2 hn)]

theorem sum_derivX_derivX (k : X) : ∑ j : Fin 3, derivX j (derivX j k) = -k := by
  have e1 : ∀ j, ((derivX j (derivX j k) : X) : L2C) =ᵐ[volume]
      fun ξ => derivSymbol j ξ • derivSymbol j ξ • (k : L2C) ξ := by
    intro j
    filter_upwards [derivX_ae j (derivX j k), derivX_ae j k] with ξ a b
    rw [a, b]
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3 => ((derivX j (derivX j k) : X) : L2C)),
    Lp.coeFn_neg (k : L2C), ae_all_iff.2 e1, Measure.ae_ne volume 0] with ξ hs hn he h0
  rw [hs, hn, Finset.sum_apply, Pi.neg_apply]
  simp only [he, smul_smul]
  rw [← Finset.sum_smul, sum_derivSymbol_mul_self h0, neg_one_smul]

end Breakdown.Cert.Internal.SliceFields
