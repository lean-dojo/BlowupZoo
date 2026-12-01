/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.FreqTrConjSym
public import NavierStokes.Unforced.FreqTr.PartialDecay
public import PDE.Analysis.Complex.Definitions

/-!
# The inverse Fourier transform is an isometry from `Sig` to real fields

The norms of `HBar` are norms on the Fourier side, and to read them as `L²` norms of real fields on
`ℝ³` the map `toPhys`, the real part of the inverse transform, must lose nothing on `Sig`.
`Breakdown.Cert.norm_toPhys_of_mem_sig` shows that `‖toPhys F‖ = ‖F‖` for every `F` in `Sig`: such
an `F` is its own reflected conjugate, so it is the transform of the real field `toPhys F`.
`NavierStokes.Unforced.Cert.ProjectionSpec`, `NavierStokes.Unforced.Cert.SliceFields` and
`NavierStokes.Unforced.Cert.ReadingEnergy` use it.

## Motivation

The norms of `HBar` are norms on the Fourier side. To read them as `L²` norms of real fields
on `ℝ³`, the map `toPhys`, the real part of the inverse transform, must lose nothing on the
subspace `Sig` of transforms of real divergence-free fields. This module proves it. It is a
tool for the fields of a slice and for the solenoidal projection in the fixed point of a
certificate (question `unforced`), used in the chains certificate, coercive, cell and
fractional.

## The idea

Let `F` be in `Sig` and `f` its inverse transform. Split `f = r + i m` with real fields `r`
and `m`, and let `A`, `B` be the transforms of `r` and `m`. Both satisfy the symmetry
`g(-ξ) = conj g(ξ)`, so the reflected conjugate of `F = A + iB` is `A - iB`. An element of
`Sig` is its own reflected conjugate, hence `iB = 0` and `F = A`. So `toPhys F = r`, and
`‖r‖ = ‖F‖` by the Plancherel identity.

## Main results

* **all** `Breakdown.Cert.norm_toPhys_of_mem_sig`: `‖toPhys F‖ = ‖F‖` for every `F` in `Sig`.
* **definition** `Breakdown.Cert.Internal.SliceFieldsIsometry.imagL`: the imaginary part, a
  continuous linear map from `L²(ℝ³; ℂ³)` to `L²(ℝ³; ℝ³)`.
* **general lemma** `Breakdown.Cert.Internal.SliceFieldsIsometry.split`: every `f` in `L²(ℝ³; ℂ³)`
  is the complexification of its real part plus `i` times that of its imaginary part.
* **general lemma** `Breakdown.Cert.Internal.SliceFieldsIsometry.reflConj_I_smul`:
  `reflConj (i B) = -(i reflConj B)`.
* **general lemma** `Breakdown.Cert.Internal.SliceFieldsIsometry.norm_complexify`,
  `Breakdown.Freq.l2R_norm_sq` (in `NavierStokes.Unforced.FreqTr.Basic`): the complexification keeps
  the `L²` norm; `‖f‖² = ∫ |f|²` for a real field.

Two further lemmas on vectors of `ℂ³` are steps of these proofs.

## Relations

The module uses `Breakdown.Freq.freqTrConjSym` and `Breakdown.Freq.fieldOpRealized`.
`Breakdown.Cert.norm_toPhys_of_mem_sig` is used by `NavierStokes.Unforced.Cert.ProjectionSpec`,
`NavierStokes.Unforced.Cert.SliceFields`, `NavierStokes.Unforced.Cert.ReadingEnergy` and
`NavierStokes.Unforced.Cert.TimeModulus`. The splitting lemmas are used by
`NavierStokes.Unforced.Cert.ProjectionSpec`.

## What stays open

Nothing: the statement is proved for every element of `Sig`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.SliceFieldsIsometry

theorem vec_decomp (z : Coef) :
    z = complexifyVec (realVec z) + Complex.I • complexifyVec (realVec ((-Complex.I) • z)) := by
  ext i
  apply Complex.ext <;> simp [complexifyVec, realVec]

/-- The imaginary part, a continuous linear map from `L²(ℝ³; ℂ³)` to `L²(ℝ³; ℝ³)`. -/
def imagL : L2C →L[ℝ] L2R := realPart ∘L ContinuousLinearMap.compLpL 2 volume (cmul (-Complex.I))

/-- Every `f` in `L²(ℝ³; ℂ³)` is the complexification of its real part plus `i` times that of its
imaginary part. -/
theorem split (f : L2C) : f = complexify (realPart f) + Complex.I • complexify (imagL f) := by
  have e3 : (complexify (realPart f) : Space → Coef) =ᵐ[volume]
      fun ξ => complexifyVec ((realPart f : Space → Space) ξ) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (realPart f)
  have e4 : (complexify (imagL f) : Space → Coef) =ᵐ[volume]
      fun ξ => complexifyVec ((imagL f : Space → Space) ξ) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (imagL f)
  have e5 : (realPart f : Space → Space) =ᵐ[volume] fun ξ => realVec (f ξ) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec f
  have e6 : (imagL f : Space → Space) =ᵐ[volume]
      fun ξ => realVec ((ContinuousLinearMap.compLpL 2 volume (cmul (-Complex.I)) f : L2C) ξ) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec _
  have e7 : ((ContinuousLinearMap.compLpL 2 volume (cmul (-Complex.I)) f : L2C) : Space → Coef)
      =ᵐ[volume] fun ξ => cmul (-Complex.I) (f ξ) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) (cmul (-Complex.I)) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (complexify (realPart f)) (Complex.I • complexify (imagL f)),
    Lp.coeFn_smul Complex.I (complexify (imagL f)), e3, e4, e5, e6, e7]
    with ξ h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, h7]
  exact vec_decomp (f ξ)

/-- `reflConj (i B) = -(i reflConj B)`. -/
theorem reflConj_I_smul (B : L2C) : reflConj (Complex.I • B) = -(Complex.I • reflConj B) := by
  apply Lp.ext
  filter_upwards [Freq.reflConj_ae Breakdown.Freq.fieldOpRealized (Complex.I • B),
    Freq.reflConj_ae Breakdown.Freq.fieldOpRealized B,
    Lp.coeFn_neg (Complex.I • reflConj B), Lp.coeFn_smul Complex.I (reflConj B),
    (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul Complex.I B)] with ξ h1 h2 h3 h4 h5
  rw [h1, h3, Pi.neg_apply, h4, Pi.smul_apply, h2]
  have h5' : (Complex.I • B : L2C) (-ξ) = Complex.I • B (-ξ) := h5
  rw [h5']
  ext i
  simp [conjVec]

theorem norm_complexify (r : L2R) : ‖complexify r‖ = ‖r‖ := by
  have h : ‖complexify r‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [Freq.l2_norm_sq, Freq.l2R_norm_sq]
    apply integral_congr_ae
    have e : (complexify r : Space → Coef) =ᵐ[volume] fun ξ => complexifyVec (r ξ) :=
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec r
    filter_upwards [e] with ξ hξ
    rw [hξ, Freq.norm_complexifyVec_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end Internal.SliceFieldsIsometry

open Internal.SliceFieldsIsometry in
/-- `‖toPhys F‖ = ‖F‖` for every `F` in `Sig`. -/
theorem norm_toPhys_of_mem_sig (F : Freq.L2C) (hF : F ∈ Freq.Sig) : ‖Freq.toPhys F‖ = ‖F‖ := by
  have hR : reflConj F = F := by
    have := (Submodule.mem_inf.1 hF).1
    rw [LinearMap.mem_ker] at this
    exact sub_eq_zero.1 this
  set f : L2C := freqTrL2.symm F with hf
  set r : L2R := realPart f with hr
  set A : L2C := freqTrL2 (complexify r) with hA
  set B : L2C := freqTrL2 (complexify (imagL f)) with hB
  have hFAB : F = A + Complex.I • B := by
    have h0 : F = freqTrL2 f := (freqTrL2.apply_symm_apply F).symm
    rw [h0, split f, map_add, map_smul]
  have hAr : reflConj A = A := freqTrConjSym Breakdown.Freq.fieldOpRealized r
  have hBr : reflConj B = B := freqTrConjSym Breakdown.Freq.fieldOpRealized (imagL f)
  have hRF : reflConj F = A + -(Complex.I • B) := by
    rw [hFAB, map_add, reflConj_I_smul, hAr, hBr]
  have hIB : Complex.I • B = 0 := by
    have h1 : A + Complex.I • B = A + -(Complex.I • B) := by rw [← hFAB, ← hRF, hR]
    have h2 := add_left_cancel h1
    have h3 : (2 : ℝ) • (Complex.I • B) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hFA : F = A := by rw [hFAB, hIB, add_zero]
  have htp : toPhys F = r := rfl
  rw [htp, hFA, hA, LinearIsometryEquiv.norm_map, norm_complexify]

end Breakdown.Cert
