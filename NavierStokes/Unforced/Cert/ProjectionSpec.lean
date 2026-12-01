/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Basic
public import NavierStokes.Unforced.Cert.SliceFieldsIsometry
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The solenoidal projection onto `HBar`

The map `solProj` removes the gradient part of a square integrable field, and the library defines
this Leray projection by choice from the specification `ProjSpec`. `Breakdown.Cert.exists_projSpec`
shows that the specification can be met, so that on the Fourier side `solProj F` is `F̂` minus its
component along `ξ` (`Breakdown.Cert.solProj_coe`). We also prove `‖solProj F‖ ≤ ‖F‖`,
`⟨solProj F, x⟩ = ⟨F, toPhysH x⟩` and `solProj (toPhysH x) = x`, and
`Breakdown.certificate_orbit_proved` builds `ProjectionHolds` from `Breakdown.Cert.exists_projSpec`
and these three.

## Motivation

The space `HBar` of the fixed point consists of divergence-free fields, written on the
Fourier side. The right sides of the equations are arbitrary square integrable fields. The
map `solProj` removes their gradient part; it is the Leray projection. The library defines it
by choice from a specification. This module shows that the specification can be met and
proves the properties of the projection that the proofs use. It is a tool of the fixed
point of a certificate (question `unforced`), used in the chains certificate, coercive, cell
and fractional.

## The idea

On the Fourier side the gradient part of a vector `z = f̂(ξ)` is its component along `ξ`,
`longitudinal ξ z = |ξ|⁻² ⟨ξ, z⟩ ξ`. This is a symmetric idempotent, and it commutes with the
symmetry `g(-ξ) = conj g(ξ)` that marks the transforms of real fields. So
`F ↦ F̂ - longitudinal F̂` maps real `L²` fields into `HBar`, with norm at most one. It is the
adjoint of `toPhysH : HBar → L²`, the inverse transform, which is an isometry, and
`solProj (toPhysH x) = x`. For a divergence-free test field `φ` the field `toPhysH (solField φ)`
is `φ` itself, which gives `⟨solField F, solField φ⟩ = ∫ F·φ`.

## Main results

* **construction** `Breakdown.Cert.exists_projSpec`, `Breakdown.Cert.solProj_spec`,
  `Breakdown.Cert.solProj_coe`: there is a continuous linear map `T : L² → HBar` with
  `ProjSpec T`; so `solProj` satisfies `ProjSpec`, and on the Fourier side
  `solProj F = F̂ - longitudinal F̂`.
* **all** `Breakdown.Cert.norm_solProj_le`: `‖solProj F‖ ≤ ‖F‖` for every `F` in `L²`.
* **all** `Breakdown.Cert.inner_solProj`: `⟨solProj F, x⟩ = ⟨F, toPhysH x⟩` for `F` in `L²` and
  `x` in `HBar`.
* **all** `Breakdown.Cert.solProj_toPhysH`, `Breakdown.Cert.norm_toPhysH`:
  `solProj (toPhysH x) = x` and `‖toPhysH x‖ = ‖x‖` for `x` in `HBar`.
* **all** `Breakdown.Cert.toPhysH_solField_test`: for a divergence-free test field `φ`,
  `toPhysH (solField φ)` is the class of `φ` in `L²`.
* **all** `Breakdown.Cert.inner_solField_test`: for a smooth, compactly supported,
  divergence-free `φ` and a square integrable `F`, `⟨solField F, solField φ⟩ = ∫ F·φ`.
* **general lemma** `Breakdown.Cert.Internal.ProjectionSpec.fieldOp_longitudinal_ae`,
  `Breakdown.Cert.Internal.ProjectionSpec.fieldOp_longitudinal_of_mem`,
  `Breakdown.Cert.Internal.ProjectionSpec.inner_fieldOp_longitudinal`: the multiplier
  `longitudinal` acts pointwise in `ξ`, vanishes on `Sig` and is symmetric.
* **general lemma** `Breakdown.Cert.Internal.ProjectionSpec.inner_transform`,
  `Breakdown.Cert.Internal.ProjectionSpec.freqTrR_complexify_toPhys`: `⟨F̂, Ĝ⟩ = ⟨F, G⟩` for
  real fields in `L²`; for `F` in `Sig` the transform of `toPhys F` is `F`.

The other 21 public declarations are steps of these proofs.

## Relations

`Breakdown.Cert.solProj`, `Breakdown.Cert.ProjSpec`, `Breakdown.Cert.solField` and
`Breakdown.Cert.toPhysH` are defined in `NavierStokes.Unforced.Cert.Basic`. The module uses
`Breakdown.Cert.norm_toPhys_of_mem_sig` and the realization of
`NavierStokes.Unforced.FreqTr.Realization`. `NavierStokes.Unforced.Cert.Main`,
`NavierStokes.Unforced.Cert.ExtendedMain` and `NavierStokes.Unforced.Cert.CoerciveMain` build
the proposition `Breakdown.Cert.ProjectionHolds` from four of the results. Other users are
`NavierStokes.Unforced.Cert.TestDense`, `NavierStokes.Unforced.Cert.TestPairing`,
`NavierStokes.Unforced.Cert.Invariance` and `NavierStokes.Unforced.FracCert.NiceClassDense`.

## What stays open

Nothing: the properties are proved for all fields. `solProj` is a definition by choice with
the default zero; `Breakdown.Cert.exists_projSpec` shows that the choice is the projection.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ProjectionSpec

theorem inner_freqVec_self (ξ : Space) :
    inner ℂ (freqVec ξ) (freqVec ξ) = ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, Freq.norm_freqVec]
  rfl

theorem longitudinal_idem (ξ : Space) (z : Coef) :
    longitudinal ξ (longitudinal ξ z) = longitudinal ξ z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Breakdown.Freq.Internal.NiceDense.longitudinal_eq, freqVec]
  · have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
    rw [Breakdown.Freq.Internal.NiceDense.longitudinal_eq ξ (longitudinal ξ z), Breakdown.Freq.Internal.NiceDense.longitudinal_eq ξ z, inner_smul_right,
      inner_freqVec_self]
    congr 1
    push_cast
    field_simp

theorem inner_longitudinal_left (ξ : Space) (a b : Coef) :
    inner ℂ (longitudinal ξ a) b = inner ℂ a (longitudinal ξ b) := by
  rw [Breakdown.Freq.Internal.NiceDense.longitudinal_eq, Breakdown.Freq.Internal.NiceDense.longitudinal_eq, inner_smul_left, inner_smul_right, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  ring

theorem real_inner_longitudinal_left (ξ : Space) (a b : Coef) :
    inner ℝ (longitudinal ξ a) b = inner ℝ a (longitudinal ξ b) := by
  have e : ∀ u w : Coef, inner ℝ u w = RCLike.re (inner ℂ u w) := fun u w => by
    simp only [PiLp.inner_apply, map_sum]
    rfl
  rw [e, e, inner_longitudinal_left]

theorem fieldOp_longitudinal_ae (f : L2C) :
    (fieldOp id longitudinal f : Space → Coef) =ᵐ[volume] fun ξ => longitudinal ξ (f ξ) :=
  Freq.longitudinal_ae Breakdown.Freq.fieldOpRealized f

theorem fieldOp_solenoidal :
    fieldOp id solenoidalSymbol = ContinuousLinearMap.id ℝ L2C - fieldOp id longitudinal := by
  apply fieldOp_eq_of_isRealizedBy
  intro f
  have e : (ContinuousLinearMap.id ℝ L2C - fieldOp id longitudinal) f = f - fieldOp id longitudinal f :=
    rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub f (fieldOp id longitudinal f), fieldOp_longitudinal_ae f] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]
  rfl

theorem fieldOp_longitudinal_idem (f : L2C) :
    fieldOp id longitudinal (fieldOp id longitudinal f) = fieldOp id longitudinal f := by
  apply Lp.ext
  filter_upwards [fieldOp_longitudinal_ae (fieldOp id longitudinal f), fieldOp_longitudinal_ae f]
    with ξ h1 h2
  rw [h1, h2, longitudinal_idem]

theorem reflConj_fieldOp_longitudinal (f : L2C) :
    reflConj (fieldOp id longitudinal f) = fieldOp id longitudinal (reflConj f) := by
  apply Lp.ext
  filter_upwards [Freq.reflConj_ae Breakdown.Freq.fieldOpRealized (fieldOp id longitudinal f),
    ae_comp_neg (fieldOp_longitudinal_ae f),
    fieldOp_longitudinal_ae (reflConj f),
    Freq.reflConj_ae Breakdown.Freq.fieldOpRealized f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact Freq.conjVec_longitudinal_neg ξ _

theorem inner_fieldOp_longitudinal (a b : L2C) :
    inner ℝ (fieldOp id longitudinal a) b = inner ℝ a (fieldOp id longitudinal b) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldOp_longitudinal_ae a, fieldOp_longitudinal_ae b] with ξ h1 h2
  rw [h1, h2]
  exact real_inner_longitudinal_left ξ _ _

theorem fieldOp_longitudinal_of_mem {x : L2C} (hx : x ∈ Sig) : fieldOp id longitudinal x = 0 :=
  ((Freq.Internal.H1Consistency.mem_sig_iff x).1 hx).2

theorem reflConj_of_mem {x : L2C} (hx : x ∈ Sig) : reflConj x = x :=
  ((Freq.Internal.H1Consistency.mem_sig_iff x).1 hx).1

theorem sub_longitudinal_mem (g : L2C) (hg : reflConj g = g) :
    g - fieldOp id longitudinal g ∈ Sig := by
  rw [Freq.Internal.H1Consistency.mem_sig_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sub, reflConj_fieldOp_longitudinal, hg]
  · rw [map_sub, fieldOp_longitudinal_idem, sub_self]

def projRaw : L2R →L[ℝ] L2C := fieldOp id solenoidalSymbol ∘L freqTrR ∘L complexify

theorem projRaw_apply (F : L2R) :
    projRaw F = freqTrR (complexify F) - fieldOp id longitudinal (freqTrR (complexify F)) := by
  show fieldOp id solenoidalSymbol (freqTrR (complexify F)) = _
  rw [fieldOp_solenoidal]
  rfl

theorem projRaw_mem (F : L2R) : projRaw F ∈ Sig := by
  rw [projRaw_apply]
  exact sub_longitudinal_mem _ (freqTrConjSym Breakdown.Freq.fieldOpRealized F)

def projCLM : L2R →L[ℝ] HBar := projRaw.codRestrict Sig projRaw_mem

theorem projCLM_spec : ProjSpec projCLM := fun _ => rfl

theorem norm_freqTrR (g : L2C) : ‖freqTrR g‖ = ‖g‖ :=
  freqTrL2.norm_map g

theorem freqTrR_complexify_toPhys {F : L2C} (hF : F ∈ Sig) : freqTrR (complexify (toPhys F)) = F := by
  have hR : reflConj F = F := reflConj_of_mem hF
  set f : L2C := freqTrL2.symm F
  set A : L2C := freqTrL2 (complexify (realPart f))
  set B : L2C := freqTrL2 (complexify (Internal.SliceFieldsIsometry.imagL f))
  have hFAB : F = A + Complex.I • B := by
    have h0 : F = freqTrL2 f := (freqTrL2.apply_symm_apply F).symm
    rw [h0, Internal.SliceFieldsIsometry.split f, map_add, map_smul]
  have hA : reflConj A = A := freqTrConjSym Breakdown.Freq.fieldOpRealized _
  have hB : reflConj B = B := freqTrConjSym Breakdown.Freq.fieldOpRealized _
  have hRF : reflConj F = A - Complex.I • B := by
    rw [hFAB, map_add, Internal.SliceFieldsIsometry.reflConj_I_smul, hA, hB, sub_eq_add_neg]
  have h2 : Complex.I • B = -(Complex.I • B) := by
    have h1 : A + Complex.I • B = A - Complex.I • B := by rw [← hFAB, ← hRF, hR]
    rw [sub_eq_add_neg] at h1
    exact add_left_cancel h1
  have hIB : Complex.I • B = 0 := by
    have h3 : (2 : ℝ) • (Complex.I • B) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hFA : F = A := by rw [hFAB, hIB, add_zero]
  have htp : toPhys F = realPart f := rfl
  rw [htp]
  exact hFA.symm

def transformIsometry : L2R →ₗᵢ[ℝ] L2C where
  toLinearMap := ((freqTrR ∘L complexify : L2R →L[ℝ] L2C) : L2R →ₗ[ℝ] L2C)
  norm_map' F := by
    show ‖freqTrR (complexify F)‖ = ‖F‖
    rw [norm_freqTrR, Internal.SliceFieldsIsometry.norm_complexify]

theorem inner_transform (F G : L2R) :
    inner ℝ (freqTrR (complexify F)) (freqTrR (complexify G)) = inner ℝ F G :=
  transformIsometry.inner_map_map F G

theorem norm_solenoidalSymbol_le (ξ : Space) : ‖solenoidalSymbol ξ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact Freq.Internal.NiceDense.norm_proj_le ξ z

theorem aesm_solenoidalSymbol : AEStronglyMeasurable solenoidalSymbol volume :=
  aestronglyMeasurable_const.sub Freq.aesm_longitudinal

end Internal.ProjectionSpec

open Internal.ProjectionSpec

/-- A continuous linear map `T` from real `L²` fields to `HBar` with `ProjSpec T` exists. Here
`ProjSpec T` says that `T F`, on the Fourier side, is the multiplier `solenoidalSymbol` applied to
the transform of `F`, which removes the component along `ξ`. The proof gives `projCLM`, the map
`projRaw` with its values restricted to `Sig` by `projRaw_mem`, for which `projCLM_spec` holds by
definition. -/
theorem exists_projSpec : ∃ T, ProjSpec T := ⟨projCLM, projCLM_spec⟩

theorem solProj_spec : ProjSpec solProj := by
  have h := exists_projSpec
  rw [solProj, dite_eq_left h]
  exact h.choose_spec

theorem solProj_coe (F : L2R) :
    (solProj F : L2C) = freqTrR (complexify F) - fieldOp id longitudinal (freqTrR (complexify F)) := by
  rw [solProj_spec F, fieldOp_solenoidal]
  rfl

theorem norm_toPhysH (x : HBar) : ‖toPhysH x‖ = ‖x‖ :=
  norm_toPhys_of_mem_sig x x.2

/-- `‖solProj F‖ ≤ ‖F‖` for every `F` in `L²`. -/
theorem norm_solProj_le (F : L2R) : ‖solProj F‖ ≤ ‖F‖ := by
  have h := norm_fieldOp_id_apply_le aesm_solenoidalSymbol norm_solenoidalSymbol_le (freqTrR (complexify F))
  rw [one_mul, norm_freqTrR, Internal.SliceFieldsIsometry.norm_complexify, ← solProj_spec F] at h
  exact h

theorem toPhysH_apply (x : HBar) : toPhysH x = toPhys (x : L2C) := rfl

/-- `⟨solProj F, x⟩ = ⟨F, toPhysH x⟩` for `F` in `L²` and `x` in `HBar`. -/
theorem inner_solProj (F : L2R) (x : HBar) : inner ℝ (solProj F) x = inner ℝ F (toPhysH x) := by
  change inner ℝ (solProj F : L2C) (x : L2C) = _
  rw [solProj_coe, inner_sub_left, inner_fieldOp_longitudinal, fieldOp_longitudinal_of_mem x.2,
    inner_zero_right, sub_zero, toPhysH_apply, ← inner_transform, freqTrR_complexify_toPhys x.2]

theorem solProj_toPhysH (x : HBar) : solProj (toPhysH x) = x := by
  apply Subtype.ext
  rw [solProj_coe, toPhysH_apply, freqTrR_complexify_toPhys x.2, fieldOp_longitudinal_of_mem x.2,
    sub_zero]

/-- For a divergence-free test field `φ`, `toPhysH (solField φ)` is the class of `φ` in `L²`. -/
theorem toPhysH_solField_test {φ : Space → Space} (hφ : IsTestField φ) :
    toPhysH (solField φ) = toLpOrZero 2 φ := by
  have hH : IsH1Field φ :=
    ⟨hφ.1, hφ.2.2, Freq.Internal.BilinTestFormula.test_memLp hφ 2,
      fun k => Freq.Internal.BilinTestFormula.partialField_memLp hφ k 2⟩
  have hs := Freq.Internal.H1Consistency.hat_mem_sig Breakdown.Freq.fieldOpRealized
    (freqTrConjSym Breakdown.Freq.fieldOpRealized) hH
  rw [toPhysH_apply, solField, solProj_coe, fieldOp_longitudinal_of_mem hs, sub_zero]
  exact Lp.ext (Freq.toPhys_freqTr_complexify _)

/-- For a smooth, compactly supported, divergence-free `φ` and a square integrable `F`,
`⟨solField F, solField φ⟩ = ∫ F·φ`. -/
theorem inner_solField_test (φ : Space → Space) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ y, divergenceAt φ y = 0) (F : Space → Space) (hF : MemLp F 2) :
    inner ℝ (solField F) (solField φ) = ∫ y, inner ℝ (F y) (φ y) := by
  have ht : IsTestField φ := ⟨hφ, hc, hdiv⟩
  rw [solField, inner_solProj, toPhysH_solField_test ht, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Freq.toLpOrZero_coe hF,
    Freq.toLpOrZero_coe (Freq.Internal.BilinTestFormula.test_memLp ht 2)]
    with y h1 h2
  rw [h1, h2]

end Breakdown.Cert
