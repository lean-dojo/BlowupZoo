/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# Operators on symbols given by a change of variable and a bounded multiplier

The model writes its operators on symbols as `g ↦ (ξ ↦ F ξ (g (A ξ)))` through `fieldOp A F`, which
is zero unless a bounded operator on `L²` with this formula exists. The main result is
`Breakdown.Freq.fieldOpRealized`: for every continuous linear equivalence `E` of `ℝ³` and every
bounded, almost everywhere strongly measurable `F`, `fieldOp E F g (ξ) = F ξ (g (E ξ))` almost
everywhere. It has no hypothesis. `NavierStokes.Unforced.FreqTr.Realization` supplies it wherever a
module asks for `FieldOpRealized`.

## Motivation

The model on the Fourier side writes every operator as `g ↦ (ξ ↦ F ξ (g (A ξ)))`, through the
definition `fieldOp A F`, which is zero unless a bounded operator with this formula exists. When
does it exist? The module answers this once, for all operators of the folder. It serves the
realization of the equations on the Fourier side (step 1 of the chain; question `unforced`).
Every headline chain reaches it.

## The idea

Let `E` be a continuous linear equivalence of `ℝ³` and let `F ξ` be a measurable family of real
linear maps of `ℂ³` with `‖F ξ‖ ≤ C`. The composition `g ∘ E` is in `L²` with
`‖g ∘ E‖ = |det E|^(-1/2) ‖g‖`, because `E` maps the Lebesgue measure to a multiple of itself.
Applying `F ξ` pointwise keeps the function in `L²` and multiplies the norm by at most `C`. The
resulting map is linear and respects equality almost everywhere, so it is a bounded operator on
`L²` with the required formula. Two bounded operators with the same formula are equal, so
`fieldOp E F` is that operator.

## Main results

* **all** `Breakdown.Freq.fieldOpRealized`: for every continuous linear equivalence `E` of
  `ℝ³` and every almost everywhere strongly measurable `F` with `‖F ξ‖ ≤ C`, the operator
  `fieldOp E F` satisfies `fieldOp E F g (ξ) = F ξ (g (E ξ))` almost everywhere
  (`FieldOpRealized`). No hypothesis.
* **general lemma** `Breakdown.Freq.isRealizedBy_unique`: two bounded operators with the same
  formula are equal.
* **general lemma** `Breakdown.Freq.fieldOp_eq_of_isRealizedBy`: if `T` has the formula of `A` and
  `F`, then `fieldOp A F = T`.
* **all** `Breakdown.Freq.fieldOp_ae`, `Breakdown.Freq.isRealizedBy_fieldOp`,
  `Breakdown.Freq.isRealizedBy_fieldOp_id`: the formula of `fieldOp A F` in the forms used
  elsewhere, for `A` the map of a linear equivalence and for `A = id`.
* **all** `Breakdown.Freq.norm_fieldOp_apply_le`:
  `‖fieldOp A F f‖ ≤ C |det E⁻¹|^(1/2) ‖f‖`.
* **all** `Breakdown.Freq.norm_fieldOp_id_apply_le`: `‖fieldOp id F f‖ ≤ C ‖f‖`.
* **general lemma** `Breakdown.Freq.restrictX_coe`: if `T` maps `Sig` into `Sig`, then
  `restrictX T x`, seen in `L²`, is `T x`.
* **general lemma** `Breakdown.Freq.Internal.FieldOp.qmp`: under a continuous linear equivalence of
  `ℝ³` the preimage of a Lebesgue null set is a null set.

There are 16 further lemmas and definitions (the construction of the operator).

* **general lemma** `Breakdown.FracInternal.BilinH1.fieldOp_id_ae`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.FreqTr.Basic` and the statement
`Breakdown.Freq.FieldOpRealized`. Almost every proof module of the folder takes
`FieldOpRealized` as a hypothesis, and `NavierStokes.Unforced.FreqTr.Realization` supplies it
with this theorem. Modules of `Cert`, `CertTorus`, `Frac`, `FracCert`, `Torus`, `Uniqueness`
and `Weak` use the theorem directly.

## What stays open

Nothing: the theorem is proved for every continuous linear equivalence and every bounded
measurable multiplier.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.FieldOp

theorem det_ne_zero (E : Space ≃L[ℝ] Space) : LinearMap.det (E : Space →ₗ[ℝ] Space) ≠ 0 :=
  (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

def detFactor (E : Space ≃L[ℝ] Space) : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (E : Space →ₗ[ℝ] Space))⁻¹|

theorem detFactor_ne_top (E : Space ≃L[ℝ] Space) : detFactor E ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top

theorem map_eq (E : Space ≃L[ℝ] Space) : Measure.map E volume = detFactor E • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne_zero E)

/-- Under a continuous linear equivalence of `ℝ³` the preimage of a Lebesgue null set is a null set.
-/
theorem qmp (E : Space ≃L[ℝ] Space) : QuasiMeasurePreserving E volume volume :=
  Measure.LinearMap.quasiMeasurePreserving volume (E : Space →ₗ[ℝ] Space) (det_ne_zero E)

theorem eLpNorm_comp (E : Space ≃L[ℝ] Space) {f : Space → Coef} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ E) 2 volume = detFactor E ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm f 2 volume := by
  rw [← eLpNorm_map_measure (by rw [map_eq]; exact hf.smul_measure _) (qmp E).aemeasurable, map_eq,
    eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hf]

theorem memLp_comp (E : Space ≃L[ℝ] Space) {f : Space → Coef} (hf : MemLp f 2 volume) :
    MemLp (f ∘ E) 2 volume := by
  have h : MemLp f 2 (Measure.map E volume) := by rw [map_eq]; exact hf.smul_measure (detFactor_ne_top E)
  exact h.comp_of_map (qmp E).aemeasurable

def applyFun (E : Space ≃L[ℝ] Space) (F : Space → Coef →L[ℝ] Coef) (f : L2C) : Space → Coef :=
  fun ξ => F ξ (f (E ξ))

theorem aesm_apply (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef}
    (hF : AEStronglyMeasurable F volume) (f : L2C) : AEStronglyMeasurable (applyFun E F f) volume := by
  have hg : AEStronglyMeasurable (fun ξ => (f : Space → Coef) (E ξ)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp E)
  exact (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable₂ hF hg

theorem norm_apply_le (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) (ξ : Space) :
    ‖applyFun E F f ξ‖ ≤ C * ‖((f : Space → Coef) ∘ E) ξ‖ :=
  (F ξ).le_of_opNorm_le (hC ξ) _

theorem memLp_apply (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) :
    MemLp (applyFun E F f) 2 volume :=
  (memLp_comp E (Lp.memLp f)).of_le_mul (aesm_apply E hF f) (Filter.Eventually.of_forall (norm_apply_le E hC f))


theorem comp_ae (E : Space ≃L[ℝ] Space) {f g : Space → Coef} (h : f =ᵐ[volume] g) :
    (fun ξ => f (E ξ)) =ᵐ[volume] fun ξ => g (E ξ) :=
  (qmp E).ae_eq_comp h

def opLin (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) : L2C →ₗ[ℝ] L2C where
  toFun f := (memLp_apply E hF hC f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [comp_ae E (Lp.coeFn_add f g)] with ξ hξ
    simp only [applyFun, Pi.add_apply] at hξ ⊢
    rw [hξ, map_add]
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [comp_ae E (Lp.coeFn_smul c f)] with ξ hξ
    simp only [applyFun, Pi.smul_apply, RingHom.id_apply] at hξ ⊢
    rw [hξ, map_smul]

theorem norm_opLin_le (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) :
    ‖opLin E hF hC f‖ ≤ (C * (detFactor E ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) * ‖f‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  change ‖(memLp_apply E hF hC f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (aesm_apply E hF f)
    (Filter.Eventually.of_forall (norm_apply_le E hC f)) 2
  rw [eLpNorm_comp E (Lp.aestronglyMeasurable f)] at h1
  have hfin : eLpNorm (f : Space → Coef) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top f
  have hjfin : detFactor E ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (detFactor_ne_top E)
  calc (eLpNorm (applyFun E F f) 2 volume).toReal
      ≤ (ENNReal.ofReal C * (detFactor E ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm (f : Space → Coef) 2 volume)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hjfin hfin)) h1
    _ = _ := by
        simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
        ring

def op (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) : L2C →L[ℝ] L2C :=
  (opLin E hF hC).mkContinuous _ (norm_opLin_le E hF hC)

theorem op_spec (E : Space ≃L[ℝ] Space) {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) : IsRealizedBy (op E hF hC) E F :=
  fun f => (memLp_apply E hF hC f).coeFn_toLp

end Internal.FieldOp

/-- For every continuous linear equivalence `E` of `ℝ³` and every bounded measurable `F`,
`fieldOp E F g (ξ) = F ξ (g (E ξ))` for almost every `ξ`. Here `F` is almost everywhere strongly
measurable with `‖F ξ‖ ≤ C` for all `ξ`, and `g` is any element of `L2C`. This is the proposition
`FieldOpRealized`, proved with no hypothesis. -/
theorem fieldOpRealized : FieldOpRealized := by
  intro E F C hF hC
  have h : ∃ T, IsRealizedBy T E F := ⟨Internal.FieldOp.op E hF hC, Internal.FieldOp.op_spec E hF hC⟩
  rw [fieldOp, dite_eq_left h]
  exact h.choose_spec

/-- Two bounded operators `S` and `T` on `L2C` with `IsRealizedBy S A F` and `IsRealizedBy T A F`
are equal. `IsRealizedBy T A F` says that `T f (ξ) = F ξ (f (A ξ))` for almost every `ξ`, for every
`f` in `L2C`. -/
theorem isRealizedBy_unique {S T : L2C →L[ℝ] L2C} {A : Space → Space} {F : Space → Coef →L[ℝ] Coef}
    (hS : IsRealizedBy S A F) (hT : IsRealizedBy T A F) : S = T := by
  ext1 f
  exact Lp.ext ((hS f).trans (hT f).symm)

/-- If a bounded operator `T` on `L2C` has `T f (ξ) = F ξ (f (A ξ))` for almost every `ξ` and every
`f` (`IsRealizedBy T A F`), then `fieldOp A F = T`. -/
theorem fieldOp_eq_of_isRealizedBy {T : L2C →L[ℝ] L2C} {A : Space → Space}
    {F : Space → Coef →L[ℝ] Coef} (hT : IsRealizedBy T A F) : fieldOp A F = T := by
  have h : ∃ T, IsRealizedBy T A F := ⟨T, hT⟩
  rw [fieldOp, dite_eq_left h]
  exact isRealizedBy_unique h.choose_spec hT

theorem isRealizedBy_fieldOp (E : Space ≃L[ℝ] Space) {A : Space → Space} (hA : ⇑E = A)
    {F : Space → Coef →L[ℝ] Coef} {C : ℝ} (hF : AEStronglyMeasurable F volume)
    (hC : ∀ ξ, ‖F ξ‖ ≤ C) : IsRealizedBy (fieldOp A F) A F := by
  subst hA
  exact fieldOpRealized E F C hF hC

theorem fieldOp_ae (E : Space ≃L[ℝ] Space) {A : Space → Space} (hA : ⇑E = A)
    {F : Space → Coef →L[ℝ] Coef} {C : ℝ} (hF : AEStronglyMeasurable F volume)
    (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) :
    (fieldOp A F f : Space → Coef) =ᵐ[volume] fun ξ => F ξ (f (A ξ)) :=
  isRealizedBy_fieldOp E hA hF hC f

theorem isRealizedBy_fieldOp_id {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) : IsRealizedBy (fieldOp id F) id F :=
  isRealizedBy_fieldOp (ContinuousLinearEquiv.refl ℝ Space) rfl hF hC

namespace Internal.FieldOp

theorem detFactor_rpow_toReal (E : Space ≃L[ℝ] Space) :
    (detFactor E ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt |(LinearMap.det (E : Space →ₗ[ℝ] Space))⁻¹| := by
  rw [detFactor, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _), Real.sqrt_eq_rpow]
  norm_num

end Internal.FieldOp

/-- If `A` is the map of a continuous linear equivalence `E` of `ℝ³`, then
`‖fieldOp A F f‖ ≤ C * √|(det E)⁻¹| * ‖f‖` for every `f` in `L2C`. Here `F` is almost everywhere
strongly measurable with `‖F ξ‖ ≤ C` for all `ξ`. -/
theorem norm_fieldOp_apply_le (E : Space ≃L[ℝ] Space) {A : Space → Space} (hA : ⇑E = A)
    {F : Space → Coef →L[ℝ] Coef} {C : ℝ} (hF : AEStronglyMeasurable F volume)
    (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) :
    ‖fieldOp A F f‖ ≤ C * Real.sqrt |(LinearMap.det (E : Space →ₗ[ℝ] Space))⁻¹| * ‖f‖ := by
  subst hA
  rw [fieldOp_eq_of_isRealizedBy (Internal.FieldOp.op_spec E hF hC), ← Internal.FieldOp.detFactor_rpow_toReal]
  exact Internal.FieldOp.norm_opLin_le E hF hC f

/-- If `F` is almost everywhere strongly measurable with `‖F ξ‖ ≤ C` for all `ξ`, then
`‖fieldOp id F f‖ ≤ C * ‖f‖` for every `f` in `L2C`. -/
theorem norm_fieldOp_id_apply_le {F : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : L2C) :
    ‖fieldOp id F f‖ ≤ C * ‖f‖ := by
  have h := norm_fieldOp_apply_le (ContinuousLinearEquiv.refl ℝ Space) rfl hF hC f
  have hd : LinearMap.det ((ContinuousLinearEquiv.refl ℝ Space : Space ≃L[ℝ] Space) : Space →ₗ[ℝ] Space) = 1 :=
    LinearMap.det_id
  rw [hd, inv_one, abs_one, Real.sqrt_one, mul_one] at h
  exact h

/-- If `T` maps `Sig` into `Sig`, then `restrictX T x`, seen in `L²`, is `T x`. -/
theorem restrictX_coe {T : L2C →L[ℝ] L2C} (hT : ∀ x ∈ Sig, T x ∈ Sig) (x : X) :
    (restrictX T x : L2C) = T x := by
  rw [restrictX, dite_eq_left hT]
  rfl

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FracInternal.BilinH1

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- Let `F : ℝ³ → (ℂ³ →L[ℝ] ℂ³)` be almost everywhere strongly measurable with `‖F ξ‖ ≤ C` for
every `ξ`. Then for every `f` in `L²(ℝ³; ℂ³)`, `fieldOp id F f` is almost everywhere
`ξ ↦ F ξ (f ξ)`. -/
theorem fieldOp_id_ae (F : Space → Coef →L[ℝ] Coef) (C : ℝ)
    (hF : AEStronglyMeasurable F volume) (hC : ∀ ξ, ‖F ξ‖ ≤ C) (f : Freq.L2C) :
    (Freq.fieldOp id F f : Space → Coef) =ᵐ[volume] fun ξ => F ξ (f ξ) := by
  have h := Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) F C hF hC f
  simpa using h

end Breakdown.FracInternal.BilinH1
