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
# The velocity map follows rotations and dilations of symbols

The velocity map exchanges the rotation and the dilation of symbols with the same operations on
fields: the push-forward `R_*` by an isometry and the rescaling `√μ u(√μ ·)`. This is
`Breakdown.Freq.velocityRotateDilate`, which proves `VelocityRotate` and `VelocityDilate` from
`VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedRot` and `EmbedDilate`. Almost everywhere,
`velocity (rotX R x) = R_* (velocity x)` and, for `μ > 0`,
`velocity (dilX μ x) (y) = √μ • velocity x (√μ y)`. `NavierStokes.Unforced.FreqTr.Realization`
closes it as `Breakdown.Freq.velocityCov_holds` and passes it to `Breakdown.Freq.bilinDilate` and
`Breakdown.Freq.bilinRotate`.

## Motivation

The end of the proof on `ℝ³` reads the dilated mild solution `D_{1-t} u(t)` as a velocity
field, and a profile is periodic up to an isometry. So the velocity map must exchange the
dilation and the rotation on `X` with the same operations on fields (fields `rot` and `dil`
of `Breakdown.FieldReading`). The bilinear term needs the same rules. The module proves them
for the model on the Fourier side (step 1 of the chain; question `unforced`). Every headline
chain reaches it.

## The idea

Both rules hold on symbols of test fields: the embedding exchanges the push-forward `R_*` and
the rescaling `√μ φ(√μ ·)` with `rotX R` and `dilX μ`, these operations keep the class of test
fields, and the velocity of the symbol of a test field is the field. The operations
`g ↦ M g(A ·)`, for a linear map `M` and a map `A` that scales the Lebesgue measure, are
bounded on `L⁶`. So both sides of each rule are continuous in the symbol, and the rules
extend from the dense set of test symbols to all of `X`.

## Main results

* **all** `Breakdown.Freq.velocityRotateDilate`: for every linear isometry `R`, every `μ > 0`
  and every `x` in `X`, almost everywhere `velocity (rotX R x) = R_* (velocity x)`
  (`VelocityRotate`) and `velocity (dilX μ x) (y) = √μ • velocity x (√μ y)` (`VelocityDilate`).
  Hypotheses: `VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedRot` and `EmbedDilate`;
  three further ones are not used.
* **all** `Breakdown.Freq.Internal.VelocityRotate.eq_of_test`: if a continuous map `T` of `X`
  and a bounded operator `P` of `L⁶` satisfy `velocity (T x) = P (velocity x)` on symbols of
  test fields, then on all of `X`.
* **definition** `Breakdown.Freq.Internal.VelocityRotate.compOp`: the bounded operator
  `g ↦ M g(A ·)` on `L⁶`; `Breakdown.Freq.Internal.VelocityRotate.compOp_ae` gives its
  formula almost everywhere.
* **general lemma** `Breakdown.Freq.Internal.VelocityRotate.test_pushForward`,
  `Breakdown.Freq.Internal.VelocityRotate.test_dilate`: the push-forward by an isometry and
  the rescaling of a test field are test fields.
* **general lemma** `Breakdown.isDecayField_of_isTestField` (in
  `NavierStokes.Unforced.Base.Realization`), `Breakdown.Freq.Internal.VelocityRotate.memLp_test`: a
  test field is a decay field and is in `L⁶`.

There are 6 further lemmas.

## Relations

`NavierStokes.Unforced.FreqTr.EmbedRot` and `NavierStokes.Unforced.FreqTr.EmbedDilate` prove
the two rules for the embedding. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem
as `Breakdown.Freq.velocityCov_holds`, which 14 modules use, and passes it to
`Breakdown.Freq.bilinDilate` and `Breakdown.Freq.bilinRotate`;
`NavierStokes.Unforced.Uniqueness.Space` uses it for `Breakdown.fieldReading_realization`.
Lemmas are reused in `NavierStokes.Unforced.CertTorus.ShiftCovariance`,
`NavierStokes.Unforced.Torus.Approximants`, `NavierStokes.Unforced.Frac.RVelocityDilate` and
`NavierStokes.Unforced.Frac.PSlice`.

The module uses the shared lemma `Breakdown.sum_rot` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.VelocityRotate

variable {A : Space → Space} {c : ℝ≥0∞}

theorem memLp_comp (hA : MeasurePreserving A volume (c • volume)) (hc : c ≠ ⊤)
    (M : Space →L[ℝ] Space) {g : Space → Space} (hg : MemLp g 6 volume) :
    MemLp (fun y => M (g (A y))) 6 volume :=
  M.comp_memLp' ((hg.smul_measure hc).comp_measurePreserving hA)

theorem ae_comp (hA : MeasurePreserving A volume (c • volume)) {g g' : Space → Space}
    (h : g =ᵐ[volume] g') : (fun y => g (A y)) =ᵐ[volume] fun y => g' (A y) :=
  hA.quasiMeasurePreserving.ae_eq_comp (Measure.smul_absolutelyContinuous.ae_eq h)

theorem eLpNorm_comp_le (hA : MeasurePreserving A volume (c • volume))
    (M : Space →L[ℝ] Space) {g : Space → Space} (hg : MemLp g 6 volume) :
    eLpNorm (fun y => M (g (A y))) 6 volume ≤
      ‖M‖₊ • (c ^ (1 / (6 : ℝ≥0∞)).toReal • eLpNorm g 6 volume) := by
  have hm : AEStronglyMeasurable (fun y => M (g (A y))) volume :=
    M.continuous.comp_aestronglyMeasurable
      ((hg.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous).comp_measurePreserving hA)
  have h1 : eLpNorm (fun y => M (g (A y))) 6 volume ≤ ‖M‖₊ • eLpNorm (g ∘ A) 6 volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm
      (Filter.Eventually.of_forall fun y => M.le_opNNNorm (g (A y))) 6
  have h2 : eLpNorm (g ∘ A) 6 volume = eLpNorm g 6 (c • volume) :=
    eLpNorm_comp_measurePreserving
      (hg.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous) hA
  rw [h2, eLpNorm_smul_measure_of_ne_top (by simp) _ _ hg.aestronglyMeasurable] at h1
  exact h1

/-- The bounded operator `g ↦ M (g (A ·))` on `L⁶`, for a continuous linear map `M` and a map `A`
that carries Lebesgue measure to `c` times itself, with `c ≠ ⊤`.
`Breakdown.Freq.Internal.VelocityRotate.compOp_ae` gives its formula almost everywhere. -/
def compOp (hA : MeasurePreserving A volume (c • volume)) (hc : c ≠ ⊤) (M : Space →L[ℝ] Space) :
    L6R →L[ℝ] L6R :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_comp hA hc M (Lp.memLp g)).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp (g₁ + g₂))),
          MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp g₁)),
          MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp g₂)),
          Lp.coeFn_add ((memLp_comp hA hc M (Lp.memLp g₁)).toLp _)
            ((memLp_comp hA hc M (Lp.memLp g₂)).toLp _),
          ae_comp hA (Lp.coeFn_add g₁ g₂)] with y h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h4, h1, h2, h3, h5, map_add]
      map_smul' := fun r g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp (r • g))),
          MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp g)),
          Lp.coeFn_smul r ((memLp_comp hA hc M (Lp.memLp g)).toLp _),
          ae_comp hA (Lp.coeFn_smul r g)] with y h1 h2 h3 h4
        simp only [Pi.smul_apply, RingHom.id_apply] at h3 h4 ⊢
        rw [h3, h1, h2, h4, map_smul] }
    (‖M‖ * (c ^ (1 / (6 : ℝ≥0∞)).toReal).toReal) (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      have hne : c ^ (1 / (6 : ℝ≥0∞)).toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
      have h := eLpNorm_comp_le hA M (Lp.memLp g)
      have hR : ‖M‖₊ • (c ^ (1 / (6 : ℝ≥0∞)).toReal • eLpNorm (g : Space → Space) 6 volume) ≠ ⊤ := by
        rw [ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hne (Lp.memLp g).eLpNorm_lt_top.ne)
      calc (eLpNorm (fun y => M ((g : Space → Space) (A y))) 6 volume).toReal
          ≤ (‖M‖₊ • (c ^ (1 / (6 : ℝ≥0∞)).toReal • eLpNorm (g : Space → Space) 6 volume)).toReal :=
            ENNReal.toReal_mono hR h
        _ = ‖M‖ * (c ^ (1 / (6 : ℝ≥0∞)).toReal).toReal * ‖g‖ := by
            rw [ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
              Lp.norm_def]
            simp [mul_assoc])

theorem compOp_ae (hA : MeasurePreserving A volume (c • volume)) (hc : c ≠ ⊤) (M : Space →L[ℝ] Space)
    (g : L6R) : (compOp hA hc M g : Space → Space) =ᵐ[volume] fun y => M ((g : Space → Space) (A y)) :=
  MemLp.coeFn_toLp (memLp_comp hA hc M (Lp.memLp g))

theorem compOp_toLp (hA : MeasurePreserving A volume (c • volume)) (hc : c ≠ ⊤) (M : Space →L[ℝ] Space)
    {φ : Space → Space} (hφ : MemLp φ 6 volume) :
    compOp hA hc M (toLpOrZero 6 φ) = toLpOrZero 6 (fun y => M (φ (A y))) := by
  have hφ' := memLp_comp hA hc M hφ
  simp only [toLpOrZero, dite_eq_left hφ, dite_eq_left hφ']
  apply Lp.ext
  filter_upwards [compOp_ae hA hc M (hφ.toLp φ), MemLp.coeFn_toLp hφ',
    ae_comp hA (MemLp.coeFn_toLp hφ)] with y h1 h2 h3
  rw [h1, h2, h3]

theorem memLp_test {φ : Space → Space} (hφ : IsTestField φ) : MemLp φ 6 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

theorem test_pushForward (R : Space ≃ₗᵢ[ℝ] Space) {φ : Space → Space} (hφ : IsTestField φ) :
    IsTestField (pushForward R φ) := by
  obtain ⟨hs, hc, hd⟩ := hφ
  refine ⟨?_, ?_, fun y => ?_⟩
  · exact R.contDiff.comp (hs.comp R.symm.contDiff)
  · exact (hc.comp_homeomorph R.symm.toHomeomorph).comp_left (g := R) (map_zero R)
  · have hfd : HasFDerivAt (pushForward R φ)
        ((R.toContinuousLinearEquiv : Space →L[ℝ] Space).comp
          ((fderiv ℝ φ (R.symm y)).comp (R.symm.toContinuousLinearEquiv : Space →L[ℝ] Space))) y :=
      (R.toContinuousLinearEquiv : Space →L[ℝ] Space).hasFDerivAt.comp y
        ((hs.differentiable (by simp) _).hasFDerivAt.comp y
          (R.symm.toContinuousLinearEquiv : Space →L[ℝ] Space).hasFDerivAt)
    unfold divergenceAt
    rw [hfd.fderiv]
    have := sum_rot R (fderiv ℝ φ (R.symm y))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [this]
    exact hd _

theorem test_dilate {μ : ℝ} (hμ : 0 < μ) {φ : Space → Space} (hφ : IsTestField φ) :
    IsTestField (dilateField μ φ) := by
  obtain ⟨hs, hc, hd⟩ := hφ
  have hne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  refine ⟨?_, ?_, fun y => ?_⟩
  · exact (hs.comp (contDiff_const_smul _)).const_smul _
  · exact (hc.comp_smul hne).comp_left (g := fun v : Space => Real.sqrt μ • v) (smul_zero _)
  · have hA : HasFDerivAt (fun y : Space => Real.sqrt μ • y)
        (Real.sqrt μ • ContinuousLinearMap.id ℝ Space) y := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (Real.sqrt μ)
    have hfd : HasFDerivAt (fun y => Real.sqrt μ • φ (Real.sqrt μ • y))
        (Real.sqrt μ • (fderiv ℝ φ (Real.sqrt μ • y)).comp (Real.sqrt μ • ContinuousLinearMap.id ℝ Space)) y :=
      (((hs.differentiable (by simp) _).hasFDerivAt.comp y hA).const_smul (Real.sqrt μ))
    unfold divergenceAt
    rw [show dilateField μ φ = fun y => Real.sqrt μ • φ (Real.sqrt μ • y) from rfl, hfd.fderiv]
    have h0 := hd (Real.sqrt μ • y)
    unfold divergenceAt at h0
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h0]
    ring

/-- If `TestDense` and `TestSpanSpec` hold, an identity `velocity (T x) = P (velocity x)` extends
from symbols of test fields to all of `X`. Here `T` is a continuous map of `X`, `P` a bounded
operator of `L⁶`, and the hypothesis is `velocity (T (embedX φ)) = P (velocity (embedX φ))` for
every test field `φ`. -/
theorem eq_of_test (h2 : TestDense) (h3 : TestSpanSpec) {T : X → X} (hT : Continuous T)
    (P : L6R →L[ℝ] L6R)
    (h : ∀ φ, IsTestField φ → velocity (T (embedX φ)) = P (velocity (embedX φ))) (x : X) :
    velocity (T x) = P (velocity x) := by
  have hext := Continuous.ext_on h2 (f := fun x => velocity (T x)) (g := fun x => P (velocity x))
    (velocity.continuous.comp hT) (P.continuous.comp velocity.continuous)
    (fun x hx => by obtain ⟨φ, hφ, rfl⟩ := h3 x hx; exact h φ hφ)
  exact congrFun hext x

end Internal.VelocityRotate

open Internal.VelocityRotate in
/-- If `VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedRot` and `EmbedDilate` hold, then
`VelocityRotate` and `VelocityDilate` hold. That is, for every linear isometry `R`, every `μ > 0`
and every `x` in `X`, almost everywhere `velocity (rotX R x) = pushForward R (velocity x)` and
`velocity (dilX μ x) y = √μ • velocity x (√μ • y)`. The further hypotheses `RotationAlgebra`,
`DilationAlgebra` and `EmbedLinear` of the statement are not used. -/
theorem velocityRotateDilate (h1 : VelocityExists) (h2 : TestDense) (h3 : TestSpanSpec) (h4 : EmbedRot)
    (h5 : EmbedDilate) (_h6 : RotationAlgebra) (_h7 : DilationAlgebra) (_h8 : EmbedLinear) :
    VelocityRotate ∧ VelocityDilate := by
  refine ⟨fun R x => ?_, fun μ hμ x => ?_⟩
  · have hR : MeasurePreserving R.symm volume ((1 : ℝ≥0∞) • volume) := by
      rw [one_smul]
      exact R.symm.measurePreserving
    have key := eq_of_test h2 h3 (rotX R).continuous
      (compOp hR ENNReal.one_ne_top (R.toContinuousLinearEquiv : Space →L[ℝ] Space))
      (fun φ hφ => by
        rw [h4 R φ (isDecayField_of_isTestField hφ), velocity_spec h1 _ (test_pushForward R hφ),
          velocity_spec h1 _ hφ, compOp_toLp hR _ _ (memLp_test hφ)]
        rfl) x
    rw [key]
    exact compOp_ae hR _ _ (velocity x)
  · have hne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
    have hD : MeasurePreserving (fun y : Space => Real.sqrt μ • y) volume
        (ENNReal.ofReal |(Real.sqrt μ ^ Module.finrank ℝ Space)⁻¹| • volume) :=
      ⟨(continuous_const_smul _).measurable, Measure.map_addHaar_smul volume hne⟩
    have key := eq_of_test h2 h3 (dilX μ).continuous
      (compOp hD ENNReal.ofReal_ne_top (Real.sqrt μ • ContinuousLinearMap.id ℝ Space))
      (fun φ hφ => by
        rw [h5 μ φ hμ (isDecayField_of_isTestField hφ), velocity_spec h1 _ (test_dilate hμ hφ),
          velocity_spec h1 _ hφ, compOp_toLp hD _ _ (memLp_test hφ)]
        rfl) x
    rw [key]
    exact compOp_ae hD _ _ (velocity x)

end Breakdown.Freq
