/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions

/-!
# The rotation of `X` on symbols, Sobolev norms and the velocity field

An orbit returns after a period up to an isometry `R` of space, `w(s + P) = rotX R (w s)`, so we
need to know how `rotX R` acts on norms and fields. `Breakdown.FarField.rotateSymbol_holds` proves
the proposition `RotateSymbol`: `rotX R` keeps `homSob k x` and the weighted `L¹` norms of
`velSymbol x`, and the field of `rotX R x` at `y` is `R` applied to the field of `x` at `R⁻¹y`. Here
`R` is any linear isometry of `ℝ³`. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it.

## Motivation

An orbit returns after a period up to an isometry `R` of space: `w(s + P) = rotX R (w s)`.
To turn bounds on one period into bounds for all times, and to obtain the periodicity of the
field, one needs how `rotX R` acts on the Sobolev norms, on the weighted norms of the
velocity symbol and on the field. This is the proposition `RotateSymbol`. It serves the
regularity of an orbit in the proof that a weak profile gives a profile, on the way from a
cell system to the statement on the torus (question `unforced`).

## The idea

The symbol of `rotX R x` is `rotC R (symX x (R⁻¹ξ))` almost everywhere, where `rotC R` is the
complex linear extension of `R` to `ℂ³`. This map is an isometry, commutes with the complex
conjugation of vectors, and commutes with the projection orthogonal to the frequency:
`divFreeC (Rη) (rotC R w) = rotC R (divFreeC η w)`. So the velocity symbol transforms in the
same way. The weights `|ξ|^{2k}` and `(1 + |ξ|)^k` and the Lebesgue measure are invariant
under `R`, which gives the equality of the norms. The inverse Fourier transform commutes with
`R`, which gives `physField (velSymbol (rotX R x)) y = R (physField (velSymbol x) (R⁻¹y))`.

## Main results

* **all** `Breakdown.FarField.rotateSymbol_holds`: the proposition `RotateSymbol`. For every
  linear isometry `R` of `ℝ³` and every `x` in `X`: `homSob k (rotX R x) = homSob k x`; the
  norm of `velSymbol (rotX R x)` in each weighted `L¹` space equals that of `velSymbol x`; and
  the field of `rotX R x` at `y` is `R` applied to the field of `x` at `R⁻¹y`.
* **all** `Breakdown.FarField.Internal.RotateSymbol.homSob_rotX`,
  `Breakdown.FarField.Internal.RotateSymbol.weightNorm_rotX`,
  `Breakdown.FarField.Internal.RotateSymbol.physField_rotX`: the three clauses.
* **all** `Breakdown.FarField.Internal.RotateSymbol.symX_rotX_ae`,
  `Breakdown.FarField.Internal.RotateSymbol.velSymbol_rotX_ae`: the symbol and the velocity
  symbol of `rotX R x`, almost everywhere.
* **general lemma** `Breakdown.FarField.Internal.RotateSymbol.lerayC_rotC`: `rotC R`
  commutes with the projection orthogonal to the frequency.
* **general lemma** `Breakdown.FarField.Internal.RotateSymbol.weight_transfer`: if `f` is in a
  weighted `L¹` space and `f'(ξ) = rotC R (f (R⁻¹ξ))` almost everywhere, then `f'` is in the
  same space with the same norm.

There are further declarations on `rotC R` and the weighted measure.

## Relations

`Breakdown.FarField.RotateSymbol` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`; `Breakdown.Freq.rotX` and
`Breakdown.Freq.rotC` in `NavierStokes.Unforced.FreqTr.Basic`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.OrbitDerivBoundOfSymbolCurve`, `Breakdown.FarField.OrbitTailOfSymbolCurve`
and `Breakdown.FarField.smoothFieldOfOrbit_of_regularity`. That `rotC R` keeps the norm of
`ℂ³` is `Breakdown.Freq.Internal.Rotation.norm_rotC` of
`NavierStokes.Unforced.FreqTr.Rotation`.

## What stays open

Nothing: the three clauses are proved for every linear isometry, including those that
reverse the orientation.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology FourierTransform

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.RotateSymbol

theorem rotC_comp (R S : Space ≃ₗᵢ[ℝ] Space) (z : Coef) :
    rotC R (rotC S z) = rotC (S.trans R) z := by
  ext i
  simp only [Freq.Internal.Rotation.rotC_apply, LinearIsometryEquiv.trans_apply]
  simp_rw [apply_eq_sum R (S (unitVector _)) i, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rotC_symm_rotC (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : rotC R.symm (rotC R z) = z := by
  rw [rotC_comp, LinearIsometryEquiv.self_trans_symm, Freq.rotC_refl]

theorem complexifyVec_map (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    complexifyVec (R v) = rotC R (complexifyVec v) := by
  ext i
  show ((R v i : ℝ) : ℂ) = ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) * ((v j : ℝ) : ℂ)
  rw [apply_eq_sum R v i]
  push_cast
  rfl

theorem enorm_rotC (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : ‖rotC R z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Breakdown.Freq.Internal.Rotation.norm_rotC]

def rotCIsom (R : Space ≃ₗᵢ[ℝ] Space) : Coef →ₗᵢ[ℝ] Coef where
  toLinearMap := (rotC R : Coef →ₗ[ℝ] Coef)
  norm_map' := Breakdown.Freq.Internal.Rotation.norm_rotC R

theorem rotCIsom_apply (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : rotCIsom R z = rotC R z := rfl

theorem dot_rotC (R : Space ≃ₗᵢ[ℝ] Space) (η : Space) (w : Coef) :
    ∑ i : Fin 3, ((R η i : ℝ) : ℂ) * rotC R w i = ∑ j : Fin 3, ((η j : ℝ) : ℂ) * w j := by
  simp only [Freq.Internal.Rotation.rotC_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Breakdown.Freq.Internal.BilinRotate.inner_unit_sum R η j]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `rotC R` commutes with the projection orthogonal to the frequency:
`divFreeC (R η) (rotC R w) = rotC R (divFreeC η w)`. -/
theorem lerayC_rotC (R : Space ≃ₗᵢ[ℝ] Space) (η : Space) (w : Coef) :
    divFreeC (R η) (rotC R w) = rotC R (divFreeC η w) := by
  unfold divFreeC
  rw [map_sub, Breakdown.Freq.Internal.Rotation.rotC_smul, dot_rotC, LinearIsometryEquiv.norm_map, freqVec, freqVec,
    complexifyVec_map]

theorem symX_rotX_ae (R : Space ≃ₗᵢ[ℝ] Space) (x : X) :
    symX (rotX R x) =ᵐ[volume] fun ξ => rotC R (symX x (R.symm ξ)) := by
  unfold symX
  rw [(rotation_holds R).1 x]
  exact Breakdown.Freq.fieldOpRealized R.symm.toContinuousLinearEquiv (fun _ => rotC R) ‖rotC R‖
    aestronglyMeasurable_const (fun _ => le_rfl) (x : L2C)

theorem velSymbol_rotX_ae (R : Space ≃ₗᵢ[ℝ] Space) (x : X) :
    velSymbol (rotX R x) =ᵐ[volume] fun ξ => rotC R (velSymbol x (R.symm ξ)) := by
  have h1 := symX_rotX_ae R x
  have h2 : (fun ξ => symX (rotX R x) (-ξ)) =ᵐ[volume]
      fun ξ => rotC R (symX x (R.symm (-ξ))) :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h1, h2] with ξ ha hb
  unfold velSymbol
  rw [ha, hb, map_neg, Breakdown.Freq.Internal.Rotation.conjVec_rotC, ← map_add, ← map_smul]
  have hξ : ξ = R (R.symm ξ) := (R.apply_symm_apply ξ).symm
  conv_lhs => rw [hξ]
  rw [lerayC_rotC, ← map_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply]

theorem measurePreserving_weight (R : Space ≃ₗᵢ[ℝ] Space) (k : ℕ) :
    MeasurePreserving R.symm (weightL1Measure k) (weightL1Measure k) := by
  refine ⟨R.symm.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply R.symm.continuous.measurable hs]
  simp only [weightL1Measure]
  have h := R.symm.measurePreserving.setLIntegral_comp_preimage_emb
    R.symm.toHomeomorph.measurableEmbedding (fun a => ENNReal.ofReal ((1 + ‖a‖) ^ k)) s
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [withDensity_apply _ (R.symm.continuous.measurable hs), withDensity_apply _ hs, h]

/-- If `f` is in a weighted `L¹` space and `f'(ξ) = rotC R (f (R⁻¹ξ))` almost everywhere, then `f'`
is in the same space with the same norm. -/
theorem weight_transfer (R : Space ≃ₗᵢ[ℝ] Space) (k : ℕ) {f f' : Space → Coef}
    (hf : MemLp f 1 (weightL1Measure k))
    (hae : f' =ᵐ[volume] fun ξ => rotC R (f (R.symm ξ))) :
    MemLp f' 1 (weightL1Measure k) ∧
      eLpNorm f' 1 (weightL1Measure k) = eLpNorm f 1 (weightL1Measure k) := by
  have hae' : f' =ᵐ[weightL1Measure k] fun ξ => rotC R (f (R.symm ξ)) :=
    (withDensity_absolutelyContinuous _ _).ae_le hae
  have hc : MemLp (f ∘ R.symm) 1 (weightL1Measure k) :=
    hf.comp_measurePreserving (measurePreserving_weight R k)
  have hr : MemLp (fun ξ => rotC R (f (R.symm ξ))) 1 (weightL1Measure k) :=
    (rotC R).comp_memLp' hc
  refine ⟨hr.ae_eq hae'.symm, ?_⟩
  have hn : eLpNorm (fun ξ => rotC R (f (R.symm ξ))) 1 (weightL1Measure k) =
      eLpNorm (f ∘ R.symm) 1 (weightL1Measure k) :=
    eLpNorm_congr_norm_ae hr.aestronglyMeasurable hc.aestronglyMeasurable
      (ae_of_all _ fun ξ => Breakdown.Freq.Internal.Rotation.norm_rotC R _)
  rw [eLpNorm_congr_ae hae', hn]
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_weight R k)

theorem velSymbol_rotX_ae_inv (R : Space ≃ₗᵢ[ℝ] Space) (x : X) :
    velSymbol x =ᵐ[volume] fun ξ => rotC R.symm (velSymbol (rotX R x) (R.symm.symm ξ)) := by
  have h := R.measurePreserving.quasiMeasurePreserving.ae_eq_comp (velSymbol_rotX_ae R x)
  filter_upwards [h] with ξ hξ
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_symm] at hξ ⊢
  rw [hξ, LinearIsometryEquiv.symm_apply_apply, rotC_symm_rotC]

theorem homSob_rotX (R : Space ≃ₗᵢ[ℝ] Space) (x : X) (k : ℕ) :
    homSob k (rotX R x) = homSob k x := by
  unfold homSob homNormSq
  rw [lintegral_congr_ae ((symX_rotX_ae R x).mono fun ξ hξ => by rw [hξ])]
  have h := R.symm.measurePreserving.lintegral_comp_emb R.symm.toHomeomorph.measurableEmbedding
    (fun η => ENNReal.ofReal (‖η‖ ^ (2 * k)) * ‖symX x η‖ₑ ^ 2)
  rw [← h]
  refine lintegral_congr fun ξ => ?_
  simp only [enorm_rotC, LinearIsometryEquiv.norm_map]

theorem weightNorm_rotX (R : Space ≃ₗᵢ[ℝ] Space) (x : X) (k : ℕ) :
    ‖toWeightL1 k (velSymbol (rotX R x))‖ = ‖toWeightL1 k (velSymbol x)‖ := by
  unfold toWeightL1
  by_cases hf : MemLp (velSymbol x) 1 (weightL1Measure k)
  · obtain ⟨hf', he⟩ := weight_transfer R k hf (velSymbol_rotX_ae R x)
    rw [dite_eq_left hf', dite_eq_left hf, Lp.norm_toLp, Lp.norm_toLp, he]
  · have hf' : ¬ MemLp (velSymbol (rotX R x)) 1 (weightL1Measure k) := fun h =>
      hf (weight_transfer R.symm k h (velSymbol_rotX_ae_inv R x)).1
    rw [dite_eq_right hf', dite_eq_right hf]

theorem physField_rotX (R : Space ≃ₗᵢ[ℝ] Space) (x : X) (y : Space) :
    physField (velSymbol (rotX R x)) y = R (physField (velSymbol x) (R.symm y)) := by
  unfold physField
  have h1 : 𝓕⁻ (velSymbol (rotX R x)) y =
      𝓕⁻ (fun ξ => rotC R (velSymbol x (R.symm ξ))) y := by
    simp only [Real.fourierInv_eq]
    exact integral_congr_ae ((velSymbol_rotX_ae R x).mono fun v hv => by simp only [hv])
  have h2 : 𝓕⁻ (fun ξ => rotC R (velSymbol x (R.symm ξ))) y =
      rotC R (𝓕⁻ (velSymbol x ∘ R.symm) y) := by
    simp only [Real.fourierInv_eq, Function.comp_apply]
    rw [← rotCIsom_apply, ← LinearIsometry.integral_comp_comm]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [rotCIsom_apply, Circle.smul_def, Breakdown.Freq.Internal.Rotation.rotC_smul]
  rw [h1, h2, Real.fourierInv_comp_linearIsometry, Breakdown.Freq.Internal.BilinRotate.realVec_rotC]

end Internal.RotateSymbol

open Internal.RotateSymbol in
/-- The rotation `rotX R` keeps the Sobolev norms and the weighted norms of the velocity symbol, and
rotates the field. For every linear isometry `R` of `ℝ³` and every `x` in `X`:
`homSob k (rotX R x) = homSob k x`, `‖toWeightL1 k (velSymbol (rotX R x))‖ = ‖toWeightL1 k
(velSymbol x)‖`, and `physField (velSymbol (rotX R x)) y = R (physField (velSymbol x) (R.symm y))`.
The proof puts together the three clauses, `homSob_rotX`, `weightNorm_rotX` and `physField_rotX`. -/
theorem rotateSymbol_holds : RotateSymbol := fun R x =>
  ⟨fun k => homSob_rotX R x k, fun k => weightNorm_rotX R x k, fun y => physField_rotX R x y⟩

end Breakdown.FarField
