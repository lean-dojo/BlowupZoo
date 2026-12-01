/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksMode
public import Mathlib

/-!
# Cylinder coordinates on `ℝ³`: the change of variables and its Jacobian

Many integrals over `ℝ³` are computed in cylinder coordinates `(r, θ, z)`, and here we set up the
maps and the Jacobian `r` once. The main result is `Breakdown.CellCert.Spectral.cylIntegral`: for
every integrable `f : ℝ³ → ℝ`, `∫ f = ∫_{r > 0, z ∈ ℝ} r ∫_{-π}^{π} f(r cos θ, r sin θ, z) dθ d(r,
z)`. `NavierStokes.Unforced.FracCell.CylChange` uses the maps for the version with complex values,
and `NavierStokes.Unforced.FracCell.LowEntry` and `NavierStokes.Unforced.FracCell.CircleWeak` use
them too.

## Motivation

The fields of a cell system are studied through their angular modes about the axis, so many
integrals over `ℝ³` are computed in cylinder coordinates `(r, θ, z)`. Which maps, and which
Jacobian, justify this? This module sets them up once and proves the formula for real
integrable functions. It serves the analogue with fractional dissipation, in the cell
calculus and in the spectral bound of the rows; the cell layer of the unforced equations also
reaches it (question `unforced`).

## The idea

Write `ℝ³` as `(ℝ × ℝ) × ℝ` by a measure preserving equivalence. Apply polar coordinates in
the first factor and the identity in the second. The inverse map
`((r, θ), z) ↦ ((r cos θ, r sin θ), z)` has a derivative with determinant `r`, and its image
is all of the space up to a null set. The change of variables formula gives
`∫ g = ∫ r · g((r cos θ, r sin θ), z)` over `r > 0`, `-π < θ < π`, `z ∈ ℝ`. An exchange of the
last two coordinates and the theorem of Fubini put the integral over the angle inside.

## Main results

* **general lemma** `Breakdown.CellCert.Spectral.cylIntegral`: the proposition `CylStatement`: for
  every integrable `f : ℝ³ → ℝ`,
  `∫ f = ∫_{r > 0, z ∈ ℝ} r ∫_{-π}^{π} f(r cos θ, r sin θ, z) dθ d(r, z)`.
* **definition** `Breakdown.CellCert.Spectral.Internal.CylIntegral.toSpace`: the measurable
  equivalence from `(ℝ × ℝ) × ℝ` to `ℝ³`. By
  `Breakdown.CellCert.Spectral.Internal.CylIntegral.toSpace_mp` it preserves the Lebesgue
  measure, and by `Breakdown.CellCert.Spectral.Internal.CylIntegral.toSpace_apply` it sends
  `((r cos θ, r sin θ), z)` to `cylPoint r θ z`.
* **definition** `Breakdown.CellCert.Spectral.Internal.CylIntegral.cylMap`,
  `Breakdown.CellCert.Spectral.Internal.CylIntegral.cylDeriv`: polar coordinates times the
  identity, as a partial homeomorphism, and the derivative of the inverse map
  (`Breakdown.CellCert.Spectral.Internal.CylIntegral.hasDeriv`), with determinant `r`
  (`Breakdown.CellCert.Spectral.Internal.CylIntegral.det_cylDeriv`).
* **general lemma** `Breakdown.CellCert.Spectral.Internal.CylIntegral.change`,
  `Breakdown.CellCert.Spectral.Internal.CylIntegral.change_integrable`: the change of
  variables for a real function `g` on `(ℝ × ℝ) × ℝ`, and the integrability of the right side
  when `g` is integrable.
* **definition** `Breakdown.CellCert.Spectral.Internal.CylIntegral.swapEquiv`: the exchange
  `((r, z), θ) ↦ ((r, θ), z)`. It preserves the measure
  (`Breakdown.CellCert.Spectral.Internal.CylIntegral.swapEquiv_mp`), and the preimage of the
  target of the polar map is `{r > 0} × ℝ × (-π, π)`
  (`Breakdown.CellCert.Spectral.Internal.CylIntegral.swapEquiv_preimage`).

The module has 4 further lemmas: the target of the polar map, its image up to a null set, the
absolute value of the determinant on the target, and the formula of the exchange.

* **general lemma** `Breakdown.CellCert.Spectral.Internal.CylIntegral.symm_apply`,
  `Breakdown.CellCert.Spectral.Internal.CylIntegral.symm_qmp`,
  `Breakdown.CellCert.Spectral.Internal.CylIntegral.symm_meas`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The proposition `Breakdown.CellCert.Spectral.CylStatement` is defined in
`NavierStokes.Unforced.FracCell.SpectralBlocksMode`. Polar coordinates and the change of
variables formula come from Mathlib. Eighteen modules import this one, among them
`NavierStokes.Unforced.FracCell.CylChange`, `NavierStokes.Unforced.FracCell.LowEntry`,
`NavierStokes.Unforced.FracCell.CellDensityModesSolid`,
`NavierStokes.Unforced.CertCell.InstancePairingFormula`,
`NavierStokes.Unforced.CertCell.TailAngularPlane` and
`NavierStokes.Unforced.CellReduction.PotFluxSpherical`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Real Set

noncomputable section

namespace Breakdown.CellCert.Spectral

namespace Internal.CylIntegral

scoped instance : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The measurable equivalence from `(ℝ × ℝ) × ℝ` to `ℝ³`. By
`Breakdown.CellCert.Spectral.Internal.CylIntegral.toSpace_mp` it preserves the Lebesgue measure, and
by `Breakdown.CellCert.Spectral.Internal.CylIntegral.toSpace_apply` it sends
`((r cos θ, r sin θ), z)` to `cylPoint r θ z`. -/
def toSpace : (ℝ × ℝ) × ℝ ≃ᵐ Space :=
  ((MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem toSpace_mp : MeasurePreserving toSpace volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
      (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm).comp
        Measure.measurePreserving_swap))

theorem toSpace_apply (r θ z : ℝ) :
    toSpace ((r * Real.cos θ, r * Real.sin θ), z) = cylPoint r θ z := by
  ext i
  fin_cases i <;> simp [cylPoint] <;> rfl

def cylMap : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) :=
  polarCoord.prod (OpenPartialHomeomorph.refl ℝ)

def cylDeriv (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
  (fderivPolarCoordSymm x.1).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem hasDeriv (x : (ℝ × ℝ) × ℝ) : HasFDerivAt cylMap.symm (cylDeriv x) x :=
  (hasFDerivAt_polarCoord_symm x.1).prodMap x (hasFDerivAt_id x.2)

theorem det_cylDeriv (x : (ℝ × ℝ) × ℝ) : (cylDeriv x).det = x.1.1 := by
  have : (cylDeriv x).toLinearMap =
      LinearMap.prodMap (fderivPolarCoordSymm x.1).toLinearMap LinearMap.id := rfl
  rw [ContinuousLinearMap.det, this, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    ← ContinuousLinearMap.det, det_fderivPolarCoordSymm]

theorem cylMap_target : cylMap.target = polarCoord.target ×ˢ (univ : Set ℝ) := rfl

theorem image_ae : cylMap.symm '' cylMap.target =ᵐ[volume] (univ : Set ((ℝ × ℝ) × ℝ)) := by
  rw [← Set.univ_prod_univ, cylMap.symm_image_target_eq_source]
  exact Measure.set_prod_ae_eq polarCoord_source_ae_eq_univ .rfl

theorem abs_det_eq {x : (ℝ × ℝ) × ℝ} (hx : x ∈ cylMap.target) : |(cylDeriv x).det| = x.1.1 := by
  rw [det_cylDeriv]
  exact abs_of_pos hx.1.1

theorem change (g : (ℝ × ℝ) × ℝ → ℝ) :
    ∫ w, g w = ∫ x in cylMap.target, x.1.1 * g (cylMap.symm x) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set image_ae,
    integral_image_eq_integral_abs_det_fderiv_smul volume cylMap.open_target.measurableSet
      (fun x _ => (hasDeriv x).hasFDerivWithinAt) cylMap.symm.injOn g]
  refine setIntegral_congr_fun cylMap.open_target.measurableSet fun x hx => ?_
  simp only [smul_eq_mul, abs_det_eq hx]

theorem change_integrable {g : (ℝ × ℝ) × ℝ → ℝ} (hg : Integrable g) :
    IntegrableOn (fun x => x.1.1 * g (cylMap.symm x)) cylMap.target := by
  have h1 : IntegrableOn g (cylMap.symm '' cylMap.target) :=
    (integrableOn_univ.mpr hg).congr_set_ae image_ae
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume cylMap.open_target.measurableSet
      (fun x _ => (hasDeriv x).hasFDerivWithinAt) cylMap.symm.injOn g] at h1
  refine h1.congr_fun (fun x hx => ?_) cylMap.open_target.measurableSet
  simp only [smul_eq_mul, abs_det_eq hx]

/-- The exchange `((r, z), θ) ↦ ((r, θ), z)`. It preserves the measure
(`Breakdown.CellCert.Spectral.Internal.CylIntegral.swapEquiv_mp`), and the preimage of the target of
the polar map is `{r > 0} × ℝ × (-π, π)`
(`Breakdown.CellCert.Spectral.Internal.CylIntegral.swapEquiv_preimage`). -/
def swapEquiv : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)).trans
    MeasurableEquiv.prodAssoc.symm

theorem swapEquiv_mp : MeasurePreserving swapEquiv volume volume :=
  (measurePreserving_prodAssoc volume volume volume).symm.comp
    (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc volume volume volume))

theorem swapEquiv_apply (r z θ : ℝ) : swapEquiv ((r, z), θ) = ((r, θ), z) := rfl

theorem swapEquiv_preimage :
    swapEquiv ⁻¹' cylMap.target = (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioo (-π) π := by
  ext ⟨⟨r, z⟩, θ⟩
  simp [swapEquiv_apply, cylMap_target, polarCoord_target]

end Internal.CylIntegral

open Internal.CylIntegral in
/-- Integrals over `ℝ³` can be computed in cylinder coordinates, with the Jacobian `r`. For every
integrable `f : ℝ³ → ℝ`, `∫ f = ∫_{r > 0, z ∈ ℝ} r ∫_{-π}^{π} f (cylPoint r θ z) dθ d(r, z)`. The
proof identifies `ℝ³` with `(ℝ × ℝ) × ℝ`, changes variables with the polar map `cylMap`, whose
inverse has the Jacobian `r`, exchanges the last two coordinates by `swapEquiv`, and puts the
integral over the angle inside by the theorem of Fubini. -/
theorem cylIntegral : CylStatement := by
  intro f hf
  set g : (ℝ × ℝ) × ℝ → ℝ := fun w => f (toSpace w) with hg_def
  have hg : Integrable g := (toSpace_mp.integrable_comp_emb toSpace.measurableEmbedding).mpr hf
  have hH := change_integrable hg
  set H : (ℝ × ℝ) × ℝ → ℝ := fun x => x.1.1 * g (cylMap.symm x) with hH_def
  have hHσ : IntegrableOn (H ∘ swapEquiv) ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioo (-π) π) := by
    rw [← swapEquiv_preimage]
    exact (swapEquiv_mp.integrableOn_comp_preimage swapEquiv.measurableEmbedding).mpr hH
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  calc ∫ y, f y = ∫ w, g w := (toSpace_mp.integral_comp' f).symm
    _ = ∫ x in cylMap.target, H x := change g
    _ = ∫ x in swapEquiv ⁻¹' cylMap.target, H (swapEquiv x) :=
        (swapEquiv_mp.setIntegral_preimage_emb swapEquiv.measurableEmbedding H _).symm
    _ = ∫ x in (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ×ˢ Ioo (-π) π, (H ∘ swapEquiv) x := by
        rw [swapEquiv_preimage]; rfl
    _ = ∫ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫ θ in Ioo (-π) π, (H ∘ swapEquiv) (q, θ) :=
        setIntegral_prod _ hHσ
    _ = ∫ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          q.1 * ∫ θ in (-Real.pi)..Real.pi, f (cylPoint q.1 θ q.2) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ => ?_
        rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        obtain ⟨r, z⟩ := q
        simp only [Function.comp_apply, swapEquiv_apply, hH_def, hg_def]
        rw [← toSpace_apply]
        rfl

end Breakdown.CellCert.Spectral

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.Spectral.Internal.CylIntegral

section

open MeasureTheory Set

/-- For all real `r`, `θ`, `z`, the inverse of the cylindrical coordinate chart satisfies
`cylMap.symm ((r, θ), z) = ((r * Real.cos θ, r * Real.sin θ), z)`. -/
theorem symm_apply (r θ z : ℝ) :
    cylMap.symm ((r, θ), z) = ((r * Real.cos θ, r * Real.sin θ), z) := by
  simp [cylMap]

/-- The inverse `cylMap.symm` of the cylindrical coordinate chart on `(ℝ × ℝ) × ℝ`, which sends
`((r, θ), z)` to `((r * Real.cos θ, r * Real.sin θ), z)`, is measurable. It is continuous. -/
theorem symm_meas : Measurable (cylMap.symm : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) := by
  have h : (cylMap.symm : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) = fun x => (polarCoord.symm x.1, x.2) := rfl
  rw [h]
  exact ((continuous_polarCoord_symm.comp continuous_fst).prodMk continuous_snd).measurable

end

open MeasureTheory Set in
/-- The map `cylMap.symm` is quasi measure preserving from Lebesgue measure restricted to
`cylMap.target` to Lebesgue measure on `(ℝ × ℝ) × ℝ`: the preimage of a null set is null for
the restricted measure. By the change of variables formula, whose Jacobian `r` is positive on
the target. -/
theorem symm_qmp :
    QuasiMeasurePreserving (cylMap.symm : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
      (volume.restrict cylMap.target) volume := by
  refine ⟨symm_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply symm_meas hN]
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    cylMap.open_target.measurableSet (fun x _ => (hasDeriv x).hasFDerivWithinAt) cylMap.symm.injOn
    (N.indicator 1)
  rw [lintegral_indicator_one hN] at key
  have hL : volume.restrict (cylMap.symm '' cylMap.target) N = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans h0.le)
  rw [hL] at key
  simp_rw [det_cylDeriv] at key
  have hAE : AEMeasurable (fun x : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal |x.1.1| * N.indicator 1 (cylMap.symm x)) (volume.restrict cylMap.target) :=
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (measurable_fst.comp measurable_fst))).mul
      ((measurable_one.indicator hN).comp symm_meas)).aemeasurable
  have hae := (lintegral_eq_zero_iff' hAE).mp key.symm
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae, ae_restrict_mem cylMap.open_target.measurableSet] with x hx hxt hxN
  have hpos : 0 < x.1.1 := hxt.1.1
  have hxN' : cylMap.symm x ∈ N := hxN
  simp only [Pi.zero_apply, Set.indicator_of_mem hxN', Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero] at hx
  linarith [abs_of_pos hpos]

end Breakdown.CellCert.Spectral.Internal.CylIntegral
