/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.TailFlipDecay
public import NavierStokes.Unforced.FracCell.RelTrace
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.ProductBound
public import NavierStokes.Unforced.Cert.ExtendedCoercivePassageStretch
public import NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Integrals over space-time as integrals over the half plane, and the stretch form

For an integrand invariant under the flip `y ↦ (y₀, -y₁, -y₂)`, an integral over a period and all of
space becomes one over the half plane `r > 0`, `z > 0`, the time and the angle.
`Breakdown.CertCell.Bridge.Internal.StretchMeanParts.lintegral_spacetime` gives the formula: `∫ h`
over `[0, 1] × ℝ³` is twice the integral of `r · h(τ, axialRot φ (planePoint p))`, for a measurable
`h ≥ 0`. `NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks` uses this change of variables, and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` uses
`Breakdown.CertCell.Bridge.Internal.StretchMeanParts.stretch_integrable`, the integrability of the
stretch form over a period.

## Motivation

The cell layer writes an integral over one period and all of space as an integral over the
half plane `r > 0`, `z > 0` of the meridian coordinates, the time and the angle about the axis.
This module proves that change of variables for functions that are invariant under the flip.
It also proves two facts about the stretch form of a model that the change of variables needs:
the form is integrable over a period, and it is invariant under the flip almost everywhere. It
serves the bridge from space-time integrals to forms on the half plane in the cell layer
(question `unforced`).

## The idea

A point of space is `axialRot φ (planePoint (r, z))`, and the volume element is `r dr dz dφ`.
The flip `y ↦ (y₀, -y₁, -y₂)` preserves the measure and maps the lower half space onto the
upper one; the plane `y₂ = 0` is a null set. So for a measurable `h ≥ 0` with
`h(σ, flip y) = h(σ, y)` for almost every `σ` and `y`, the integral of `h` over `[0, 1] × ℝ³`
is twice the integral of `r · h(τ, axialRot φ (planePoint p))` over `p` in the half plane,
`τ ∈ (0, 1]` and `φ ∈ (0, 2π]`. Applied to an indicator function, this shows that the map
`(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` pulls null sets back to null sets, so that
statements that hold almost everywhere in space-time can be used on the half plane. For a
model with `|W| ≤ D/(1 + |y|)`, `|∇W| ≤ D/(1 + |y|)²` and `|HW| ≤ D/(1 + |y|)³`, the stretch
form is at most `729 |D| (6 |G|² + |v|²/(1 + |y|)⁶)` in absolute value, with the Frobenius
norm of `G`. For a perturbation the first term is integrable over a period. The second is
integrable by Hölder's inequality, because `∫₀¹ ‖v(σ)‖₆² dσ` is finite and `(1 + |y|)⁻⁹` is
integrable. The flip invariance almost everywhere follows from the pointwise identity
`StretchFlipHolds`: a perturbation that is invariant under the flip has a flip-invariant weak
gradient, by the uniqueness of the weak gradient.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.lintegral_spacetime`: for a
  linear isometry `R` of space that equals the flip and a measurable `h : ℝ × Space → [0, ∞]`
  with `h (σ, flip y) = h (σ, y)` for almost every `σ ∈ [0, 1]` and almost every `y`, the
  integral of `h` over `[0, 1] × ℝ³` equals twice the integral of
  `r · h (τ, axialRot φ (planePoint p))` over `p` in the half plane, `τ ∈ (0, 1]` and
  `φ ∈ (0, 2π]`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.qmp_orbit`: for such an
  `R`, the map `(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` from the half plane times
  `(0, 1] × (0, 2π]` to `[0, 1] × ℝ³` is quasi measure preserving: the preimage of a null set is a
  null set.
* **general lemma** `Breakdown.CertCell.measurableSet_halfPlane` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`), `Breakdown.plane_null` (in
  `NavierStokes.Unforced.Space.Measure`),
  `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.measurable_orbit`: the half plane is a
  measurable set; the plane `y₂ = 0` is a null set of space; the map of `qmp_orbit` is measurable.
* **all** `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.stretch_integrable`: for every
  model with `CoerciveWeak.IsWeakSecondDerivState W HW D` and every perturbation
  `(v, G, H, g)`, the function `(σ, y) ↦ stretchFormWith W HW v G σ y` is integrable on
  `[0, 1] × ℝ³`.
* **all** `Breakdown.CertCell.Bridge.Internal.StretchMeanParts.stretch_flip_ae`: assume
  `StretchFlipHolds`, a flip-invariant model with `CoerciveWeak.IsWeakSecondDerivState`, and a
  perturbation whose set of symmetries contains the flip with time shift zero. Then for almost
  every `σ` and almost every `y`,
  `stretchFormWith W HW v G σ (flip y) = stretchFormWith W HW v G σ y`.

Ten further lemmas are steps of these: `flip_flip`, `flip_two`, `cylF_two`, `cylF_eq_rot`,
`lintegral_fold` (the change of variables at one time), `ae_orbit_pos`, `abs_stretch_le` and
`enorm_stretch_le` (the pointwise bound), `sixth_weight_finite` and `continuous_matSq`.

* **general lemma** `Breakdown.CertCell.CellCalculus.vorticity_span`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the cylinder integral `lintegral_cyl` of
`NavierStokes.Unforced.FracCell.RelTrace`, the bound
`Breakdown.CertCell.TailBand.velocitySixthSquareIntegral` and rotation identities of
`NavierStokes.Unforced.CertCell.TailFlipDecay`, the bound
`Breakdown.Coercive.Internal.PassageCommon.abs_stretchPair_le` of
`NavierStokes.Unforced.Cert.CoercivePassageCommon`, and the uniqueness of the weak gradient
from `NavierStokes.Unforced.Cert.ProductBound`. `lintegral_spacetime`, `qmp_orbit` and
`stretch_flip_ae` are used by `NavierStokes.Unforced.CertCell.ModeDensityBridgeLinks`;
`stretch_integrable` and `qmp_orbit` by `NavierStokes.Unforced.CertCell.AssemblyExteriorStretch`;
`stretch_integrable`, `lintegral_angle_shift` and `measurableSet_halfPlane` by
`NavierStokes.Unforced.CertCell.FormNegativeFinite`; `measurable_orbit` and
`lintegral_angle_shift` by `NavierStokes.Unforced.CertCell.InstanceMomentUpperOrbit`.

The module uses the shared lemmas `PDE.Analysis.lintegral_Ioo_eq_lintegral_Ioc_of_periodic` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the lemmas are proved as stated. `stretch_flip_ae` takes the pointwise identity
`Breakdown.CertCell.Bridge.StretchFlipHolds` as a hypothesis;
`NavierStokes.Unforced.CertCell.StretchFlip` proves it. The decay of the model and the flip
symmetry of the model and of the perturbation are hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.StretchMeanParts

open CellCert.CellFormula.Internal.RelTrace (cylF region lintegral_cyl measurable_cylF)

theorem cylF_two (x : (ℝ × ℝ) × ℝ) : cylF x 2 = x.1.2 := by
  simp [cylF, CellCert.CellAnalysis.cylPoint]

theorem cylF_eq_rot (x : (ℝ × ℝ) × ℝ) : cylF x = axialRot x.2 (planePoint x.1) :=
  TailBand.Internal.FlipDecay.cylArg_eq x.1 x.2

theorem lintegral_fold (R : Space ≃ₗᵢ[ℝ] Space) (hR : ∀ y, R y = flipPoint y)
    (g : Space → ℝ≥0∞) (hg : Measurable g) (hsym : ∀ᵐ y, g (flipPoint y) = g y) :
    ∫⁻ y, g y = 2 * ∫⁻ p in CertCell.halfPlane, ∫⁻ φ in Ioc 0 (2 * Real.pi),
      ENNReal.ofReal p.1 * g (axialRot φ (planePoint p)) := by
  have hc : Continuous (fun y : Space => y 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
  set U : Set Space := {y | 0 < y 2} with hUdef
  have hU : MeasurableSet U := measurableSet_lt measurable_const hc.measurable
  have hcompl : (Uᶜ : Set Space) =ᵐ[volume] {y : Space | y 2 < 0} := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) plane_null
      simp only [hUdef, mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt] at hy ⊢
      exact le_antisymm hy.1 hy.2
    · refine measure_mono_null (fun y hy => ?_) measure_empty
      simp only [hUdef, mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt, not_le] at hy
      exact absurd hy.2 (not_lt.2 hy.1.le)
  have hpre : R ⁻¹' {y : Space | y 2 < 0} = U := by
    ext y
    simp [hR, flip_two, hUdef]
  have hLint : ∫⁻ y in {y : Space | y 2 < 0}, g y = ∫⁻ y in U, g (R y) := by
    rw [← hpre]
    exact (R.measurePreserving.setLIntegral_comp_preimage_emb R.toHomeomorph.measurableEmbedding g _).symm
  have hsplit : ∫⁻ y, g y = 2 * ∫⁻ y in U, g y := by
    rw [← lintegral_add_compl g hU, setLIntegral_congr hcompl, hLint, two_mul]
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsym] with y hy
    rw [hR, hy]
  have hm : Measurable (fun x : (ℝ × ℝ) × ℝ => ENNReal.ofReal x.1.1 * U.indicator g (cylF x)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul ((hg.indicator hU).comp measurable_cylF)
  have hreg : volume.restrict region = (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hcyl : ∫⁻ y in U, g y = ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal q.1 * U.indicator g (cylF (q, θ)) := by
    rw [← lintegral_indicator hU, ← lintegral_cyl, hreg]
    exact lintegral_prod _ hm.aemeasurable
  have hinner : ∀ q : ℝ × ℝ, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal q.1 * U.indicator g (cylF (q, θ))
      = ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q => ∫⁻ θ in Ioc 0 (2 * Real.pi),
          ENNReal.ofReal q.1 * g (axialRot θ (planePoint q))) q := by
    intro q
    by_cases hq : 0 < q.2
    · have hq' : q ∈ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := ⟨trivial, hq⟩
      rw [indicator_of_mem hq']
      have e1 : ∀ θ, U.indicator g (cylF (q, θ)) = g (axialRot θ (planePoint q)) := fun θ => by
        have hmem : cylF (q, θ) ∈ U := by
          show 0 < cylF (q, θ) 2
          rw [cylF_two]
          exact hq
        rw [indicator_of_mem hmem, cylF_eq_rot]
      simp_rw [e1]
      exact lintegral_Ioo_eq_lintegral_Ioc_of_periodic _ fun θ => by
        simp only [axialRot_add_two_pi]
    · have hq' : q ∉ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := fun h => hq h.2
      rw [indicator_of_notMem hq']
      have e0 : ∀ θ, U.indicator g (cylF (q, θ)) = 0 := fun θ => by
        refine indicator_of_notMem (fun h => hq ?_) g
        have h' : 0 < cylF (q, θ) 2 := h
        rwa [cylF_two] at h'
      simp [e0]
  rw [hsplit, hcyl]
  congr 1
  simp_rw [hinner]
  rw [setLIntegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi), Set.prod_inter_prod,
    univ_inter, inter_univ]
  rfl

theorem measurable_orbit :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.2.1, axialRot w.2.2 (planePoint w.1))) := by
  have e : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.2.1, axialRot w.2.2 (planePoint w.1)))
      = fun w => (w.2.1, cylF (w.1, w.2.2)) := by
    funext w
    rw [cylF_eq_rot]
  rw [e]
  exact measurable_snd.fst.prodMk (measurable_cylF.comp (measurable_fst.prodMk measurable_snd.snd))

/-- For a flip-invariant measurable `h ≥ 0`, the integral of `h` over `[0, 1] × ℝ³` is twice the
integral of `r · h (τ, axialRot φ (planePoint p))`. The second integral is over `p` in `halfPlane`,
`τ ∈ (0, 1]` and `φ ∈ (0, 2π]`. The hypotheses: `h (σ, flipPoint y) = h (σ, y)` for almost every
`σ ∈ [0, 1]` and almost every `y`, and a linear isometry `R` of space equals `flipPoint`. -/
theorem lintegral_spacetime (R : Space ≃ₗᵢ[ℝ] Space) (hR : ∀ y, R y = flipPoint y)
    (h : ℝ × Space → ℝ≥0∞) (hh : Measurable h)
    (hsym : ∀ᵐ σ ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ᵐ y, h (σ, flipPoint y) = h (σ, y)) :
    ∫⁻ z, h z ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)
      = 2 * ∫⁻ w, ENNReal.ofReal w.1.1 * h (w.2.1, axialRot w.2.2 (planePoint w.1))
          ∂((volume.restrict CertCell.halfPlane).prod
            ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi))))) := by
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal w.1.1 * h (w.2.1, axialRot w.2.2 (planePoint w.1)) with hFdef
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul (hh.comp measurable_orbit)
  have e1 : ∀ p : ℝ × ℝ, ∫⁻ s, F (p, s) ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc 0 (2 * Real.pi))))
      = ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ φ in Ioc 0 (2 * Real.pi), F (p, (τ, φ)) := fun p =>
    lintegral_prod _ (hFm.comp measurable_prodMk_left).aemeasurable
  have hsw : Measurable (fun x : (ℝ × ℝ) × ℝ => ∫⁻ φ in Ioc 0 (2 * Real.pi), F (x.1, (x.2, φ))) :=
    (hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  have hR1 : ∫⁻ w, F w ∂((volume.restrict CertCell.halfPlane).prod
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))))
      = ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ p in CertCell.halfPlane, ∫⁻ φ in Ioc 0 (2 * Real.pi), F (p, (τ, φ)) := by
    rw [lintegral_prod _ hFm.aemeasurable, lintegral_congr e1, lintegral_lintegral_swap hsw.aemeasurable]
  rw [lintegral_prod _ hh.aemeasurable, hR1,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsym] with σ hσ
  exact lintegral_fold R hR (fun y => h (σ, y)) (hh.comp measurable_prodMk_left) hσ

theorem ae_orbit_pos :
    ∀ᵐ w ∂((volume.restrict CertCell.halfPlane).prod
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi))))),
      0 < w.1.1 ∧ 0 < w.1.2 := by
  rw [ae_iff]
  refine measure_mono_null (t := (CertCell.halfPlane)ᶜ ×ˢ univ) (fun w hw => ⟨fun h => hw h, trivial⟩) ?_
  rw [Measure.prod_prod, Measure.restrict_apply' measurableSet_halfPlane, compl_inter_self, measure_empty,
    zero_mul]

/-- The map `(p, τ, φ) ↦ (τ, axialRot φ (planePoint p))` from `halfPlane` times `(0, 1] × (0, 2π]`
to `[0, 1] × ℝ³` is quasi measure preserving. That is, the preimage of a null set is a null set. The
hypothesis is a linear isometry `R` of space with `R y = flipPoint y` for all `y`. -/
theorem qmp_orbit (R : Space ≃ₗᵢ[ℝ] Space) (hR : ∀ y, R y = flipPoint y) :
    QuasiMeasurePreserving (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.2.1, axialRot w.2.2 (planePoint w.1)))
      ((volume.restrict CertCell.halfPlane).prod
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
  refine ⟨measurable_orbit.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply measurable_orbit hs]
  have hΦ : MeasurePreserving (Prod.map id R) ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) :=
    (MeasurePreserving.id (volume.restrict (Icc (0 : ℝ) 1))).prod R.measurePreserving
  have hi : Measurable (s.indicator (1 : ℝ × Space → ℝ≥0∞)) := measurable_one.indicator hs
  set h : ℝ × Space → ℝ≥0∞ := fun z => s.indicator 1 z + s.indicator 1 (Prod.map id R z) with hdef
  have hhm : Measurable h := hi.add (hi.comp hΦ.measurable)
  have hsym : ∀ᵐ σ ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ᵐ y, h (σ, flipPoint y) = h (σ, y) :=
    Filter.Eventually.of_forall fun σ => Filter.Eventually.of_forall fun y => by
      simp only [hdef, Prod.map, id, hR, flipPoint_flipPoint]
      rw [add_comm]
  have hzero : ∫⁻ z, h z ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume) = 0 := by
    rw [lintegral_add_left hi, lintegral_indicator_one hs, h0, zero_add,
      hΦ.lintegral_comp hi, lintegral_indicator_one hs, h0]
  rw [lintegral_spacetime R hR h hhm hsym] at hzero
  have hz := (mul_eq_zero.1 hzero).resolve_left two_ne_zero
  have hFm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal w.1.1 * h (w.2.1, axialRot w.2.2 (planePoint w.1))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul (hhm.comp measurable_orbit)
  rw [lintegral_eq_zero_iff hFm] at hz
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hz, ae_orbit_pos] with w hw hw0 hmem
  rcases mul_eq_zero.1 hw with h1 | h1
  · rw [ENNReal.ofReal_eq_zero] at h1
    linarith [hw0.1]
  · have hm' : (w.2.1, axialRot w.2.2 (planePoint w.1)) ∈ s := hmem
    simp only [hdef, indicator_of_mem hm'] at h1
    simp at h1

theorem abs_stretch_le {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {D : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW D) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) :
    |CoerciveWeak.stretchFormWith W HW v G σ y|
      ≤ 729 * |D| * (6 * matSq (G σ y) + ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 6) := by
  have e : CoerciveWeak.stretchFormWith W HW v G σ y
      = Coercive.Internal.PassageCommon.stretchPair (G σ y) (G σ y) (fderiv ℝ (W σ) y) (HW σ y)
        (v σ y) (v σ y) := rfl
  rw [e]
  have hb := Coercive.Internal.PassageCommon.abs_stretchPair_le (G σ y) (G σ y) (fderiv ℝ (W σ) y)
    (HW σ y) (v σ y) (v σ y)
  have h1 := CoerciveWeak.Internal.PassageStretch.norm_fderiv_le_abs hW σ y
  have h2 := (hW.decay σ y).2.2
  have hf := opNorm_sq_le_matSq (G σ y)
  set gg := ‖G σ y‖
  set dd := ‖fderiv ℝ (W σ) y‖
  set hh := ‖HW σ y‖
  set vv := ‖v σ y‖
  set r := 1 + ‖y‖ with hr
  have hr0 : 0 < r := by rw [hr]; linarith [norm_nonneg y]
  have g0 : 0 ≤ gg := norm_nonneg _
  have d0 : 0 ≤ dd := norm_nonneg _
  have h0 : 0 ≤ hh := norm_nonneg _
  have v0 : 0 ≤ vv := norm_nonneg _
  have hh3 : hh * r ^ 3 ≤ |D| := ((le_div_iff₀ (by positivity)).1 h2).trans (le_abs_self D)
  set q := vv / r ^ 3 with hq
  have q0 : 0 ≤ q := div_nonneg v0 (by positivity)
  have hvq : vv = q * r ^ 3 := by rw [hq]; field_simp
  have hhv : hh * vv ≤ |D| * q := by
    rw [hvq, show hh * (q * r ^ 3) = (hh * r ^ 3) * q by ring]
    exact mul_le_mul_of_nonneg_right hh3 q0
  have t1 : dd * gg * gg ≤ |D| * (gg * gg) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have t2 : hh * vv * gg ≤ |D| * q * gg := mul_le_mul_of_nonneg_right hhv g0
  have hq2 : q ^ 2 = vv ^ 2 / r ^ 6 := by rw [hq, div_pow, ← pow_mul]
  have hD0 := abs_nonneg D
  have key : 2 * q * gg ≤ gg ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (gg - q)]
  have k2 := mul_le_mul_of_nonneg_left key hD0
  refine hb.trans ?_
  have s1 : 729 * dd * gg * gg + 729 * hh * vv * gg + 729 * hh * gg * vv
      ≤ 729 * |D| * (2 * gg ^ 2 + q ^ 2) := by
    nlinarith [t1, t2, k2]
  refine s1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hq2]
  nlinarith [hf]

theorem sixth_weight_finite {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) :
    ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 6) < ⊤ := by
  set K : ℝ≥0∞ := (∫⁻ y : Space, ENNReal.ofReal ((1 + ‖y‖) ^ (-(9 : ℝ)))) ^ (1 / (3 / 2 : ℝ)) with hKdef
  have hK : K < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    refine (Integrable.lintegral_lt_top (integrable_one_add_norm ?_)).ne
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hvm := hv.measurable_velocity
  rw [Measure.volume_eq_prod] at hvm
  have hle : ∀ᵐ σ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 6)
        ≤ (∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6)) ^ (1 / (3 : ℝ)) * K := by
    filter_upwards [ae_restrict_of_ae hvm.prodMk_left] with σ hσ
    have hF : AEMeasurable (fun y => ENNReal.ofReal (‖v σ y‖ ^ 2)) volume :=
      (hσ.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hc : Continuous (fun y : Space => (1 + ‖y‖) ^ (-(6 : ℝ))) :=
      Continuous.rpow_const (continuous_const.add continuous_norm) fun y =>
        Or.inl (by linarith [norm_nonneg y])
    have hG : AEMeasurable (fun y : Space => ENNReal.ofReal ((1 + ‖y‖) ^ (-(6 : ℝ)))) volume :=
      hc.measurable.ennreal_ofReal.aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hF hG
    have e1 : ∀ y : Space, ENNReal.ofReal (‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 6)
        = ((fun y => ENNReal.ofReal (‖v σ y‖ ^ 2)) * fun y : Space => ENNReal.ofReal ((1 + ‖y‖) ^ (-(6 : ℝ)))) y := by
      intro y
      have hy : (0 : ℝ) < 1 + ‖y‖ := by linarith [norm_nonneg y]
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hy.le,
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have e2 : ∀ y : Space, ENNReal.ofReal (‖v σ y‖ ^ 2) ^ (3 : ℝ) = ENNReal.ofReal (‖v σ y‖ ^ 6) := by
      intro y
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    have e3 : ∀ y : Space, ENNReal.ofReal ((1 + ‖y‖) ^ (-(6 : ℝ))) ^ (3 / 2 : ℝ)
        = ENNReal.ofReal ((1 + ‖y‖) ^ (-(9 : ℝ))) := by
      intro y
      have hy : (0 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy _) (by norm_num), ← Real.rpow_mul hy]
      norm_num
    rw [lintegral_congr e1]
    refine hH.trans (le_of_eq ?_)
    rw [lintegral_congr e2, lintegral_congr e3]
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  rw [lintegral_mul_const' _ _ hK.ne]
  exact ENNReal.mul_lt_top (TailBand.velocitySixthSquareIntegral _ _ _ _ _ _ hv) hK

theorem enorm_stretch_le {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {D : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW D) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (z : ℝ × Space) :
    ‖CoerciveWeak.stretchFormWith W HW v G z.1 z.2‖ₑ
      ≤ ENNReal.ofReal (729 * |D|) * (6 * ENNReal.ofReal (matSq (G z.1 z.2))
        + ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 6)) := by
  have hc0 : 0 ≤ 729 * |D| := by positivity
  have hy : (0 : ℝ) < 1 + ‖z.2‖ := by linarith [norm_nonneg z.2]
  have hfr : 0 ≤ matSq (G z.1 z.2) := by
    unfold matSq
    positivity
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal (abs_stretch_le hW v G z.1 z.2)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 6) (by norm_num), ENNReal.ofReal_ofNat]

/-- The stretch form `(σ, y) ↦ stretchFormWith W HW v G σ y` is integrable on `[0, 1] × ℝ³`. Here
the model satisfies `CoerciveWeak.IsWeakSecondDerivState W HW D` and `(v, G, H, g)` is a
perturbation. -/
theorem stretch_integrable {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {D : ℝ} (hW : CoerciveWeak.IsWeakSecondDerivState W HW D) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hv : IsPerturbation Γ P v G H g) :
    Integrable (fun z : ℝ × Space => CoerciveWeak.stretchFormWith W HW v G z.1 z.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
  have hμ : (volume.restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Space)
      = (volume : Measure (ℝ × Space)).restrict (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hm : AEMeasurable (fun z : ℝ × Space => CoerciveWeak.stretchFormWith W HW v G z.1 z.2) volume :=
    CoerciveWeak.Internal.AbsorbStep.aem_stretchFormWith (W := W) (v := v) (G := G) (HW := HW) hW hv.measurable_velocity hv.measurable_gradient
  have hfs := continuous_matNorm
  have hA : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (matSq (G z.1 z.2)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
    rw [hμ]
    exact (hfs.comp_aestronglyMeasurable hv.measurable_gradient).aemeasurable.ennreal_ofReal.restrict
  have hB : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 6))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
    rw [hμ]
    have hr : Continuous (fun z : ℝ × Space => (1 + ‖z.2‖) ^ 6) := by fun_prop
    exact ((hv.measurable_velocity.norm.aemeasurable.pow_const 2).div hr.aemeasurable).ennreal_ofReal.restrict
  refine ⟨by rw [hμ]; exact hm.aestronglyMeasurable.restrict, ?_⟩
  have hpt := enorm_stretch_le hW v G
  have hfA : ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2)) ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume) < ⊤ := by
    rw [lintegral_prod _ hA]
    exact hv.gradient_finite
  have hfB : ∫⁻ z, ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 6)
      ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume) < ⊤ := by
    rw [lintegral_prod _ hB]
    exact sixth_weight_finite hv
  have hbound : ∫⁻ z, ‖CoerciveWeak.stretchFormWith W HW v G z.1 z.2‖ₑ
      ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)
      ≤ ENNReal.ofReal (729 * |D|) * (6 * ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2))
          ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)
        + ∫⁻ z, ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 6)
          ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hA.const_mul 6),
      lintegral_const_mul' (6 : ℝ≥0∞) _ (by simp)]
  have hlt : ENNReal.ofReal (729 * |D|) * (6 * ∫⁻ z, ENNReal.ofReal (matSq (G z.1 z.2))
          ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)
        + ∫⁻ z, ENNReal.ofReal (‖v z.1 z.2‖ ^ 2 / (1 + ‖z.2‖) ^ 6)
          ∂((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hfA, hfB⟩)
  exact lt_of_le_of_lt hbound hlt

/-- If `StretchFlipHolds` holds, then `stretchFormWith W HW v G σ (flipPoint y) = stretchFormWith W
HW v G σ y` for almost every `σ` and almost every `y`. Here the model is flip-invariant
(`IsFlipInvariantModel W HW`) with `CoerciveWeak.IsWeakSecondDerivState W HW D`, and the set of
symmetries of the perturbation contains the flip with time shift zero. -/
theorem stretch_flip_ae (hF : StretchFlipHolds) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} (hI : IsFlipInvariantModel W HW)
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW D) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (γ : Symmetry) (hγ : γ ∈ Γ)
    (hR : ∀ y, γ.1 y = flipPoint y) (hγ2 : γ.2 = 0) :
    ∀ᵐ σ, ∀ᵐ y, CoerciveWeak.stretchFormWith W HW v G σ (flipPoint y)
      = CoerciveWeak.stretchFormWith W HW v G σ y := by
  have hRs : ∀ x, γ.1.symm x = flipPoint x := fun x => by
    rw [LinearIsometryEquiv.symm_apply_eq, hR, flipPoint_flipPoint]
  have hinv := hv.invariant γ hγ
  rw [Measure.volume_eq_prod] at hinv
  have hvσ := Measure.ae_ae_of_ae_prod hinv
  have hdiff : ∀ σ, Differentiable ℝ (W σ) := fun σ =>
    (hW.smooth.differentiable (by norm_num)).comp ((differentiable_const σ).prodMk differentiable_id)
  filter_upwards [hvσ, hv.weak_gradient] with σ hσv hσG
  have hσv' : ∀ᵐ y, v σ (flipPoint y) = flipPoint (v σ y) := by
    filter_upwards [hσv] with y hy
    simpa [hγ2, hR] using hy
  have hG' : ∀ᵐ y, ∀ a, G σ (flipPoint y) (flipPoint a) = flipPoint (G σ y a) := by
    set g' : Space → (Space →L[ℝ] Space) := fun y =>
      (γ.1.symm.toContinuousLinearEquiv : Space →L[ℝ] Space).comp
        ((G σ (γ.1 y)).comp (γ.1.toContinuousLinearEquiv : Space →L[ℝ] Space)) with hg'
    have hrot : IsWeakGradient (fun y => γ.1.symm (v σ (γ.1 y))) g' :=
      Coercive.ModeDerivative.Internal.weakGradient_rotate hσG γ.1 (fun _ => rfl) (fun _ _ => rfl)
    have hfe : (fun y => γ.1.symm (v σ (γ.1 y))) =ᵐ[volume] v σ := by
      filter_upwards [hσv'] with y hy
      rw [hR, hy, hRs, flipPoint_flipPoint]
    have h2 := isWeakGradient_congr hrot hfe Filter.EventuallyEq.rfl
    have hu := weakGradient_unique hσG h2
    filter_upwards [hu] with y hy a
    have h3 : G σ y a = g' y a := by rw [hy]
    have h4 : g' y a = flipPoint (G σ (flipPoint y) (flipPoint a)) := by
      show γ.1.symm (G σ (γ.1 y) (γ.1 a)) = _
      rw [hRs, hR, hR]
    rw [h3, h4, flipPoint_flipPoint]
  filter_upwards [hσv', hG'] with y h1 h2
  exact hF W HW hI hdiff v G σ y h1 h2

end Internal.StretchMeanParts

end Bridge

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.CellCalculus

open MeasureTheory Set in
open scoped ENNReal NNReal ComplexConjugate in
/-- If `IsWeakSecondDerivState W HW B` holds and `S` is a harmonic expansion of `W`, `HW`
(`IsHarmonicExpansion S W HW`), then each component of the vorticity is the sum over `S` of the
real parts of its modes: `vorticityOf W σ x i = ∑ β ∈ S, (modeVel β (vorticityOf W) σ x i).re`.
The modes of the vorticity are the curls of the modes of the gradient, which span the gradient. -/
theorem vorticity_span {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : CoerciveWeak.IsWeakSecondDerivState W HW B) {S : Finset (ℤ × ℤ)} (hS : Bridge.IsHarmonicExpansion S W HW)
    (σ : ℝ) (x : Space) (i : Fin 3) :
    CellCalculus.vorticityOf W σ x i = ∑ β ∈ S, (Breakdown.modeVel β (CellCalculus.vorticityOf W) σ x i).re := by
  have hD := continuous_slice_fderiv hW.smooth
  have hc : ∀ β : ℤ × ℤ, Breakdown.modeVel β (CellCalculus.vorticityOf W) σ x = Breakdown.curlOfGrad (Breakdown.modeGrad β (Breakdown.gradField W) σ x) := fun β =>
    (Coercive.Internal.CurlEnergy.curlOfGrad_modeGrad_eq β (z := (σ, x))
      (Coercive.Internal.ModeRotation.integrable_box_of_continuous (continuous_orbit hD σ x))).symm
  simp_rw [hc]
  show curlVec (fderiv ℝ (W σ) x) i = _
  simp_rw [curlVec_apply, hS.gradient_span, Breakdown.curlOfGrad, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

end Breakdown.CertCell.CellCalculus
