/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch
public import NavierStokes.Unforced.Cert.ExtendedCoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentity
import PDE.Analysis.Scalar.AbsMul
import PDE.Analysis.Scalar.Inequalities
import PDE.Analysis.Scalar.Sums

/-!
# The energy identity of the linearized equation for a model with a weak second derivative

For a model `W` with a weak second derivative `HW` and a smooth perturbation `v` with curl `ω`, the
pairing of `smoothRight P W v` with `-Δv` over a period equals the integral of `|∇ω|² + (1/4) |ω|²`
plus the stretch form with `HW`. `Breakdown.CoerciveWeak.energyIdentitySmoothWeak_of_symmetric`
proves this if `HW` is symmetric almost everywhere (`WeakSecondDerivSymmetricHolds`). The part
without `W` comes from the smooth case with the zero flow, and the advection terms from
`Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.stretch_slice_weak`.
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` uses the theorem.

## Motivation

The multiplier argument starts from the pairing of the linearized equation with `-Δv`. For a
twice continuously differentiable profile this pairing equals the vorticity energy plus the
stretch form. This module proves the same identity when the model has only a weak second
derivative. It serves the coercive estimate of an extended certificate (question `unforced`),
in the chains coercive and cell.

## The idea

Write the linearized operator as `T v + (W·∇)v + (v·∇)W` with
`T = (1/P) ∂σ + 1/2 + (1/2) y·∇ - Δ`. At a fixed time the pairing of `T v` with `-Δv` is a
time derivative term plus `∫ (|∇ω|² + (1/4) |ω|²)`, where `ω` is the curl of `v`; this part
does not involve `W` and is taken from the smooth case with the zero flow. The pairing of
the advection terms with `-Δv` equals the integral of the stretch form with `HW`, by
integration by parts against the weak second derivative, which is symmetric almost
everywhere. The time derivative term integrates to zero over a period.

## Main results

* **all** `Breakdown.CoerciveWeak.energyIdentitySmoothWeak_of_symmetric`: from
  `WeakSecondDerivSymmetricHolds`, the proposition `EnergyIdentitySmoothWeakHolds`. For
  `0 < P`, a model `W` with weak second derivative `HW` (`IsWeakSecondDerivState`) and a
  smooth perturbation `v`, the integral over a period of `smoothRight P W v` paired with
  `-Δv` equals the integral over a period of
  `|∇ω|² + (1/4) |ω|² + stretchFormWith W HW v (∇v)`.
* **all** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.slice_identity_weak`: the
  identity at a fixed time, with the time derivative term `(1/P) ∫ timePair v`.
* **all** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.stretch_slice_weak`: at a fixed
  time, the advection terms paired with `-Δv` integrate to the stretch form with `HW`.
* **general lemma** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.slice_data`,
  `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.slice_decay`: a time slice of a model
  and of a smooth perturbation with finite slice norms, with `HW σ` measurable and symmetric
  almost everywhere, satisfies the hypotheses `WeakSliceData` of the slice lemmas; at each
  time `|W| ≤ D`, `|∇W| ≤ D/(1 + |y|)` and `|HW| ≤ D/(1 + |y|)`.
* **general lemma** `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.advection_integrable`,
  `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.stretch_integrable`,
  `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.stretch_measurable`: the two integrands
  are integrable at a fixed time, and the stretch form is measurable.

And one further lemma on the zero flow.

## Relations

The module uses `Breakdown.CoerciveWeak.EnergyIdentityWeakInternal.stretch_weak` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentityStretch` and the slice lemmas of
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentity`. The hypothesis is proved by
`Breakdown.CoerciveWeak.weakSecondDerivSymmetricHolds_proof` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveSecondDerivSymm`. The theorem is used by
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain`.

## What stays open

Nothing beyond the symmetry of the weak second derivative, which another module proves. The
identity is for smooth perturbations; the passage to general perturbations is made elsewhere.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace EnergyIdentityWeakInternal

open Coercive Coercive.EnergyIdentityInternal Coercive.SmoothEnergyIdentityInternal
open Coercive.SmoothEnergyIdentityInternal.SliceIntegrable

theorem slice_decay {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ}
    (hW : IsWeakSecondDerivState W HW D) (σ : ℝ) :
    0 ≤ D ∧ (∀ y, ‖W σ y‖ ≤ D) ∧ (∀ y, ‖fderiv ℝ (W σ) y‖ ≤ D / (1 + ‖y‖)) ∧
      (∀ y, ‖HW σ y‖ ≤ D / (1 + ‖y‖)) := by
  have r1 : ∀ y : Space, (1 : ℝ) ≤ 1 + ‖y‖ := fun y => by linarith [norm_nonneg y]
  have r0 : ∀ y : Space, (0 : ℝ) < 1 + ‖y‖ := fun y => by linarith [norm_nonneg y]
  have hD0 : 0 ≤ D := by
    have := (norm_nonneg _).trans (hW.decay σ 0).1
    simpa using this
  refine ⟨hD0, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (hW.decay σ y).1.trans (div_le_self hD0 (r1 y))
  · exact (hW.decay σ y).2.1.trans
      (div_le_div_of_nonneg_left hD0 (r0 y) (le_self_pow₀ (r1 y) (by norm_num)))
  · exact (hW.decay σ y).2.2.trans
      (div_le_div_of_nonneg_left hD0 (r0 y) (le_self_pow₀ (r1 y) (by norm_num)))

theorem slice_data (P : ℝ) {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {D : ℝ} {v : ℝ → Space → Space} (hW : IsWeakSecondDerivState W HW D) (hv : IsSmoothPerturbation P v)
    (σ : ℝ) (hs : SliceBounds P v σ) (hm : AEStronglyMeasurable (HW σ))
    (hsym : ∀ᵐ y, ∀ a b, HW σ y a b = HW σ y b a) :
    WeakSliceData (v σ) (W σ) (HW σ) D := by
  obtain ⟨D0, n0, n1, n2⟩ := slice_decay hW σ
  exact
    { hu := hv.smooth.comp (contDiff_const.prodMk contDiff_id)
      hd := hv.divergence_free σ
      i0 := hs.weighted
      i1 := hs.first
      i2 := hs.second
      hW := hW.smooth.comp (contDiff_const.prodMk contDiff_id)
      hWd := hW.divergence_free σ
      D0 := D0
      W0 := n0
      W1 := n1
      W2 := n2
      hHm := hm
      hweak := hW.secondDeriv_weak σ
      hsym := hsym }

theorem zero_flow_decay :
    ∃ D, ∀ (σ : ℝ) (y : Space), ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j ((fun _ _ => (0 : Space)) σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1) :=
  ⟨0, fun σ y j _ => by simp⟩

theorem advection_integrable (P : ℝ) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} {v : ℝ → Space → Space}
    (hW : IsWeakSecondDerivState W HW D) (hv : IsSmoothPerturbation P v) (σ : ℝ) (hs : SliceBounds P v σ) :
    Integrable (fun y => inner ℝ (advectionPart W v σ y) (-secondDerivTrace (secondDerivField v σ y))) := by
  obtain ⟨hsm, c1, c2, c3, ct, cdt⟩ := slice_cont P v hv σ
  obtain ⟨hD0, nW, nA', -⟩ := slice_decay hW σ
  have hWs : ContDiff ℝ 1 (W σ) := hW.smooth.comp (contDiff_const.prodMk contDiff_id)
  have w0 : Continuous (W σ) := hWs.continuous
  have w1 : Continuous (fun y => fderiv ℝ (W σ) y) := hWs.continuous_fderiv (by norm_num)
  have c0 : Continuous (v σ) := hsm.continuous
  have cr : Continuous (fun y : Space => ‖v σ y‖ / (1 + ‖y‖)) :=
    c0.norm.div (continuous_const.add continuous_norm) (fun y => by positivity)
  have mH : AEStronglyMeasurable (fun y => ‖secondDerivField v σ y‖) := c2.norm.aestronglyMeasurable
  have mG : AEStronglyMeasurable (fun y => ‖fderiv ℝ (v σ) y‖) := c1.norm.aestronglyMeasurable
  have mr : AEStronglyMeasurable (fun y : Space => ‖v σ y‖ / (1 + ‖y‖)) := cr.aestronglyMeasurable
  have hwr : Integrable (fun y : Space => (‖v σ y‖ / (1 + ‖y‖)) ^ 2) := by
    simpa only [div_pow] using hs.weighted
  have iHG := int_mul mH mG hs.second hs.first
  have iHr := int_mul mH mr hs.second hwr
  refine ((iHG.const_mul (3 * D)).add (iHr.const_mul (3 * D))).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · simp only [secondDerivTrace, secondDerivField, advectionPart]
    exact (Continuous.inner (by fun_prop) (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    have ht := norm_trace_le (secondDerivField v σ y)
    have ha : ‖advectionPart W v σ y‖ ≤ ‖fderiv ℝ (v σ) y‖ * D + D * (‖v σ y‖ / (1 + ‖y‖)) := by
      unfold advectionPart
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((fderiv ℝ (v σ) y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (nW y) (norm_nonneg _))
      · refine ((fderiv ℝ (W σ) y).le_opNorm _).trans ?_
        calc ‖fderiv ℝ (W σ) y‖ * ‖v σ y‖ ≤ D / (1 + ‖y‖) * ‖v σ y‖ :=
              mul_le_mul_of_nonneg_right (nA' y) (norm_nonneg _)
          _ = D * (‖v σ y‖ / (1 + ‖y‖)) := by ring
    have h1 := norm_nonneg (secondDerivTrace (secondDerivField v σ y))
    have h3 : 0 ≤ ‖v σ y‖ / (1 + ‖y‖) := by positivity
    have h4 := norm_nonneg (fderiv ℝ (v σ) y)
    calc ‖advectionPart W v σ y‖ * ‖secondDerivTrace (secondDerivField v σ y)‖
        ≤ (‖fderiv ℝ (v σ) y‖ * D + D * (‖v σ y‖ / (1 + ‖y‖))) * (3 * ‖secondDerivField v σ y‖) :=
          mul_le_mul ha ht h1 (by positivity)
      _ = 3 * D * (‖secondDerivField v σ y‖ * ‖fderiv ℝ (v σ) y‖)
          + 3 * D * (‖secondDerivField v σ y‖ * (‖v σ y‖ / (1 + ‖y‖))) := by ring

theorem stretch_measurable {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {v : ℝ → Space → Space} (σ : ℝ) (cv : Continuous (v σ)) (cdv : Continuous (fun y => fderiv ℝ (v σ) y))
    (cdW : Continuous (fun y => fderiv ℝ (W σ) y)) (hm : AEStronglyMeasurable (HW σ)) :
    AEStronglyMeasurable (fun y => stretchFormWith W HW v (gradField v) σ y) := by
  have key : Continuous (fun p : Space × (Space →L[ℝ] Space →L[ℝ] Space) =>
      -(∑ i : Fin 3, ∑ j : Fin 3, curlCLM (fderiv ℝ (v σ) p.1) i
          * ((fderiv ℝ (W σ) p.1 (unitVector j) i + fderiv ℝ (W σ) p.1 (unitVector i) j) / 2)
          * curlCLM (fderiv ℝ (v σ) p.1) j)
        + ∑ j : Fin 3, (∑ m : Fin 3, v σ p.1 m * ∑ a : Fin 3, ∑ b : Fin 3,
            alternatingSymbol j a b * p.2 (unitVector m) (unitVector a) b) * curlCLM (fderiv ℝ (v σ) p.1) j
        + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
            alternatingSymbol i m l * (∑ a : Fin 3, ∑ b : Fin 3,
              alternatingSymbol j a b * p.2 (unitVector m) (unitVector a) b)
              * fderiv ℝ (v σ) p.1 (unitVector j) i * v σ p.1 l) := by
    fun_prop
  have h := key.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hm)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [stretchFormWith, vortGrad, gradField, curlCLM_apply, id]

theorem stretch_integrable (P : ℝ) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} {v : ℝ → Space → Space}
    (hW : IsWeakSecondDerivState W HW D) (hv : IsSmoothPerturbation P v) (σ : ℝ) (hs : SliceBounds P v σ)
    (hm : AEStronglyMeasurable (HW σ)) :
    Integrable (fun y => stretchFormWith W HW v (gradField v) σ y) := by
  obtain ⟨hsm, c1, c2, c3, ct, cdt⟩ := slice_cont P v hv σ
  obtain ⟨hD0, nW, nA', nB⟩ := slice_decay hW σ
  have hWs : ContDiff ℝ 1 (W σ) := hW.smooth.comp (contDiff_const.prodMk contDiff_id)
  have w1 : Continuous (fun y => fderiv ℝ (W σ) y) := hWs.continuous_fderiv (by norm_num)
  have c0 : Continuous (v σ) := hsm.continuous
  have nA : ∀ y, ‖fderiv ℝ (W σ) y‖ ≤ D := fun y =>
    (nA' y).trans (div_le_self hD0 (by linarith [norm_nonneg y]))
  have cr : Continuous (fun y : Space => ‖v σ y‖ / (1 + ‖y‖)) :=
    c0.norm.div (continuous_const.add continuous_norm) (fun y => by positivity)
  have mG : AEStronglyMeasurable (fun y => ‖fderiv ℝ (v σ) y‖) := c1.norm.aestronglyMeasurable
  have mr : AEStronglyMeasurable (fun y : Space => ‖v σ y‖ / (1 + ‖y‖)) := cr.aestronglyMeasurable
  have hwr : Integrable (fun y : Space => (‖v σ y‖ / (1 + ‖y‖)) ^ 2) := by
    simpa only [div_pow] using hs.weighted
  have iGr := int_mul mG mr hs.first hwr
  set K := ‖curlCLM‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ((hs.first.const_mul (9 * (K * K) * D)).add
    (iGr.const_mul (81 * K * D + 729 / 2 * D))).mono' (stretch_measurable σ c0 c1 w1 hm)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  set G := fderiv ℝ (v σ) y with hG
  set A := fderiv ℝ (W σ) y with hA
  set B := HW σ y with hB
  have hGc : ∀ i, |curlVec G i| ≤ K * ‖G‖ := fun i => (coord_abs_le _ i).trans (Coercive.EnergyIdentityInternal.curl_norm_le G)
  have hAs : ∀ i j : Fin 3, |(A (unitVector j) i + A (unitVector i) j) / 2| ≤ ‖A‖ := by
    intro i j
    rw [abs_div, abs_two]
    have := abs_add_le (A (unitVector j) i) (A (unitVector i) j)
    have := entry_le A i j
    have := entry_le A j i
    linarith
  have T1 : |∑ i : Fin 3, ∑ j : Fin 3, curlVec G i * ((A (unitVector j) i + A (unitVector i) j) / 2)
      * curlVec G j| ≤ 3 * (3 * (K * ‖G‖ * ‖A‖ * (K * ‖G‖))) :=
    abs_sum_fin_three_le _ _ fun i => abs_sum_fin_three_le _ _ fun j => PDE.Analysis.abs_mul_mul_le_of_le (hGc i) (hAs i j) (hGc j)
  have T2 : |∑ j : Fin 3, (∑ m : Fin 3, v σ y m * vortGrad B j m) * curlVec G j|
      ≤ 3 * (3 * (‖v σ y‖ * (3 * (3 * ‖B‖))) * (K * ‖G‖)) :=
    abs_sum_fin_three_le _ _ fun j => PDE.Analysis.abs_mul_le_of_le (abs_sum_fin_three_le _ _ fun m => PDE.Analysis.abs_mul_le_of_le (coord_abs_le _ m) (vort_le B j m)) (hGc j)
  have T3 : |∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
      alternatingSymbol i m l * vortGrad B j m * G (unitVector j) i * v σ y l|
      ≤ 3 * (3 * (3 * (3 * (1 * (3 * (3 * ‖B‖)) * ‖G‖ * ‖v σ y‖)))) :=
    abs_sum_fin_three_le _ _ fun i => abs_sum_fin_three_le _ _ fun m => abs_sum_fin_three_le _ _ fun l => abs_sum_fin_three_le _ _ fun j =>
      abs_mul_mul_mul_le_of_le (abs_alternatingSymbol_le i m l) (vort_le B j m) (entry_le G i j) (coord_abs_le _ l)
  have hs3 : |stretchFormWith W HW v (gradField v) σ y| ≤
      3 * (3 * (K * ‖G‖ * ‖A‖ * (K * ‖G‖)))
      + 3 * (3 * (‖v σ y‖ * (3 * (3 * ‖B‖))) * (K * ‖G‖))
      + 1 / 2 * (3 * (3 * (3 * (3 * (1 * (3 * (3 * ‖B‖)) * ‖G‖ * ‖v σ y‖))))) := by
    unfold stretchFormWith
    simp only [gradField]
    rw [← hG, ← hA, ← hB]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ T2)) ?_)
    · rw [abs_neg]
      exact T1
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left T3 (by norm_num)
  refine hs3.trans ?_
  have g0 := norm_nonneg G
  have u0 := norm_nonneg (v σ y)
  have hAD := nA y
  have hBD := nB y
  rw [← hA] at hAD
  rw [← hB] at hBD
  have r0 : (0 : ℝ) < 1 + ‖y‖ := by positivity
  calc 3 * (3 * (K * ‖G‖ * ‖A‖ * (K * ‖G‖)))
      + 3 * (3 * (‖v σ y‖ * (3 * (3 * ‖B‖))) * (K * ‖G‖))
      + 1 / 2 * (3 * (3 * (3 * (3 * (1 * (3 * (3 * ‖B‖)) * ‖G‖ * ‖v σ y‖)))))
      ≤ 3 * (3 * (K * ‖G‖ * D * (K * ‖G‖)))
      + 3 * (3 * (‖v σ y‖ * (3 * (3 * (D / (1 + ‖y‖))))) * (K * ‖G‖))
      + 1 / 2 * (3 * (3 * (3 * (3 * (1 * (3 * (3 * (D / (1 + ‖y‖)))) * ‖G‖ * ‖v σ y‖))))) := by
        gcongr
    _ = 9 * (K * K) * D * ‖G‖ ^ 2 + (81 * K * D + 729 / 2 * D) * (‖G‖ * (‖v σ y‖ / (1 + ‖y‖))) := by
        field_simp
        ring

/-- At a fixed time, the advection terms paired with `-Δv` integrate to the stretch form with `HW`.
That is, `∫ ⟨(W·∇)v + (v·∇)W, -Δv⟩ = ∫ stretchFormWith W HW v (∇v)` at a time `σ` with
`SliceBounds P v σ`, where `HW σ` is measurable and symmetric almost everywhere. The proof is
`stretch_weak` applied to the slice hypotheses `WeakSliceData` that `slice_data` provides. -/
theorem stretch_slice_weak (P : ℝ) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} {v : ℝ → Space → Space}
    (hW : IsWeakSecondDerivState W HW D) (hv : IsSmoothPerturbation P v) (σ : ℝ) (hs : SliceBounds P v σ)
    (hm : AEStronglyMeasurable (HW σ)) (hsym : ∀ᵐ y, ∀ a b, HW σ y a b = HW σ y b a) :
    ∫ y, inner ℝ (advectionPart W v σ y) (-secondDerivTrace (secondDerivField v σ y)) =
      ∫ y, stretchFormWith W HW v (gradField v) σ y :=
  stretch_weak (slice_data P hW hv σ hs hm hsym)

/-- The energy identity at a fixed time, with the time derivative term `(1/P) ∫ timePair v`. For a
model with `IsWeakSecondDerivState W HW D`, a smooth perturbation `v` with curl `ω` and a time `σ`
with `SliceBounds P v σ` at which `HW σ` is measurable and symmetric almost everywhere, `∫
⟨smoothRight P W v, -Δv⟩ = (1/P) ∫ timePair v + ∫ (|∇ω|² + (1/4) |ω|² + stretchFormWith W HW v
(∇v))`. The proof splits `smoothRight` with `smoothRight_split` into the transport part, `-Δv` and
the advection part, and applies `transport_slice`, `sumSecondPartials_slice` and
`stretch_slice_weak` to the three integrals. -/
theorem slice_identity_weak (P : ℝ) {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {D : ℝ} {v : ℝ → Space → Space}
    (hW : IsWeakSecondDerivState W HW D) (hv : IsSmoothPerturbation P v) (σ : ℝ) (hs : SliceBounds P v σ)
    (hm : AEStronglyMeasurable (HW σ)) (hsym : ∀ᵐ y, ∀ a b, HW σ y a b = HW σ y b a) :
    ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)) =
      (1 / P) * (∫ y, timePair v σ y)
      + ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchFormWith W HW v (gradField v) σ y) := by
  obtain ⟨i1, i2, -, -, i5, i6, -⟩ :=
    slice_integrable P (fun _ _ => (0 : Space)) v contDiff_const zero_flow_decay hv σ hs
  have i3 := advection_integrable P hW hv σ hs
  have i7 := stretch_integrable P hW hv σ hs hm
  simp_rw [smoothRight_split]
  rw [integral_add _ i3, integral_add i1 i2, integral_add _ i7, integral_add i5 i6,
    transport_slice P v hv σ hs, sumSecondPartials_slice P v hv σ hs, stretch_slice_weak P hW hv σ hs hm hsym]
  all_goals first | exact i5.add i6 | exact i1.add i2 | ring

end EnergyIdentityWeakInternal

open EnergyIdentityWeakInternal Coercive Coercive.SmoothEnergyIdentityInternal in
/-- The energy identity over a period holds for a model with a symmetric weak second derivative.
This is `EnergyIdentitySmoothWeakHolds` from `WeakSecondDerivSymmetricHolds`: for `0 < P`,
`IsWeakSecondDerivState W HW D` and a smooth perturbation `v`, the period integral of
`smoothRight P W v` paired with `-Δv` equals that of
`|∇ω|² + (1/4) |ω|² + stretchFormWith W HW v (∇v)`. The proof applies `slice_identity_weak` at
almost every time and integrates, where the time derivative term vanishes by `time_term_zero`; if
the rest is not integrable in time, both sides are zero by convention. -/
theorem energyIdentitySmoothWeak_of_symmetric (hH : WeakSecondDerivSymmetricHolds) :
    EnergyIdentitySmoothWeakHolds := by
  intro P W HW D v _ hW hv
  have hm : ∀ᵐ σ, AEStronglyMeasurable (HW σ) :=
    AEStronglyMeasurable.prodMk_left (f := fun z : ℝ × Space => HW z.1 z.2) hW.secondDeriv_measurable
  have hae : (fun σ => ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun σ => (1 / P) * (∫ y, timePair v σ y)
        + ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
          + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchFormWith W HW v (gradField v) σ y) := by
    filter_upwards [slice_bounds_ae P v hv, ae_restrict_of_ae hm] with σ hs hmσ
    exact slice_identity_weak P hW hv σ hs hmσ (hH hW σ)
  rw [integral_congr_ae hae]
  have hT : Integrable (fun σ => (1 / P) * ∫ y, timePair v σ y) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (time_integrable P v hv).const_mul _
  by_cases hR : Integrable (fun σ => ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
      + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchFormWith W HW v (gradField v) σ y))
      (volume.restrict (Set.Icc (0 : ℝ) 1))
  · rw [integral_add hT hR, integral_const_mul, time_term_zero P v hv, mul_zero, zero_add]
  · have hS : ¬ Integrable (fun σ => (1 / P) * (∫ y, timePair v σ y)
        + ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
          + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchFormWith W HW v (gradField v) σ y))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      intro h
      refine hR ((h.sub hT).congr (Eventually.of_forall fun σ => ?_))
      simp only [Pi.sub_apply]
      ring
    rw [integral_undef hS, integral_undef hR]

end CoerciveWeak

end Breakdown
