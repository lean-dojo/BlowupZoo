/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# The modes of a perturbation at a fixed time: local integrability and weak derivatives

At almost every time, each component of the gradient mode `G_ι` of a perturbation has the matching
component of the second derivative mode `H_ι` as its weak partial derivative on `ℝ³`.
`Breakdown.Coercive.CurlWeight.Internal.ae_modeSlice_weak` derives this from `ModeDerivativeHolds`
for every perturbation and every mode `ι`, for the real and the imaginary parts separately. It also
gives the local integrability of the components.
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof` uses it to integrate by parts
in space at a fixed time.

## Motivation

The curl weight bound integrates by parts in space at a fixed time. For that, each component
of the gradient mode of the perturbation must have the matching component of the second
derivative mode as its weak partial derivative. This module puts the proposition on the
derivatives of modes into that form. It serves the coercive estimate of a certificate
(question `unforced`). The chains certificate, coercive and cell reach it.

## The idea

`ModeDerivativeHolds` says: for almost every time, the real and the imaginary part of each
column of the gradient mode `G_ι`, read as vector fields on `ℝ³`, have the real and the
imaginary part of the second derivative mode `H_ι` as weak gradients. A weak gradient of a
vector field contains a weak partial derivative of each of its components, and both fields are
locally integrable by definition. The module reads off the components.

## Main results

* **all** `Breakdown.Coercive.CurlWeight.Internal.ae_modeSlice_weak`: if `ModeDerivativeHolds`
  holds, then for every perturbation `(v, G, H, g)` and every mode `ι`, at almost every time
  all components of `G_ι` and of `H_ι` are locally integrable on `ℝ³`, and `Re H_ι(n, j, m)` and
  `Im H_ι(n, j, m)` are the weak partial derivatives in the direction `j` of `Re G_ι(n, m)` and
  `Im G_ι(n, m)`.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.locallyIntegrable_of_re_im`: a complex
  function with locally integrable real and imaginary parts is locally integrable.

There are 6 further lemmas: the coordinates of `reVec`, `imVec`, `reMat`, `imMat`, and local
integrability of a component and of a value of a matrix field.

## Relations

`Breakdown.Coercive.ModeDerivativeHolds` and the maps `Breakdown.Coercive.reVec`,
`Breakdown.Coercive.reMat` are defined in `NavierStokes.Unforced.Cert.CoerciveNodes`;
`Breakdown.Coercive.Internal.PerturbationFacts.IsWeakPartial` is defined in
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`. The module uses
`Breakdown.Coercive.Internal.PerturbationFacts.weak_component` of that module: a weak gradient
of a vector field gives a weak partial derivative of each component. The result is used by
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof`.

## What stays open

`ModeDerivativeHolds` is a hypothesis here. It is proved in
`NavierStokes.Unforced.Cert.CoerciveModeDerivative`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace CurlWeight.Internal

open Internal.PerturbationFacts

/-- A complex function with locally integrable real and imaginary parts is locally integrable. -/
theorem locallyIntegrable_of_re_im {F : Space → ℂ} (hre : LocallyIntegrable (fun y => (F y).re) volume)
    (him : LocallyIntegrable (fun y => (F y).im) volume) : LocallyIntegrable F volume := by
  rw [locallyIntegrable_iff] at hre him ⊢
  intro k hk
  have h1 : Integrable (fun y => (F y).re) (volume.restrict k) := hre k hk
  have h2 : Integrable (fun y => (F y).im) (volume.restrict k) := him k hk
  exact Integrable.re_im_iff.1 ⟨by simpa using h1, by simpa using h2⟩

/-- If `ModeDerivativeHolds` holds, the modes of the gradient and of the second derivative of a
perturbation are weakly related at almost every time. For a perturbation `(v, G, H, g)` and a mode
`ι`, at almost every time `σ` all components of `G_ι = modeGrad ι G σ` and of
`H_ι = modeSecondDeriv ι H σ` are locally integrable on `ℝ³`. Moreover `Re H_ι(n, j, m)` and
`Im H_ι(n, j, m)` are the weak partial derivatives in the direction `j` of `Re G_ι(n, m)` and
`Im G_ι(n, m)`. -/
theorem ae_modeSlice_weak (hD : ModeDerivativeHolds) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) :
    ∀ᵐ σ, (∀ n m : Fin 3, LocallyIntegrable (fun y => modeGrad ι G σ y (n, m)) volume) ∧
      (∀ n j m : Fin 3, LocallyIntegrable (fun y => modeSecondDeriv ι H σ y (n, j, m)) volume) ∧
      ∀ n j m : Fin 3,
        IsWeakPartial (fun y => (modeGrad ι G σ y (n, m)).re) (fun y => (modeSecondDeriv ι H σ y (n, j, m)).re) j ∧
        IsWeakPartial (fun y => (modeGrad ι G σ y (n, m)).im) (fun y => (modeSecondDeriv ι H σ y (n, j, m)).im) j := by
  filter_upwards [(hD Γ P v G H g hv ι).2.1] with σ hσ
  have hre : ∀ n j m : Fin 3, IsWeakPartial (fun y => (modeGrad ι G σ y (n, m)).re)
      (fun y => (modeSecondDeriv ι H σ y (n, j, m)).re) j := by
    intro n j m
    have h := Breakdown.Coercive.Internal.PerturbationFacts.weak_component (hσ m).1 j n
    simp only [reVec_apply, reMat_apply] at h
    exact h
  have him : ∀ n j m : Fin 3, IsWeakPartial (fun y => (modeGrad ι G σ y (n, m)).im)
      (fun y => (modeSecondDeriv ι H σ y (n, j, m)).im) j := by
    intro n j m
    have h := Breakdown.Coercive.Internal.PerturbationFacts.weak_component (hσ m).2 j n
    simp only [imVec_apply, imMat_apply] at h
    exact h
  refine ⟨fun n m => ?_, fun n j m => ?_, fun n j m => ⟨hre n j m, him n j m⟩⟩
  · refine locallyIntegrable_of_re_im ?_ ?_
    · have h := loc_coord (hσ m).1.1 n
      simp only [reVec_apply] at h
      exact h
    · have h := loc_coord (hσ m).2.1 n
      simp only [imVec_apply] at h
      exact h
  · refine locallyIntegrable_of_re_im ?_ ?_
    · have h := loc_coord (locallyIntegrable_apply (hσ m).1.2.1 (unitVector j)) n
      simp only [reMat_apply] at h
      exact h
    · have h := loc_coord (locallyIntegrable_apply (hσ m).2.2.1 (unitVector j)) n
      simp only [imMat_apply] at h
      exact h

end CurlWeight.Internal

end Coercive

end Breakdown
