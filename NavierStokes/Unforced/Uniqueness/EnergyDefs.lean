/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolDefs

/-!
# The quantities of the local energy argument for uniqueness

With the radial cutoff `χ` at the radius `r`, the local energy of a field `w` is `(1/2) ∫ χ⁴ |w|²`,
its dissipation is `∫ χ⁴ |∇w|²`, and the stress pairing of two fields `a`, `b` for a function `θ` is
`∫ aᵢ bⱼ ∂ᵢ∂ⱼθ`. `Breakdown.differenceRHS` is the sum of seven terms for the time derivative of the
local energy of a difference of two solutions, with the pressure replaced by stress pairings. The
estimates of this folder are stated with these quantities, and `NavierStokes.Unforced.Frac.StSpace`
reuses them.

## Motivation

Two smooth solutions of bounded energy from the same datum are compared through the energy
of their difference in a large ball. This module defines the quantities of that argument
(question `unforced`), for the uniqueness step of the chain `space`.

## The idea

With the radial cutoff `χ` at the radius `r`, the local energy of a field `w` is
`(1/2) ∫ χ⁴ |w|²` and its dissipation is `∫ χ⁴ |∇w|²`. The pressure is not assumed to decay.
It is replaced by its expression through the velocity: for a function `θ`, the stress
pairing of two fields `a`, `b` is `∫ aᵢ bⱼ ∂ᵢ∂ⱼθ`, and the pressure tested against a field
`ϕ` should equal the stress pairing of the velocity with itself for `θ` the Newtonian
potential of `div ϕ`. The pressure defect is the difference of the two sides. The quantity
`differenceRHS` is the time derivative of the local energy of a difference `w` of two
solutions, the first being `u`, after the pressure has been replaced in this way.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.cutoffPow`, `Breakdown.cutoffEnergy`,
  `Breakdown.cutoffDissipation`: `χ⁴`, `(1/2) ∫ χ⁴ |w|²` and `∫ χ⁴ ∑ᵢ |∂ᵢw|²`.
* **definition** `Breakdown.cutoffSixthNorm`: the `L⁶` norm of `χ² |w|`.
* **definition** `Breakdown.cutoffFlux`, `Breakdown.cutoffSource`: the functions `∇χ·w` and
  `div (χ⁴ w)`.
* **definition** `Breakdown.stressPairing`: `∫ ∑ᵢⱼ aᵢ bⱼ ∂ᵢ∂ⱼθ`.
* **definition** `Breakdown.pressureDefect`: `∫ ∇q(t)·ϕ` minus the stress pairing of `v(t)`
  with itself for the potential of `div ϕ`.
* **definition** `Breakdown.differenceRHS`: the sum of the seven terms described above.
* **definition** `Breakdown.IsFiniteEnergyField`: `w` is smooth and divergence free, `A ≥ 0`
  and `∫ |w|² ≤ A²`.
* **definition** `Breakdown.IsDifferenceData`: `w` is such a field and `u` is smooth and
  divergence free with `|u| ≤ U₀` and `|∇u| ≤ U₁` everywhere.
* **general lemma** `Breakdown.integrable_sq_of_energy`, `Breakdown.stressPairing_self_sub`, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the Newtonian potential and the second partial derivatives of
`NavierStokes.Unforced.Uniqueness.FundSolDefs` and the cutoff of
`NavierStokes.Unforced.Uniqueness.Basic`. The estimates of the folder are stated with these
quantities, `Breakdown.pressureDefect_eq_zero` shows that the defect vanishes, and
`Breakdown.eq_of_isSolutionOn` identifies `differenceRHS` with the derivative of the local
energy. The fractional folder reuses the definitions in `NavierStokes.Unforced.Frac.StSpace`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. -/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

def cutoffPow (r : ℝ) (x : Space) : ℝ := radialCutoff r x ^ 4

def cutoffEnergy (r : ℝ) (w : Space → Space) : ℝ := (1 / 2) * ∫ x, cutoffPow r x * ‖w x‖ ^ 2

def cutoffDissipation (r : ℝ) (w : Space → Space) : ℝ :=
  ∫ x, cutoffPow r x * ∑ i, ‖fderiv ℝ w x (unitVector i)‖ ^ 2

/-- The `L⁶` norm of `χ² |w|`, that is `(∫ (χ² |w|)⁶)^(1/6)`, with the cutoff `χ = radialCutoff r`.
-/
def cutoffSixthNorm (r : ℝ) (w : Space → Space) : ℝ :=
  (∫ x, (radialCutoff r x ^ 2 * ‖w x‖) ^ 6) ^ (1 / 6 : ℝ)

def cutoffFlux (r : ℝ) (w : Space → Space) (x : Space) : ℝ := fderiv ℝ (radialCutoff r) x (w x)

def cutoffSource (r : ℝ) (w : Space → Space) : Space → ℝ :=
  divergenceAt (fun x => cutoffPow r x • w x)

/-- The stress pairing `∫ ∑ᵢⱼ aᵢ bⱼ ∂ᵢ∂ⱼθ` of two fields `a`, `b` for a function `θ`. -/
def stressPairing (a b : Space → Space) (θ : Space → ℝ) : ℝ :=
  ∫ x, ∑ i, ∑ j, a x i * b x j * FundSol.secondPartial θ i j x

/-- The pressure defect `∫ ∇q(t)·ϕ - stressPairing (v t) (v t) θ`, where
`θ = FundSol.potential (divergenceAt ϕ)` is the Newtonian potential of `div ϕ`. -/
def pressureDefect (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (t : ℝ) (ϕ : Space → Space) : ℝ :=
  (∫ x, inner ℝ (gradientAt (q t) x) (ϕ x)) -
    stressPairing (v t) (v t) (FundSol.potential (divergenceAt ϕ))

/-- The sum of seven terms that stands for the time derivative of the local energy of a difference
`w` of two solutions, the first being `u`. It is `-cutoffDissipation r w + (1/2) ∫ |w|² Δ(χ⁴) +
(1/2) ∫ |w|² (u + w)·∇(χ⁴) - ∫ χ⁴ w·(w·∇)u` minus the stress pairings of `(w, w)`, `(u, w)` and
`(w, u)` for `θ`. Here `χ⁴ = cutoffPow r` and `θ = FundSol.potential (cutoffSource r w)` is the
Newtonian potential of `div (χ⁴ w)`. -/
def differenceRHS (r : ℝ) (u w : Space → Space) : ℝ :=
  -cutoffDissipation r w
    + (1 / 2) * (∫ x, ‖w x‖ ^ 2 * FundSol.scalarSumSecondPartials (cutoffPow r) x)
    + (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x + w x) (gradientAt (cutoffPow r) x))
    - (∫ x, cutoffPow r x * inner ℝ (w x) (fderiv ℝ u x (w x)))
    - (stressPairing w w (FundSol.potential (cutoffSource r w))
      + stressPairing u w (FundSol.potential (cutoffSource r w))
      + stressPairing w u (FundSol.potential (cutoffSource r w)))

/-- `w` is smooth and divergence free, `A ≥ 0` and `∫ |w|² ≤ A²`. -/
structure IsFiniteEnergyField (A : ℝ) (w : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ w
  div_free : ∀ x, divergenceAt w x = 0
  nonneg : 0 ≤ A
  energy : ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal (A ^ 2)

/-- `w` is a finite energy field (`IsFiniteEnergyField A w`) and `u` is smooth and divergence free
with `|u| ≤ U₀` and `|∇u| ≤ U₁` everywhere. -/
structure IsDifferenceData (A U₀ U₁ : ℝ) (u w : Space → Space) : Prop where
  field : IsFiniteEnergyField A w
  smooth_u : ContDiff ℝ ∞ u
  div_u : ∀ x, divergenceAt u x = 0
  bound_u : ∀ x, ‖u x‖ ≤ U₀
  bound_du : ∀ x, ‖fderiv ℝ u x‖ ≤ U₁

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- If `IsFiniteEnergyField A w`, then `x ↦ ‖w x‖ ^ 2` is integrable on `ℝ³`. The function is
continuous, and the energy bound of the structure makes its integral finite. -/
theorem integrable_sq_of_energy {A : ℝ} {w : Space → Space} (hw : IsFiniteEnergyField A w) :
    Integrable (fun x => ‖w x‖ ^ 2) :=
  ⟨(hw.smooth.continuous.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).2
      (hw.energy.trans_lt ENNReal.ofReal_lt_top)⟩

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- For continuous square integrable fields `a`, `b` and a weight `θ` whose second partial derivatives
are continuous and bounded, `stressPairing a a θ - stressPairing b b θ` is
`stressPairing (a - b) (a - b) θ + stressPairing b (a - b) θ + stressPairing (a - b) b θ`. -/
theorem stressPairing_self_sub {a b : Space → Space} {θ : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (ha2 : Integrable (fun x => ‖a x‖ ^ 2)) (hb2 : Integrable (fun x => ‖b x‖ ^ 2))
    (hm : ∀ i j, Continuous (FundSol.secondPartial θ i j)) {K : ℝ}
    (hK : ∀ i j x, |FundSol.secondPartial θ i j x| ≤ K) :
    stressPairing a a θ - stressPairing b b θ =
      stressPairing (a - b) (a - b) θ + stressPairing b (a - b) θ + stressPairing (a - b) b θ := by
  have hd : Continuous (a - b) := ha.sub hb
  have hd2 : Integrable (fun x => ‖(a - b) x‖ ^ 2) := integrable_sq_sub_field ha hb ha2 hb2
  have iaa := FundSol.integrable_bilinearStress ha ha ha2 ha2 hm hK
  have ibb := FundSol.integrable_bilinearStress hb hb hb2 hb2 hm hK
  have idd := FundSol.integrable_bilinearStress hd hd hd2 hd2 hm hK
  have ibd := FundSol.integrable_bilinearStress hb hd hb2 hd2 hm hK
  have idb := FundSol.integrable_bilinearStress hd hb hd2 hb2 hm hK
  show (∫ x, FundSol.bilinearStress a a θ x) - (∫ x, FundSol.bilinearStress b b θ x) =
    (∫ x, FundSol.bilinearStress (a - b) (a - b) θ x) + (∫ x, FundSol.bilinearStress b (a - b) θ x) +
      (∫ x, FundSol.bilinearStress (a - b) b θ x)
  rw [← integral_sub iaa ibb, ← integral_add idd ibd, ← integral_add (f := fun x => FundSol.bilinearStress (a - b) (a - b) θ x + FundSol.bilinearStress b (a - b) θ x)
    (idd.add ibd) idb]
  exact integral_congr_ae (ae_of_all _ fun x => FundSol.bilinearStress_self_sub a b θ x)

end Breakdown
