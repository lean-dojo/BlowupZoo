/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedStatement
public import NavierStokes.Unforced.Cert.StatementLemmas
public import NavierStokes.Unforced.Space.Calculus

/-!
# Basic lemmas on the definitions of `Cert/ExtendedStatement.lean`

These are the basic facts about the definitions of an extended certificate that the proofs use again
and again, each proved once. For example `Breakdown.profile_slice_smooth` says that if
`IsExtendedCertificate d` holds, then for every parameter `q` the profile `(σ, y) ↦ d.profile q σ y`
is continuously differentiable on `ℝ × ℝ³`. Others give the continuity and the decay of the profile,
the sign of `stationaryEnergy` and the measurability of the defect. Ten modules use them, among them
`NavierStokes.Unforced.Cert.ExtendedSigmaProfileOfHeld`,
`NavierStokes.Unforced.Cert.ExtendedHeldWeakEquation` and
`NavierStokes.Unforced.Cert.ExtendedAtProfile`.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.Cert.ExtendedStatement` (The
extended certificate: data, conditions and hypothesis) do the proofs of the library use again and
again? This module proves each of them once. The statement module holds its definitions in the order
of the statement file and has no lemma of this kind, so they are collected here (question
`unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.ExtendedCertificateData`,
`Breakdown.IsExtendedCertificate`, `Breakdown.ExtendedCertificateData.profile`,
`Breakdown.ExtendedCertificateData.params`, `Breakdown.ExtendedCertificateData.decay` and
`Breakdown.stationaryEnergy`.

## Main results

* **general lemma** `Breakdown.profile_slice_smooth`: if `IsExtendedCertificate d` holds, then for
  every parameter `q` the profile `(σ, y) ↦ d.profile q σ y` is continuously differentiable on
  `ℝ × ℝ³` (used in 4 modules).
* **general lemma** `Breakdown.Cert.Internal.decay_nonneg`: if `IsExtendedCertificate d` holds and
  `q ∈ d.params`, then `0 ≤ d.decay` (used in 3 modules).
* **general lemma** `Breakdown.profile_slice_contDiff`: if `IsExtendedCertificate d` holds, then for
  every parameter `q` and every time `σ` the map `y ↦ d.profile q σ y` is continuously
  differentiable on `ℝ³` (used in 3 modules).
* **general lemma** `Breakdown.continuous_fderiv_profile`: if `IsExtendedCertificate d` holds, then
  for every parameter `q` the derivative in `y` of the profile,
  `(σ, y) ↦ fderiv ℝ (d.profile q σ) y`, is continuous on `ℝ × ℝ³` (used in 2 modules).
* **general lemma** `Breakdown.continuous_profile`: if `IsExtendedCertificate d` holds, then for
  every parameter `p` the profile `(σ, y) ↦ d.profile p σ y` is continuous on `ℝ × ℝ³` (used in 2
  modules).
* **general lemma** `Breakdown.sq_fderiv_le`: if `IsExtendedCertificate d` holds and `q ∈ d.params`,
  then for every time `σ` and point `y`,
  `‖fderiv ℝ (d.profile q σ) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))` (used in 2 modules).
* **general lemma** `Breakdown.stationaryEnergy_nonneg`: if `IsExtendedCertificate d` holds, then
  for all fields `G` and `H` on `ℝ³` the number `stationaryEnergy d.weightFn G H`, the sum of
  `∫ y, ‖secondDerivTrace (H y)‖ ^ 2` and `∫ y, d.weightFn y * matSq (G y)`, is nonnegative (used in
  2 modules).
* **general lemma** `Breakdown.aestronglyMeasurable_weakDefect`: if `(σ, y) ↦ V σ y` is continuously
  differentiable on `ℝ × ℝ³`, and `Hs`, `g` and each `b i` are almost everywhere strongly measurable
  in `(σ, y)`, then so is `(σ, y) ↦ weakDefectField P V Hs g b lam σ y` (used in 1 modules).

There are 1 further lemmas of the same kind. Each has its own docstring.
* **general lemma** `Breakdown.integrable_actuator`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.ExtendedStatement`,
`NavierStokes.Unforced.Cert.StatementLemmas` and `NavierStokes.Unforced.Space.Calculus`. 10 modules
of the library use at least one of its lemmas; those that use the most are
`NavierStokes.Unforced.Cert.ExtendedSigmaProfileOfHeld`,
`NavierStokes.Unforced.Cert.ExtendedHeldWeakEquation` and
`NavierStokes.Unforced.Cert.ExtendedAtProfile`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown

open MeasureTheory Filter in
open scoped ContDiff ENNReal NNReal Topology in
/-- If `IsExtendedCertificate d` holds, then for every parameter `q` and every time `σ` the map
`y ↦ d.profile q σ y` is continuously differentiable on `ℝ³`. -/
theorem profile_slice_contDiff {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (q : Fin k → ℝ) (σ : ℝ) : ContDiff ℝ 1 (d.profile q σ) :=
  hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- If `IsExtendedCertificate d` holds, then for every parameter `q` the profile
`(σ, y) ↦ d.profile q σ y` is continuously differentiable on `ℝ × ℝ³`. -/
theorem profile_slice_smooth {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (q : Fin k → ℝ) : ContDiff ℝ 1 (fun z : ℝ × Space => d.profile q z.1 z.2) :=
  hd.profile_smooth.comp (contDiff_const.prodMk contDiff_id)

/-- If `IsExtendedCertificate d` holds, then for every parameter `q` the derivative in `y` of the
profile, `(σ, y) ↦ fderiv ℝ (d.profile q σ) y`, is continuous on `ℝ × ℝ³`. The profile is
continuously differentiable in `(q, σ, y)`. -/
theorem continuous_fderiv_profile {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) (q : Fin k → ℝ) :
    Continuous (fun z : ℝ × Breakdown.Space => fderiv ℝ (d.profile q z.1) z.2) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry fun (z : ℝ × Breakdown.Space) (y : Breakdown.Space) => d.profile q z.1 y) :=
    hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_fst.fst.prodMk contDiff_snd))
  exact (h1.fderiv (g := fun z : ℝ × Breakdown.Space => z.2) contDiff_snd (n := 0) (by norm_num)).continuous

/-- If `IsExtendedCertificate d` holds, then for every parameter `p` the profile
`(σ, y) ↦ d.profile p σ y` is continuous on `ℝ × ℝ³`. -/
theorem continuous_profile {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (p : Fin k → ℝ) : Continuous (fun z : ℝ × Space => d.profile p z.1 z.2) :=
  hd.profile_smooth.continuous.comp (continuous_const.prodMk continuous_id)

end

open MeasureTheory Filter Set in
open scoped ContDiff ENNReal Topology in
/-- If `IsExtendedCertificate d` holds, then for all fields `G` and `H` on `ℝ³` the number
`stationaryEnergy d.weightFn G H`, the sum of `∫ y, ‖secondDerivTrace (H y)‖ ^ 2` and
`∫ y, d.weightFn y * matSq (G y)`, is nonnegative. Both integrands are nonnegative, since
`d.weightFn y ≥ d.weight > 0`. -/
theorem stationaryEnergy_nonneg {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    0 ≤ stationaryEnergy d.weightFn G H :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun y => mul_nonneg (hd.weight_pos.le.trans (hd.weightFn_lower y))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

/-- If `(σ, y) ↦ V σ y` is continuously differentiable on `ℝ × ℝ³`, and `Hs`, `g` and each `b i`
are almost everywhere strongly measurable in `(σ, y)`, then so is
`(σ, y) ↦ weakDefectField P V Hs g b lam σ y`. The terms in `V` alone are continuous, and the
trace of `Hs` and the finite sum of the `b i` are measurable. -/
theorem aestronglyMeasurable_weakDefect {k : ℕ} {P : ℝ} {V : ℝ → Breakdown.Space → Breakdown.Space}
    {Hs : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space)} {g : ℝ → Breakdown.Space → Breakdown.Space}
    {b : Fin k → ℝ → Breakdown.Space → Breakdown.Space} (lam : Fin k → ℝ)
    (hV : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => V z.1 z.2))
    (hH : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => Hs z.1 z.2) volume)
    (hg : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => g z.1 z.2) volume)
    (hb : ∀ i, AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => b i z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => weakDefectField P V Hs g b lam z.1 z.2) volume := by
  obtain ⟨hC, hA⟩ := continuous_weak_part (P := P) hV
  have hT : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => secondDerivTrace (Hs z.1 z.2)) volume :=
    continuous_secondDerivTrace.comp_aestronglyMeasurable hH
  have hS : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => ∑ i, lam i • b i z.1 z.2) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hb i).const_smul (lam i)
  exact (((hC.aestronglyMeasurable.sub hT).add hA.aestronglyMeasurable).add hS).add hg

/-- If `V`, `Hs`, `g` and each `b i` have period one in the time (`IsTimePeriodic`), then so has
`weakDefectField P V Hs g b lam`. The time derivative of `V` is periodic because `V` is. -/
theorem weakDefect_periodic {k : ℕ} {P : ℝ} {V : ℝ → Space → Space}
    {Hs : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    {b : Fin k → ℝ → Space → Space} (lam : Fin k → ℝ) (hV : IsTimePeriodic V)
    (hH : IsTimePeriodic Hs) (hg : IsTimePeriodic g) (hb : ∀ i, IsTimePeriodic (b i)) :
    IsTimePeriodic (weakDefectField P V Hs g b lam) := by
  intro σ y
  have h1 : V (σ + 1) = V σ := funext (hV σ)
  have h2 : Hs (σ + 1) y = Hs σ y := hH σ y
  have h3 : deriv (fun s => V s y) (σ + 1) = deriv (fun s => V s y) σ := by
    rw [← deriv_comp_add_const]
    congr 1
    funext s
    exact hV s y
  have h4 : ∀ i, b i (σ + 1) y = b i σ y := fun i => hb i σ y
  have h5 : g (σ + 1) y = g σ y := hg σ y
  simp only [weakDefectField, h1, h2, h3, h4, h5]

end

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal Topology in
/-- If `IsExtendedCertificate d` holds and `q ∈ d.params`, then for every time `σ` and point `y`,
`‖fderiv ℝ (d.profile q σ) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))`. This is the square
of the bound `‖fderiv ℝ (d.profile q σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ 2` of the certificate. -/
theorem sq_fderiv_le {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params) (σ : ℝ)
    (y : Space) :
    ‖fderiv ℝ (d.profile q σ) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  have h := (hd.profile_decay q hq σ y).2.1
  have hy : 0 < 1 + ‖y‖ := by positivity
  have h0 := norm_nonneg (fderiv ℝ (d.profile q σ) y)
  have e : (1 + ‖y‖) ^ (-(4 : ℝ)) = 1 / (1 + ‖y‖) ^ 4 := by
    rw [Real.rpow_neg hy.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [e]
  calc ‖fderiv ℝ (d.profile q σ) y‖ ^ 2 ≤ (d.decay / (1 + ‖y‖) ^ 2) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = d.decay ^ 2 * (1 / (1 + ‖y‖) ^ 4) := by
      generalize 1 + ‖y‖ = t
      ring

end Breakdown

namespace Breakdown.Cert.Internal

open MeasureTheory Filter in
open scoped ContDiff ENNReal NNReal Topology in
/-- If `IsExtendedCertificate d` holds and `q ∈ d.params`, then `0 ≤ d.decay`. The decay clause of
the certificate at `σ = 0`, `y = 0` gives `‖d.profile q 0 0‖ ≤ d.decay`. -/
theorem decay_nonneg {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    {q : Fin k → ℝ} (hq : q ∈ d.params) : 0 ≤ d.decay := by
  have h := (hd.profile_decay q hq 0 0).1
  simp only [norm_zero, add_zero, div_one] at h
  exact (norm_nonneg _).trans h

end Breakdown.Cert.Internal

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- For an extended certificate `d`, real coefficients `κ` and a space-time test field `φ`, the pairing
`⟨∑ i, κ i • d.actuator i σ y, φ σ y⟩` is integrable over `ℝ × ℝ³`. -/
theorem integrable_actuator {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (κ : Fin k → ℝ) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) volume := by
  simp_rw [sum_inner, inner_smul_left]
  refine integrable_finsetSum _ fun i _ => ?_
  refine Integrable.const_mul ?_ _
  have hfin : Breakdown.periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤ := by
    have h := hd.actuator_norm
    have hle : Breakdown.periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
        ∑ j, Breakdown.periodLIntegral (fun σ y => ‖d.actuator j σ y‖ ^ 2) :=
      Finset.single_le_sum (f := fun j => Breakdown.periodLIntegral (fun σ y => ‖d.actuator j σ y‖ ^ 2))
        (fun j _ => bot_le) (Finset.mem_univ i)
    exact lt_of_le_of_lt (hle.trans h) ENNReal.ofReal_lt_top
  exact integrable_inner_of_periodic (hd.actuator_measurable i) (hd.actuator_periodic i) hfin
    (continuous_test hφ) hφ.2.1

end Breakdown
