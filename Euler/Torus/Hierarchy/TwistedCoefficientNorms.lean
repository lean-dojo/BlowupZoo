/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedCoefficientNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.ParentCoframeEstimates
public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Hierarchy.TwistedFastSourceBounds

/-!
# The norm of the phase coefficient `Z ↦ (Z·κ)/h` of a parent

We bound the coefficient `Z ↦ (Z·κ)/h` of the advection of a phase `(Z·κ) ∂ₛY` at every order.
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets`:
if `κ` has no phase, `ℓ D^7 ≤ 1`, `h = freq^(-1/2)` and the label derivatives of order `j ≤ n` of
`κ/freq` are at most `C j D^(7j+2)`, its norm `‖·‖_[n]` is at most a constant times
`D^2 freq^(3/2)`. The constant depends on `n` and the `C j` only, so one power of `D` serves every
order. `Euler.Torus.Hierarchy.StageCoefficientCaps` uses it for the field `fastCap` of
`TorusEuler.InductiveEulerStage.StageCoefficientCaps`.

## Motivation

In the advection of a phase, `(Z·κ) ∂ₛY`, the phase derivative costs `|κ|/h`. How large is the
coefficient `Z ↦ (Z·κ)/h` in the norm `‖·‖_[n]` at every order `n`? The paper uses
`|κ| h⁻¹ ≤ D² λ^(3/2)` in the proof of Theorem 5.6 (Section 5.5), from (5.3) and the coefficient
bound (5.8) for `κ/λ`. This module proves the bound in the norm of order `n` for the profile of
the coefficient. It is the coefficient hypothesis of the estimate for the fast advection, the
second line of (5.39), on which the bounds of Theorem 5.6 for the correctors of each step of the
proof of Theorem 1.1 rest.

## The idea

The coefficient does not depend on the phase, so only label derivatives occur in its norm.
Write `(Z·κ)/h = (λ/h) (Z·κ/λ)` with `λ` the length of the wave vector at the origin at the
activation time. With `h = λ^(-1/2)` the factor `λ/h` is `λ^(3/2)`. Proposition 5.1 bounds the
label derivatives of order `j` of `κ/λ` by `C j * D ^ (7 * j + 2)`. In the norm each label
derivative carries a factor `ℓ`, and `ℓ * D ^ 7 ≤ 1`, so every term of the norm is at most
`C j * D ^ 2 * λ^(3/2)`. Summing over the derivative words gives the bound, with one power of `D`
that does not depend on the order.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_le_of_labelCoefficientJets`:
  if a twisted profile equals at each time of `[0, T]` a function of the label alone whose
  weighted derivatives of order at most `n` are at most `B`, then its norm `‖·‖_[n]` is at most
  `B` times the number of sorted derivative words of order at most `n`.
* **family**
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets`:
  for a wave vector profile `κ` without phase, `ℓ ≥ 0`, `D ≥ 0` with `ℓ * D ^ 7 ≤ 1`, `freq > 0`,
  `h = freq ^ (-1/2)` and constants `C j ≥ 0` such that the label derivatives of order `j ≤ n`
  of `κ/freq` are at most `C j * D ^ (7 * j + 2)` on `[0, T]`: the norm of order `n` of
  `Z ↦ (Z·κ)/h` is at most the number of words times `C 0 + ... + C n` times
  `D ^ 2 * freq ^ (3/2)`.

## Relations

The profile of the coefficient is `TorusEuler.HierarchyTwistedProfile.scaledPhaseCoefficientProfile`
(`Euler.Torus.Hierarchy.TwistedFastSourceBounds`), and the norm is
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm` (`Euler.Torus.Hierarchy.ActualNorms`).
The step in which the radius `ℓ` pays for the powers of `D` is
`TorusEuler.HierarchyRelayCoefficientJets.of_parent_power_bound`
(`Euler.Torus.Hierarchy.LinearRelayBounds`). The second result is the first applied to the
coefficient. Its hypothesis on the derivatives of `κ/freq` is one of the conclusions of
`TorusEuler.exists_parent_coefficientJetBounds` (`Euler.Torus.Flow.ParentCoframeEstimates`), the
Lean form of Proposition 5.1.

The second result gives the field `fastCap` of
`TorusEuler.InductiveEulerStage.StageCoefficientCaps` (`Euler.Torus.Hierarchy.StageCoefficientCaps`)
and is used in `Euler.Torus.Paper.TruncatedHierarchyBounds`. The first is also used for the
residual of the parent in `Euler.Torus.Hierarchy.ParentResidualNorm`, in
`Euler.Torus.Induction.StageProfileFlowBounds`, and for the auxiliary theorem in
`Euler.Torus.Terminal.CoefficientTimeNorms`.

## What stays open

The bounds for the label derivatives of `κ/freq` are a hypothesis here. The coefficient of the
label advection, a row of the inverse deformation divided by `ℓ`, is treated in
`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`. The exponents `7` and `2` are those of the Lean
form of Proposition 5.1; the paper states the bound with an unspecified absolute exponent.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3

/-- A normalized label coefficient bound controls the exact mixed-word
seminorm of its phase-independent twisted realization. In detail: let the twisted profile `f`
equal, at each time `t` of `[0, T]` and each point `(a, s)`, the value `c t a` of a function of
the label alone, and let `c` satisfy `HierarchyRelayCoefficientJets ℓ h n B`, that is, be smooth
with all weighted derivatives of order at most `n` bounded by `B`. Then the norm `‖f‖_[n]` over
`[0, T]` is at most `B` times the number of sorted derivative words of order at most `n`. This
turns a bound for a coefficient of a parent into a bound for the norm of its profile. The proof
bounds each term of the sum that defines the norm by `B`. -/
theorem unweightedSeminorm_le_of_labelCoefficientJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 < T)
    (ℓ h : ℝ) (n : ℕ) {B : ℝ} (f : HierarchyTwistedProfile T k E)
    (c : Icc (0 : ℝ) T → Vec3 → E)
    (hval : ∀ (t : Icc (0 : ℝ) T) (x : Vec3 × ℝ), f.val.val.val (t, x) = c t x.1)
    (hc : HierarchyRelayCoefficientJets ℓ h n B c) :
    unweightedSeminorm False ℓ h n hT f ≤
      (hierarchyAdmissibleWords (Fin 4) n).card * B := by
  let S := Icc (0 : ℝ) T
  have heq : weightedSlices S (fun _ => 1) f = fun t x => c t x.1 := by
    funext t x
    change (1 : ℝ) • f.val.val.val (t, x) = c t x.1
    rw [one_smul, hval]
  change hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
    (weightedSlices S (fun _ => 1) f) ≤ _
  rw [heq]
  exact hierarchyFiniteWordNorm_sup_le hc.2.1 hc.2.2

set_option maxHeartbeats 1000000 in
/-- The normalized covector jets imply the exact `h⁻¹κ` coefficient budget
with one fixed parent power and the fast frequency factor `freq^(3/2)`. In detail: let `κ` be a
twisted profile that does not depend on the phase, let `ℓ ≥ 0` and `D ≥ 0` with
`ℓ * D ^ 7 ≤ 1`, let `freq > 0` and `h = freq ^ (-1/2)`, and let `C j ≥ 0` be constants such that
on `[0, T]` the label derivatives of order `j ≤ n` of `κ/freq` have norm at most
`C j * D ^ (7 * j + 2)`. Then the norm `‖·‖_[n]` of the profile of the form `Z ↦ (Z·κ)/h` is at
most the number of sorted derivative words of order at most `n`, times `C 0 + ... + C n`, times
`D ^ 2 * freq ^ (3/2)`. This is the bound `|κ|/h ≤ D² λ^(3/2)` of the paper at every order; the
estimate for the advection of a phase uses it as its coefficient hypothesis. The proof writes
the form as `freq/h = freq ^ (3/2)` times the inner product with `κ/freq`, lets each factor `ℓ`
of the norm pay for `D ^ 7`, and applies `unweightedSeminorm_le_of_labelCoefficientJets`. -/
theorem unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets
    (hT : 0 < T) (κ : VP) (hκ : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    {ℓ h D freq : ℝ} (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D) (hscale : ℓ * D ^ (7 : ℕ) ≤ 1)
    (hfreq : 0 < freq) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (n : ℕ) (C : ℕ → ℝ) (hC : ∀ j ≤ n, 0 ≤ C j)
    (hjet : ∀ j ≤ n, ∀ t ∈ Icc 0 T, ∀ a,
      ‖iteratedFDeriv ℝ j (fun b => freq⁻¹ • κ.val.val.val (t, b, 0)) a‖ ≤
        C j * D ^ (7 * j + 2)) :
    unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) ≤
      ((hierarchyAdmissibleWords (Fin 4) n).card *
        (∑ j ∈ Finset.range (n + 1), C j)) * D ^ 2 * freq ^ (3 / 2 : ℝ) := by
  let S := Icc (0 : ℝ) T
  let q (t : S) (a : Vec3) := freq⁻¹ • κ.val.val.val (t, a, 0)
  let factor := freq ^ (3 / 2 : ℝ)
  let L : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) := (h⁻¹ * freq) • innerSL ℝ
  let c (t : S) := L ∘ q t
  have hwidth' : h⁻¹ * freq = factor := by
    rw [hWidth, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hfreq.le, inv_inv]
    change freq ^ (1 / 2 : ℝ) * freq = freq ^ (3 / 2 : ℝ)
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hfreq, Real.rpow_one]
  have hfactor : 0 ≤ factor := Real.rpow_nonneg hfreq.le _
  have hL : ‖L‖ ≤ factor := by
    apply L.opNorm_le_bound hfactor
    intro v
    change ‖(h⁻¹ * freq) • innerSL ℝ v‖ ≤ factor * ‖v‖
    rw [norm_smul, hwidth', Real.norm_eq_abs, abs_of_nonneg hfactor, innerSL_apply_norm]
  have hq (t : S) : ContDiff ℝ ∞ (q t) :=
    ((HierarchySmoothProfile.contDiff_labelPhase_slice κ.val.val t.property).comp
      (contDiff_id.prodMk contDiff_const)).const_smul _
  have hc (t : S) : ContDiff ℝ ∞ (c t) := L.contDiff.comp (hq t)
  have hcv (t : S) (x : Vec3 × ℝ) :
      (scaledPhaseCoefficientProfile h κ).val.val.val (t, x) = c t x.1 := by
    rw [scaledPhaseCoefficientProfile_apply h κ t.property x]
    have hx : (t.val, x.1, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨t.property, mem_univ _⟩
    have hphase : κ.val.val.val (t, x) = κ.val.val.val (t, x.1, 0) := by
      rcases x with ⟨a, s⟩
      exact hκ (t.val, a, 0) hx s
    rw [hphase]
    change _ = (h⁻¹ * freq) • ((innerSL ℝ) (freq⁻¹ • κ.val.val.val (t, x.1, 0)))
    rw [map_smul, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hfreq.ne', mul_one]
  have hjetc (t : S) (j : ℕ) (hj : j ≤ n) (a : Vec3) :
      ‖iteratedFDeriv ℝ j (c t) a‖ ≤ C j * (D ^ 2 * factor) * D ^ (7 * j) := by
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (q t) a‖ :=
        L.norm_iteratedFDeriv_comp_left (hq t).contDiffAt (by simp)
      _ ≤ factor * (C j * D ^ (7 * j + 2)) :=
        mul_le_mul hL (hjet j hj t t.property a) (norm_nonneg _) hfactor
      _ = _ := by rw [pow_add]; ring
  have hJ := HierarchyRelayCoefficientJets.of_parent_power_bound (h := h) (q := 7)
    hℓ hD (mul_nonneg (sq_nonneg _) hfactor) hscale hc hC hjetc
  refine (unweightedSeminorm_le_of_labelCoefficientJets hT ℓ h n
    (scaledPhaseCoefficientProfile h κ) c hcv hJ).trans_eq ?_
  dsimp only [factor]
  ring

end

end TorusEuler.HierarchyTwistedProfile
