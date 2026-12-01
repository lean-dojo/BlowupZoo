/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalCoefficientTimeNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedCoefficientNorms
public import Euler.Torus.Induction.ParentGeometry
public import Euler.Torus.Terminal.CoefficientTimeBase
public import Euler.Torus.Terminal.TimeJetNorms

/-!
# From pointwise bounds for a coefficient to its time norms as a profile

Pointwise bounds for the time and label derivatives of a coefficient bound its time norms as a
profile. `TorusEuler.HierarchyTwistedProfile.unweighted_timeJetSeminorm_le_of_labelMixedJetBound`:
if a profile has the values of a field with `TerminalMixedJetBound 0 T q p D A C`, `T ≤ 1` and
`ℓ * D ^ p ≤ 1`, its time norm at every order `n` is at most
`terminalLabelTimeSeminormCost C q n * A`. The label length `ℓ` absorbs the factors `D ^ p`, so `A`
is unchanged. `Euler.Torus.Terminal.TransverseCoefficientBounds`,
`Euler.Torus.Terminal.RelayCoefficientProfiles` and
`Euler.Torus.Terminal.ScheduledSourceCoefficients` apply it.

## Motivation

The expansion of a step is estimated in the norms `J_q(f) = Σ_{i ≤ q} Tⁱ ‖∂ₜⁱ f‖_[n] / i!` of the
auxiliary note, where `‖·‖_[n]` weights each label derivative by the label length `ℓ` and each
phase derivative by the phase length `h`. The coefficients of the step and the residual of the
parent read along the flow are known through pointwise bounds for their time and label
derivatives. How large are they in the norms `J_q`? This module answers it. It carries the end
of the paragraph on the time derivatives of the coefficients in Section 2 of the note: the bound
(2.2) for the residual, and the bounds for the coefficients at every order `n` with an exponent
that does not depend on `n`. They are inputs of the time estimates for the expansion, in the
proof of the auxiliary theorem on terminal smoothness.

## The idea

Suppose the label derivative of order `j` of every time derivative of a coefficient is at most
`C j * A * D ^ (p * j)`. In the norm `‖·‖_[n]` this derivative is multiplied by `ℓ ^ j`. The label
length is a large negative power of `D`, so `ℓ * D ^ p ≤ 1` and every weighted derivative is at
most `C j * A`. Summing over the finitely many derivatives of order at most `n` gives a bound
`const * A` at every order, with the amplitude `A` unchanged. A coefficient does not depend on
the phase, so phase derivatives vanish. Finally the weights `Tⁱ / i!` are at most `1` because
`T ≤ 1`, and the sum over `i ≤ q` costs the factor `q + 1`.

## Main results

* **definition** `TorusEuler.terminalLabelTimeSeminormCost`: the constant
  `(q + 1) * (number of derivative words of order at most n) * Σ_{j ≤ n} C j`.
* **lemma** `HierarchyTwistedProfile.unweighted_timeJetSeminorm_le_of_labelMixedJetBound`: let a
  profile on `[0, T]`, `0 < T ≤ 1`, have the values `f(t, a)` of a field of time and label that
  satisfies `TerminalMixedJetBound 0 T q p D A C`, and let `ℓ * D ^ p ≤ 1`. Then its norm `J_q`,
  unweighted and at every order `n`, is at most `terminalLabelTimeSeminormCost C q n * A`.
* **lemma**
  `HierarchyTwistedProfile.scaledPhaseCoefficientProfile_unweighted_timeJetSeminorm_le`: the
  same for the wave vector divided by the phase length, the coefficient of the fast advection.
  If the bound holds for the wave vector divided by the frequency `λ` and `h = λ^(-1/2)`, the
  norm is at most the constant times `A * λ^(3/2)`.
* **family** `InductiveEulerStage.OnSlab.residualProfile_unweighted_timeJetSeminorm_le`: for every
  stage restricted to a slab, the profile of its residual read along its flow inherits the bound
  of the field `(t, x) ↦ R(t, X(t, x))`. This is (2.2) of the note in the norms `J_q`.

## Relations

The step from pointwise bounds to the norm without time derivatives is
`HierarchyTwistedProfile.unweightedSeminorm_le_of_labelCoefficientJets` with
`HierarchyRelayCoefficientJets.of_parent_power_bound` (`Euler.Torus.Hierarchy`). The time norm is
`HierarchyTwistedProfile.timeJetSeminorm` (`Euler.Torus.Terminal.TimeJetNorms`) and the pointwise
predicate is `TorusEuler.TerminalMixedJetBound`. The results are used for the coefficients of the
transverse equation (`Euler.Torus.Terminal.TransverseCoefficientBounds`), of the relay
(`Euler.Torus.Terminal.RelayCoefficientProfiles`) and of the sources
(`Euler.Torus.Terminal.ScheduledSourceCoefficients`), and the constant enters the table of
`Euler.Torus.Terminal.ScheduledProfileBounds`.

## What stays open

The pointwise bound for the label field and the condition `ℓ * D ^ p ≤ 1` are hypotheses. The
first is proved for the coefficients of a stage in `Euler.Torus.Terminal.StageCoefficientBounds`
and its neighbors, the second holds for the label length of the construction. Only norms
without the weight of the seed are treated here.
-/

@[expose] public section

open ContinuousLinearMap Finset Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The finite composition and summation constant for the label time norm.
The derivative slope is absorbed by the label length before these sums. The value is `q + 1`,
for the time orders `0` to `q`, times the number of derivative words of order at most `n` in
the three label directions and the phase, times the sum of the constants `C j` for `j ≤ n`. It
is the constant with which a coefficient with pointwise constants `C` is bounded in the time
norm of order `q` at the spatial order `n`. -/
def terminalLabelTimeSeminormCost (C : ℕ → ℝ) (q n : ℕ) : ℝ :=
  (q + 1 : ℝ) * ((hierarchyAdmissibleWords (Fin 4) n).card *
    ∑ j ∈ range (n + 1), C j)

/-- The constant `terminalLabelTimeSeminormCost C q n` is nonnegative when the constants `C j`
are. -/
theorem terminalLabelTimeSeminormCost_nonneg {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j)
    (q n : ℕ) : 0 ≤ terminalLabelTimeSeminormCost C q n :=
  mul_nonneg (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hC j))

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read the derivative at fixed label and phase from the exact closed-slab
time jet of the physical label field. -/
theorem timeJet_eval_of_labelField {f : ℝ → Vec3 → E} (hT : 0 < T)
    (profile : HierarchyTwistedProfile T k E)
    (hVal : ∀ x ∈ hierarchyProfileSlab T, profile.val.val.val x = f x.1 x.2.1)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (timeJet hT i profile).val.val.val (t, x) = slabTimeJet 0 T i f t x.1 := by
  rw [timeJet_apply hT i profile ht]
  exact iteratedDerivWithin_congr (fun u hu => hVal (u, x) ⟨hu, mem_univ _⟩) ht

private theorem contDiffOn_labelField_of_eval {f : ℝ → Vec3 → E}
    (profile : HierarchyTwistedProfile T k E)
    (hVal : ∀ x ∈ hierarchyProfileSlab T, profile.val.val.val x = f x.1 x.2.1) :
    ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)) := by
  refine ((HierarchySmoothProfile.smooth profile.val.val).comp
    (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    (fun z (hz : z ∈ Icc 0 T ×ˢ (univ : Set Vec3)) => ⟨hz.1, mem_univ (z.2, (0 : ℝ))⟩)).congr ?_
  intro x hx
  exact (hVal (x.1, x.2, 0) ⟨hx.1, mem_univ _⟩).symm

/-- Each measured spatial derivative of a time jet has the same amplitude
as the label field's zeroth spatial order. -/
theorem unweightedSeminorm_timeJet_le_of_labelMixedJetBound {f : ℝ → Vec3 → E}
    {ℓ h D A : ℝ} {q p : ℕ} {C : ℕ → ℝ} (hT : 0 < T)
    (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hScale : ℓ * D ^ p ≤ 1)
    (profile : HierarchyTwistedProfile T k E)
    (hVal : ∀ x ∈ hierarchyProfileSlab T, profile.val.val.val x = f x.1 x.2.1)
    (hRaw : TerminalMixedJetBound 0 T q p D A C f)
    (hC : ∀ n, 0 ≤ C n) (n : ℕ) {i : ℕ} (hi : i ≤ q) :
    unweightedSeminorm False ℓ h n hT (timeJet hT i profile) ≤
      ((hierarchyAdmissibleWords (Fin 4) n).card * ∑ j ∈ range (n + 1), C j) * A := by
  let c (t : Icc (0 : ℝ) T) := slabTimeJet 0 T i f t
  have hSmooth := contDiffOn_labelField_of_eval profile hVal
  have hJet : HierarchyRelayCoefficientJets ℓ h n ((∑ j ∈ range (n + 1), C j) * A) c :=
    HierarchyRelayCoefficientJets.of_parent_power_bound (q := p) hℓ hD hA hScale
      (fun t => slabTimeJet_slice_smooth hT hSmooth i t.property)
      (fun j _ => hC j) (fun t j _ x => hRaw i hi j t t.property x)
  simpa only [mul_assoc] using
    unweightedSeminorm_le_of_labelCoefficientJets hT ℓ h n (timeJet hT i profile) c
      (fun t x => timeJet_eval_of_labelField hT profile hVal i t.property x) hJet

/-- The factorial time norm of a transported coefficient or residual
keeps the raw amplitude and has a fixed order-dependent constant. Let `profile` be a profile on
`[0, T]`, `0 < T ≤ 1`, whose value at `(t, a, s)` is `f t a` for a field `f` of time and label,
let `f` satisfy `TerminalMixedJetBound 0 T q p D A C` with `A ≥ 0`, `D ≥ 0` and nonnegative
constants, and let `0 ≤ ℓ` and `ℓ * D ^ p ≤ 1`. Then the time norm of order `q` of the profile,
built on the unweighted norm with the label length `ℓ` at the order `n`, is at most
`terminalLabelTimeSeminormCost C q n * A`, for every `n`. So the exponent of the amplitude does
not grow with the number of label derivatives. The coefficients and the residual of the parent
enter the time estimates of the expansion through this bound. The proof bounds each time
derivative by `unweightedSeminorm_timeJet_le_of_labelMixedJetBound` and uses that the weights
`T ^ i / i!` are at most `1`. -/
theorem unweighted_timeJetSeminorm_le_of_labelMixedJetBound {f : ℝ → Vec3 → E}
    {ℓ h D A : ℝ} {q p : ℕ} {C : ℕ → ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hScale : ℓ * D ^ p ≤ 1)
    (profile : HierarchyTwistedProfile T k E)
    (hVal : ∀ x ∈ hierarchyProfileSlab T, profile.val.val.val x = f x.1 x.2.1)
    (hRaw : TerminalMixedJetBound 0 T q p D A C f) (hC : ∀ n, 0 ≤ C n) (n : ℕ) :
    timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) profile ≤
      terminalLabelTimeSeminormCost C q n * A := by
  let B : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card * ∑ j ∈ range (n + 1), C j
  have hB : 0 ≤ B * A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => hC j)) hA
  have hWeight (i : ℕ) : terminalTimeJetWeight T i ≤ 1 := by
    have hi : (1 : ℝ) ≤ i.factorial := by
      exact_mod_cast (Nat.factorial_pos i : 0 < i.factorial)
    exact (div_le_one (by positivity)).mpr ((pow_le_one₀ hT.le hT₁).trans hi)
  rw [timeJetSeminorm_apply]
  calc
    _ ≤ ∑ _ ∈ range (q + 1), B * A := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_left
        (unweightedSeminorm_timeJet_le_of_labelMixedJetBound hT hℓ hD hA hScale
          profile hVal hRaw hC n (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        (terminalTimeJetWeight_pos hT i).le).trans (mul_le_of_le_one_left hB (hWeight i))
    _ = _ := by simp [terminalLabelTimeSeminormCost, B, mul_assoc, nsmul_eq_mul]

/-- The normalized transported covector gives the fast coefficient's mixed
time norm, with the carrier and phase losses made explicit together. Let `κ` be the profile of
the transported wave vector, with the values `f t a`, let `freq > 0` and let the phase length
be `h = freq ^ (-1 / 2)`. If the normalized wave vector `freq⁻¹ • f` satisfies
`TerminalMixedJetBound 0 T q p D A C` and `ℓ * D ^ p ≤ 1`, `T ≤ 1`, then the time norm of order
`q` of the coefficient `h⁻¹ ⟨κ, ·⟩` of the fast advection, unweighted at the order `n`, is at
most `terminalLabelTimeSeminormCost C q n * A * freq ^ (3 / 2)`. The factor `freq ^ (3 / 2)` is
`freq / h`: the size of the wave vector divided by the phase length, the cost of one phase
derivative in an advection. The proof writes the coefficient as a linear map of norm at most
`freq ^ (3 / 2)` applied to the normalized wave vector and uses
`unweighted_timeJetSeminorm_le_of_labelMixedJetBound`. -/
theorem scaledPhaseCoefficientProfile_unweighted_timeJetSeminorm_le
    {f : ℝ → Vec3 → Vec3} {ℓ h D A freq : ℝ} {q p : ℕ} {C : ℕ → ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hScale : ℓ * D ^ p ≤ 1) (hFreq : 0 < freq) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (κ : HierarchyTwistedProfile T k Vec3)
    (hVal : ∀ x ∈ hierarchyProfileSlab T, κ.val.val.val x = f x.1 x.2.1)
    (hRaw : TerminalMixedJetBound 0 T q p D A C (fun t x => freq⁻¹ • f t x))
    (hC : ∀ n, 0 ≤ C n) (n : ℕ) :
    timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) (scaledPhaseCoefficientProfile h κ) ≤
      terminalLabelTimeSeminormCost C q n * A * freq ^ (3 / 2 : ℝ) := by
  let factor := freq ^ (3 / 2 : ℝ)
  let L : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) := (h⁻¹ * freq) • innerSL ℝ
  let c (t : ℝ) (a : Vec3) := L (freq⁻¹ • f t a)
  have hfactor : 0 ≤ factor := Real.rpow_nonneg hFreq.le _
  have hEq : h⁻¹ * freq = factor := by
    rw [hWidth, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hFreq.le, inv_inv]
    change freq ^ (1 / 2 : ℝ) * freq = freq ^ (3 / 2 : ℝ)
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hFreq, Real.rpow_one]
  have hL : ‖L‖ ≤ factor := by
    apply L.opNorm_le_bound hfactor
    intro v
    change ‖(h⁻¹ * freq) • innerSL ℝ v‖ ≤ factor * ‖v‖
    rw [norm_smul, hEq, Real.norm_of_nonneg hfactor, innerSL_apply_norm]
  have hSmooth : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => freq⁻¹ • f t x))
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    (contDiffOn_labelField_of_eval κ hVal).const_smul _
  have hBound := hRaw.apply_clm hT hSmooth L
  have hMapped : TerminalMixedJetBound 0 T q p D (A * factor) C c := by
    intro i hi j t ht x
    refine (hBound i hi j t ht x).trans ?_
    calc
      _ ≤ (factor * C j) * A * D ^ (p * j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (hC j)) hA) (pow_nonneg hD _)
      _ = _ := by ring
  have hc (x : HierarchyProfilePoint) (hx : x ∈ hierarchyProfileSlab T) :
      (scaledPhaseCoefficientProfile h κ).val.val.val x = c x.1 x.2.1 := by
    rcases x with ⟨t, a, s⟩
    rw [scaledPhaseCoefficientProfile_apply h κ hx.1, hVal _ hx]
    change h⁻¹ • innerSL ℝ (f t a) = (h⁻¹ * freq) • innerSL ℝ (freq⁻¹ • f t a)
    rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hFreq.ne', mul_one]
  simpa only [mul_assoc] using unweighted_timeJetSeminorm_le_of_labelMixedJetBound
    hT hT₁ hℓ hD (mul_nonneg hA hfactor) hScale (scaledPhaseCoefficientProfile h κ) hc hMapped hC n

end HierarchyTwistedProfile

namespace InductiveEulerStage.OnSlab

open HierarchyTwistedProfile

/-- The exact parent residual in the selected mean source inherits its
transported mixed time bound at the fixed label length. For a stage restricted to a slab
`[0, T]`, `T ≤ 1`, the profile `d.residualProfile` is the residual of the stage read along its
flow, `(t, a) ↦ R(t, X(t, a))`. If this field satisfies `TerminalMixedJetBound 0 T q p D A C`
and `ℓ * D ^ p ≤ 1`, then the time norm of order `q` of the profile, unweighted at the order
`n`, is at most `terminalLabelTimeSeminormCost C q n * A`. This is the bound (2.2) of the
auxiliary note in the time norms. The residual of the parent enters the expansion only through
the mean source of level two, which is measured one time order lower. The statement is
`unweighted_timeJetSeminorm_le_of_labelMixedJetBound` for this profile. -/
theorem residualProfile_unweighted_timeJetSeminorm_le
    {P : InductiveEulerParameters} {j : ℕ} {activation T ℓ h D A : ℝ} {q p : ℕ} {C : ℕ → ℝ}
    {s : InductiveEulerStage P j activation} {hT : 0 < T} {k : Vec3} (d : s.OnSlab hT k)
    (hT₁ : T ≤ 1) (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hScale : ℓ * D ^ p ≤ 1)
    (hRaw : TerminalMixedJetBound 0 T q p D A C (fun t x => s.residual t (s.flow 0 t x)))
    (hC : ∀ n, 0 ≤ C n) (n : ℕ) :
    timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) d.residualProfile ≤
      terminalLabelTimeSeminormCost C q n * A :=
  unweighted_timeJetSeminorm_le_of_labelMixedJetBound hT hT₁ hℓ hD hA hScale
    d.residualProfile d.residualProfile_value hRaw hC n

end InductiveEulerStage.OnSlab

end

end TorusEuler
