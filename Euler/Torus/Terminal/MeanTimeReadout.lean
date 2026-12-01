/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanTimeReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhaseIndependentNorm
public import Euler.Torus.Hierarchy.PhysicalSolvers
public import Euler.Torus.Terminal.TimeGraphBounds
public import Euler.Torus.Terminal.TimeJet
public import Euler.Torus.Terminal.TimeJetNorms

/-!
# The mean of the hierarchy in the norms with time derivatives

The hierarchy selects the mean of the endpoint solve or its odd part, whose label norms are not
larger. `TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_raw`: for `T ≤ 1`, if
the time derivatives up to the order `q` of that mean have label norms at most `C`, the selected
mean has time norm of order `q` at most `(q + 1) * C`.
`TorusEuler.HierarchyTwistedProfile.meanSource_timeJet_labelNorm_le` goes the other way for the
source: a time derivative of order `i ≤ q` costs at most `q!/T^q` times the time norm.
`Euler.Torus.Terminal.MeanGain` and `Euler.Torus.Terminal.ScheduledMeanBounds` use them.

## Motivation

Section 2 of the auxiliary note on terminal smoothness measures the time derivatives of a
profile `f` by `J_q(f) = ∑_{i ≤ q} Tⁱ ‖∂ₜⁱf‖ / i!`, and states the mean estimate (2.3) in these
norms. The estimate itself is proved for the field on the label torus that the endpoint solve
returns, one time derivative at a time. How do bounds for the time derivatives of that field
give a bound in the norm `J_q(·)` for the mean that the hierarchy uses, and how is one time
derivative of the source recovered from `J_q(·)`? This module answers both. It serves the
auxiliary theorem on terminal smoothness.

## The idea

A mean and its source are profiles without phase, so their norm `‖·‖_[n]` is the label norm of
the field on the label torus, and a time derivative of the profile is the time derivative of
that field. The mean that the hierarchy selects is the mean of the endpoint solve or, when the
construction is kept odd, its odd part in the label. Taking the odd part commutes with time
derivatives and does not increase the label norms. Since `T ≤ 1`, every weight `Tⁱ / i!` is at
most one, so `J_q(·)` of the selected mean is at most `q + 1` times a common bound for the time
derivatives of the mean of the endpoint solve. In the other direction one term of the sum is at
most the sum: `‖∂ₜⁱf‖ ≤ (i! / T ^ i) J_q(f) ≤ (q! / T ^ q) J_q(f)` for `i ≤ q`. This is the cost
of extracting one time derivative that the note states.

## Main results

* **all** `TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_raw`: for every
  mean result `r` of the hierarchy on `[0, T]`, `T ≤ 1`: if the label norm of order `n` of the
  time derivatives of order `i ≤ q` of `r.rawMean` is at most `C`, then `timeJetSeminorm hT q`
  of the selected mean `r.output.B`, in the unweighted norm of order `n`, is at most
  `(q + 1) * C`.
* **all** `TorusEuler.HierarchyTwistedProfile.rawMean_timeJet_labelNorm_le`: for every mean
  result, the unweighted norm of order `n` of the time derivative of order `q` of the selected
  mean is at most the label norm of order `n` of the same time derivative of `r.rawMean`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.meanSource_timeJet_labelNorm_le`: for a profile
  `S` that equals its phase average, `T ≤ 1` and `i ≤ q`, the label norm of order `n` of the
  time derivative of order `i` of `S` is at most `q! / T ^ q` times `timeJetSeminorm hT q` of
  `S` in the unweighted norm of order `n`.
* **lemma** `TorusEuler.slabTimeJet_endpointTimeParityPart`: for a field that is smooth on
  `[0, T] × ℝ³`, the time derivative of order `q` of its parity part is the parity part of its
  time derivative of order `q`.

## Relations

The module uses the record `TorusEuler.HierarchyTwistedProfile.MeanResult`
(`Euler.Torus.Hierarchy.PhysicalSolvers`), whose field `meanSelection` says that the selected
mean is `rawMean` or its odd part; the identity between the profile norm and the label norm,
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_false_eq_labelWordNorm_of_phaseIndependent`
(`Euler.Torus.Hierarchy.PhaseIndependentNorm`); the bound for the odd part,
`TorusEuler.hierarchyFiniteLabelNorm_endpointParityPart_le`
(`Euler.Torus.Endpoint.PhysicalMeanParity`); and from this folder
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm` with
`TorusEuler.HierarchyTwistedProfile.norm_timeJet_le`. Later use:
`TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps` ends with
`selectedMean_timeJetSeminorm_le_of_raw`, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` uses
`meanSource_timeJet_labelNorm_le` for the source of the mean.

## What stays open

The bounds for the time derivatives of `rawMean` are a hypothesis here; they are proved in
`Euler.Torus.Terminal.MeanGain`. Nothing is said about the pressure of the mean. The factor
`q + 1` and the cost `q! / T ^ q` are not optimized.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- Taking the parity part of a velocity commutes with all within-slab time derivatives. In
detail: for a field `f` that is smooth on `[0, T] × ℝ³`, a sign `σ`, a time `t ∈ [0, T]` and a
point `x`, the time derivative of order `q` of `x ↦ (f(t, x) + σ f(t, -x)) / 2` is the same
combination of the time derivatives of order `q` of `f`. `rawMean_timeJet_labelNorm_le` uses it
with `σ = -1`, the odd part. The proof is an induction on `q`. -/
theorem slabTimeJet_endpointTimeParityPart {T : ℝ} (hT : 0 < T) {f : Velocity}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (σ : ℝ) (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) :
    slabTimeJet 0 T q (endpointTimeParityPart σ f) t x =
      endpointTimeParityPart σ (slabTimeJet 0 T q f) t x := by
  induction q generalizing t with
  | zero =>
      rw [slabTimeJet_zero (E := Vec3) 0 T f]
      simp only [slabTimeJet, iteratedDerivWithin_zero]
  | succ n ih =>
      rw [slabTimeJet_succ]
      have hDer := derivWithin_congr
        (fun r hr => ih hr) (ih ht)
      rw [hDer, derivWithin_endpointTimeParityPart hT (slabTimeJet_smooth hT hf n) ht,
        endpointTimeParityPart]
      exact congrArg (fun g => endpointParityPart σ g x)
        (funext fun y => (slabTimeJet_succ 0 T n f t y).symm)

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ S : HierarchyTwistedProfile T k Vec3} {hT : 0 < T} {d : MeanCoefficients G M}

local notation "I" => Icc (0 : ℝ) T

/-- A time derivative of the selected mean is not larger than the same time derivative of the
mean of the endpoint solve. In detail: for a mean result `r` of the hierarchy, `ℓ ≥ 0` and all
`n`, `q`, the unweighted norm of order `n` of the time derivative of order `q` of the profile
`r.output.B` is at most the label norm of order `n` of the time derivative of order `q` of the
field `r.rawMean` on `[0, T]`. `selectedMean_timeJetSeminorm_le_of_raw` sums this over the time
orders. The proof uses that the mean does not depend on the phase, so its norm is a label
norm, and that it is `r.rawMean` or its odd part, whose time derivatives are the odd parts of
those of `r.rawMean` and have label norms that are not larger. -/
theorem rawMean_timeJet_labelNorm_le (r : MeanResult hT G M κ S d)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (n q : ℕ) :
    unweightedSeminorm False ℓ h n hT (timeJet hT q r.output.B) ≤
      hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
        (fun (t : I) => slabTimeJet 0 T q r.rawMean t) := by
  have hAvg : HierarchyPeriodicProfile.profilePhaseAverage hT r.output.B.val = r.output.B.val :=
    congrArg Subtype.val r.output.average_B
  have hPhase :=
    HierarchyPeriodicProfile.phaseIndependent_of_profilePhaseAverage_eq_self hT r.output.B.val hAvg
  rw [unweightedSeminorm_false_eq_labelWordNorm_of_phaseIndependent hT ℓ h n _
    (timeJet_phaseIndependent hT r.output.B hPhase q)]
  rcases r.meanSelection with hRaw | hOdd
  · have hEq : (fun (t : I) a => (timeJet hT q r.output.B).val.val.val (t,a,0)) =
        (fun (t : I) => slabTimeJet 0 T q r.rawMean t) := by
      funext t a
      rw [timeJet_apply hT q r.output.B t.property]
      exact iteratedDerivWithin_congr (fun s hs => hRaw s hs a) t.property
    rw [hEq]
  · have hEq : (fun (t : I) a => (timeJet hT q r.output.B).val.val.val (t,a,0)) =
        (fun (t : I) => endpointTimeParityPart (-1) (slabTimeJet 0 T q r.rawMean) t) := by
      funext t a
      rw [timeJet_apply hT q r.output.B t.property,
        ← slabTimeJet_endpointTimeParityPart hT r.rawMean_smooth (-1) q t.property a]
      exact iteratedDerivWithin_congr (fun s hs => hOdd s hs a) t.property
    rw [hEq]
    exact hierarchyFiniteLabelNorm_endpointParityPart_le
      (f := fun (t : I) => slabTimeJet 0 T q r.rawMean t)
      (fun t => slabTimeJet_slice_smooth hT r.rawMean_smooth q t.property)
      False ℓ n (sign := -1) (by norm_num)
      (fun w _ => (bddAbove_endpointLabelWord_of_smooth_periodic hT hℓ
        (slabTimeJet_smooth hT r.rawMean_smooth q)
        (fun _ ht => slabTimeJet_periodic r.rawMean_periodic q ht) w).1)

/-- A common bound on the raw mean time slices gives the factorial norm of
the very same mean selected by the hierarchy. In detail: let `r` be a mean result of the
hierarchy on `[0, T]` with `T ≤ 1`, and let `ℓ ≥ 0` and `C ≥ 0`. If for every `i ≤ q` the label
norm of order `n` of the time derivative of order `i` of `r.rawMean` is at most `C`, then
`timeJetSeminorm hT q` of the selected mean `r.output.B`, in the unweighted norm of order `n`, is
at most `(q + 1) * C`. This is the last step of
`selectedMean_timeJetSeminorm_le_of_holderCaps`. The proof bounds each of the `q + 1` terms of
the norm by `rawMean_timeJet_labelNorm_le`; the weights `T ^ i / i!` are at most one. -/
theorem selectedMean_timeJetSeminorm_le_of_raw (r : MeanResult hT G M κ S d)
    (hT₁ : T ≤ 1) {ℓ h C : ℝ} (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (n q : ℕ)
    (hRaw : ∀ i ≤ q, hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
      (fun (t : I) => slabTimeJet 0 T i r.rawMean t) ≤ C) :
    timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) r.output.B ≤ ((q : ℝ) + 1) * C := by
  rw [timeJetSeminorm_apply]
  calc
    _ ≤ ∑ i ∈ Finset.range (q + 1), C := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : terminalTimeJetWeight T i ≤ 1 := by
        apply (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos i))).mpr
        exact (pow_le_one₀ hT.le hT₁).trans (by exact_mod_cast Nat.factorial_pos i)
      exact (mul_le_mul_of_nonneg_left
        ((rawMean_timeJet_labelNorm_le r hℓ (h := h) n i).trans (hRaw i
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (terminalTimeJetWeight_pos hT i).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hC)
    _ = _ := by simp [nsmul_eq_mul]

/-- Extract any fixed source derivative from the factorial mixed norm with
one constant at the prescribed time order. In detail: let `S` be a profile that equals its
phase average, on `[0, T]` with `T ≤ 1`. For every `i ≤ q`, the label norm of order `n` of the
time derivative of order `i` of the field `S (t, a, 0)` is at most `q! * T⁻¹ ^ q` times
`timeJetSeminorm hT q` of `S` in the unweighted norm of order `n`. The note states this cost of
extracting a time derivative; `ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` uses
it for the source of the mean. The proof applies `norm_timeJet_le` and bounds `i! * T⁻¹ ^ i` by
`q! * T⁻¹ ^ q`. -/
theorem meanSource_timeJet_labelNorm_le {q : ℕ} (hT₁ : T ≤ 1) {ℓ h : ℝ} (n : ℕ)
    (hS : (twistedHierarchyOperators hT G M κ).average S = S)
    (i : ℕ) (hi : i ≤ q) :
    hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
      (fun (t : I) => slabTimeJet 0 T i (fun r a => S.val.val.val (r,a,0)) t) ≤
      (q.factorial : ℝ) * T⁻¹ ^ q * timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) S := by
  have hAvg : HierarchyPeriodicProfile.profilePhaseAverage hT S.val = S.val := congrArg Subtype.val hS
  have hPhase := HierarchyPeriodicProfile.phaseIndependent_of_profilePhaseAverage_eq_self hT S.val hAvg
  have hEq : (fun (t : I) a => (timeJet hT i S).val.val.val (t,a,0)) =
      (fun (t : I) => slabTimeJet 0 T i (fun r a => S.val.val.val (r,a,0)) t) := by
    funext t a
    exact timeJet_apply hT i S t.property (a,0)
  rw [← hEq, ← unweightedSeminorm_false_eq_labelWordNorm_of_phaseIndependent hT ℓ h n _
    (timeJet_phaseIndependent hT S hPhase i)]
  refine (norm_timeJet_le hT hi _ S).trans ?_
  have hF : (i.factorial : ℝ) ≤ q.factorial := by
    exact_mod_cast Nat.monotone_factorial hi
  have hI : T⁻¹ ^ i ≤ T⁻¹ ^ q := pow_le_pow_right₀ ((one_le_inv₀ hT).mpr hT₁) hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul hF hI (by positivity) (Nat.cast_nonneg _))
    (apply_nonneg _ _)

end HierarchyTwistedProfile
end
end TorusEuler
