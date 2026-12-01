/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.GradInvSpec
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import PDE.Analysis.Complex.Definitions

/-!
# Pairing the mild formula with a family of functionals: exchange of the two integrals

The gradient part of the free solution is an integral over `τ > 0` of propagated right sides, and to
test it against a field a pairing must be moved inside this integral. The main result is
`Breakdown.Cert.Internal.SlicePairingSwap.circlePairing_gradInv`: if `IsSlicePairingBound Φ C R`,
then `circlePairing Φ (gradInv P f) = ∫_{τ>0} ∫ Φ(σ + τ/P, slicePropagator τ (f(σ))) dσ dτ`.
`NavierStokes.Unforced.Cert.FreeTransportMild` uses it with
`Breakdown.Cert.Internal.SlicePairingSwap.integral_swap_kernelPairing`, which exchanges the
integrals in `τ` and in the time `σ`.

## Motivation

The gradient part of the solution of the free problem is an integral over `τ > 0` of
propagated right sides, with values in `L²` of the circle of times. To test it against a field
on `ℝ × ℝ³` one has to move a pairing in space and time inside this integral and then exchange
the integrals in `τ` and in the time `σ`. This module proves both steps for a general family of
functionals. It serves the free problem in the fixed point argument that leads from a
certificate, in either form, to a weak profile (question `unforced`); the chains certificate
and cell reach it.

## The idea

Let `Φ(r, h)` be real, jointly continuous in the time `r` and in `h` in `Freq.X`, linear in
`h`, bounded by `C ‖h‖`, and zero for `|r| > R`. Then `g ↦ ∫ Φ(σ, g(σ)) dσ` over the real line
is a bounded linear functional on `HH`: only `σ` in `[-R, R]` contribute, and the `L¹` norm of
`g` over that interval is at most `(⌈2R⌉ + 1) ‖g‖`. A bounded functional commutes with the
integral that defines `gradInv P f`, which gives a double integral of
`Φ(σ + τ/P, slicePropagator τ (f(σ)))` over `τ > 0` and `σ`. The integrand is bounded by `C`
times the kernel of the propagator, which is integrable in `τ`, times `‖f(σ)‖`, so the theorem
of Fubini exchanges the two integrals.

## Main results

* **definition** `Breakdown.Cert.Internal.SlicePairingSwap.IsSlicePairingBound`: the
  properties of `Φ` listed above, with the constants `C ≥ 0` and `R`.
* **definition** `Breakdown.Cert.Internal.SlicePairingSwap.circlePairing`: the number
  `∫ Φ(σ, g(σ)) dσ` over the real line, for `g` in `HH` read as a function of period one.
* **general lemma** `Breakdown.Cert.Internal.SlicePairingSwap.abs_circlePairing_le`:
  `|circlePairing Φ g| ≤ C (⌈2R⌉ + 1) ‖g‖`.
* **general lemma** `Breakdown.Cert.Internal.SlicePairingSwap.circlePairing_gradInv`:
  `circlePairing Φ (gradInv P f) = ∫_{τ>0} ∫ Φ(σ + τ/P, slicePropagator τ (f(σ))) dσ dτ`.
* **general lemma** `Breakdown.Cert.Internal.SlicePairingSwap.integral_swap_kernelPairing`: the
  double integral equals the one with the order of `τ` and `σ` exchanged.
* **general lemma** `Breakdown.Cert.Internal.SlicePairingSwap.integrable_kernelPairing`: the
  integrand is integrable on the product of `(0, ∞)` and the real line.
* **general lemma** `Breakdown.Cert.Internal.SlicePairingSwap.integral_norm_coe_le`: for `g` in `HH`
  and `b ≤ a + ℓ`, `∫_a^b ‖g(σ)‖ dσ ≤ (⌈ℓ⌉ + 1) ‖g‖`.

The other 18 public declarations are measurability, linearity and pointwise identities used in
these proofs.

## Relations

The module uses `Breakdown.Cert.gradInv_spec`, `Breakdown.Cert.integrable_propagatorIntegrand`
and the kernel bound `Breakdown.Cert.GradInv.Internal.norm_slicePropagator_op_le` of
`NavierStokes.Unforced.Cert.GradInvSpec`. `NavierStokes.Unforced.Cert.FreeTransportMild`
applies the two main lemmas to `Φ(r, h) = ∫ ⟨velocity h, ψ(r)⟩` for a continuous compactly
supported field `ψ`.

## What stays open

Nothing: the lemmas are proved as stated, for every family `Φ` with these properties.
-/

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.SlicePairingSwap

/-- The proposition that `Φ(r, h)` is continuous in `(r, h)`, linear in `h`, bounded by `C ‖h‖` and
zero for `r` outside `[-R, R]`. Here `r` is a time, `h` is in `Freq.X` and `C ≥ 0`. -/
def IsSlicePairingBound (Φ : ℝ → Freq.X → ℝ) (C R : ℝ) : Prop :=
  Continuous (fun p : ℝ × Freq.X => Φ p.1 p.2) ∧ 0 ≤ C ∧
    (∀ r h h', Φ r (h + h') = Φ r h + Φ r h') ∧ (∀ r (c : ℝ) h, Φ r (c • h) = c * Φ r h) ∧
    (∀ r h, |Φ r h| ≤ C * ‖h‖) ∧ ∀ r h, r ∉ Icc (-R) R → Φ r h = 0

theorem lintegral_Ioc_nat (F : UnitAddCircle → ℝ≥0∞) (t : ℝ) (m : ℕ) :
    ∫⁻ σ in Ioc t (t + m), F (σ : UnitAddCircle) = m * ∫⁻ s, F s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hu : Ioc t (t + ((m + 1 : ℕ) : ℝ)) = Ioc t (t + m) ∪ Ioc (t + m) (t + m + 1) := by
      rw [Nat.cast_succ, ← add_assoc]
      exact (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [hu, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ih,
      AddCircle.lintegral_preimage 1 (t + m) F]
    push_cast
    ring

theorem lintegral_Icc_le (F : UnitAddCircle → ℝ≥0∞) {a b ℓ : ℝ} (h : b ≤ a + ℓ) :
    ∫⁻ σ in Icc a b, F (σ : UnitAddCircle) ≤ ((⌈ℓ⌉₊ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s, F s := by
  rw [← lintegral_Ioc_nat F (a - 1)]
  refine lintegral_mono_set fun x hx => ⟨by linarith [hx.1], ?_⟩
  have h1 : ℓ ≤ (⌈ℓ⌉₊ : ℝ) := Nat.le_ceil ℓ
  push_cast
  linarith [hx.2]

set_option maxHeartbeats 1000000 in
theorem lintegral_enorm_le (g : HH) :
    ∫⁻ s, ENNReal.ofReal ‖(g : UnitAddCircle → HBar) s‖ ≤ ENNReal.ofReal ‖g‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := (volume : Measure UnitAddCircle)) (by norm_num) (Lp.aestronglyMeasurable g)
  rw [AddCircle.measure_univ, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)] at h
  have e1 : ∫⁻ s, ENNReal.ofReal ‖(g : UnitAddCircle → HBar) s‖ = eLpNorm (g : UnitAddCircle → HBar) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
    exact lintegral_congr fun s => ofReal_norm _
  have e2 : eLpNorm (g : UnitAddCircle → HBar) 2 volume = ENNReal.ofReal ‖g‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  rw [e1, ← e2, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
  exact h

theorem stronglyMeasurable_coe (g : HH) :
    StronglyMeasurable (fun σ : ℝ => (g : UnitAddCircle → HBar) (σ : UnitAddCircle)) :=
  (Lp.stronglyMeasurable g).comp_measurable (AddCircle.continuous_mk' (1 : ℝ)).measurable

theorem integrableOn_norm_coe (g : HH) (a b : ℝ) :
    IntegrableOn (fun σ : ℝ => ‖(g : UnitAddCircle → HBar) (σ : UnitAddCircle)‖) (Icc a b) := by
  refine ⟨(stronglyMeasurable_coe g).norm.aestronglyMeasurable, ?_⟩
  show ∫⁻ σ in Icc a b, ‖‖(g : UnitAddCircle → HBar) (σ : UnitAddCircle)‖‖ₑ < ⊤
  have e : ∫⁻ σ in Icc a b, ‖‖(g : UnitAddCircle → HBar) (σ : UnitAddCircle)‖‖ₑ =
      ∫⁻ σ in Icc a b, ENNReal.ofReal ‖(g : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ :=
    lintegral_congr fun σ => (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (norm_norm _))
  rw [e]
  refine (lintegral_Icc_le (fun s => ENNReal.ofReal ‖(g : UnitAddCircle → HBar) s‖) (ℓ := b - a)
    (by linarith)).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ((lintegral_enorm_le g).trans_lt ENNReal.ofReal_lt_top)

set_option maxHeartbeats 1000000 in
/-- For `g` in `HH` and `b ≤ a + ℓ`, `∫_a^b ‖g(σ)‖ dσ ≤ (⌈ℓ⌉ + 1) ‖g‖`. -/
theorem integral_norm_coe_le (g : HH) {a b ℓ : ℝ} (h : b ≤ a + ℓ) :
    ∫ σ in Icc a b, ‖(g : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ ≤ ((⌈ℓ⌉₊ + 1 : ℕ) : ℝ) * ‖g‖ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => norm_nonneg _)
    (stronglyMeasurable_coe g).norm.aestronglyMeasurable]
  have h1 := (lintegral_Icc_le (fun s => ENNReal.ofReal ‖(g : UnitAddCircle → HBar) s‖) h).trans
    (mul_le_mul_of_nonneg_left (lintegral_enorm_le g) zero_le)
  have h2 : (((⌈ℓ⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ‖g‖).toReal = ((⌈ℓ⌉₊ + 1 : ℕ) : ℝ) * ‖g‖ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_natCast]
  rw [← h2]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1

/-- The number `∫ Φ(σ, g(σ)) dσ` over the real line, for `g` in `HH` read as a function of period
one. -/
def circlePairing (Φ : ℝ → Freq.X → ℝ) (g : HH) : ℝ :=
  ∫ σ : ℝ, Φ σ ((g : UnitAddCircle → HBar) (σ : UnitAddCircle))

variable {Φ : ℝ → Freq.X → ℝ} {C R : ℝ}

theorem integrable_pairing (hΦ : IsSlicePairingBound Φ C R) (g : HH) :
    Integrable (fun σ : ℝ => Φ σ ((g : UnitAddCircle → HBar) (σ : UnitAddCircle))) := by
  have hm : AEStronglyMeasurable (fun σ : ℝ => Φ σ ((g : UnitAddCircle → HBar) (σ : UnitAddCircle))) volume :=
    (hΦ.1.comp_stronglyMeasurable (stronglyMeasurable_id.prodMk (stronglyMeasurable_coe g))).aestronglyMeasurable
  refine Integrable.mono' (IntegrableOn.integrable_indicator ((integrableOn_norm_coe g (-R) R).const_mul C) measurableSet_Icc)
    hm (ae_of_all _ fun σ => ?_)
  by_cases hσ : σ ∈ Icc (-R) R
  · rw [indicator_of_mem hσ, Real.norm_eq_abs]
    exact hΦ.2.2.2.2.1 σ _
  · rw [indicator_of_notMem hσ, hΦ.2.2.2.2.2 σ _ hσ, norm_zero]

theorem circlePairing_add (hΦ : IsSlicePairingBound Φ C R) (g g' : HH) :
    circlePairing Φ (g + g') = circlePairing Φ g + circlePairing Φ g' := by
  have e : ∀ᵐ σ : ℝ, ((g + g' : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle) =
      (g : UnitAddCircle → HBar) σ + (g' : UnitAddCircle → HBar) σ :=
    (ae_coe_iff (fun t => ((g + g' : HH) : UnitAddCircle → HBar) t =
      (g : UnitAddCircle → HBar) t + (g' : UnitAddCircle → HBar) t)).1 (Lp.coeFn_add g g')
  unfold circlePairing
  refine (integral_congr_ae ?_).trans (integral_add (integrable_pairing hΦ g) (integrable_pairing hΦ g'))
  filter_upwards [e] with σ hσ
  exact (congrArg (Φ σ) hσ).trans (hΦ.2.2.1 σ _ _)

theorem circlePairing_smul (hΦ : IsSlicePairingBound Φ C R) (c : ℝ) (g : HH) :
    circlePairing Φ (c • g) = c * circlePairing Φ g := by
  have e : ∀ᵐ σ : ℝ, ((c • g : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle) = c • (g : UnitAddCircle → HBar) σ :=
    (ae_coe_iff (fun t => ((c • g : HH) : UnitAddCircle → HBar) t = c • (g : UnitAddCircle → HBar) t)).1
      (Lp.coeFn_smul c g)
  unfold circlePairing
  refine (integral_congr_ae ?_).trans (integral_const_mul c _)
  filter_upwards [e] with σ hσ
  exact (congrArg (Φ σ) hσ).trans (hΦ.2.2.2.1 σ c _)

set_option maxHeartbeats 1000000 in
/-- If `IsSlicePairingBound Φ C R` holds, then `|circlePairing Φ g| ≤ C (⌈2R⌉ + 1) ‖g‖` for every
`g` in `HH`. Here `circlePairing Φ g` is `∫ Φ(σ, g(σ)) dσ` over the real line.
`IsSlicePairingBound Φ C R` says that `Φ(r, h)` is continuous, linear in `h`, bounded by `C ‖h‖` and
zero for `r` outside `[-R, R]`. -/
theorem abs_circlePairing_le (hΦ : IsSlicePairingBound Φ C R) (g : HH) :
    |circlePairing Φ g| ≤ C * ((⌈2 * R⌉₊ + 1 : ℕ) : ℝ) * ‖g‖ := by
  rw [← Real.norm_eq_abs]
  unfold circlePairing
  have hb := IntegrableOn.integrable_indicator ((integrableOn_norm_coe g (-R) R).const_mul C) measurableSet_Icc
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun σ => ?_)).trans ?_
  · by_cases hσ : σ ∈ Icc (-R) R
    · rw [indicator_of_mem hσ, Real.norm_eq_abs]
      exact hΦ.2.2.2.2.1 σ _
    · rw [indicator_of_notMem hσ, hΦ.2.2.2.2.2 σ _ hσ, norm_zero]
  rw [integral_indicator measurableSet_Icc, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_coe_le g (ℓ := 2 * R) (by linarith)) hΦ.2.1

def circlePairingCLM (hΦ : IsSlicePairingBound Φ C R) : HH →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := circlePairing Φ
      map_add' := circlePairing_add hΦ
      map_smul' := fun c g => (circlePairing_smul hΦ c g).trans (smul_eq_mul c _).symm }
    (C * ((⌈2 * R⌉₊ + 1 : ℕ) : ℝ)) fun g => (Real.norm_eq_abs _).trans_le (abs_circlePairing_le hΦ g)

theorem circlePairingCLM_apply (hΦ : IsSlicePairingBound Φ C R) (g : HH) :
    circlePairingCLM hΦ g = circlePairing Φ g := rfl

theorem propagatorIntegrand_apply_ae (P : ℝ) (f : HH) (τ : ℝ) :
    ∀ᵐ t : UnitAddCircle, ((propagatorIntegrand P f τ : HH) : UnitAddCircle → HBar) t =
      slicePropagator τ (((shiftLp (-(τ / P)) f : HH) : UnitAddCircle → HBar) t) :=
  ContinuousLinearMap.coeFn_compLpL (slicePropagator τ) (shiftLp (-(τ / P)) f)

set_option maxHeartbeats 1000000 in
theorem coe_propagatorIntegrand_ae (P : ℝ) (f : HH) (τ : ℝ) :
    ∀ᵐ σ : ℝ, ((propagatorIntegrand P f τ : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle) =
      slicePropagator τ ((f : UnitAddCircle → HBar) ((σ - τ / P : ℝ) : UnitAddCircle)) := by
  have h1 := propagatorIntegrand_apply_ae P f τ
  have h2 := coeFn_shift (-(τ / P)) f
  have h3 := (ae_coe_iff (fun t : UnitAddCircle =>
    ((propagatorIntegrand P f τ : HH) : UnitAddCircle → HBar) t =
      slicePropagator τ (((shiftLp (-(τ / P)) f : HH) : UnitAddCircle → HBar) t) ∧
    ((shiftLp (-(τ / P)) f : HH) : UnitAddCircle → HBar) t =
      (f : UnitAddCircle → HBar) (t + ((-(τ / P) : ℝ) : UnitAddCircle)))).1 (h1.and h2)
  filter_upwards [h3] with σ hσ
  refine hσ.1.trans ?_
  refine congrArg (slicePropagator τ) (hσ.2.trans ?_)
  rw [sub_eq_add_neg, AddCircle.coe_add]

theorem circlePairing_propagatorIntegrand (P : ℝ) (f : HH) (τ : ℝ) :
    circlePairing Φ (propagatorIntegrand P f τ) =
      ∫ σ : ℝ, Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))) := by
  have e1 : circlePairing Φ (propagatorIntegrand P f τ) =
      ∫ σ : ℝ, Φ σ (slicePropagator τ ((f : UnitAddCircle → HBar) ((σ - τ / P : ℝ) : UnitAddCircle))) := by
    unfold circlePairing
    refine integral_congr_ae ?_
    filter_upwards [coe_propagatorIntegrand_ae P f τ] with σ hσ
    exact congrArg (Φ σ) hσ
  have e2 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun σ : ℝ => Φ σ (slicePropagator τ ((f : UnitAddCircle → HBar) ((σ - τ / P : ℝ) : UnitAddCircle)))) (τ / P)
  refine e1.trans (e2.symm.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)))
  show Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) ((σ + τ / P - τ / P : ℝ) : UnitAddCircle))) = _
  rw [add_sub_cancel_right]

/-- A bounded family of functionals `Φ` can be moved inside the integral that defines `gradInv P f`.
If `IsSlicePairingBound Φ C R` holds, then `circlePairing Φ (gradInv P f) = ∫_{τ>0} ∫ Φ(σ + τ/P,
slicePropagator τ (f(σ))) dσ dτ`. The proof makes `circlePairing Φ` a bounded linear functional on
`HH` (`circlePairingCLM`), which commutes with the integral of `Breakdown.Cert.gradInv_spec`, and
computes it on each integrand by `circlePairing_propagatorIntegrand`. -/
theorem circlePairing_gradInv (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) :
    circlePairing Φ (gradInv P f) =
      ∫ τ in Ioi (0 : ℝ), ∫ σ : ℝ, Φ (σ + τ / P)
        (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))) := by
  have h1 : circlePairingCLM hΦ (gradInv P f) =
      circlePairingCLM hΦ (∫ τ in Ioi (0 : ℝ), propagatorIntegrand P f τ) :=
    congrArg (circlePairingCLM hΦ) (gradInv_spec P f)
  have h2 := (circlePairingCLM hΦ).integral_comp_comm (integrable_propagatorIntegrand P f)
  refine (circlePairingCLM_apply hΦ _).symm.trans (h1.trans (h2.symm.trans ?_))
  exact integral_congr_ae (ae_of_all _ fun τ =>
    (circlePairingCLM_apply hΦ _).trans (circlePairing_propagatorIntegrand P f τ))

theorem stronglyMeasurable_shifted (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) (τ : ℝ) :
    StronglyMeasurable (fun σ : ℝ =>
      Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))) :=
  hΦ.1.comp_stronglyMeasurable
    ((continuous_id.add continuous_const).stronglyMeasurable.prodMk
      ((slicePropagator τ).continuous.comp_stronglyMeasurable (stronglyMeasurable_coe f)))

theorem continuous_shifted_max (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) (σ ε : ℝ)
    (hε : 0 < ε) :
    Continuous (fun τ : ℝ => Φ (σ + max τ ε / P)
      (slicePropagator (max τ ε) ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))) := by
  have hm : Continuous (fun τ : ℝ => max τ ε) := continuous_id.max continuous_const
  have hS : Continuous (fun τ : ℝ => slicePropagator (max τ ε) ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))) :=
    (GradInv.Internal.continuousOn_slicePropagator _).comp_continuous hm
      fun τ => lt_of_lt_of_le hε (le_max_right τ ε)
  exact hΦ.1.comp ((continuous_const.add (hm.div_const P)).prodMk hS)

theorem aestronglyMeasurable_kernelPairing (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) :
    AEStronglyMeasurable (Function.uncurry fun τ σ : ℝ =>
      Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hn : ∀ n : ℕ, AEStronglyMeasurable (Function.uncurry fun τ σ : ℝ =>
      Φ (σ + max τ (1 / ((n : ℝ) + 1)) / P)
        (slicePropagator (max τ (1 / ((n : ℝ) + 1))) ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := fun n =>
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun σ => continuous_shifted_max hΦ P f σ _ Nat.one_div_pos_of_nat)
      (fun τ => stronglyMeasurable_shifted hΦ P f (max τ (1 / ((n : ℝ) + 1))))).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hn ?_
  have hpos : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), 0 < p.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => ae_of_all _ fun _ => hτ)
  filter_upwards [hpos] with p hp
  refine tendsto_const_nhds.congr' ?_
  have hN := (exists_nat_one_div_lt hp).choose_spec
  filter_upwards [eventually_ge_atTop (exists_nat_one_div_lt hp).choose] with n hn
  have hle : 1 / ((n : ℝ) + 1) ≤ p.1 := by
    refine le_trans ?_ hN.le
    gcongr
  show Φ (p.2 + p.1 / P) (slicePropagator p.1 ((f : UnitAddCircle → HBar) (p.2 : UnitAddCircle))) =
    Φ (p.2 + max p.1 (1 / ((n : ℝ) + 1)) / P)
      (slicePropagator (max p.1 (1 / ((n : ℝ) + 1))) ((f : UnitAddCircle → HBar) (p.2 : UnitAddCircle)))
  rw [max_eq_left hle]

set_option maxHeartbeats 1000000 in
theorem lintegral_kernelPairing_le (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) {τ : ℝ}
    (hτ : 0 < τ) :
    ∫⁻ σ : ℝ, ‖Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))‖ₑ ≤
      ENNReal.ofReal (C * GradInv.Internal.kernel τ) *
        (((⌈2 * R⌉₊ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s, ENNReal.ofReal ‖(f : UnitAddCircle → HBar) s‖) := by
  have hpt : ∀ σ : ℝ, ‖Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))‖ₑ ≤
      (Icc (-R - τ / P) (R - τ / P)).indicator (fun σ => ENNReal.ofReal (C * GradInv.Internal.kernel τ) *
        ENNReal.ofReal ‖(f : UnitAddCircle → HBar) (σ : UnitAddCircle)‖) σ := by
    intro σ
    by_cases hσ : σ ∈ Icc (-R - τ / P) (R - τ / P)
    · rw [indicator_of_mem hσ]
      have hr : ‖Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))‖ ≤
          C * GradInv.Internal.kernel τ * ‖(f : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ := by
        rw [Real.norm_eq_abs, mul_assoc]
        refine (hΦ.2.2.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hΦ.2.1)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (GradInv.Internal.norm_slicePropagator_op_le hτ) (norm_nonneg _))
      calc ‖Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))‖ₑ
          = ENNReal.ofReal ‖Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (C * GradInv.Internal.kernel τ * ‖(f : UnitAddCircle → HBar) (σ : UnitAddCircle)‖) :=
            ENNReal.ofReal_le_ofReal hr
        _ = ENNReal.ofReal (C * GradInv.Internal.kernel τ) *
              ENNReal.ofReal ‖(f : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ :=
            ENNReal.ofReal_mul (mul_nonneg hΦ.2.1 (GradInv.Internal.kernel_pos hτ).le)
    · rw [indicator_of_notMem hσ, hΦ.2.2.2.2.2 _ _ ?_, eNorm_zero]
      intro h
      exact hσ ⟨by linarith [h.1], by linarith [h.2]⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (lintegral_Icc_le (fun s => ENNReal.ofReal ‖(f : UnitAddCircle → HBar) s‖) (ℓ := 2 * R)
    (by linarith)) zero_le

/-- If `IsSlicePairingBound Φ C R` holds, `(τ, σ) ↦ Φ(σ + τ/P, slicePropagator τ (f(σ)))` is
integrable on the product of `(0, ∞)` and the real line. Here `f` is in `HH`, read as a function of
period one. `IsSlicePairingBound Φ C R` says that `Φ(r, h)` is continuous, linear in `h`, bounded by
`C ‖h‖` and zero for `r` outside `[-R, R]`. -/
theorem integrable_kernelPairing (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) :
    Integrable (Function.uncurry fun τ σ : ℝ =>
      Φ (σ + τ / P) (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm := aestronglyMeasurable_kernelPairing hΦ P f
  refine ⟨hm, ?_⟩
  have hB : ((⌈2 * R⌉₊ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s, ENNReal.ofReal ‖(f : UnitAddCircle → HBar) s‖ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ((lintegral_enorm_le f).trans_lt ENNReal.ofReal_lt_top)
  show ∫⁻ p, ‖Function.uncurry (fun τ σ : ℝ => Φ (σ + τ / P)
    (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))) p‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) < ⊤
  rw [lintegral_prod _ hm.eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun τ hτ => lintegral_kernelPairing_le hΦ P f hτ))) ?_
  rw [lintegral_mul_const' _ _ hB.ne]
  exact ENNReal.mul_lt_top ((GradInv.Internal.integrableOn_kernel.const_mul C).lintegral_lt_top) hB

/-- If `IsSlicePairingBound Φ C R` holds, the integrals over `τ > 0` and over `σ` in `ℝ` of
`Φ(σ + τ/P, slicePropagator τ (f(σ)))` can be exchanged. That is,
`∫_{τ>0} ∫ Φ(σ + τ/P, slicePropagator τ (f(σ))) dσ dτ` equals the same integral with `dτ dσ`, for
`f` in `HH` read as a function of period one. `IsSlicePairingBound Φ C R` says that `Φ(r, h)` is
continuous, linear in `h`, bounded by `C ‖h‖` and zero for `r` outside `[-R, R]`. -/
theorem integral_swap_kernelPairing (hΦ : IsSlicePairingBound Φ C R) (P : ℝ) (f : HH) :
    ∫ τ in Ioi (0 : ℝ), ∫ σ : ℝ, Φ (σ + τ / P)
        (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))) =
      ∫ σ : ℝ, ∫ τ in Ioi (0 : ℝ), Φ (σ + τ / P)
        (slicePropagator τ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))) :=
  integral_integral_swap (integrable_kernelPairing hΦ P f)

end Internal.SlicePairingSwap

end Breakdown.Cert
