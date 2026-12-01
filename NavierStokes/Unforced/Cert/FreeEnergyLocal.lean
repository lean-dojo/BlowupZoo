/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.Cert.HalfOrderGraphMem
public import NavierStokes.Unforced.Cert.FreeInv
import PDE.Analysis.MeasureTheory.LpNorm
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.InnerProduct
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Scalar.Powers

/-!
# The energy identity of the free problem between two times

A bound for the supremum in time of `‖∇u(σ)‖`, for the free solution `u`, needs an energy identity
between two arbitrary times. The main result is `Breakdown.Cert.freeEnergyLocalHolds_of`: if four
propositions on the free problem hold, there is a continuous `y` of period one with
`y(σ) = ‖gradPart (u(σ))‖²` almost everywhere that satisfies the identity. The identity is
`(1/(2P)) (y(b) - y(a)) = ∫_a^b (⟨f, k⟩ - ‖k‖² - y/4) dσ` with `u = freeInv P f` and
`k = secondPart u`, and `NavierStokes.Unforced.Cert.Main` and
`NavierStokes.Unforced.Cert.ExtendedMain` use it.

## Motivation

The fixed point argument needs the supremum in time of `‖∇u(σ)‖` for the solution `u` of the
free linear problem, and the estimate of the free problem controls only integrals over a
period. The bridge is an energy identity between two arbitrary times, which requires a
continuous representative of `σ ↦ ‖∇u(σ)‖²`. This module proves the identity. It serves the
free problem in the fixed point argument that leads from a certificate, in either form, to a
weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

For `u = freeInv P f`, pairing the equation `(1/P) ∂σu + u/2 + (y·∇)u/2 - Δu = f` with `-Δu`
at a fixed time gives, formally, `(1/(2P)) d/dσ ‖∇u‖² = ⟨f, -Δu⟩ - ‖Δu‖² - ‖∇u‖²/4`. For right
sides in a dense subspace there is a continuous curve of period one that equals the gradient
part of `u` almost everywhere and satisfies the integrated identity. The identity and the
estimate of the free problem bound the curve: `‖c(σ)‖² ≤ (4 + 6P) ‖f‖²` at every time. The
curve is linear in `f`, so for `fₙ → f` the curves converge uniformly. The limit is continuous
and periodic, equals the gradient part almost everywhere, and the identity passes to the
limit.

## Main results

* **all** `Breakdown.Cert.freeEnergyLocalHolds_of`: the proposition `FreeEnergyLocalHolds`. For
  every `P > 0` and `f` in `HH` there is a continuous function `y` of period one with
  `y(σ) = ‖gradPart (u(σ))‖²` for almost every `σ`, `u = freeInv P f`, and for all `a ≤ b`,
  `(1/(2P)) (y(b) - y(a)) = ∫_a^b (⟨f(σ), k(σ)⟩ - ‖k(σ)‖² - y(σ)/4) dσ` with
  `k(σ) = secondPart (u(σ))`. Hypotheses: `PropagatorBoundHolds`, `GradInvHolds`,
  `GraphClosedHolds`, `FreeInvHolds`.
* **definition** `Breakdown.Cert.Internal.FreeEnergyLocal.IsEnergyCurve`: a continuous curve
  `c` in `Freq.X` of period one that equals the gradient part of `freeInv P f` almost
  everywhere and satisfies the identity above with `‖c‖²` in place of `y`.
* **all** `Breakdown.Cert.Internal.FreeEnergyLocal.exists_energyCurve`: under the four
  hypotheses every `f` in `HH` has an energy curve.
* **all** `Breakdown.Cert.Internal.FreeEnergyLocal.exists_dense_curve`: the same for `f` in a
  dense subspace of `HH`.
* **all** `Breakdown.Cert.Internal.FreeEnergyLocal.norm_sq_le_of_energyCurve`: an energy curve
  satisfies `‖c(σ)‖² ≤ (4 + 6P) ‖f‖²` for every `σ`. Hypothesis: `FreeInvHolds`.
* **all** `Breakdown.Cert.Internal.FreeEnergyLocal.energyCurve_sub`: energy curves of `f`, `g`
  and `f - g` satisfy `e = c - d` at every time.
* **all** `Breakdown.Cert.Internal.FreeEnergyLocal.energyCurve_of_tendsto`: if `Fₙ → f` in `HH`
  and energy curves of `Fₙ` converge uniformly to `c`, then `c` is an energy curve of `f`.

The other eight public declarations and the 14 private ones are steps of the limit.

## Relations

The dense family comes from `Breakdown.Cert.exists_dense_energyCurve_band`, which is
built on band-limited right sides in
`NavierStokes.Unforced.Cert.DenseEnergyCurveBand`. The module also uses
`Breakdown.Cert.halfSsp_of_xbar` and `Breakdown.Freq.halfSsp_unique` of
`NavierStokes.Unforced.Cert.HalfOrderGraphMem`. `Breakdown.certificate_orbit_proved` and
`Breakdown.extended_certificate_orbit_proved` pass the theorem to the assemblies, where the
supremum bounds `Breakdown.Cert.supBoundHolds_of` and
`Breakdown.Cert.extendedSupBoundHolds_of` and the reading at every time,
`Breakdown.Cert.sliceReadingHolds_of`, consume it.

## What stays open

The four propositions are hypotheses here; other modules prove them without any assumption on
a certificate. The identity is for the free linear problem only.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.FreeEnergyLocal

/-- A continuous curve `c` in `Freq.X` of period one that equals the gradient part of `freeInv P f`
almost everywhere and satisfies an energy identity. The identity is `(1/(2P)) (‖c(b)‖² - ‖c(a)‖²) =
∫ₐᵇ (⟨f(σ), k(σ)⟩ - ‖k(σ)‖² - ‖c(σ)‖²/4) dσ` for all `a ≤ b`, where `k(σ)` is the second part of
`freeInv P f` at the time `σ`. -/
def IsEnergyCurve (P : ℝ) (f : HH) (c : ℝ → Freq.X) : Prop :=
  Continuous c ∧ (∀ σ, c (σ + 1) = c σ) ∧ (∀ᵐ σ : ℝ, c σ = gradPart (sliceOf (freeInv P f) (σ : UnitAddCircle))) ∧
  ∀ a b, a ≤ b → (1 / (2 * P)) * (‖c b‖ ^ 2 - ‖c a‖ ^ 2) =
    ∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2)

theorem energyCurve_of_local (h : FreeInvHolds) {P : ℝ} (hP : 0 < P) {f : HH} {c k : ℝ → Freq.X}
    (hc : Continuous c) (hper : ∀ σ, c (σ + 1) = c σ)
    (hae : ∀ᵐ σ : ℝ, c σ = ((gradInv P f : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle))
    (hk : ∀ᵐ σ : ℝ, IsHalfSspOf (c σ) (k σ))
    (hid : ∀ a b, a ≤ b → (1 / (2 * P)) * (‖c b‖ ^ 2 - ‖c a‖ ^ 2) =
        ∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) (k σ) - ‖k σ‖ ^ 2
          - (1 / 4 : ℝ) * ‖c σ‖ ^ 2)) :
    IsEnergyCurve P f c := by
  have hspec := freeInv_spec h hP f
  have h0' : ((gradCLM (freeInv P f) : HH) : UnitAddCircle → HBar) =
      ((gradInv P f : HH) : UnitAddCircle → HBar) :=
    congrArg (fun v : HH => (v : UnitAddCircle → HBar)) hspec
  have h1 : ∀ᵐ t : UnitAddCircle, gradPart (((freeInv P f : XX) : UnitAddCircle → XBar) t) =
      ((gradInv P f : HH) : UnitAddCircle → HBar) t := by
    have h0 := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure UnitAddCircle))
      gradPart (freeInv P f)
    filter_upwards [h0] with t ht
    exact ht.symm.trans (congrFun h0' t)
  have h2 := (ae_coe_iff (fun t : UnitAddCircle => gradPart (((freeInv P f : XX) : UnitAddCircle → XBar) t) =
      ((gradInv P f : HH) : UnitAddCircle → HBar) t)).mp h1
  have hg : ∀ᵐ σ : ℝ, c σ = gradPart (sliceOf (freeInv P f) (σ : UnitAddCircle)) := by
    filter_upwards [hae, h2] with σ h3 h4
    exact h3.trans h4.symm
  have hs : ∀ᵐ σ : ℝ, secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)) = k σ := by
    filter_upwards [hg, hk] with σ h3 h4
    have h5 := halfSsp_of_xbar (sliceOf (freeInv P f) (σ : UnitAddCircle))
    have h6 : IsHalfSspOf (c σ) (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle))) :=
      (congrArg (fun z => IsHalfSspOf z (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)))) h3).mpr h5
    exact Freq.halfSsp_unique (c σ) _ _ h6 h4
  refine ⟨hc, hper, hg, fun a b hab => (hid a b hab).trans ?_⟩
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hs] with σ h3 _
  exact (congrArg (fun z : Freq.X => inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) z - ‖z‖ ^ 2
    - (1 / 4 : ℝ) * ‖c σ‖ ^ 2) h3).symm

/-- If four propositions on the free problem hold, then for `P > 0` there is a dense subspace of
`HH` every `f` of which has an energy curve. The propositions are `PropagatorBoundHolds`,
`GradInvHolds`, `GraphClosedHolds` and `FreeInvHolds`, and an energy curve of `f` is a `c` with
`IsEnergyCurve P f c`. -/
theorem exists_dense_curve (hb : PropagatorBoundHolds) (hg : GradInvHolds)
    (hgc : GraphClosedHolds) (h : FreeInvHolds) (P : ℝ) (hP : 0 < P) :
    ∃ D : Submodule ℝ HH, Dense (D : Set HH) ∧ ∀ f ∈ D, ∃ c, IsEnergyCurve P f c := by
  have hD0 := Breakdown.Cert.exists_dense_energyCurve_band hb hg hgc hP
  obtain ⟨D, hD, hloc⟩ := hD0
  refine ⟨D, hD, fun f hf => ?_⟩
  have h0 := hloc f hf
  obtain ⟨k, c, hc, hper, hae, hk, hid⟩ := h0
  have hk' := (ae_coe_iff (fun t : UnitAddCircle =>
    IsHalfSspOf ((gradInv P f : UnitAddCircle → HBar) t) ((k : UnitAddCircle → HBar) t))).mp hk
  have hk2 : ∀ᵐ σ : ℝ, IsHalfSspOf (c σ) ((k : UnitAddCircle → HBar) (σ : UnitAddCircle)) := by
    filter_upwards [hae, hk'] with σ h3 h4
    exact (congrArg (fun z => IsHalfSspOf z ((k : UnitAddCircle → HBar) (σ : UnitAddCircle))) h3).mpr h4
  exact ⟨c, energyCurve_of_local h hP hc hper hae hk2 hid⟩

private theorem lift_intervalIntegrable {g : UnitAddCircle → ℝ} (hg : Integrable g) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => g (s : UnitAddCircle)) volume t (t + 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact (AddCircle.measurePreserving_mk (1 : ℝ) t).integrable_comp_of_integrable hg

private theorem lift_intervalIntegral (g : UnitAddCircle → ℝ) (t : ℝ) :
    ∫ s in t..t + 1, g (s : UnitAddCircle) = ∫ x, g x :=
  AddCircle.intervalIntegral_preimage (1 : ℝ) t g

private theorem sup_bound_core {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : ℝ} (hP : 0 < P) (c : ℝ → E)
    (x : UnitAddCircle → E) (k φ : UnitAddCircle → H) (A B Fn : ℝ) (hcont : Continuous c)
    (hae : ∀ᵐ s : ℝ, c s = x (s : UnitAddCircle))
    (hid : ∀ a b, a ≤ b → (1 / (2 * P)) * (‖c b‖ ^ 2 - ‖c a‖ ^ 2) =
      ∫ s in a..b, (inner ℝ (φ (s : UnitAddCircle)) (k (s : UnitAddCircle)) - ‖k (s : UnitAddCircle)‖ ^ 2
        - (1 / 4 : ℝ) * ‖c s‖ ^ 2))
    (hx : Integrable (fun t => ‖x t‖ ^ 2)) (hxi : ∫ t, ‖x t‖ ^ 2 = A)
    (hk : Integrable (fun t => ‖k t‖ ^ 2)) (hki : ∫ t, ‖k t‖ ^ 2 = B)
    (hφ : Integrable (fun t => ‖φ t‖ ^ 2)) (hφi : ∫ t, ‖φ t‖ ^ 2 = Fn)
    (hin : Integrable (fun t => inner ℝ (φ t) (k t))) (hb : B + (1 / 4 : ℝ) * A ≤ Fn) (σ : ℝ) :
    ‖c σ‖ ^ 2 ≤ (4 + 6 * P) * Fn := by
  have hσ : σ - 1 + 1 = σ := by ring
  have hcs : Continuous (fun s => ‖c s‖ ^ 2) := by fun_prop
  obtain ⟨a, ha, hamin⟩ := (isCompact_Icc (a := σ - 1) (b := σ)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) hcs.continuousOn
  have hA0 : 0 ≤ A := hxi ▸ integral_nonneg fun t => sq_nonneg _
  have hB0 : 0 ≤ B := hki ▸ integral_nonneg fun t => sq_nonneg _
  have hF0 : 0 ≤ Fn := hφi ▸ integral_nonneg fun t => sq_nonneg _
  have hmean : ‖c a‖ ^ 2 ≤ A := by
    have hI1 : ∫ s in (σ - 1)..σ, ‖c a‖ ^ 2 ≤ ∫ s in (σ - 1)..σ, ‖c s‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcs.intervalIntegrable _ _) fun s hs => hamin hs
    have hI2 : ∫ s in (σ - 1)..σ, ‖c s‖ ^ 2 = ∫ s in (σ - 1)..σ, ‖x (s : UnitAddCircle)‖ ^ 2 :=
      intervalIntegral.integral_congr_ae (hae.mono fun s hs _ => by rw [hs])
    have hI3 : ∫ s in (σ - 1)..σ, ‖x (s : UnitAddCircle)‖ ^ 2 = A := by
      have h0 := lift_intervalIntegral (fun t => ‖x t‖ ^ 2) (σ - 1)
      rw [hσ] at h0
      rw [h0, hxi]
    have hI0 : ∫ s in (σ - 1)..σ, ‖c a‖ ^ 2 = ‖c a‖ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hD : Integrable (fun t => inner ℝ (φ t) (k t) - ‖k t‖ ^ 2 - (1 / 4 : ℝ) * ‖x t‖ ^ 2) :=
    (hin.sub hk).sub (hx.const_mul (1 / 4 : ℝ))
  have hG : Integrable (fun t => (1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2
      + (1 / 4 : ℝ) * ‖x t‖ ^ 2) :=
    ((hφ.const_mul (1 / 2 : ℝ)).add (hk.const_mul (3 / 2 : ℝ))).add (hx.const_mul (1 / 4 : ℝ))
  have hpt : ∀ t, |inner ℝ (φ t) (k t) - ‖k t‖ ^ 2 - (1 / 4 : ℝ) * ‖x t‖ ^ 2| ≤
      (1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2 + (1 / 4 : ℝ) * ‖x t‖ ^ 2 := by
    intro t
    have h1 := abs_le.mp (abs_real_inner_le_norm (φ t) (k t))
    have h2 : 0 ≤ (‖φ t‖ - ‖k t‖) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖k t‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖x t‖ ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  have hGi : ∫ t, ((1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2 + (1 / 4 : ℝ) * ‖x t‖ ^ 2)
      = (1 / 2 : ℝ) * Fn + (3 / 2 : ℝ) * B + (1 / 4 : ℝ) * A := by
    have i1 : ∫ t, ((1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2 + (1 / 4 : ℝ) * ‖x t‖ ^ 2) =
        (∫ t, ((1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2)) + ∫ t, (1 / 4 : ℝ) * ‖x t‖ ^ 2 :=
      integral_add ((hφ.const_mul (1 / 2 : ℝ)).add (hk.const_mul (3 / 2 : ℝ))) (hx.const_mul (1 / 4 : ℝ))
    have i2 : ∫ t, ((1 / 2 : ℝ) * ‖φ t‖ ^ 2 + (3 / 2 : ℝ) * ‖k t‖ ^ 2) =
        (∫ t, (1 / 2 : ℝ) * ‖φ t‖ ^ 2) + ∫ t, (3 / 2 : ℝ) * ‖k t‖ ^ 2 :=
      integral_add (hφ.const_mul (1 / 2 : ℝ)) (hk.const_mul (3 / 2 : ℝ))
    rw [i1, i2, integral_const_mul, integral_const_mul, integral_const_mul, hφi, hki, hxi]
  have hDi : ∫ t, |inner ℝ (φ t) (k t) - ‖k t‖ ^ 2 - (1 / 4 : ℝ) * ‖x t‖ ^ 2| ≤ 2 * Fn := by
    have hm := integral_mono hD.abs hG hpt
    rw [hGi] at hm
    linarith
  have hdae : ∀ᵐ s : ℝ, (inner ℝ (φ (s : UnitAddCircle)) (k (s : UnitAddCircle)) - ‖k (s : UnitAddCircle)‖ ^ 2
        - (1 / 4 : ℝ) * ‖c s‖ ^ 2) = inner ℝ (φ (s : UnitAddCircle)) (k (s : UnitAddCircle))
        - ‖k (s : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖x (s : UnitAddCircle)‖ ^ 2 :=
    hae.mono fun s hs => by rw [hs]
  have hid1 := hid a σ ha.2
  rw [intervalIntegral.integral_congr_ae (hdae.mono fun s hs _ => hs)] at hid1
  have hK : ∫ s in a..σ, (inner ℝ (φ (s : UnitAddCircle)) (k (s : UnitAddCircle))
      - ‖k (s : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖x (s : UnitAddCircle)‖ ^ 2) ≤ 2 * Fn := by
    refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs ha.2).trans ?_)
    have hint := lift_intervalIntegrable hD.abs (σ - 1)
    rw [hσ] at hint
    have hk3 := intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl
        (ae_of_all _ fun s => abs_nonneg _) hint
    have h0 := lift_intervalIntegral
      (fun t => |inner ℝ (φ t) (k t) - ‖k t‖ ^ 2 - (1 / 4 : ℝ) * ‖x t‖ ^ 2|) (σ - 1)
    rw [hσ] at h0
    exact hk3.trans (h0.le.trans hDi)
  have hP2 : 0 < 2 * P := by linarith
  have hlhs : ‖c σ‖ ^ 2 - ‖c a‖ ^ 2 = 2 * P * ∫ s in a..σ, (inner ℝ (φ (s : UnitAddCircle)) (k (s : UnitAddCircle))
      - ‖k (s : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖x (s : UnitAddCircle)‖ ^ 2) := by
    rw [← hid1]
    field_simp
  nlinarith

/-- If `FreeInvHolds` holds, an energy curve `c` of `f` satisfies `‖c(σ)‖² ≤ (4 + 6P) ‖f‖²` for
every `σ`. Here `P > 0`, and an energy curve of `f` is a `c` with `IsEnergyCurve P f c`. -/
theorem norm_sq_le_of_energyCurve (h : FreeInvHolds) {P : ℝ} (hP : 0 < P) {f : HH}
    {c : ℝ → Freq.X} (hc : IsEnergyCurve P f c) (σ : ℝ) :
    ‖c σ‖ ^ 2 ≤ (4 + 6 * P) * ‖f‖ ^ 2 := by
  obtain ⟨hcont, _, hae, hid⟩ := hc
  have hga : ((gradCLM (freeInv P f) : HH) : UnitAddCircle → HBar) =ᵐ[volume]
      fun t => gradPart (sliceOf (freeInv P f) t) :=
    ContinuousLinearMap.coeFn_compLpL gradPart (freeInv P f)
  have hsa : ((secondCLM (freeInv P f) : HH) : UnitAddCircle → HBar) =ᵐ[volume]
      fun t => secondPart (sliceOf (freeInv P f) t) :=
    ContinuousLinearMap.coeFn_compLpL secondPart (freeInv P f)
  have e1 : (fun t => ‖((gradCLM (freeInv P f) : HH) : UnitAddCircle → HBar) t‖ ^ 2) =ᵐ[volume]
      fun t => ‖gradPart (sliceOf (freeInv P f) t)‖ ^ 2 :=
    hga.mono fun t ht => congrArg (fun v : Freq.X => ‖v‖ ^ 2) ht
  have e2 : (fun t => ‖((secondCLM (freeInv P f) : HH) : UnitAddCircle → HBar) t‖ ^ 2) =ᵐ[volume]
      fun t => ‖secondPart (sliceOf (freeInv P f) t)‖ ^ 2 :=
    hsa.mono fun t ht => congrArg (fun v : Freq.X => ‖v‖ ^ 2) ht
  have e3 : (fun t => inner ℝ ((f : UnitAddCircle → HBar) t)
        (((secondCLM (freeInv P f) : HH) : UnitAddCircle → HBar) t)) =ᵐ[volume]
      fun t => inner ℝ ((f : UnitAddCircle → HBar) t) (secondPart (sliceOf (freeInv P f) t)) :=
    hsa.mono fun t ht => congrArg (fun v : Freq.X => inner ℝ ((f : UnitAddCircle → HBar) t) v) ht
  have hx := (PDE.Analysis.integrable_norm_sq_Lp_two (gradCLM (freeInv P f))).congr e1
  have hxi := (integral_congr_ae e1).symm.trans (MeasureTheory.Lp.norm_sq_eq_integral_norm_sq (gradCLM (freeInv P f))).symm
  have hk := (PDE.Analysis.integrable_norm_sq_Lp_two (secondCLM (freeInv P f))).congr e2
  have hki := (integral_congr_ae e2).symm.trans (MeasureTheory.Lp.norm_sq_eq_integral_norm_sq (secondCLM (freeInv P f))).symm
  have hφ := PDE.Analysis.integrable_norm_sq_Lp_two f
  have hφi := (MeasureTheory.Lp.norm_sq_eq_integral_norm_sq f).symm
  have hin := (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f (secondCLM (freeInv P f))).congr e3
  have hb := (h P hP).2 f
  exact sup_bound_core hP c (fun t => gradPart (sliceOf (freeInv P f) t))
    (fun t => secondPart (sliceOf (freeInv P f) t)) (fun t => (f : UnitAddCircle → HBar) t)
    (‖gradCLM (freeInv P f)‖ ^ 2) (‖secondCLM (freeInv P f)‖ ^ 2) (‖f‖ ^ 2) hcont hae hid
    hx hxi hk hki hφ hφi hin hb σ

/-- Energy curves `c`, `d` and `e` of `f`, `g` and `f - g` (`IsEnergyCurve`) satisfy
`e(σ) = c(σ) - d(σ)` at every time `σ`. -/
theorem energyCurve_sub {P : ℝ} {f g : HH} {c d e : ℝ → Freq.X} (hc : IsEnergyCurve P f c)
    (hd : IsEnergyCurve P g d) (he : IsEnergyCurve P (f - g) e) : ∀ σ, e σ = c σ - d σ := by
  obtain ⟨hcc, -, hca, -⟩ := hc
  obtain ⟨hdc, -, hda, -⟩ := hd
  obtain ⟨hec, -, hea, -⟩ := he
  have h2 : freeInv P (f - g) = freeInv P f - freeInv P g := (freeInv P).map_sub f g
  have h2' : ((freeInv P (f - g) : XX) : UnitAddCircle → XBar) =
      ((freeInv P f - freeInv P g : XX) : UnitAddCircle → XBar) :=
    congrArg (fun u : XX => (u : UnitAddCircle → XBar)) h2
  have h1 : ∀ᵐ t : UnitAddCircle, ((freeInv P (f - g) : XX) : UnitAddCircle → XBar) t =
      ((freeInv P f : XX) : UnitAddCircle → XBar) t - ((freeInv P g : XX) : UnitAddCircle → XBar) t := by
    have h0 := Lp.coeFn_sub (freeInv P f) (freeInv P g)
    filter_upwards [h0] with t ht
    exact (congrFun h2' t).trans ht
  have h3 := (ae_coe_iff (fun t : UnitAddCircle => ((freeInv P (f - g) : XX) : UnitAddCircle → XBar) t =
      ((freeInv P f : XX) : UnitAddCircle → XBar) t - ((freeInv P g : XX) : UnitAddCircle → XBar) t)).mp h1
  have hcd : (fun σ => e σ) =ᵐ[volume] fun σ => c σ - d σ := by
    filter_upwards [hea, hca, hda, h3] with σ h4 h5 h6 h7
    exact h4.trans ((congrArg gradPart h7).trans
      ((map_sub gradPart (((freeInv P f : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))
        (((freeInv P g : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle))).trans
        (congrArg₂ (fun a b : Freq.X => a - b) h5.symm h6.symm)))
  have h8 := (Continuous.ae_eq_iff_eq volume hec (hcc.sub hdc)).mp hcd
  intro σ
  exact congrFun h8 σ

theorem ae_eq_of_tendsto {P : ℝ} {f : HH} {F : ℕ → HH}
    (hF : Tendsto F atTop (𝓝 f)) {C : ℕ → ℝ → Freq.X} (hC : ∀ n, IsEnergyCurve P (F n) (C n))
    {c : ℝ → Freq.X} (hu : TendstoUniformly C c atTop) :
    ∀ᵐ σ : ℝ, c σ = gradPart (sliceOf (freeInv P f) (σ : UnitAddCircle)) := by
  have hG : Tendsto (fun n => gradCLM (freeInv P (F n))) atTop (𝓝 (gradCLM (freeInv P f))) :=
    ((gradCLM.continuous.comp (freeInv P).continuous).tendsto f).comp hF
  have hm := tendstoInMeasure_of_tendsto_Lp hG
  have hs := hm.exists_seq_tendsto_ae
  obtain ⟨ns, hns_mono, hns⟩ := hs
  have hcoe : ∀ n, ∀ᵐ t : UnitAddCircle, (gradCLM (freeInv P (F n)) : UnitAddCircle → Freq.X) t =
      gradPart (sliceOf (freeInv P (F n)) t) := fun n =>
    ContinuousLinearMap.coeFn_compLpL gradPart (freeInv P (F n))
  have hcoef : ∀ᵐ t : UnitAddCircle, (gradCLM (freeInv P f) : UnitAddCircle → Freq.X) t =
      gradPart (sliceOf (freeInv P f) t) :=
    ContinuousLinearMap.coeFn_compLpL gradPart (freeInv P f)
  have hall := ae_all_iff.mpr hcoe
  have hcirc : ∀ᵐ t : UnitAddCircle, Tendsto (fun i => gradPart (sliceOf (freeInv P (F (ns i))) t))
      atTop (𝓝 (gradPart (sliceOf (freeInv P f) t))) := by
    filter_upwards [hns, hall, hcoef] with t h1 h2 h3
    have h6 := h1.mono_right (le_of_eq (congrArg nhds h3))
    exact h6.congr fun i => h2 (ns i)
  have hR := (ae_coe_iff (fun t : UnitAddCircle => Tendsto
    (fun i => gradPart (sliceOf (freeInv P (F (ns i))) t)) atTop
      (𝓝 (gradPart (sliceOf (freeInv P f) t))))).mp hcirc
  have hCae : ∀ᵐ σ : ℝ, ∀ n, C n σ = gradPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle)) :=
    ae_all_iff.mpr fun n => (hC n).2.2.1
  filter_upwards [hR, hCae] with σ h1 h2
  have h3 : Tendsto (fun i => C (ns i) σ) atTop (𝓝 (c σ)) :=
    (hu.tendsto_at σ).comp hns_mono.tendsto_atTop
  have h4 : (fun i => C (ns i) σ) = fun i => gradPart (sliceOf (freeInv P (F (ns i))) (σ : UnitAddCircle)) :=
    funext fun i => h2 (ns i)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 h1

def circInt (P : ℝ) (g : HH) (t : UnitAddCircle) : ℝ :=
  inner ℝ ((g : UnitAddCircle → HBar) t) (secondPart (sliceOf (freeInv P g) t))
    - ‖secondPart (sliceOf (freeInv P g) t)‖ ^ 2

theorem integrable_circInt (P : ℝ) (g : HH) : Integrable (circInt P g) := by
  have hk : ∀ᵐ t : UnitAddCircle, (secondCLM (freeInv P g) : UnitAddCircle → HBar) t =
      secondPart (sliceOf (freeInv P g) t) :=
    ContinuousLinearMap.coeFn_compLpL secondPart (freeInv P g)
  have i1 := L2.integrable_inner (𝕜 := ℝ) g (secondCLM (freeInv P g))
  have i2 := L2.integrable_inner (𝕜 := ℝ) (secondCLM (freeInv P g)) (secondCLM (freeInv P g))
  have i1' : Integrable (fun t => inner ℝ ((g : UnitAddCircle → HBar) t)
      (secondPart (sliceOf (freeInv P g) t))) :=
    i1.congr (hk.mono fun t ht => congrArg (inner ℝ ((g : UnitAddCircle → HBar) t)) ht)
  have i2' : Integrable (fun t => ‖secondPart (sliceOf (freeInv P g) t)‖ ^ 2) :=
    i2.congr (hk.mono fun t ht => (congrArg (fun v : HBar => inner ℝ v v) ht).trans
      (real_inner_self_eq_norm_sq (secondPart (sliceOf (freeInv P g) t))))
  exact i1'.sub i2'

private theorem integrable_norm_sub_mul_circle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x x' y : Lp E 2 (volume : Measure UnitAddCircle)) :
    Integrable (fun t => ‖(x : UnitAddCircle → E) t - (x' : UnitAddCircle → E) t‖ *
      ‖(y : UnitAddCircle → E) t‖) := by
  refine (PDE.Analysis.integrable_norm_mul_norm_Lp_two (x - x') y).congr ?_
  filter_upwards [Lp.coeFn_sub x x'] with t ht
  rw [ht, Pi.sub_apply]

private theorem integral_norm_sub_mul_le_circle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x x' y : Lp E 2 (volume : Measure UnitAddCircle)) :
    ∫ t, ‖(x : UnitAddCircle → E) t - (x' : UnitAddCircle → E) t‖ * ‖(y : UnitAddCircle → E) t‖ ≤
      ‖x - x'‖ * ‖y‖ := by
  have e : ∫ t, ‖(x : UnitAddCircle → E) t - (x' : UnitAddCircle → E) t‖ * ‖(y : UnitAddCircle → E) t‖ =
      ∫ t, ‖((x - x' : Lp E 2 (volume : Measure UnitAddCircle)) : UnitAddCircle → E) t‖ * ‖(y : UnitAddCircle → E) t‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x x'] with t ht
    rw [ht, Pi.sub_apply]
  rw [e]
  exact PDE.Analysis.integral_norm_mul_norm_le_Lp_two (x - x') y

private theorem circInt_ae (P : ℝ) (g : HH) :
    ∀ᵐ t : UnitAddCircle, circInt P g t = inner ℝ ((g : UnitAddCircle → HBar) t)
      ((secondCLM (freeInv P g) : UnitAddCircle → HBar) t)
      - ‖(secondCLM (freeInv P g) : UnitAddCircle → HBar) t‖ ^ 2 := by
  have hk : ∀ᵐ t : UnitAddCircle, (secondCLM (freeInv P g) : UnitAddCircle → HBar) t =
      secondPart (sliceOf (freeInv P g) t) :=
    ContinuousLinearMap.coeFn_compLpL secondPart (freeInv P g)
  filter_upwards [hk] with t ht
  exact (congrArg (fun z : HBar => inner ℝ ((g : UnitAddCircle → HBar) t) z - ‖z‖ ^ 2) ht).symm

private theorem circ_integral_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a a' b b' : Lp E 2 (volume : Measure UnitAddCircle)) (u u' : UnitAddCircle → ℝ)
    (hu : ∀ᵐ t : UnitAddCircle, u t = inner ℝ ((a : UnitAddCircle → E) t) ((b : UnitAddCircle → E) t)
      - ‖(b : UnitAddCircle → E) t‖ ^ 2)
    (hu' : ∀ᵐ t : UnitAddCircle, u' t = inner ℝ ((a' : UnitAddCircle → E) t) ((b' : UnitAddCircle → E) t)
      - ‖(b' : UnitAddCircle → E) t‖ ^ 2) :
    ∫ t, ‖u t - u' t‖ ≤ ‖a - a'‖ * ‖b‖ + ‖b - b'‖ * ‖a'‖ + ‖b - b'‖ * ‖b‖ + ‖b - b'‖ * ‖b'‖ := by
  have i1 := integrable_norm_sub_mul_circle a a' b
  have i2 := integrable_norm_sub_mul_circle b b' a'
  have i3 := integrable_norm_sub_mul_circle b b' b
  have i4 := integrable_norm_sub_mul_circle b b' b'
  have hmono : ∫ t, ‖u t - u' t‖ ≤ ∫ t, (‖(a : UnitAddCircle → E) t - (a' : UnitAddCircle → E) t‖ *
      ‖(b : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(a' : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(b : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(b' : UnitAddCircle → E) t‖) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (((i1.add i2).add i3).add i4) ?_
    filter_upwards [hu, hu'] with t h1 h2
    rw [h1, h2, Real.norm_eq_abs]
    exact abs_inner_sub_norm_sq_sub_le _ _ _ _
  have j12 : Integrable (fun t => ‖(a : UnitAddCircle → E) t - (a' : UnitAddCircle → E) t‖ *
      ‖(b : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(a' : UnitAddCircle → E) t‖) := i1.add i2
  have j123 : Integrable (fun t => ‖(a : UnitAddCircle → E) t - (a' : UnitAddCircle → E) t‖ *
      ‖(b : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(a' : UnitAddCircle → E) t‖ + ‖(b : UnitAddCircle → E) t - (b' : UnitAddCircle → E) t‖ *
      ‖(b : UnitAddCircle → E) t‖) := j12.add i3
  rw [integral_add j123 i4, integral_add j12 i3, integral_add i1 i2] at hmono
  linarith [integral_norm_sub_mul_le_circle a a' b, integral_norm_sub_mul_le_circle b b' a',
    integral_norm_sub_mul_le_circle b b' b, integral_norm_sub_mul_le_circle b b' b']

theorem tendsto_circInt {P : ℝ} {f : HH} {F : ℕ → HH} (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => ∫ t, ‖circInt P (F n) t - circInt P f t‖) atTop (𝓝 0) := by
  have hB : Tendsto (fun n => secondCLM (freeInv P (F n))) atTop (𝓝 (secondCLM (freeInv P f))) :=
    ((secondCLM.comp (freeInv P)).continuous.tendsto f).comp hF
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hF
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hB
  have h3 : Tendsto (fun n => ‖secondCLM (freeInv P (F n))‖) atTop
      (𝓝 ‖secondCLM (freeInv P f)‖) := (continuous_norm.tendsto (secondCLM (freeInv P f))).comp hB
  have hlim : Tendsto (fun n => ‖F n - f‖ * ‖secondCLM (freeInv P (F n))‖
      + ‖secondCLM (freeInv P (F n)) - secondCLM (freeInv P f)‖ * ‖f‖
      + ‖secondCLM (freeInv P (F n)) - secondCLM (freeInv P f)‖ * ‖secondCLM (freeInv P (F n))‖
      + ‖secondCLM (freeInv P (F n)) - secondCLM (freeInv P f)‖ * ‖secondCLM (freeInv P f)‖)
      atTop (𝓝 0) := by
    have h4 := (((h1.mul h3).add (h2.mul (tendsto_const_nhds (x := ‖f‖)))).add (h2.mul h3)).add
      (h2.mul (tendsto_const_nhds (x := ‖secondCLM (freeInv P f)‖)))
    simp only [zero_mul, add_zero] at h4
    exact h4
  refine squeeze_zero (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_) hlim
  exact circ_integral_le (F n) f (secondCLM (freeInv P (F n))) (secondCLM (freeInv P f))
    (circInt P (F n)) (circInt P f) (circInt_ae P (F n)) (circInt_ae P f)

theorem lift_bound (g : UnitAddCircle → ℝ) (hg : Integrable g) (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun σ : ℝ => g (σ : UnitAddCircle)) volume a b ∧
      ‖∫ σ in a..b, g (σ : UnitAddCircle)‖ ≤ (⌈b - a⌉₊ : ℝ) * ∫ t, ‖g t‖ := by
  have hone : ∀ (k : UnitAddCircle → ℝ), Integrable k → ∀ t : ℝ,
      IntervalIntegrable (fun σ : ℝ => k (σ : UnitAddCircle)) volume t (t + 1) := by
    intro k hk t
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact ((AddCircle.measurePreserving_mk 1 t).integrable_comp hk.aestronglyMeasurable).mpr hk
  have hgn : Integrable (fun t => ‖g t‖) := hg.norm
  have hstep : ∀ N : ℕ, IntervalIntegrable (fun σ : ℝ => g (σ : UnitAddCircle)) volume a (a + N) ∧
      IntervalIntegrable (fun σ : ℝ => ‖g (σ : UnitAddCircle)‖) volume a (a + N) ∧
      ∫ σ in a..(a + N), ‖g (σ : UnitAddCircle)‖ = (N : ℝ) * ∫ t, ‖g t‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e : a + ((N + 1 : ℕ) : ℝ) = (a + N) + 1 := by push_cast; ring
      rw [e]
      have j1 := hone g hg (a + N)
      have j2 := hone (fun t => ‖g t‖) hgn (a + N)
      refine ⟨i1.trans j1, i2.trans j2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i2 j2, i3,
        AddCircle.intervalIntegral_preimage 1 (a + N) (fun t => ‖g t‖)]
      push_cast
      ring
  obtain ⟨k1, k2, k3⟩ := hstep ⌈b - a⌉₊
  have hb : b ≤ a + ⌈b - a⌉₊ := by
    have := Nat.le_ceil (b - a)
    linarith
  have hsub : Set.uIcc a b ⊆ Set.uIcc a (a + ⌈b - a⌉₊) :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hab hb)
  refine ⟨k1.mono_set hsub, ?_⟩
  calc ‖∫ σ in a..b, g (σ : UnitAddCircle)‖ ≤ ∫ σ in a..b, ‖g (σ : UnitAddCircle)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ σ in a..(a + ⌈b - a⌉₊), ‖g (σ : UnitAddCircle)‖ :=
        intervalIntegral.integral_mono_interval le_rfl hab hb
          (Eventually.of_forall fun σ => norm_nonneg _) k2
    _ = _ := k3

theorem tendsto_rhs_of_tendsto {P : ℝ} {f : HH} {F : ℕ → HH}
    (hF : Tendsto F atTop (𝓝 f)) {C : ℕ → ℝ → Freq.X} (hC : ∀ n, IsEnergyCurve P (F n) (C n))
    {c : ℝ → Freq.X} (hu : TendstoUniformly C c atTop) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n => ∫ σ in a..b, (inner ℝ ((F n : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖C n σ‖ ^ 2))
      atTop (𝓝 (∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2))) := by
  have hcc : Continuous c := hu.continuous (Eventually.of_forall fun n => (hC n).1).frequently
  have hpt : ∀ σ, Tendsto (fun n => C n σ) atTop (𝓝 (c σ)) := fun σ => hu.tendsto_at σ
  have hq : ∀ n, IntervalIntegrable (fun σ => ‖C n σ‖ ^ 2) volume a b := fun n =>
    ((hC n).1.norm.pow 2).intervalIntegrable a b
  have hqc : IntervalIntegrable (fun σ => ‖c σ‖ ^ 2) volume a b := (hcc.norm.pow 2).intervalIntegrable a b
  have hi : ∀ g : HH, IntervalIntegrable (fun σ : ℝ => circInt P g (σ : UnitAddCircle)) volume a b :=
    fun g => (lift_bound (circInt P g) (integrable_circInt P g) a b hab).1
  have h1 : Tendsto (fun n => ∫ σ in a..b, circInt P (F n) (σ : UnitAddCircle)) atTop
      (𝓝 (∫ σ in a..b, circInt P f (σ : UnitAddCircle))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := (tendsto_circInt (P := P) hF).const_mul ((⌈b - a⌉₊ : ℝ))
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have e := lift_bound (fun t => circInt P (F n) t - circInt P f t)
      ((integrable_circInt P (F n)).sub (integrable_circInt P f)) a b hab
    have hs := intervalIntegral.integral_sub (hi (F n)) (hi f)
    calc ‖(∫ σ in a..b, circInt P (F n) (σ : UnitAddCircle)) - ∫ σ in a..b, circInt P f (σ : UnitAddCircle)‖
        = ‖∫ σ in a..b, (circInt P (F n) (σ : UnitAddCircle) - circInt P f (σ : UnitAddCircle))‖ :=
          congrArg norm hs.symm
      _ ≤ _ := e.2
  have h2 : Tendsto (fun n => ∫ σ in a..b, ‖C n σ‖ ^ 2) atTop (𝓝 (∫ σ in a..b, ‖c σ‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun σ => (‖c σ‖ + 1) ^ 2) (Eventually.of_forall fun n =>
        ((hC n).1.norm.pow 2).aestronglyMeasurable) ?_
      (((hcc.norm.add continuous_const).pow 2).intervalIntegrable a b)
      (Eventually.of_forall fun σ _ => (hpt σ).norm.pow 2)
    have hev := Metric.tendstoUniformly_iff.mp hu 1 one_pos
    filter_upwards [hev] with n hn
    refine Eventually.of_forall fun σ _ => ?_
    have hd : dist (c σ) (C n σ) < 1 := hn σ
    rw [dist_eq_norm] at hd
    have htri : ‖C n σ‖ ≤ ‖c σ‖ + 1 := by
      have := norm_sub_norm_le (C n σ) (c σ)
      have h3 : ‖C n σ - c σ‖ = ‖c σ - C n σ‖ := norm_sub_rev (C n σ) (c σ)
      linarith
    have h0 : 0 ≤ ‖C n σ‖ := norm_nonneg (C n σ)
    have h4 : ‖‖C n σ‖ ^ 2‖ = ‖C n σ‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 2)]
    rw [h4]
    exact pow_le_pow_left₀ h0 htri 2
  have heq : ∀ n, (∫ σ in a..b, (inner ℝ ((F n : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖C n σ‖ ^ 2)) =
      (∫ σ in a..b, circInt P (F n) (σ : UnitAddCircle)) - (1 / 4 : ℝ) * ∫ σ in a..b, ‖C n σ‖ ^ 2 := by
    intro n
    have e1 := intervalIntegral.integral_sub (hi (F n)) ((hq n).const_mul (1 / 4 : ℝ))
    have e2 := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b) (1 / 4 : ℝ)
      (fun σ => ‖C n σ‖ ^ 2)
    exact e1.trans (congrArg (fun x => (∫ σ in a..b, circInt P (F n) (σ : UnitAddCircle)) - x) e2)
  have heq0 : (∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2)) =
      (∫ σ in a..b, circInt P f (σ : UnitAddCircle)) - (1 / 4 : ℝ) * ∫ σ in a..b, ‖c σ‖ ^ 2 := by
    have e1 := intervalIntegral.integral_sub (hi f) (hqc.const_mul (1 / 4 : ℝ))
    have e2 := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b) (1 / 4 : ℝ)
      (fun σ => ‖c σ‖ ^ 2)
    exact e1.trans (congrArg (fun x => (∫ σ in a..b, circInt P f (σ : UnitAddCircle)) - x) e2)
  have hfin := (h1.sub (h2.const_mul (1 / 4 : ℝ))).congr fun n => (heq n).symm
  exact hfin.mono_right (le_of_eq (congrArg nhds heq0.symm))

/-- A uniform limit of energy curves of `Fₙ → f` is an energy curve of `f`. That is, if `Fₙ → f` in
`HH`, each `Cₙ` is an energy curve of `Fₙ` for the period `P`, and `Cₙ → c` uniformly, then
`IsEnergyCurve P f c`. The proof passes each clause to the limit: continuity and the period one from
the uniform convergence, the equality almost everywhere by `ae_eq_of_tendsto`, and the identity by
`tendsto_rhs_of_tendsto`. -/
theorem energyCurve_of_tendsto {P : ℝ} {f : HH} {F : ℕ → HH}
    (hF : Tendsto F atTop (𝓝 f)) {C : ℕ → ℝ → Freq.X} (hC : ∀ n, IsEnergyCurve P (F n) (C n))
    {c : ℝ → Freq.X} (hu : TendstoUniformly C c atTop) : IsEnergyCurve P f c := by
  have hpt : ∀ σ, Tendsto (fun n => C n σ) atTop (𝓝 (c σ)) := fun σ => hu.tendsto_at σ
  refine ⟨hu.continuous (Eventually.of_forall fun n => (hC n).1).frequently, fun σ => ?_,
    ae_eq_of_tendsto hF hC hu, fun a b hab => ?_⟩
  · have h1 : Tendsto (fun n => C n (σ + 1)) atTop (𝓝 (c σ)) := by
      have h2 : (fun n => C n (σ + 1)) = fun n => C n σ := funext fun n => (hC n).2.1 σ
      rw [h2]
      exact hpt σ
    exact tendsto_nhds_unique (hpt (σ + 1)) h1
  · have hl : Tendsto (fun n => (1 / (2 * P)) * (‖C n b‖ ^ 2 - ‖C n a‖ ^ 2)) atTop
        (𝓝 ((1 / (2 * P)) * (‖c b‖ ^ 2 - ‖c a‖ ^ 2))) :=
      (((hpt b).norm.pow 2).sub ((hpt a).norm.pow 2)).const_mul _
    have heq : (fun n => (1 / (2 * P)) * (‖C n b‖ ^ 2 - ‖C n a‖ ^ 2)) = fun n =>
        ∫ σ in a..b, (inner ℝ ((F n : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P (F n)) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * ‖C n σ‖ ^ 2) :=
      funext fun n => (hC n).2.2.2 a b hab
    rw [heq] at hl
    exact tendsto_nhds_unique hl (tendsto_rhs_of_tendsto hF hC hu a b hab)

/-- Every right side `f` in `HH` has an energy curve, for every period `P > 0`. The hypotheses are
`PropagatorBoundHolds`, `GradInvHolds`, `GraphClosedHolds` and `FreeInvHolds`. The proof takes
`Fₙ → f` in the dense subspace of `exists_dense_curve`; by `energyCurve_sub` and
`norm_sq_le_of_energyCurve` the curves satisfy `‖Cₘ(σ) - Cₙ(σ)‖ ≤ √(4 + 6P) ‖Fₘ - Fₙ‖`, so they
converge uniformly, and `energyCurve_of_tendsto` applies. -/
theorem exists_energyCurve (hb : PropagatorBoundHolds) (hg : GradInvHolds) (hgc : GraphClosedHolds)
    (h : FreeInvHolds) {P : ℝ} (hP : 0 < P) (f : HH) :
    ∃ c, IsEnergyCurve P f c := by
  have hD0 := exists_dense_curve hb hg hgc h P hP
  obtain ⟨D, hD, hgood⟩ := hD0
  have hF0 : ∃ F : ℕ → HH, (∀ n, F n ∈ D) ∧ Tendsto F atTop (𝓝 f) :=
    mem_closure_iff_seq_limit.mp (hD f)
  obtain ⟨F, hFD, hF⟩ := hF0
  choose C hC using fun n => hgood (F n) (hFD n)
  have hdiff : ∀ m n σ, ‖C m σ - C n σ‖ ≤ Real.sqrt (4 + 6 * P) * ‖F m - F n‖ := by
    intro m n σ
    have he0 := hgood (F m - F n) (D.sub_mem (hFD m) (hFD n))
    obtain ⟨e, he⟩ := he0
    have hsub := energyCurve_sub (hC m) (hC n) he
    have hb := norm_sq_le_of_energyCurve h hP he σ
    have hb2 : ‖C m σ - C n σ‖ ^ 2 ≤ (4 + 6 * P) * ‖F m - F n‖ ^ 2 := by
      calc ‖C m σ - C n σ‖ ^ 2 = ‖e σ‖ ^ 2 := by rw [hsub σ]
        _ ≤ _ := hb
    have hK0 : (0 : ℝ) ≤ 4 + 6 * P := by linarith
    exact le_sqrt_mul_of_sq_le (norm_nonneg (C m σ - C n σ)) (norm_nonneg (F m - F n)) hK0 hb2
  have hunif : UniformCauchySeqOn C atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hK : 0 < Real.sqrt (4 + 6 * P) + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF.cauchySeq (ε / (Real.sqrt (4 + 6 * P) + 1))
      (div_pos hε hK)
    refine ⟨N, fun m hm n hn σ _ => ?_⟩
    have h1 := hN m hm n hn
    rw [dist_eq_norm] at h1 ⊢
    calc ‖C m σ - C n σ‖ ≤ Real.sqrt (4 + 6 * P) * ‖F m - F n‖ := hdiff m n σ
      _ ≤ (Real.sqrt (4 + 6 * P) + 1) * ‖F m - F n‖ := by
        have := norm_nonneg (F m - F n); nlinarith
      _ < (Real.sqrt (4 + 6 * P) + 1) * (ε / (Real.sqrt (4 + 6 * P) + 1)) :=
        mul_lt_mul_of_pos_left h1 hK
      _ = ε := by field_simp
  have hpt : ∀ σ, ∃ v, Tendsto (fun n => C n σ) atTop (𝓝 v) := fun σ =>
    cauchySeq_tendsto_of_complete (hunif.cauchySeq (Set.mem_univ σ))
  choose c hc using hpt
  have hu : TendstoUniformly C c atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hunif.tendstoUniformlyOn_of_tendsto (fun σ _ => hc σ)
  exact ⟨c, energyCurve_of_tendsto hF hC hu⟩

/-- The free solution `u = freeInv P f` satisfies an energy identity between any two times `a ≤ b`.
If `PropagatorBoundHolds`, `GradInvHolds`, `GraphClosedHolds` and `FreeInvHolds` hold and `P > 0`,
there is a continuous `y` of period one with `y(σ) = ‖gradPart (u(σ))‖²` almost everywhere and
`(1/(2P)) (y(b) - y(a)) = ∫_a^b (⟨f, k⟩ - ‖k‖² - y/4) dσ`, where `k(σ) = secondPart (u(σ))`. The
proof takes `y = ‖c‖²` for the energy curve `c` of `exists_energyCurve`. -/
theorem exists_energy_function (hb : PropagatorBoundHolds) (hg : GradInvHolds)
    (hgc : GraphClosedHolds) (h : FreeInvHolds) {P : ℝ} (hP : 0 < P) (f : HH) :
    ∃ y : ℝ → ℝ, Continuous y ∧ (∀ σ, y (σ + 1) = y σ) ∧
    (∀ᵐ σ : ℝ, y σ = ‖gradPart (sliceOf (freeInv P f) (σ : UnitAddCircle))‖ ^ 2) ∧
    ∀ a b, a ≤ b → (1 / (2 * P)) * (y b - y a) =
      ∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
          (secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle)))
        - ‖secondPart (sliceOf (freeInv P f) (σ : UnitAddCircle))‖ ^ 2 - (1 / 4 : ℝ) * y σ) := by
  have hc0 := exists_energyCurve hb hg hgc h hP f
  obtain ⟨c, hcont, hper, hae, hid⟩ := hc0
  refine ⟨fun σ => ‖c σ‖ ^ 2, by fun_prop, fun σ => by simp only [hper], ?_, ?_⟩
  · filter_upwards [hae] with σ hσ
    exact congrArg (fun v : Freq.X => ‖v‖ ^ 2) hσ
  · intro a b hab
    exact hid a b hab

end Internal.FreeEnergyLocal

/-- The energy identity of the free problem between two times holds, in the form
`FreeEnergyLocalHolds`. If `PropagatorBoundHolds`, `GradInvHolds`, `GraphClosedHolds` and
`FreeInvHolds` hold, then for every `P > 0` and `f` in `HH` there is a continuous `y` of period one
that equals `‖gradPart (u(σ))‖²` almost everywhere, with `u = freeInv P f`, and satisfies the
identity. The proof is `Breakdown.Cert.Internal.FreeEnergyLocal.exists_energy_function`. -/
theorem freeEnergyLocalHolds_of (hb : PropagatorBoundHolds) (hg : GradInvHolds)
    (hgc : GraphClosedHolds) (h : FreeInvHolds) : FreeEnergyLocalHolds :=
  fun _ hP f => Internal.FreeEnergyLocal.exists_energy_function hb hg hgc h hP f

end Breakdown.Cert
