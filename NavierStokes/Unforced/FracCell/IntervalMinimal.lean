/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StSpectral

/-!
# The resolvent on `[-1, 1]` minimizes the smoothing functional

## Motivation

The value `∫ intervalSmoothed μ p · p` is used in the spectral bound as the smallest value
of `∫ (p - w)² + μ⁻¹ ∫ w'²` over functions `w` that vanish at `±1`. This module proves that
it is a lower bound for every Lipschitz `w` with these boundary values, so that trial
functions give upper bounds for it. It serves the analogue with fractional dissipation
(question `unforced`), in the spectral bound of the cell system.

## The idea

Let `u = intervalResolvent μ p`, which is `C²`, vanishes at `±1` and satisfies
`u'' = μ (u - p)`. For a Lipschitz `w` with `w(±1) = 0` expand both terms around `u`:
`∫ (p - w)² = ∫ (p - u)² + ∫ (u - w)² - 2 ∫ (u - p) u + 2 ∫ (u - p) w` and
`∫ w'² = ∫ (w' - u')² + 2 ∫ u' w' - ∫ u'²`. Integration by parts, for absolutely continuous
functions and with the boundary values zero, gives `μ⁻¹ ∫ u' w' = -∫ (u - p) w` and
`μ⁻¹ ∫ u'² = -∫ (u - p) u`. The cross terms cancel, and what remains is the value at `u`
plus `∫ (u - w)² + μ⁻¹ ∫ (w' - u')² ≥ 0`. The value at `u` is `∫ intervalSmoothed μ p · p`
by the energy identity.

## Main results

* **all** `Breakdown.CellCert.Spectral.intervalMinimal_of`: if `IntervalIdentityStatement`
  holds, then `IntervalMinimalStatement` holds: for every `μ > 0`, real polynomial `p` and
  Lipschitz `w : ℝ → ℝ` with `w(-1) = w(1) = 0`,
  `∫_{-1}^{1} intervalSmoothed μ p · p ≤ ∫_{-1}^{1} (p - w)² + μ⁻¹ ∫_{-1}^{1} w'²`.
* **all** `Breakdown.CellCert.Spectral.IntervalMinimalInternal.resolvent_second`: for
  `μ > 0`, `(intervalResolvent μ p)'' (x) = μ (intervalResolvent μ p x - p(x))` at every `x`.
* **general lemma** `Breakdown.CellCert.Spectral.IntervalMinimalInternal.second_form`: the second
  derivative of `E(x) - A cosh(s x) - B sinh(s x)` for a polynomial `E`.

## Relations

The statements are in `NavierStokes.Unforced.FracCell.StSpectral`; the hypothesis is proved
in `NavierStokes.Unforced.FracCell.IntervalIdentity`. The theorem is used by
`NavierStokes.Unforced.FracCell.SpectralAssembly` and
`NavierStokes.Unforced.FracCell.FieldWitness`, and it is the hypothesis of
`Breakdown.CellCert.Spectral.intervalClosed_of` and
`Breakdown.CellCert.Spectral.intervalMonotone_of`.

The module uses the shared lemma `Breakdown.CellCert.Spectral.evenSeries_second` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

## What stays open

Nothing inside the module. The energy identity is a hypothesis of the theorem; the library
proves it.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

namespace IntervalMinimalInternal

theorem second_form (E : ℝ[X]) (A B s : ℝ) :
    deriv (deriv (fun x => E.eval x - A * Real.cosh (s * x) - B * Real.sinh (s * x))) =
      fun x => (derivative (derivative E)).eval x
        - s ^ 2 * (A * Real.cosh (s * x) + B * Real.sinh (s * x)) := by
  have h1 : ∀ x, HasDerivAt (fun x => E.eval x - A * Real.cosh (s * x) - B * Real.sinh (s * x))
      ((derivative E).eval x - A * s * Real.sinh (s * x) - B * s * Real.cosh (s * x)) x := by
    intro x
    have hc := ((hasDerivAt_id x).const_mul s).cosh
    have hs := ((hasDerivAt_id x).const_mul s).sinh
    convert ((E.hasDerivAt x).sub (hc.const_mul A)).sub (hs.const_mul B) using 1
    all_goals first | rfl | (simp only [id, mul_one]; ring)
  have hd1 : deriv (fun x => E.eval x - A * Real.cosh (s * x) - B * Real.sinh (s * x)) =
      fun x => (derivative E).eval x - A * s * Real.sinh (s * x) - B * s * Real.cosh (s * x) :=
    funext fun x => (h1 x).deriv
  rw [hd1]
  funext x
  have hc := ((hasDerivAt_id x).const_mul s).cosh
  have hs := ((hasDerivAt_id x).const_mul s).sinh
  have h2 : HasDerivAt
      (fun x => (derivative E).eval x - A * s * Real.sinh (s * x) - B * s * Real.cosh (s * x))
      ((derivative (derivative E)).eval x
        - s ^ 2 * (A * Real.cosh (s * x) + B * Real.sinh (s * x))) x := by
    convert (((derivative E).hasDerivAt x).sub (hs.const_mul (A * s))).sub (hc.const_mul (B * s))
      using 1
    all_goals first | rfl | (simp only [id, mul_one]; ring)
  exact h2.deriv

theorem resolvent_second (μ : ℝ) (hμ : 0 < μ) (p : ℝ[X]) (x : ℝ) :
    deriv (deriv (intervalResolvent μ p)) x = μ * (intervalResolvent μ p x - p.eval x) := by
  have hu : intervalResolvent μ p = fun x => (evenSeries μ p).eval x
      - ((evenSeries μ p).eval 1 + (evenSeries μ p).eval (-1)) / (2 * Real.cosh (Real.sqrt μ))
        * Real.cosh (Real.sqrt μ * x)
      - ((evenSeries μ p).eval 1 - (evenSeries μ p).eval (-1)) / (2 * Real.sinh (Real.sqrt μ))
        * Real.sinh (Real.sqrt μ * x) := by
    funext y
    simp only [intervalResolvent, intervalSmoothed]
    ring
  rw [hu, second_form, evenSeries_second μ hμ.ne' p, Real.sq_sqrt hμ.le]
  simp only [eval_smul, eval_sub, smul_eq_mul]
  ring

end IntervalMinimalInternal

open IntervalMinimalInternal in
theorem intervalMinimal_of (h1 : IntervalIdentityStatement) : IntervalMinimalStatement := by
  intro μ p hμ w hwL hw0 hw1
  obtain ⟨K, hK⟩ := hwL
  obtain ⟨hC, hu0, hu1, hval⟩ := h1 μ p hμ
  rw [← hval]
  have hODE : ∀ x, deriv (deriv (intervalResolvent μ p)) x
      = μ * (intervalResolvent μ p x - p.eval x) := resolvent_second μ hμ p
  set u := intervalResolvent μ p with hu_def
  have hPc : Continuous fun x => p.eval x := p.continuous
  have huc : Continuous u := hC.continuous
  have hC1 : ContDiff ℝ 1 (deriv u) := hC.deriv'
  have hu'c : Continuous (deriv u) := hC1.continuous
  have hwc : Continuous w := hK.continuous
  have hwAC : AbsolutelyContinuousOnInterval w (-1) 1 :=
    hK.lipschitzOnWith.absolutelyContinuousOnInterval
  have huAC : AbsolutelyContinuousOnInterval u (-1) 1 :=
    (hC.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hu'AC : AbsolutelyContinuousOnInterval (deriv u) (-1) 1 :=
    hC1.contDiffOn.absolutelyContinuousOnInterval
  have hw'i : IntervalIntegrable (deriv w) volume (-1) 1 := hwAC.intervalIntegrable_deriv
  have hw'b : ∀ x, |deriv w x| ≤ K := fun x => by
    have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hK
    simpa using this
  have hw'2 : IntervalIntegrable (fun x => deriv w x ^ 2) volume (-1) 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (K : ℝ) ^ 2) intervalIntegrable_const
      ((measurable_deriv w).pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw'b x) 2
  have huw : IntervalIntegrable (fun x => deriv u x * deriv w x) volume (-1) 1 :=
    hw'i.continuousOn_mul hu'c.continuousOn
  have hci : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-1) 1 :=
    fun f hf => hf.intervalIntegrable _ _
  have hdd : IntervalIntegrable (fun x => (deriv w x - deriv u x) ^ 2) volume (-1) 1 := by
    have := (hw'2.sub (huw.const_mul 2)).add (hci (fun x => deriv u x ^ 2) (by fun_prop))
    convert this using 1
    funext x
    ring
  have hIBPw : ∫ x in (-1 : ℝ)..1, deriv u x * deriv w x
      = -∫ x in (-1 : ℝ)..1, deriv (deriv u) x * w x := by
    rw [hu'AC.integral_mul_deriv_eq_deriv_mul hwAC, hw0, hw1]
    ring
  have hIBPu : ∫ x in (-1 : ℝ)..1, deriv u x ^ 2
      = -∫ x in (-1 : ℝ)..1, deriv (deriv u) x * u x := by
    have h := hu'AC.integral_mul_deriv_eq_deriv_mul huAC
    rw [hu0, hu1] at h
    simp only [sq]
    rw [h]
    ring
  have hc1 : ∫ x in (-1 : ℝ)..1, deriv (deriv u) x * w x
      = μ * ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * w x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [hODE]
    ring
  have hc2 : ∫ x in (-1 : ℝ)..1, deriv (deriv u) x * u x
      = μ * ∫ x in (-1 : ℝ)..1, (u x - p.eval x) * u x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [hODE]
    ring
  have ha1 : ∫ x in (-1 : ℝ)..1, (p.eval x - w x) ^ 2
      = (∫ x in (-1 : ℝ)..1, (p.eval x - u x) ^ 2) + (∫ x in (-1 : ℝ)..1, (u x - w x) ^ 2)
        - 2 * (∫ x in (-1 : ℝ)..1, (u x - p.eval x) * u x)
        + 2 * (∫ x in (-1 : ℝ)..1, (u x - p.eval x) * w x) := by
    have hf : (fun x => (p.eval x - w x) ^ 2) = fun x => ((p.eval x - u x) ^ 2 + (u x - w x) ^ 2)
        - 2 * ((u x - p.eval x) * u x) + 2 * ((u x - p.eval x) * w x) := by
      funext x
      ring
    rw [hf, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals exact hci _ (by fun_prop)
  have hb1 : ∫ x in (-1 : ℝ)..1, deriv w x ^ 2
      = (∫ x in (-1 : ℝ)..1, (deriv w x - deriv u x) ^ 2)
        + 2 * (∫ x in (-1 : ℝ)..1, deriv u x * deriv w x)
        - ∫ x in (-1 : ℝ)..1, deriv u x ^ 2 := by
    have hf : (fun x => deriv w x ^ 2) = fun x => ((deriv w x - deriv u x) ^ 2
        + 2 * (deriv u x * deriv w x)) - deriv u x ^ 2 := by
      funext x
      ring
    rw [hf, intervalIntegral.integral_sub (hdd.add (huw.const_mul 2)) (hci _ (by fun_prop)),
      intervalIntegral.integral_add hdd (huw.const_mul 2), intervalIntegral.integral_const_mul]
  have h3 : 0 ≤ ∫ x in (-1 : ℝ)..1, (u x - w x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have h4 : 0 ≤ ∫ x in (-1 : ℝ)..1, (deriv w x - deriv u x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hk2 : μ⁻¹ * ∫ x in (-1 : ℝ)..1, deriv u x ^ 2
      = -∫ x in (-1 : ℝ)..1, (u x - p.eval x) * u x := by
    rw [hIBPu, hc2]
    field_simp
  have hk4 : μ⁻¹ * ∫ x in (-1 : ℝ)..1, deriv u x * deriv w x
      = -∫ x in (-1 : ℝ)..1, (u x - p.eval x) * w x := by
    rw [hIBPw, hc1]
    field_simp
  have h5 : 0 ≤ μ⁻¹ * ∫ x in (-1 : ℝ)..1, (deriv w x - deriv u x) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hμ.le) h4
  rw [ha1, hb1]
  have hexp : μ⁻¹ * ((∫ x in (-1 : ℝ)..1, (deriv w x - deriv u x) ^ 2)
        + 2 * (∫ x in (-1 : ℝ)..1, deriv u x * deriv w x)
        - ∫ x in (-1 : ℝ)..1, deriv u x ^ 2)
      = μ⁻¹ * (∫ x in (-1 : ℝ)..1, (deriv w x - deriv u x) ^ 2)
        + 2 * (μ⁻¹ * ∫ x in (-1 : ℝ)..1, deriv u x * deriv w x)
        - μ⁻¹ * ∫ x in (-1 : ℝ)..1, deriv u x ^ 2 := by
    ring
  rw [hexp]
  linarith

end Spectral

end CellCert

end Breakdown
