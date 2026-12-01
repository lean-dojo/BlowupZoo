/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# An orbit is a continuous curve in every homogeneous Sobolev class

The homogeneous Sobolev norms `homSob k (w s)` of an orbit `w` are finite at every self-similar time
`s`, for every `k`, and `w` is continuous in each of these norms.
`Breakdown.FarField.orbitHomSobolevOfWindows_holds` proves this proposition, `OrbitHomSobolev`, from
`OrbitWindows`, `MildSmoothing` and `DilateSymbol`. For each `s₀` the window curve
`t ↦ dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))` is a mild solution, hence a curve in each Sobolev class,
and a dilation carries this back to `w`. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it.

## Motivation

The smoothing of mild solutions is a statement in the time `t` of the equations. An orbit is
a curve in the self-similar time `s`. This module transfers the statement: for every orbit
`w` and every `k`, the norm `homSob k (w s)` is finite for all `s`, and `w` is continuous in
this norm. This is the proposition `OrbitHomSobolev`. It serves the regularity of an orbit in
the proof that a weak profile gives a profile, on the way from a cell system to the
statement on the torus (question `unforced`).

## The idea

Fix `s₀`. The window curve `u(t) = dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))` is a mild solution
on `[0, T]` for every `T < 1`, so it is a continuous curve in each Sobolev class on `[a', T]`
for `a' > 0`. The orbit is recovered by `w(σ) = dilX μ (u (1 - μ))` with `μ = e^{-(σ - s₀)}`.
A dilation multiplies `homSob k` by `μ^{k + 1/2}`, and `μ ↦ dilX μ x` is continuous in this
norm when the norm of `x` is finite. For `s > s₀` this gives the finiteness at `s`, and the
continuity at `s` from the two continuities and the inequality
`homSob k (a + b) ≤ 2 (homSob k a + homSob k b)`. Every `s` is reached with `s₀ = s - 1`.

## Main results

* **all** `Breakdown.FarField.orbitHomSobolevOfWindows_holds`: the proposition
  `OrbitHomSobolevOfWindows`, that is
  `OrbitWindows → MildSmoothing → DilateSymbol → OrbitHomSobolev`. The conclusion: for every
  orbit `w` of the realization and every `k`, `IsHomSobolevCurve k w univ`.

The module has 7 private declarations: the window curve, the inverse of a dilation, the
inequality for a sum, and the statement near one time.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`. The
hypotheses are proved in `NavierStokes.Unforced.CertTorus.OrbitWindows`,
`NavierStokes.Unforced.CertTorus.MildSmoothing` and
`NavierStokes.Unforced.CertTorus.DilateSymbol`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.OrbitDerivBoundOfSymbolCurve` and `Breakdown.FarField.OrbitTailOfSymbolCurve`.

## What stays open

Nothing: the implication is proved as stated, for every orbit of the realization on the
Fourier side.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

private theorem symX_add_ae (a b : X) : symX (a + b) =ᵐ[volume] symX a + symX b :=
  Lp.coeFn_add (a : L2C) (b : L2C)

private theorem homSob_add_le (k : ℕ) (a b : X) :
    homSob k (a + b) ≤ 2 * (homSob k a + homSob k b) := by
  have hma : AEMeasurable (fun ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symX a ξ‖ₑ ^ 2) volume := by
    refine (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable.mul ?_
    exact (Lp.aestronglyMeasurable (a : L2C)).eNorm.pow_const 2
  calc homSob k (a + b)
      = ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symX a ξ + symX b ξ‖ₑ ^ 2 := by
        unfold homSob homNormSq
        refine lintegral_congr_ae ?_
        filter_upwards [symX_add_ae a b] with ξ h
        rw [h, Pi.add_apply]
    _ ≤ ∫⁻ ξ, 2 * (ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symX a ξ‖ₑ ^ 2 +
          ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symX b ξ‖ₑ ^ 2) := by
        refine lintegral_mono fun ξ => ?_
        calc ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symX a ξ + symX b ξ‖ₑ ^ 2
            ≤ ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * (2 * (‖symX a ξ‖ₑ ^ 2 + ‖symX b ξ‖ₑ ^ 2)) :=
              mul_le_mul' le_rfl ((pow_le_pow_left₀ (by positivity) (eNorm_add_le _ _) 2).trans
                (ennreal_add_sq_le_two_mul _ _))
          _ = _ := by ring
    _ = 2 * (homSob k a + homSob k b) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hma]
        rfl

private def windowCurve (w : ℝ → X) (s₀ t : ℝ) : X := dilX (1 - t)⁻¹ (w (s₀ - Real.log (1 - t)))

private theorem eq_dilX_windowCurve (w : ℝ → X) (s₀ σ : ℝ) :
    w σ = dilX (exp (-(σ - s₀))) (windowCurve w s₀ (1 - exp (-(σ - s₀)))) := by
  unfold windowCurve
  rw [sub_sub_cancel, Real.log_exp, show s₀ - -(σ - s₀) = σ by ring,
    Freq.dilX_inv_cancel (exp_pos _)]

set_option maxHeartbeats 1000000 in
private theorem homSobolev_near (hOW : OrbitWindows) (hMS : MildSmoothing) (hDS : DilateSymbol)
    {w : ℝ → X} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (hw : realization.F.IsOrbit (realization.rot R) w P) (k : ℕ) (s₀ s : ℝ) (hs : s₀ < s) :
    homSob k (w s) < ⊤ ∧ Tendsto (fun σ => homSob k (w σ - w s)) (𝓝 s) (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c, exp (-(s - s₀)) = c := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [← hc]
    exact exp_pos _
  have hc1 : c < 1 := by
    rw [← hc, Real.exp_lt_one_iff]
    linarith
  have hT0 : 0 < 1 - c / 2 := by linarith
  have hT1 : 1 - c / 2 < 1 := by linarith
  have ha : (1 - c) / 2 ∈ Ioo 0 (1 - c / 2) := ⟨by linarith, by linarith⟩
  have hmild : IsMildX (windowCurve w s₀) 0 (1 - c / 2) := hOW w P R hw s₀ _ hT0 hT1
  have hS : IsHomSobolevCurve k (windowCurve w s₀) (Icc ((1 - c) / 2) (1 - c / 2)) :=
    hMS _ 0 _ hT0 hmild _ ha k
  have htI : 1 - c ∈ Ioo ((1 - c) / 2) (1 - c / 2) := ⟨by linarith, by linarith⟩
  have hfin : homSob k (windowCurve w s₀ (1 - c)) < ⊤ := hS.1 _ (Ioo_subset_Icc_self htI)
  have hws : w s = dilX c (windowCurve w s₀ (1 - c)) := by
    rw [← hc]
    exact eq_dilX_windowCurve w s₀ s
  refine ⟨?_, ?_⟩
  · rw [hws, (hDS c hc0 _).1 k]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hμt : Tendsto (fun σ => exp (-(σ - s₀))) (𝓝 s) (𝓝 c) := by
    rw [← hc]
    exact (continuous_exp.comp (by fun_prop : Continuous fun σ : ℝ => -(σ - s₀))).tendsto s
  have htn : Tendsto (fun σ => 1 - exp (-(σ - s₀))) (𝓝 s) (𝓝 (1 - c)) :=
    tendsto_const_nhds.sub hμt
  have htt : Tendsto (fun σ => 1 - exp (-(σ - s₀))) (𝓝 s)
      (𝓝[Icc ((1 - c) / 2) (1 - c / 2)] (1 - c)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn ?_
    exact (htn.eventually (isOpen_Ioo.mem_nhds htI)).mono fun σ h => Ioo_subset_Icc_self h
  have h1 : Tendsto (fun σ => homSob k (windowCurve w s₀ (1 - exp (-(σ - s₀))) -
      windowCurve w s₀ (1 - c))) (𝓝 s) (𝓝 0) :=
    (hS.2 (1 - c) (Ioo_subset_Icc_self htI)).comp htt
  have hfac : Tendsto (fun σ => ENNReal.ofReal (exp (-(σ - s₀)) ^ ((k : ℝ) + 1 / 2))) (𝓝 s)
      (𝓝 (ENNReal.ofReal (c ^ ((k : ℝ) + 1 / 2)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hμt.rpow_const (Or.inl hc0.ne'))
  have h2 : Tendsto (fun ν => homSob k (dilX ν (windowCurve w s₀ (1 - c)) -
      dilX c (windowCurve w s₀ (1 - c)))) (𝓝 c) (𝓝 0) :=
    ((hDS c hc0 _).2.1 k).resolve_right hfin.ne
  have hlim := ENNReal.Tendsto.const_mul
    ((ENNReal.Tendsto.mul hfac (Or.inr ENNReal.zero_ne_top) h1
      (Or.inr ENNReal.ofReal_ne_top)).add (h2.comp hμt)) (a := 2) (Or.inr (by norm_num))
  have e : (2 : ℝ≥0∞) * (ENNReal.ofReal (c ^ ((k : ℝ) + 1 / 2)) * 0 + 0) = 0 := by simp
  rw [e] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => by positivity) fun σ => ?_
  have hsplit : w σ - w s = dilX (exp (-(σ - s₀)))
      (windowCurve w s₀ (1 - exp (-(σ - s₀))) - windowCurve w s₀ (1 - c)) +
      (dilX (exp (-(σ - s₀))) (windowCurve w s₀ (1 - c)) - dilX c (windowCurve w s₀ (1 - c))) := by
    rw [map_sub, sub_add_sub_cancel, ← hws, ← eq_dilX_windowCurve w s₀ σ]
  rw [hsplit]
  refine (homSob_add_le k _ _).trans ?_
  rw [(hDS _ (exp_pos _) _).1 k]
  exact le_rfl

/-- `OrbitWindows`, `MildSmoothing` and `DilateSymbol` imply `OrbitHomSobolev`. This implication is
the proposition `OrbitHomSobolevOfWindows`. The conclusion says: for every orbit `w` of the
realization and every `k`, `IsHomSobolevCurve k w univ`, that is, `homSob k (w s)` is finite at
every `s` and `w` is continuous with respect to `homSob k`. -/
theorem orbitHomSobolevOfWindows_holds : OrbitHomSobolevOfWindows := by
  intro hOW hMS hDS w P R hw k
  refine ⟨fun s _ => (homSobolev_near hOW hMS hDS hw k (s - 1) s (by linarith)).1, fun s _ => ?_⟩
  rw [nhdsWithin_univ]
  exact (homSobolev_near hOW hMS hDS hw k (s - 1) s (by linarith)).2

end Breakdown.FarField
