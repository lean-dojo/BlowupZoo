/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldStateLimitBParts
public import NavierStokes.Unforced.FracCert.HeldStateLimitBBound
public import NavierStokes.Unforced.FracCert.HeldStateLimitBWeak
public import NavierStokes.Unforced.FracCert.HeldStateLimitBExtract
public import NavierStokes.Unforced.FracCert.DriftSymbolWeak
public import NavierStokes.Unforced.FracCert.HeldWeakProfileParts
public import NavierStokes.Unforced.FracCert.GradientOrthogonal
public import NavierStokes.Unforced.FracCert.QuadraticSquare

/-!
# The weak limit of held solutions, from uniform bounds and an identified limit

## Motivation

Along parameters `pₙ → q` a sequence of held solutions of bounded size must have a limit
state at `q`, in the weak sense of `HeldStateLimitStatement`. This module derives that
statement from two parts: uniform `L²` bounds for the fractional power and the drift
field of held solutions, and the existence of an identified weak limit when these bounds
hold. It serves the analogue with fractional dissipation of the step "a certificate
gives a weak profile" (question `unforced`).

## The idea

The multipliers `κₙ` are bounded by `R/μ`, so a subsequence converges to some `κ₀`. With
the uniform bounds the second part gives a further subsequence and a state at `q` whose
residual with `κ₀` is orthogonal to every solenoidal field. The residual with `κ = 0`
differs from it by the actuator terms, so its pairing with a solenoidal field `ζ` equals
`-∑ κ₀ᵢ ∫ actuatorᵢ·ζ`; the same holds along the sequence with `κₙ`, and `κₙ → κ₀`. This is
the convergence of the pairings in the statement. The lower semicontinuity of the energy
follows from the weak convergence of the gradients and of `Δuₙ`, for the weight of the
certificate and for the weight one.

## Main results

* **all** `Breakdown.SteadyCert.heldStateLimit_of_bounds`: the proposition
  `HeldStateLimitStatement`, from `HeldUniformBoundStatement` and
  `HeldBoundedLimitStatement`.
* **all** `Breakdown.SteadyCert.heldBoundedLimit_of`: the proposition
  `HeldBoundedLimitStatement` (with the bounds and `κₙ → κ₀` there are a subsequence and a
  state at `q` with lower semicontinuous energy, weakly convergent gradients and a
  residual orthogonal to solenoidal fields), from `HeldLimitIdentifyStatement`.

The module also has nine private lemmas: the residual written in its terms and in `L²`,
its pairing split off the actuators, the orthogonality of the residual of a held
solution, and a bound of each multiplier by the size.

## Relations

The statements are defined in `NavierStokes.Unforced.FracCert.HeldStateLimitBParts` and
`NavierStokes.Unforced.FracCert.HeldLimitParts`. The proof uses the lower semicontinuity
lemmas of `NavierStokes.Unforced.FracCert.HeldStateLimitBWeak`.
`NavierStokes.Unforced.FracCert.HeldStateLimitBExports` supplies the hypotheses with
`Breakdown.SteadyCert.heldUniformBound_of` and `Breakdown.SteadyCert.heldLimitIdentify_of`
and obtains `Breakdown.SteadyCert.heldStateLimit_b`.

## What stays open

Nothing inside the module. The uniform bounds and the identified limit are hypotheses
here, proved in `NavierStokes.Unforced.FracCert.HeldStateLimitBBound` and
`NavierStokes.Unforced.FracCert.HeldStateLimitBExtract`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

private theorem held_orthogonal {α : ℝ} (hα1 : 1 < α) (hα2 : α < 5 / 4) {k N : ℕ} (d : FracCertData k N)
    (hd : IsFracCert α d) {p : Fin k → ℝ} (hp : p ∈ box d.radius) {u : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} {P : Space → Space}
    {κ : Fin k → ℝ} (hsol : d.IsHeldSolution α p u G H P κ) (ζ : Space → Space) (hζ : IsSolenoidalL2 ζ) :
    ∫ y, inner ℝ (d.heldResidual α p u G H P κ y) (ζ y) = 0 := by
  have hres := HeldBoundInternal.residual_memLp' hα1 hα2 d hd hp hsol.state κ
  obtain ⟨Q, hQg, hQ⟩ := hsol.equation
  have hQe : (fun y => -d.heldResidual α p u G H P κ y) =ᵐ[volume] Q := by
    filter_upwards [hQ] with y hy
    exact neg_eq_of_add_eq_zero_right hy
  have hQ2 : MemLp Q 2 volume := hres.neg.ae_eq hQe
  have h0 := gradientOrthogonal Q ζ hQg hQ2 hζ
  have e : ∫ y, inner ℝ (d.heldResidual α p u G H P κ y) (ζ y) = -∫ y, inner ℝ (Q y) (ζ y) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hQe] with y hy
    rw [← hy, inner_neg_left, neg_neg]
  rw [e, h0, neg_zero]

theorem heldStateLimit_of_bounds (h1 : HeldUniformBoundStatement) (h2 : HeldBoundedLimitStatement) :
    HeldStateLimitStatement := by
  intro α hα1 hα2 k N d hd p q hp hq hpq u G H P κ R hsol hsize
  obtain ⟨B, hB⟩ := h1 α hα1 hα2 d hd R
  have hμ := hd.multiplierScale_pos
  have hbd : ∀ n, κ n ∈ Metric.closedBall (0 : Fin k → ℝ) (R / d.multiplierScale) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR0 : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (hsize n)
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hR0 hμ.le)).2 fun i => ?_
    rw [Real.norm_eq_abs, le_div_iff₀ hμ, mul_comm]
    exact coord_bound d hd _ _ _ (hsize n) i
  obtain ⟨κ₀, -, φ₁, hφ₁, hκ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  obtain ⟨φ₂, hφ₂, u₀, G₀, H₀, P₀, hst, hlsc, hG, horth⟩ :=
    h2 α hα1 hα2 d hd (fun n => p (φ₁ n)) q (fun n => hp (φ₁ n)) hq (hpq.comp hφ₁.tendsto_atTop)
      (fun n => u (φ₁ n)) (fun n => G (φ₁ n)) (fun n => H (φ₁ n)) (fun n => P (φ₁ n)) (fun n => κ (φ₁ n))
      R B κ₀ (fun n => hsol (φ₁ n)) (fun n => hsize (φ₁ n))
      (fun n => hB (p (φ₁ n)) (hp (φ₁ n)) _ _ _ _ _ (hsol (φ₁ n)) (hsize (φ₁ n))) hκ
  refine ⟨fun n => φ₁ (φ₂ n), hφ₁.comp hφ₂, u₀, G₀, H₀, P₀, hst, hlsc, hG, ?_⟩
  intro ζ hζ
  have h0 := HeldBoundInternal.residual_memLp' hα1 hα2 d hd hq hst 0
  have hlim : ∫ y, inner ℝ (d.heldResidual α q u₀ G₀ H₀ P₀ 0 y) (ζ y) =
      -∑ i, κ₀ i * ∫ y, inner ℝ (d.actuator i y) (ζ y) := by
    have e := residual_pair d α q u₀ G₀ H₀ P₀ κ₀ ζ h0 hζ.1 hd.actuator_two
    rw [horth ζ hζ] at e
    linarith
  have hseq : (fun n => ∫ y, inner ℝ (d.heldResidual α (p (φ₁ (φ₂ n))) (u (φ₁ (φ₂ n))) (G (φ₁ (φ₂ n)))
      (H (φ₁ (φ₂ n))) (P (φ₁ (φ₂ n))) 0 y) (ζ y)) =
      fun n => -∑ i, κ (φ₁ (φ₂ n)) i * ∫ y, inner ℝ (d.actuator i y) (ζ y) := by
    funext n
    have hn := hsol (φ₁ (φ₂ n))
    have e := residual_pair d α _ _ _ _ _ (κ (φ₁ (φ₂ n))) ζ
      (HeldBoundInternal.residual_memLp' hα1 hα2 d hd (hp (φ₁ (φ₂ n))) hn.state 0) hζ.1 hd.actuator_two
    rw [held_orthogonal hα1 hα2 d hd (hp (φ₁ (φ₂ n))) hn ζ hζ] at e
    linarith
  rw [hseq, hlim]
  refine Filter.Tendsto.neg (tendsto_finsetSum _ fun i _ => ?_)
  exact ((((continuous_apply i).tendsto κ₀).comp (hκ.comp hφ₂.tendsto_atTop))).mul_const _

open WeakFieldLimit in
theorem heldBoundedLimit_of (h : HeldLimitIdentifyStatement) : HeldBoundedLimitStatement := by
  intro α hα1 hα2 k N d hd p q hp hq hpq u G H P κ R B κ₀ hsol hsize hB hκ
  obtain ⟨φ, hφ, u₀, G₀, H₀, P₀, hst, hGw, hTw, horth⟩ :=
    h α hα1 hα2 d hd p q hp hq hpq u G H P κ R B κ₀ hsol hsize hB hκ
  have hGc : ∀ n i, MemLp (fun y => G (φ n) y (unitVector i)) 2 volume := fun n i =>
    LinearStateClosedInternal.col_memLp (hsol (φ n)).state.second.measurable_gradient
      (hsol (φ n)).state.second.gradient_two i
  have hG₀c : ∀ i, MemLp (fun y => G₀ y (unitVector i)) 2 volume := fun i =>
    LinearStateClosedInternal.col_memLp hst.second.measurable_gradient hst.second.gradient_two i
  refine ⟨φ, hφ, u₀, G₀, H₀, P₀, hst, ?_, fun E hE hEi => entryInner_tendsto hGc hG₀c hGw E hE hEi, horth⟩
  intro ε hε
  have h1 := weighted_entry_lsc hGc hG₀c hGw hd.weight_measurable
    (fun y => hd.weightMin_pos.le.trans (hd.weight_lower y)) hd.weight_upper (ε / 2) (by linarith)
  have h2 := weighted_lsc (fun n => trace_two (hsol (φ n)).state.second) (trace_two hst.second)
    (w := fun _ => (1 : ℝ)) (wmax := 1) measurable_const (fun _ => zero_le_one) (fun _ => le_refl 1) hTw
    (ε / 2) (by linarith)
  filter_upwards [h1, h2] with n h1 h2
  simp only [one_mul] at h2
  unfold FracCertData.energy weightedEnergy
  linarith

end SteadyCert

end Breakdown
