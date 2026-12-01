/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothMuRest
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuTransport
import PDE.Analysis.ENNReal.Basic

/-!
# The lower bound for the velocity part of the multiplier: smooth perturbations, mode weights

## Motivation

The multiplier field of a perturbation `v` contains, for each mode, the mode of `v` times
`i muW`. The coercive theorems need a lower bound for the pairing of this part with the right
side of the linearized equation. This module proves the bound for smooth perturbations and
weights given mode by mode: the node `ModeMuEstimateSmoothHolds` of the coercive theorems
(chains coercive and cell; question `unforced`).

## The idea

Write `v_ι(σ, y)` for the mode `ι = (n, k)` of `v`: its Fourier coefficient of frequency `n` in
the time shift and of order `k` in the rotation about the axis. Let `Q` be the divergence-free
part of the right side `F = (1/P) ∂σv + ½ v + ½ (y·∇)v - Δv + (W·∇)v + (v·∇)W` (`smoothRight`)
and `μ_ι` the weight `muW` of the class of `ι`. The pairing is `Σ_ι ∫∫ Re(i μ_ι v_ι · conj Q_ι)`
(`muPairing`). In the mode `ι` the time derivative and the rotation at the rate of the class
act as `i ω_ι` with `ω_ι(y) = 2πn/P + k rate(y)` (`dop`), and admissible weights have
`μ_ι ω_ι ≥ 0`. So the part `F - (v·∇)W` gives `∫∫ |μ_ι| |ω_ι| |v_ι|²` minus a transport loss,
and the rest of `Q`, which holds `(v·∇)W` and the pressure, costs at most a pressure loss. The
module adds the two bounds for each mode and sums over the modes. With the seminorm
`S = Σ_ι ∫∫ |μ_ι| |ω_ι| |v_ι|²` (`frequencySeminormSq`) the result is
`muPairing - cμ S ≥ (1 - cμ) S - Σ_ι ∫∫ (transport loss + pressure loss)`.

## Main results

* **all** `Breakdown.Coercive.modeMuEstimateSmoothHolds_of`: the propositions
  `ModeSquareSumHolds`, `ModeDerivativeHolds`, `ModeRotationHolds`, `SolenoidalModeHolds`,
  `SmoothPerturbationIsPerturbationHolds` and `WeightedSumSecondPartialsPairingHolds` imply
  `ModeMuEstimateSmoothHolds`. That is: for admissible mode weights `m`, valid bounds `b` of a
  `C²`, time periodic, divergence-free `W` with `|∇ʲW| ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`, every
  smooth perturbation `v` and every divergence-free part `Q` of `smoothRight P W v`, the bound
  above holds in the form `IsSplitLowerBound`, with the terms `modeMuPos` and `modeMuRest`.
* **all** `Breakdown.Coercive.Internal.MuSmooth.mode_bound_of`: one mode. If the pairing with
  `Q` is the pairing with the inner part plus the pairing with a field `Y`, the transport bound
  `dopMode + (-q)⁺ ≤ q⁺ + ∫∫ transportLoss` holds for the pairing `q` with the inner part, and
  `-pairMode m v Y ι ≤ ∫∫ pressureLoss`, then
  `dopMode + (-p)⁺ ≤ p⁺ + restMode` with `p = pairMode m v Q ι`.
* **all** `Breakdown.Coercive.Internal.MuSmooth.restMode_split`,
  `Breakdown.Coercive.Internal.MuSmooth.rest_measurable_of`: when the two losses are
  measurable, `restMode` is the sum of their integrals and its integrand is measurable.

The module has no further public declarations.

## Relations

The six hypotheses are propositions of `NavierStokes.Unforced.Cert.CoerciveNodes`. The module
uses `Breakdown.Coercive.Internal.MuTransport.transport_bound_of`,
`Breakdown.Coercive.Internal.MuSmooth.pressure_bound_of`,
`Breakdown.Coercive.Internal.MuSmooth.pair_split_of`,
`Breakdown.Coercive.Internal.MuSmooth.rest_finite_of`,
`Breakdown.Coercive.Internal.MuSmooth.pair_summable_of` and
`Breakdown.Coercive.Internal.MuSmooth.split_of_modes`.
`NavierStokes.Unforced.Cert.CoerciveMain` passes the theorem to
`Breakdown.Coercive.multiplierDensityHolds_of_nodes`, the assembly behind
`Breakdown.ModeWeights.multiplier_density_proved`.

## What stays open

The theorem is an implication from six propositions; `NavierStokes.Unforced.Cert.CoerciveMain`
supplies their proofs. It is for smooth perturbations;
`Breakdown.Coercive.modeDensityPassageHolds_of` passes to all perturbations. That the weights
are admissible and that the bounds `b` are valid for `W` are hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.MuSmooth

theorem rest_measurable_of {C : Type} (m : ModeWeights C) (W v : ℝ → Space → Space) (ι : ℤ × ℤ)
    (h : Measurable (fun p : ℝ × Space => transportLoss m W v ι p.1 p.2) ∧
      Measurable (fun p : ℝ × Space => pressureLoss m W v ι p.1 p.2)) :
    Measurable (fun p : ℝ × Space => ENNReal.ofReal (-modeMuRest m W v (gradField v) ι p.1 p.2)) := by
  simp_rw [neg_rest_eq]
  exact (h.1.add h.2).ennreal_ofReal

theorem restMode_split {C : Type} (m : ModeWeights C) (hη : ∀ c, 0 < m.eta c) (W v : ℝ → Space → Space)
    (ι : ℤ × ℤ)
    (h : Measurable (fun p : ℝ × Space => transportLoss m W v ι p.1 p.2) ∧
      Measurable (fun p : ℝ × Space => pressureLoss m W v ι p.1 p.2)) :
    restMode m W v ι = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (transportLoss m W v ι σ y))
      + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (pressureLoss m W v ι σ y) := by
  unfold restMode
  have hpt : ∀ σ y, ENNReal.ofReal (-modeMuRest m W v (gradField v) ι σ y)
      = ENNReal.ofReal (transportLoss m W v ι σ y) + ENNReal.ofReal (pressureLoss m W v ι σ y) :=
    fun σ y => by
      rw [neg_rest_eq, ENNReal.ofReal_add (transportLoss_nonneg m W v ι σ y)
        (pressureLoss_nonneg m hη W v ι σ y)]
  simp_rw [hpt]
  have hT := h.1.ennreal_ofReal
  have hin : ∀ σ, ∫⁻ y, (ENNReal.ofReal (transportLoss m W v ι σ y) + ENNReal.ofReal (pressureLoss m W v ι σ y))
      = (∫⁻ y, ENNReal.ofReal (transportLoss m W v ι σ y)) + ∫⁻ y, ENNReal.ofReal (pressureLoss m W v ι σ y) :=
    fun σ => lintegral_add_left (hT.comp measurable_prodMk_left) _
  simp_rw [hin]
  exact lintegral_add_left (hT.lintegral_prod_right' (ν := volume)) _

theorem mode_bound_of {C : Type} (m : ModeWeights C) (P : ℝ) (hη : ∀ c, 0 < m.eta c)
    (W v Q Y : ℝ → Space → Space) (ι : ℤ × ℤ)
    (h : Measurable (fun p : ℝ × Space => transportLoss m W v ι p.1 p.2) ∧
      Measurable (fun p : ℝ × Space => pressureLoss m W v ι p.1 p.2))
    (hsplit : pairMode m v Q ι = pairMode m v (innerPart P W v) ι
      + pairMode m v Y ι)
    (htr : dopMode m P v ι + ENNReal.ofReal (-pairMode m v (innerPart P W v) ι)
      ≤ ENNReal.ofReal (pairMode m v (innerPart P W v) ι)
        + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (transportLoss m W v ι σ y))
    (hpr : ENNReal.ofReal (-pairMode m v Y ι)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (pressureLoss m W v ι σ y)) :
    dopMode m P v ι + ENNReal.ofReal (-pairMode m v Q ι)
      ≤ ENNReal.ofReal (pairMode m v Q ι) + restMode m W v ι := by
  rw [restMode_split m hη W v ι h]
  set R1 := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (transportLoss m W v ι σ y)
  set R2 := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (pressureLoss m W v ι σ y)
  set TD := pairMode m v (innerPart P W v) ι
  set TY := pairMode m v Y ι
  rw [hsplit]
  by_cases h1 : R1 = ⊤
  · rw [h1]
    simp
  by_cases h2 : R2 = ⊤
  · rw [h2]
    simp
  obtain ⟨hDt, hD⟩ := ne_top_and_toReal_le_add_toReal h1 htr
  have hY : -TY ≤ R2.toReal := by
    have := ENNReal.toReal_mono h2 hpr
    rw [ENNReal.toReal_ofReal'] at this
    exact le_trans (le_max_left _ _) this
  rw [← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ofReal_add_neg_le_of_sub_le ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by linarith)

end Internal.MuSmooth

open Internal.MuSmooth in
theorem modeMuEstimateSmoothHolds_of (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds)
    (hRotM : ModeRotationHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds) : ModeMuEstimateSmoothHolds := by
  intro C m P b w W w₀ epsSup epsGradSup ratio hm hb hW hWp hWdiv hWdecay _hwb v hv Q hQ
  have hL := fun ι => loss_measurable_of m P b w W hm hW v hv ι
  obtain ⟨Q', hQ', hsplit⟩ := pair_split_of hPars hSolenoidal m P b w W hm hW hWp hWdiv hWdecay v hv Q hQ
  exact split_of_modes m P W v Q hm.cμ_lt_one hm.eta_pos
    (fun ι => rest_measurable_of m W v ι (hL ι))
    (fun ι => dop_measurable_of m P b w hm v hv ι)
    (rest_finite_of hPars m P b w W hm hb hW hWp hWdecay v hv)
    (pair_summable_of hPars m P b w hm v hv _ Q hQ)
    (fun ι => mode_bound_of m P hm.eta_pos W v Q _ ι (hL ι) (hsplit ι)
      (Breakdown.Coercive.Internal.MuTransport.transport_bound_of hPars hDer hRotM hSP hSsp m P b w W hm hb hW hWp hWdiv hWdecay v hv ι)
      (pressure_bound_of hPars hSolenoidal m P b w W hm hb hW hWp hWdiv hWdecay v hv Q hQ Q' hQ' ι))

end Coercive

end Breakdown
