/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsApprox

/-!
# The cut-off self-similar field on the torus: smoothness, divergence and support

A profile's self-similar solution `u` is cut off near the centre of the cell as `χ u + ∇χ × A` with
`curl A = u`, so it stays divergence free. `Breakdown.Periodic.approxFieldProperties` shows, given
`SelfSimilarSolves`, `HomotopyCurl` and `CutoffDivergenceFree`, that it is smooth for `t < T`,
divergence free, zero at distance `≥ 1/8` from the centre and equal to `u` at distance `≤ 1/16`.
`NavierStokes.Unforced.Torus.Main` closes it as `Breakdown.Periodic.approxFieldProperties_holds`.

## Motivation

The torus chain (question `unforced`) derives the breakdown statement on the torus from a
profile, `Breakdown.breakdown_on_torus`. Its approximate solution is the self-similar solution
of the profile, cut off near the centre of the periodicity cell. Is this cut-off field smooth
and divergence free, and where does it agree with the self-similar solution? This module
answers that. It serves the construction of the approximate solution.

## The idea

For a profile `W` and a time `T > 0` the self-similar solution is
`u(t, x) = (T - t)^(-1/2) W(s, (x - c)/√(T - t))` with `s = -log((T - t)/T)` and `c` the
centre of the cell. A product `χ u` with a bump function `χ` is not divergence free. The field
`approxField W T t` is `χ u + ∇χ × A`, where `A` is a vector potential of `u` (`curl A = u`),
so it is the curl of `χ A`. The bump `χ` (`centralCut`) is one on the ball of radius `1/16`
around `c` and zero outside the ball of radius `1/8`. So the field is `u` on the small ball
and zero outside the large one. The pressure is `χ` times the self-similar pressure minus its
value at a fixed point. Smoothness on `t < T` is proved through a smooth clamp of the time
variable: a family `f(t, x)` is smooth on `t < T` if `f(ψ(t), x)` is smooth for every smooth
`ψ` with values below `T`.

## Main results

* **all** `Breakdown.Periodic.approxFieldProperties`: for every profile `W`, `q` and every
  `T > 0`, the field `approxField W T` and the pressure `approxPressure q T` are smooth on
  `t < T`; for `t < T` the field is divergence free, field and pressure vanish at distance at
  least `1/8` from the centre, and the field equals the self-similar solution at distance at
  most `1/16`. Hypotheses: the propositions `SelfSimilarSolves`, `HomotopyCurl` and
  `CutoffDivergenceFree`.
* **general lemma** `Breakdown.Periodic.ApproxField.Internal.contDiffOn_of_clamped`: a family
  `f(t, x)` is smooth on `t < T` if `f(ψ(t), x)` is smooth for every smooth `ψ` with `ψ < T`.
* **definition** `Breakdown.Periodic.ApproxField.Internal.timeClamp`: a smooth function of
  `t` that equals `t` for `t ≤ a` and is at most `a + δ`.
* **general lemma** `Breakdown.Periodic.ApproxField.Internal.contDiff_unitIntegral`: if `F(s, y)` is
  smooth, then `y ↦ ∫₀¹ F(s, y) ds` is smooth.
* **all** `Breakdown.Periodic.ApproxField.Internal.contDiff_cutoffField_family`: for a smooth
  family `g(t, x)` the cut-off field of `g(t, ·)` is smooth in `(t, x)`.
* **general lemma** `Breakdown.Periodic.ApproxField.Internal.centralCut_inner`,
  `Breakdown.Periodic.ApproxField.Internal.centralCut_outer`: the bump is one within distance
  `1/16` of the centre and zero at distance at least `1/8`.
* and 12 further lemmas on the bump, its gradient, the cross product and the time clamp, and
  one auxiliary definition.

## Relations

The definitions are in `NavierStokes.Unforced.Torus.StatementsApprox` and
`NavierStokes.Unforced.Torus.StatementsCutoff`. The three hypotheses are proved by
`Breakdown.Periodic.selfSimilarSolves`, `Breakdown.Periodic.homotopyCurl` and
`Breakdown.Periodic.cutoffDivergenceFree`. `NavierStokes.Unforced.Torus.Main` closes the
theorem as `Breakdown.Periodic.approxFieldProperties_holds`. The result is a hypothesis of
`Breakdown.Periodic.approxLinks`, `Breakdown.Periodic.approxResidualSmall`,
`Breakdown.Periodic.approxSizes` and `Breakdown.Periodic.approxClose`. The lemmas on the bump
and on the time clamp are also used by `NavierStokes.Unforced.Torus.ApproxLinks` and by the
fractional analogue `NavierStokes.Unforced.Frac.TorusApproxField`.

## What stays open

Nothing inside the module: the theorem holds for every profile, given three propositions that
other modules prove. That a profile exists is a hypothesis of the chain.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ApproxField.Internal

section UnitIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def sliceFDeriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : ℝ × E → G) (s : ℝ)
    (y : E) : E →L[ℝ] G :=
  (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)

theorem hasFDerivAt_unitIntegral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (F : ℝ × E → G) (hF : ContDiff ℝ 1 F) (y : E) :
    HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, F (s, p)) (∫ s in (0 : ℝ)..1, sliceFDeriv F s y) y := by
  have hD : Continuous (fun w : ℝ × E => sliceFDeriv F w.1 w.2) :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall y 1)).exists_bound_of_continuousOn
    hD.continuousOn
  have hsl : ∀ p : E, Continuous (fun s : ℝ => F (s, p)) := fun p =>
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hsl' : Continuous (fun s : ℝ => sliceFDeriv F s y) :=
    hD.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun p s => sliceFDeriv F s p) (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall fun p => (hsl p).aestronglyMeasurable)
    ((hsl y).intervalIntegrable 0 1) hsl'.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun s hs p hp => hC (s, p) ⟨?_, Metric.ball_subset_closedBall hp⟩
    rw [uIoc_of_le zero_le_one] at hs
    exact Ioc_subset_Icc_self hs
  · exact Eventually.of_forall fun s _ p _ =>
      ((hF.differentiable one_ne_zero) (s, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)

theorem contDiff_unitIntegral_nat (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (F : ℝ × E → G), ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun p => ∫ s in (0 : ℝ)..1, F (s, p)) := by
  induction n with
  | zero =>
    intro G _ _ _ F hF
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p =>
      (hasFDerivAt_unitIntegral F (hF.of_le (by simp)) p).continuousAt)
  | succ n ih =>
    intro G _ _ _ F hF
    have h1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have hfd : fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, F (s, p)) =
        fun p => ∫ s in (0 : ℝ)..1, sliceFDeriv F s p :=
      funext fun p => (hasFDerivAt_unitIntegral F h1 p).fderiv
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv.2
      ⟨fun p => (hasFDerivAt_unitIntegral F h1 p).differentiableAt, by simp, ?_⟩
    rw [hfd]
    exact ih (fun w => sliceFDeriv F w.1 w.2)
      ((contDiff_infty_iff_fderiv.1 hF).2.clm_comp contDiff_const)

/-- If `F(s, y)` is smooth, then `y ↦ ∫₀¹ F(s, y) ds` is smooth. -/
theorem contDiff_unitIntegral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (F : ℝ × E → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, F (s, p)) :=
  contDiff_infty.2 fun n => contDiff_unitIntegral_nat n F hF

end UnitIntegral

theorem contDiff_cross_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X → Space}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun y => cross (u y) (v y)) := by
  have hc : ∀ w : X → Space, ContDiff ℝ ∞ w → ∀ i, ContDiff ℝ ∞ (fun y => w y i) :=
    fun w hw i => (contDiff_piLp 2).1 hw i
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact ((hc u hu 1).mul (hc v hv 2)).sub ((hc u hu 2).mul (hc v hv 1))
  · exact ((hc u hu 2).mul (hc v hv 0)).sub ((hc u hu 0).mul (hc v hv 2))
  · exact ((hc u hu 0).mul (hc v hv 1)).sub ((hc u hu 1).mul (hc v hv 0))

theorem cross_zero_left (b : Space) : cross 0 b = 0 := by
  simp [cross]

/-- The function `timeClamp a δ t = t - (t - a) smoothTransition((t - a)/δ)`. It is smooth in `t`,
and for `δ > 0` it equals `t` for `t ≤ a` and is at most `a + δ`. -/
def timeClamp (a δ t : ℝ) : ℝ := t - (t - a) * smoothTransition ((t - a) / δ)

theorem contDiff_timeClamp (a δ : ℝ) : ContDiff ℝ ∞ (timeClamp a δ) := by
  unfold timeClamp
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => t - a) := contDiff_id.sub contDiff_const
  exact contDiff_id.sub (h1.mul ((smoothTransition.contDiff (n := ⊤)).comp (h1.div_const δ)))

theorem timeClamp_of_le {a δ t : ℝ} (hδ : 0 < δ) (h : t ≤ a) : timeClamp a δ t = t := by
  have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [timeClamp, smoothTransition.zero_of_nonpos this]

theorem timeClamp_le {a δ : ℝ} (hδ : 0 < δ) (t : ℝ) : timeClamp a δ t ≤ a + δ := by
  unfold timeClamp
  rcases le_or_gt t (a + δ) with h | h
  · have : 0 ≤ (t - a) * smoothTransition ((t - a) / δ) := by
      rcases le_or_gt t a with h' | h'
      · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
        simp
      · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)
    linarith
  · have : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [smoothTransition.one_of_one_le this]
    linarith

/-- A family `f(t, x)` is smooth on `t < T` if `f(ψ(t), x)` is smooth for every smooth `ψ` with
`ψ < T`. -/
theorem contDiffOn_of_clamped {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ)
    (f : ℝ → Space → X)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ t, ψ t < T) →
      ContDiff ℝ ∞ (fun z : ℝ × Space => f (ψ z.1) z.2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Iio T ×ˢ univ) := by
  intro z hz
  have hz1 : z.1 < T := hz.1
  set δ := (T - z.1) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hψ : ∀ t, timeClamp (z.1 + δ) δ t < T := fun t => by
    have := timeClamp_le (a := z.1 + δ) hδ t
    rw [hδdef] at this ⊢
    linarith
  have hG := h _ (contDiff_timeClamp (z.1 + δ) δ) hψ
  refine (hG.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hmem : Iio (z.1 + δ) ×ˢ (univ : Set Space) ∈ 𝓝 z :=
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨show z.1 < z.1 + δ by linarith, mem_univ _⟩
  filter_upwards [hmem] with w hw
  rw [timeClamp_of_le hδ (le_of_lt hw.1)]

theorem contDiff_gradient_centralCut : ContDiff ℝ ∞ (gradientAt centralCut) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ centralCut) := (contDiff_infty_iff_fderiv.1 centralCut_contDiff).2
  unfold gradientAt
  exact ContDiff.sum fun i _ => (hd.clm_apply contDiff_const).smul contDiff_const

/-- For a smooth family `g(t, x)` the cut-off field `cutoffField centralCut center (g(t, ·))` is
smooth in `(t, x)`. -/
theorem contDiff_cutoffField_family (g : ℝ × Space → Space) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => cutoffField centralCut center (fun x => g (z.1, x)) z.2) := by
  have hF : ContDiff ℝ ∞ (fun w : ℝ × (ℝ × Space) =>
      w.1 • cross (g (w.2.1, center + w.1 • (w.2.2 - center))) (w.2.2 - center)) := by
    have hd : ContDiff ℝ ∞ (fun w : ℝ × (ℝ × Space) => w.2.2 - center) :=
      (contDiff_snd.comp contDiff_snd).sub contDiff_const
    have harg : ContDiff ℝ ∞ (fun w : ℝ × (ℝ × Space) =>
        ((w.2.1, center + w.1 • (w.2.2 - center)) : ℝ × Space)) :=
      (contDiff_fst.comp contDiff_snd).prodMk (contDiff_const.add (contDiff_fst.smul hd))
    exact contDiff_fst.smul (contDiff_cross_comp (hg.comp harg) hd)
  have hpot : ContDiff ℝ ∞
      (fun z : ℝ × Space => homotopyPotential center (fun x => g (z.1, x)) z.2) :=
    contDiff_unitIntegral _ hF
  unfold cutoffField
  exact ((centralCut_contDiff.comp contDiff_snd).smul hg).add
    (contDiff_cross_comp (contDiff_gradient_centralCut.comp contDiff_snd) hpot)

theorem centralCut_outer {x : Space} (hx : centralRadius / 2 ≤ dist x center) : centralCut x = 0 :=
  centralBump.zero_of_le_dist hx

theorem centralCut_inner {x : Space} (hx : dist x center ≤ centralRadius / 4) : centralCut x = 1 :=
  centralBump.one_of_mem_closedBall (Metric.mem_closedBall.2 hx)

theorem fderiv_centralCut_outer {x : Space} (hx : centralRadius / 2 ≤ dist x center) :
    fderiv ℝ centralCut x = 0 := by
  have h0 : centralCut x = 0 := centralCut_outer hx
  refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
  rw [h0]
  exact centralBump.nonneg

theorem fderiv_centralCut_inner {x : Space} (hx : dist x center ≤ centralRadius / 4) :
    fderiv ℝ centralCut x = 0 := by
  have h1 : centralCut x = 1 := centralCut_inner hx
  refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
  rw [h1]
  exact centralBump.le_one

theorem gradient_eq_zero_of_fderiv {x : Space} (h : fderiv ℝ centralCut x = 0) :
    gradientAt centralCut x = 0 := by
  simp [gradientAt, h]

end ApproxField.Internal

open ApproxField.Internal

/-- The cut-off self-similar field is smooth, divergence free and supported near the centre of the
cell. This is `ApproxFieldProperties`, from `SelfSimilarSolves` and `CutoffDivergenceFree`
(`HomotopyCurl` is not used): for `t < T` the field and the pressure are smooth and vanish at
distance at least `1/8` from the centre, and the field equals the self-similar solution within
distance `1/16`. The proof gets the smoothness of the field from
`Breakdown.Periodic.ApproxField.Internal.contDiffOn_of_clamped` and
`Breakdown.Periodic.ApproxField.Internal.contDiff_cutoffField_family`, the zero divergence from
`CutoffDivergenceFree`, and the claims on the support from the values `0` and `1` of `centralCut`.
-/
theorem approxFieldProperties (hS : SelfSimilarSolves) (_hC : HomotopyCurl)
    (hD : CutoffDivergenceFree) : ApproxFieldProperties := by
  intro W q C T hW hT
  obtain ⟨hSW, hSq, hSdiv⟩ := hS W q C T hW hT
  have hslice : ∀ t < T, ContDiff ℝ ∞ (selfSimilar W T t) := fun t ht =>
    hSW.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  refine ⟨?_, ?_, fun t ht x => ⟨?_, fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩⟩
  · refine contDiffOn_of_clamped T (approxField W T) fun ψ hψ hψT => ?_
    have hg : ContDiff ℝ ∞ (fun z : ℝ × Space => selfSimilar W T (ψ z.1) z.2) :=
      hSW.comp_contDiff ((hψ.comp contDiff_fst).prodMk contDiff_snd)
        (fun z => ⟨hψT z.1, mem_univ _⟩)
    exact contDiff_cutoffField_family (fun z => selfSimilar W T (ψ z.1) z.2) hg
  · have hP : ContDiffOn ℝ ∞ (fun z : ℝ × Space => selfSimilarPressure q T z.1 pressureAnchor)
        (Iio T ×ˢ univ) :=
      hSq.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
        (fun z hz => ⟨hz.1, mem_univ _⟩)
    exact ((centralCut_contDiff.comp contDiff_snd).contDiffOn).mul (hSq.sub hP)
  · exact (hD centralCut center (selfSimilar W T t) centralCut_contDiff (hslice t ht)
      (fun y => (hSdiv t ht y).1)).2 x
  · show centralCut x • selfSimilar W T t x +
        cross (gradientAt centralCut x) (homotopyPotential center (selfSimilar W T t) x) = 0
    rw [gradient_eq_zero_of_fderiv (fderiv_centralCut_outer hx), cross_zero_left,
      centralCut_outer hx]
    simp
  · show centralCut x * _ = 0
    rw [centralCut_outer hx]
    simp
  · show centralCut x • selfSimilar W T t x +
        cross (gradientAt centralCut x) (homotopyPotential center (selfSimilar W T t) x) = _
    rw [gradient_eq_zero_of_fderiv (fderiv_centralCut_inner hx), cross_zero_left,
      centralCut_inner hx]
    simp

end Breakdown.Periodic
