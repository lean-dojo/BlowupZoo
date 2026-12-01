/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import NavierStokes.Unforced.Torus.TimeCoef
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Torus.Transplant
public import NavierStokes.Unforced.Torus.ApproxField
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Discrete

/-!
# The pieces of the approximate solution on the torus and the link between consecutive pieces

On the torus the approximate solution on step `n` is the curve `s ↦ μₙ^(1/4) toV(a(tₙ + μₙ s))` on
`[0, 1 - λ]`, with `tₙ = T (1 - λⁿ)`, `μₙ = T λⁿ` and `a = approxPeriodic W T`.
`Breakdown.Periodic.approxLinks` proves `ApproxLinks` from `ApproxFieldProperties` and
`FreqTrSeriesSpec`: `approxPiece W T λ n` is this curve, and piece `n + 1` starts at `λ^(1/4)` times
the end of piece `n`. `Breakdown.Periodic.approxLinks_holds` in `NavierStokes.Unforced.Torus.Main`
applies it to the proofs of the hypotheses.

## Motivation

The torus chain (question `unforced`) cuts the time interval `[0, T)` into steps that shrink
geometrically and treats the approximate solution on each step as a continuous curve in the
space `V` of the torus. Are these curves well defined, and does each one start where the
previous one ends, up to the change of scale? This module proves it, the proposition
`Breakdown.Periodic.ApproxLinks`. It serves the construction of the approximate solution.

## The idea

Step `n` starts at `tₙ = T (1 - λⁿ)` (`stepStart`) and has the scale `μₙ = T λⁿ`
(`stepScale`), with `0 < λ < 1`. The piece `approxPiece W T λ n` is the curve
`s ↦ μₙ^(1/4) toV(a(tₙ + μₙ s))` for `s ∈ [0, 1 - λ]`. Here `a(t)` is the periodic extension
of the cut-off self-similar field (`approxPeriodic`), and `toV` sends a smooth periodic
divergence-free field to its element of `V`. The definition returns zero if the curve is not
continuous. The cut-off field vanishes at distance `1/8` from the centre of the cell, so near
every point the periodic extension is one translate of it. Hence the extension is smooth,
periodic and divergence free, the curve is continuous, and the definition is the formula.
Since `tₙ + μₙ (1 - λ) = tₙ₊₁` and `μₙ₊₁ = λ μₙ`, the start of piece `n + 1` is `λ^(1/4)`
times the end of piece `n`.

## Main results

* **all** `Breakdown.Periodic.approxLinks`: for every profile, `0 < T ≤ 1`, `0 < λ < 1` and
  every `n`, the piece `n` is given by the formula above at every `s ∈ [0, 1 - λ]`, and the
  value of piece `n + 1` at `0` is `λ^(1/4)` times the value of piece `n` at `1 - λ`.
  Hypotheses: `ApproxFieldProperties` and `FreqTrSeriesSpec` (the argument `TransplantSmooth`
  is not used in the proof).
* **all** `Breakdown.Periodic.ApproxLinks.Internal.contDiff_approxPeriodic`: for a smooth time
  change `c` with values below `T`, the field `(s, x) ↦ a(c(s), x)` is smooth.
* **all** `Breakdown.Periodic.ApproxLinks.Internal.divergence_approxPeriodic`,
  `Breakdown.Periodic.ApproxLinks.Internal.isPeriodic_approxPeriodic`: for `t < T` the
  periodic extension is divergence free; it is periodic for every `t`.
* **all** `Breakdown.Periodic.ApproxLinks.Internal.continuousOn_toV_approxPeriodic`: the curve
  `s ↦ toV(a(c(s)))` is continuous on `[0, ∞)`.
* **general lemma** `Breakdown.Periodic.ApproxLinks.Internal.wrap_eq_near`: if `f` vanishes at
  distance at least `1/8` from the centre, then on the ball of radius `1/4` around `x` the
  function `f ∘ wrap` is `f` shifted by one lattice vector.
* **all** `Breakdown.Periodic.ApproxLinks.Internal.approxPiece_apply`: the formula for the
  piece, for `T > 0` and `λ > 0`.
* and 5 further lemmas.

## Relations

The definitions `Breakdown.Periodic.approxPiece` and `Breakdown.Periodic.ApproxLinks` are in
`NavierStokes.Unforced.Torus.StatementsApproxSteps`. The proof uses
`Breakdown.Periodic.toVContinuous`, `Breakdown.Periodic.coefDeriv` and the time clamp of
`NavierStokes.Unforced.Torus.ApproxField`. `NavierStokes.Unforced.Torus.Main` closes the
theorem as `Breakdown.Periodic.approxLinks_holds`; it is a hypothesis of
`Breakdown.Periodic.approxResidualSmall`, `Breakdown.Periodic.approxSizes`,
`Breakdown.Periodic.datumClose`, `Breakdown.Periodic.approxClose` and
`Breakdown.Periodic.torusBlowup_of_parts`.

## What stays open

Nothing inside the module. The theorem is stated for a profile; that one exists is a
hypothesis of the chain.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ApproxLinks.Internal

theorem coord_near_of_ne {f : Space → Space} (hf : ∀ y, 1 / 8 ≤ dist y center → f y = 0) {v : Space}
    (hv : f v ≠ 0) (j : Fin 3) : |v j - 1 / 2| ≤ 1 / 8 := by
  have hd : dist v center < 1 / 8 := lt_of_not_ge fun h => hv (hf v h)
  have h1 := coord_abs_le (v - center) j
  rw [PiLp.sub_apply, center_coord] at h1
  rw [dist_eq_norm] at hd
  linarith

theorem wrap_eq_shift {f : Space → Space} (hf : ∀ y, 1 / 8 ≤ dist y center → f y = 0) (y : Space)
    (n : Lattice) (hn : ∀ j, |y j - n j - 1 / 2| < 7 / 8) :
    f (wrap y) = f (y - freq n) := by
  have hw : (∀ j, round (y j - 1 / 2) = n j) → wrap y = y - freq n := by
    intro h
    ext j
    rw [wrap_apply, PiLp.sub_apply, freq_coord, h j]
  by_cases h1 : f (wrap y) = 0
  · by_cases h2 : f (y - freq n) = 0
    · rw [h1, h2]
    · rw [hw fun j => ?_]
      have a1 := coord_near_of_ne hf h2 j
      have a2 := abs_sub_round (y j - 1 / 2)
      rw [PiLp.sub_apply, freq_coord] at a1
      refine eq_of_abs_intCast_sub_lt_one ?_
      rw [abs_le] at a1 a2
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · rw [hw fun j => ?_]
    have a1 := coord_near_of_ne hf h1 j
    have a2 := hn j
    rw [wrap_apply] at a1
    refine eq_of_abs_intCast_sub_lt_one ?_
    rw [abs_le] at a1
    rw [abs_lt] at a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- If `f` vanishes at distance at least `1/8` from `center`, then on the ball of radius `1/4`
around `x`, `f ∘ wrap` is `f` shifted by one lattice vector. -/
theorem wrap_eq_near {f : Space → Space} (hf : ∀ y, 1 / 8 ≤ dist y center → f y = 0) {x y : Space}
    (hy : y ∈ Metric.ball x (1 / 4)) :
    f (wrap y) = f (y - freq (fun j => round (x j - 1 / 2))) := by
  refine wrap_eq_shift hf y _ fun j => ?_
  have h1 := coord_abs_le (y - x) j
  rw [PiLp.sub_apply] at h1
  have h2 := abs_sub_round (x j - 1 / 2)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [abs_le] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {C T : ℝ}

theorem approxField_far (hA : ApproxFieldProperties) (hW : IsSimilarityProfile W q C) (hT : 0 < T)
    {t : ℝ} (ht : t < T) (y : Space) (hy : 1 / 8 ≤ dist y center) : approxField W T t y = 0 := by
  refine (((hA W q C T hW hT).2.2 t ht y).2.1 ?_).1
  rw [show centralRadius / 2 = 1 / 8 by norm_num [centralRadius]]
  exact hy

theorem isPeriodic_approxPeriodic (t : ℝ) : IsPeriodic (approxPeriodic W T t) := fun i x => by
  show approxField W T t (wrap (x + unitVector i)) = approxField W T t (wrap x)
  rw [wrap_add_unit]

theorem divergence_approxPeriodic (hA : ApproxFieldProperties) (hW : IsSimilarityProfile W q C)
    (hT : 0 < T) {t : ℝ} (ht : t < T) (x : Space) : divergenceAt (approxPeriodic W T t) x = 0 := by
  have e : approxPeriodic W T t =ᶠ[𝓝 x]
      fun y => approxField W T t (y - freq (fun j => round (x j - 1 / 2))) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    exact wrap_eq_near (approxField_far hA hW hT ht) hy
  have e' := e.fderiv_eq (𝕜 := ℝ)
  have h := ((hA W q C T hW hT).2.2 t ht (x - freq (fun j => round (x j - 1 / 2)))).1
  simp only [divergenceAt] at h
  simp only [divergenceAt, e', fderiv_comp_sub (f := approxField W T t)]
  exact h

/-- If `ApproxFieldProperties` holds, `(s, x) ↦ approxPeriodic W T (c s) x` is smooth for a smooth
time change `c` with values below `T`. Here `W` is a similarity profile, `T > 0`, and
`approxPeriodic W T t` is the periodic extension of the cut-off self-similar field at the time `t`.
-/
theorem contDiff_approxPeriodic (hA : ApproxFieldProperties) (hW : IsSimilarityProfile W q C)
    (hT : 0 < T) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hcT : ∀ s, c s < T) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => approxPeriodic W T (c z.1) z.2) := by
  have hsm := (hA W q C T hW hT).1
  have hG : ∀ n : Lattice,
      ContDiff ℝ ∞ (fun z : ℝ × Space => approxField W T (c z.1) (z.2 - freq n)) := fun n =>
    hsm.comp_contDiff (f := fun z : ℝ × Space => (c z.1, z.2 - freq n))
      ((hc.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))
      (fun z => ⟨hcT z.1, mem_univ _⟩)
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  refine (hG (fun j => round (z.2 j - 1 / 2))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (Metric.ball_mem_nhds z.2 (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
  exact wrap_eq_near (approxField_far hA hW hT (hcT w.1)) hw

/-- If `ApproxFieldProperties` and `FreqTrSeriesSpec` hold, the curve
`s ↦ toV (approxPeriodic W T (c s))` is continuous on `[0, ∞)`. Here `W` is a similarity profile,
`T > 0`, and `c` is a smooth time change with values below `T`. -/
theorem continuousOn_toV_approxPeriodic (hA : ApproxFieldProperties) (hF : FreqTrSeriesSpec)
    (hW : IsSimilarityProfile W q C) (hT : 0 < T) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcT : ∀ s, c s < T) :
    ContinuousOn (fun s => toV (approxPeriodic W T (c s))) (Ici 0) :=
  toVContinuous coefDeriv hF (fun s => approxPeriodic W T (c s))
    (contDiff_approxPeriodic hA hW hT hc hcT).contDiffOn
    (fun s _ => isPeriodic_approxPeriodic (c s))
    (fun s _ x => divergence_approxPeriodic hA hW hT (hcT s) x)

theorem continuous_approxPiece (hA : ApproxFieldProperties) (hF : FreqTrSeriesSpec)
    (hW : IsSimilarityProfile W q C) (hT : 0 < T) {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    Continuous (fun s : Icc (0 : ℝ) (1 - lam) => (stepScale T lam n) ^ (1 / 4 : ℝ) •
      toV (approxPeriodic W T (stepStart T lam n + stepScale T lam n * s))) := by
  have hμ := stepScale_pos hT hl n
  have hμ1 := stepScale_pos hT hl (n + 1)
  have haT : stepStart T lam (n + 1) < T := by
    simp only [stepStart]
    linarith
  have hδ : 0 < (T - stepStart T lam (n + 1)) / 2 := by linarith
  have hc : ContDiff ℝ ∞ (fun s => ApproxField.Internal.timeClamp (stepStart T lam (n + 1))
      ((T - stepStart T lam (n + 1)) / 2) (stepStart T lam n + stepScale T lam n * s)) :=
    (ApproxField.Internal.contDiff_timeClamp _ _).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hcT : ∀ s, ApproxField.Internal.timeClamp (stepStart T lam (n + 1))
      ((T - stepStart T lam (n + 1)) / 2) (stepStart T lam n + stepScale T lam n * s) < T := by
    intro s
    have := ApproxField.Internal.timeClamp_le (a := stepStart T lam (n + 1)) hδ (stepStart T lam n + stepScale T lam n * s)
    linarith
  have hcont := continuousOn_toV_approxPeriodic hA hF hW hT hc hcT
  have hon : ContinuousOn (fun s : ℝ => (stepScale T lam n) ^ (1 / 4 : ℝ) •
      toV (approxPeriodic W T (stepStart T lam n + stepScale T lam n * s))) (Icc 0 (1 - lam)) := by
    refine ((hcont.mono Icc_subset_Ici_self).const_smul ((stepScale T lam n) ^ (1 / 4 : ℝ))).congr
      fun s hs => ?_
    have hle : stepStart T lam n + stepScale T lam n * s ≤ stepStart T lam (n + 1) := by
      rw [stepStart_succ]
      have := mul_le_mul_of_nonneg_left hs.2 hμ.le
      linarith
    rw [Pi.smul_apply, ApproxField.Internal.timeClamp_of_le hδ hle]
  exact hon.domRestrict

/-- If `ApproxFieldProperties` and `FreqTrSeriesSpec` hold, the piece `approxPiece W T lam n` is
given by its formula at every `s` in `[0, 1 - lam]`. The formula is `(stepScale T lam n)^(1/4) • toV
(approxPeriodic W T (stepStart T lam n + stepScale T lam n * s))`, for a similarity profile `W`,
`T > 0` and `lam > 0`. -/
theorem approxPiece_apply (hA : ApproxFieldProperties) (hF : FreqTrSeriesSpec)
    (hW : IsSimilarityProfile W q C) (hT : 0 < T) {lam : ℝ} (hl : 0 < lam) (n : ℕ)
    (s : Icc (0 : ℝ) (1 - lam)) :
    approxPiece W T lam n s = (stepScale T lam n) ^ (1 / 4 : ℝ) •
      toV (approxPeriodic W T (stepStart T lam n + stepScale T lam n * s)) := by
  unfold approxPiece toPiece
  rw [dite_eq_left (continuous_approxPiece hA hF hW hT hl n)]
  rfl

end ApproxLinks.Internal

open ApproxLinks.Internal in
/-- Each piece of the approximate solution on the torus is given by its formula, and consecutive
pieces link up. Under `ApproxFieldProperties` and `FreqTrSeriesSpec`, for a similarity profile,
`0 < T ≤ 1` and `0 < λ < 1`, `approxPiece W T λ n` is
`s ↦ μₙ^(1/4) toV(approxPeriodic W T (tₙ + μₙ s))`, with `tₙ = T (1 - λⁿ)` and `μₙ = T λⁿ`, and
piece `n + 1` starts at `λ^(1/4)` times the end of piece `n`. The proof takes the formula from
`approxPiece_apply` and the link from `tₙ₊₁ = tₙ + μₙ (1 - λ)`, `μₙ₊₁ = λ μₙ`; `TransplantSmooth` is
not used. -/
theorem approxLinks (hA : ApproxFieldProperties) (_hT : TransplantSmooth) (hF : FreqTrSeriesSpec) :
    ApproxLinks := by
  intro W q C T lam hW hT0 _ hl hl1 n
  refine ⟨approxPiece_apply hA hF hW hT0 hl n, ?_⟩
  have h0 : (0 : ℝ) ≤ 1 - lam := by linarith
  unfold extendPiece pieceEnd
  rw [dite_eq_left h0, dite_eq_left h0, Set.IccExtend_left, ContinuousMap.evalCLM_apply,
    approxPiece_apply hA hF hW hT0 hl, approxPiece_apply hA hF hW hT0 hl]
  have e1 : stepStart T lam n + stepScale T lam n * (1 - lam) =
      stepStart T lam (n + 1) + stepScale T lam (n + 1) * 0 := by
    rw [mul_zero, add_zero, stepStart_succ]
  have e2 : stepScale T lam (n + 1) ^ (1 / 4 : ℝ) =
      lam ^ (1 / 4 : ℝ) * stepScale T lam n ^ (1 / 4 : ℝ) := by
    rw [show stepScale T lam (n + 1) = lam * stepScale T lam n by
      simp only [stepScale, pow_succ]; ring]
    exact Real.mul_rpow hl.le (stepScale_pos hT0 hl n).le
  dsimp only
  rw [e1, e2, smul_smul]

end Breakdown.Periodic
