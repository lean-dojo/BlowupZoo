/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEst
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurve
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxLimit
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxHs
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# A fixed point of the Picard map on a short interval

Local existence on the Fourier side is a fixed point problem for the Picard map `Φ`, solved here by
iteration. `Breakdown.SmoothFlow.exists_varConst_fixedPoint` says: for `m ≥ 3` and real `R` there is
`δ > 0` such that, for every time `a` and every measurable solenoidal `F₀` with `‖F₀‖²_{Hᵐ} ≤ R`,
some curve `G`, continuous in `Hᵐ` on `[a, a + δ]`, has `G(t) = Φ(G)(t)` almost everywhere. The
symmetry `G(t)(-ξ) = conj G(t)(ξ)` holds almost everywhere too, and
`Breakdown.SmoothFlow.exists_local_varConst` in `NavierStokes.Unforced.Uniqueness.RegLocal` removes
the null sets.

## Motivation

Local existence on the Fourier side is a fixed point problem for the Picard map. This module
solves it by iteration, on an interval whose length depends only on a bound of the data. It serves
the local existence of the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Put `R' = max(R, 1)`, `B = 4 R'` and `δ = min(1, 1 / (16 C R'))`, where `C` is the larger of the
two constants of the estimates of the Picard map `Φ`. The iteration starts from the constant
curve `F₀` and applies `Φ`. With this `δ` the iterates stay in the ball `‖G(t)‖²_{Hᵐ} ≤ B`, and
the squared distance of two consecutive iterates decreases by the factor `1/4` at each step. A
sequence of curves with these properties converges uniformly in time to a continuous curve, and
the limit is a fixed point up to null sets. The symmetry `G(-ξ) = conj G(ξ)` passes to the
limit.

## Main results

* **all** `Breakdown.SmoothFlow.exists_varConst_fixedPoint`: for `m ≥ 3` and real `R` there is
  `δ > 0` such that for every time `a` and every measurable solenoidal symbol `F₀` with
  `‖F₀‖²_{Hᵐ} ≤ R` there is a curve `G`, continuous in `Hᵐ` on `[a, a + δ]`, with
  `G(t) = Φ(G)(t)` almost everywhere and `G(t)(-ξ) = conj G(t)(ξ)` for almost every `ξ`, for
  each `t` in `[a, a + δ]`.

## Relations

Uses `Breakdown.SmoothFlow.varConstMap_bound`, `Breakdown.SmoothFlow.varConstMap_contract`,
`Breakdown.SmoothFlow.varConstMap_isHsCurve`, `Breakdown.SmoothFlow.hsCurve_limit` and the
lemmas of `NavierStokes.Unforced.Uniqueness.RegLocalAuxHs`. Used by
`Breakdown.SmoothFlow.exists_local_varConst` in `NavierStokes.Unforced.Uniqueness.RegLocal`.

## What stays open

Nothing: the statement is proved for all data in the class. The fixed point equation holds up
to null sets; `NavierStokes.Unforced.Uniqueness.RegLocal` removes them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private def fixedPointIter (a : ℝ) (F₀ : Space → Coef) : ℕ → ℝ → Space → Coef
  | 0 => fun _ => F₀
  | n + 1 => varConstMap a F₀ (fixedPointIter a F₀ n)

/-- For `m ≥ 3` the Picard map has a fixed point on a short interval, up to null sets. For every
real `R` there is `δ > 0` such that, for every time `a` and every measurable solenoidal `F₀` with
`‖F₀‖²_{Hᵐ} ≤ R`, some curve `G`, continuous in `Hᵐ` on `[a, a + δ]`, has
`G t = varConstMap a F₀ G t` and `G t (-ξ) = conjVec (G t ξ)` almost everywhere at each time. The
proof iterates the map from the constant curve `F₀`: `varConstMap_bound` and `varConstMap_contract`
make the iterates converge geometrically, `hsCurve_limit` gives the limit, and
`ae_eq_zero_of_hsNormSq_eq_zero` makes it a fixed point. -/
theorem exists_varConst_fixedPoint (m : ℕ) (hm : 3 ≤ m) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℝ) (F₀ : Space → Coef), AEStronglyMeasurable F₀ volume → IsSolenoidalSymbol F₀ →
      hsNormSq m F₀ ≤ ENNReal.ofReal R →
      ∃ G : ℝ → Space → Coef, IsHsCurve m G a (a + δ) ∧
        (∀ t ∈ Icc a (a + δ), G t =ᵐ[volume] varConstMap a F₀ G t) ∧
        ∀ t ∈ Icc a (a + δ), ∀ᵐ ξ ∂volume, G t (-ξ) = conjVec (G t ξ) := by
  -- Take the constants `C1` of `varConstMap_bound` and `C2` of `varConstMap_contract`, and put
  -- `R' = max R 1`, `B = 4 * R'`, `C = max C1 C2`.
  obtain ⟨C1, hC1, hbd⟩ := varConstMap_bound m hm
  obtain ⟨C2, hC2, hctr⟩ := varConstMap_contract m hm
  set R' := max R 1 with hR'
  set B := 4 * R' with hB
  set C := max C1 C2 with hC
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hR'0 : 0 < R' := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hCpos : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  -- The length of the interval is `δ = min 1 (1 / (16 * C * R'))`. Then `C2 * δ * B ≤ 1 / 4` and
  -- `C1 * δ * B ^ 2 ≤ R'`.
  set δ := min 1 (1 / (16 * C * R')) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : δ * (16 * C * R') ≤ 1 := by
    have h := min_le_right 1 (1 / (16 * C * R'))
    rw [← hδdef, le_div_iff₀ (by positivity)] at h
    exact h
  have hCδB : C * δ * B ≤ 1 / 4 := by
    have : C * δ * B = δ * (16 * C * R') / 4 := by rw [hB]; ring
    rw [this]
    linarith
  have hC2δB : C2 * δ * B ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) hB0)
      hCδB
  have hC1δB : C1 * δ * B ^ 2 ≤ R' := by
    have h1 : C1 * δ * B ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) hB0)
        hCδB
    have : C1 * δ * B ^ 2 = (C1 * δ * B) * B := by ring
    rw [this]
    nlinarith
  refine ⟨δ, hδ, fun a F₀ hmeas hsol hR => ?_⟩
  have hF₀R' : hsNormSq m F₀ ≤ ENNReal.ofReal R' := hR.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hF₀B : hsNormSq m F₀ ≤ ENNReal.ofReal B :=
    hF₀R'.trans (ENNReal.ofReal_le_ofReal (by rw [hB]; linarith))
  have hfin : hsNormSq m F₀ < ⊤ := lt_of_le_of_lt hR ENNReal.ofReal_lt_top
  have hsub : ∀ t ∈ Icc a (a + δ), ∀ s ∈ uIcc a t, s ∈ Icc a (a + δ) := by
    intro t ht s hs
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  -- The iteration `G`: `G 0` is the constant curve `F₀`, and `G (n + 1) = varConstMap a F₀ (G n)`.
  set G := fixedPointIter a F₀ with hGdef
  have hG0 : G 0 = fun _ => F₀ := rfl
  have hGs : ∀ n, G (n + 1) = varConstMap a F₀ (G n) := fun n => rfl
  -- By induction (`hP`): `IsHsCurve m (G n) a (a + δ)`, the bound
  -- `hsNormSq m (G n t) ≤ ENNReal.ofReal B`, and the symmetry almost everywhere.
  have hP : ∀ n, IsHsCurve m (G n) a (a + δ) ∧
      (∀ t ∈ Icc a (a + δ), hsNormSq m (G n t) ≤ ENNReal.ofReal B) ∧
      (∀ t ∈ Icc a (a + δ), ∀ᵐ ξ ∂volume, G n t (-ξ) = conjVec (G n t ξ)) := by
    intro n
    induction n with
    | zero =>
      rw [hG0]
      refine ⟨⟨fun t _ => ⟨hmeas, hfin⟩, fun t₀ _ => ?_⟩, fun t _ => hF₀B,
        fun t _ => Eventually.of_forall fun ξ => (hsol ξ).2⟩
      simp only [sub_self]
      have h0 : hsNormSq m (0 : Space → Coef) = 0 := by simp [hsNormSq]
      rw [h0]
      exact tendsto_const_nhds
    | succ n ih =>
      obtain ⟨hc, hb, hj⟩ := ih
      rw [hGs]
      refine ⟨varConstMap_isHsCurve m hm a δ F₀ (G n) hδ hmeas hfin hc, fun t ht => ?_,
        fun t ht => Eventually.of_forall fun ξ =>
          (varConstMap_solenoidal hsol (fun s hs => hj s (hsub t ht s hs)) ξ).2⟩
      refine (hbd a δ B F₀ (G n) hδ hδ1 hmeas hc hb t ht).trans ?_
      calc 2 * hsNormSq m F₀ + ENNReal.ofReal (C1 * δ * B ^ 2)
          ≤ 2 * ENNReal.ofReal R' + ENNReal.ofReal R' := by
            gcongr
        _ = ENNReal.ofReal (2 * R' + R') := by
            rw [two_mul_ofReal R', ENNReal.ofReal_add (by linarith) hR'0.le]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by rw [hB]; linarith)
  -- By induction, `hsNormSq m (G (n + 1) t - G n t)` is at most `ENNReal.ofReal (K * (1 / 4) ^ n)`:
  -- the contraction `hctr` has factor at most `1 / 4`.
  set K := 4 * B with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hstep : ∀ n, ∀ t ∈ Icc a (a + δ),
      hsNormSq m (G (n + 1) t - G n t) ≤ ENNReal.ofReal (K * (1 / 4) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hm1 := ((hP 1).1.1 t ht).1
      rw [sub_eq_add_neg]
      refine (persistHs_add_le m hm1 ((hP 0).1.1 t ht).1.neg).trans ?_
      rw [hsNormSq_neg]
      calc 2 * hsNormSq m (G 1 t) + 2 * hsNormSq m (G 0 t)
          ≤ 2 * ENNReal.ofReal B + 2 * ENNReal.ofReal B := by
            gcongr
            · exact (hP 1).2.1 t ht
            · exact (hP 0).2.1 t ht
        _ = ENNReal.ofReal (K * (1 / 4) ^ 0) := by
            rw [two_mul_ofReal B, ← ENNReal.ofReal_add (by linarith) (by linarith), hK]
            congr 1
            ring
    | succ n ih =>
      intro t ht
      rw [hGs (n + 1), hGs n]
      refine (hctr a δ B F₀ (G (n + 1)) (G n) hδ hδ1 hmeas hfin (hP (n + 1)).1 (hP n).1
        (hP (n + 1)).2.1 (hP n).2.1 t ht).trans ?_
      have hsup : ⨆ s ∈ Icc a (a + δ), hsNormSq m (G (n + 1) s - G n s) ≤
          ENNReal.ofReal (K * (1 / 4) ^ n) := iSup₂_le fun s hs => ih s hs
      calc ENNReal.ofReal (C2 * δ * B) * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G (n + 1) s - G n s)
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (K * (1 / 4) ^ n) := by
            gcongr
        _ = ENNReal.ofReal (K * (1 / 4) ^ (n + 1)) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
  -- The limit curve `L` comes from `hsCurve_limit`. It has the same bound and symmetry, and `G n`
  -- tends to `L` uniformly on `Icc a (a + δ)` (`hLt`).
  obtain ⟨L, hLc, hLB, hLconj, hLt⟩ :=
    hsCurve_limit m a (a + δ) B K G (fun n => (hP n).1) (fun n => (hP n).2.1)
      (fun n => (hP n).2.2) hstep
  refine ⟨L, hLc, fun t ht => ?_, hLconj⟩
  have hD := varConstMap_isHsCurve m hm a δ F₀ L hδ hmeas hfin hLc
  set c := C2 * δ * B with hc
  -- For every `n`, `hsNormSq m (varConstMap a F₀ L t - L t)` is bounded by the distances of `G n`
  -- and `G (n + 1)` to `L`, going through `G (n + 1) t`.
  have hbound : ∀ n, hsNormSq m (varConstMap a F₀ L t - L t) ≤
      2 * (ENNReal.ofReal c * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G n s - L s)) +
        2 * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G (n + 1) s - L s) := by
    intro n
    have hdec : varConstMap a F₀ L t - L t =
        (varConstMap a F₀ L t - G (n + 1) t) + (G (n + 1) t - L t) := by abel
    rw [hdec]
    refine (persistHs_add_le m (((hD.1 t ht).1).sub ((hP (n + 1)).1.1 t ht).1)
      ((((hP (n + 1)).1.1 t ht).1).sub (hLc.1 t ht).1)).trans ?_
    gcongr
    · rw [hGs n]
      refine (hctr a δ B F₀ L (G n) hδ hδ1 hmeas hfin hLc (hP n).1 hLB (hP n).2.1 t ht).trans ?_
      gcongr with s hs
      rw [hsNormSq_sub_comm]
    · exact le_iSup₂ (f := fun s _ => hsNormSq m (G (n + 1) s - L s)) t ht
  -- These bounds tend to zero by `hLt`, so `hsNormSq m (varConstMap a F₀ L t - L t)` is zero and
  -- `L t` equals `varConstMap a F₀ L t` almost everywhere.
  have hlim : Tendsto (fun n => 2 * (ENNReal.ofReal c * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G n s - L s)) +
      2 * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G (n + 1) s - L s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal c * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G n s - L s))
        atTop (𝓝 (ENNReal.ofReal c * 0)) :=
      ENNReal.Tendsto.const_mul hLt (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun n => 2 * (ENNReal.ofReal c * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G n s - L s)))
        atTop (𝓝 (2 * (ENNReal.ofReal c * 0))) :=
      ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num))
    have h3 : Tendsto (fun n => 2 * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G (n + 1) s - L s))
        atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul (hLt.comp (tendsto_add_atTop_nat 1)) (Or.inr (by norm_num))
    simpa using h2.add h3
  have hzero : hsNormSq m (varConstMap a F₀ L t - L t) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hae := ae_eq_zero_of_hsNormSq_eq_zero m (((hD.1 t ht).1).sub (hLc.1 t ht).1) hzero
  filter_upwards [hae] with ξ hξ
  have := sub_eq_zero.mp hξ
  exact this.symm

end Breakdown.SmoothFlow
