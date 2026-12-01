/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsSeqOps
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# Right inverses under perturbation, and the transfer of a right inverse through shell data

A right inverse of a bounded operator between Banach spaces survives a small perturbation, and it
passes from one operator of the form `chainOp` to another when their reductions to a common space
are close. `Breakdown.Periodic.rightInversePerturb` proves the first: if `A R = 1`, `‖R‖ ≤ K` and
`‖A' - A‖ K ≤ 1/2`, then some `R'` has `A' R' = 1` and `‖R'‖ ≤ 2K`.
`Breakdown.Periodic.shellInverseTransfer` derives the second from the first, with an explicit bound.
`NavierStokes.Unforced.Torus.Main` and `NavierStokes.Unforced.Frac.TorusBlowupExports` use both.

## Motivation

The torus chain (question `unforced`) has a right inverse of the linearized operator on `ℝ³`
and needs one on the torus. The two operators act on different spaces, so they cannot be
compared directly. This module proves two statements about bounded operators on Banach
spaces: a right inverse survives a small perturbation
(`Breakdown.Periodic.RightInversePerturb`), and a right inverse passes from one operator of
the form `chainOp` to another when their reductions to the common intermediate space are
close (`Breakdown.Periodic.ShellInverseTransfer`).

## The idea

If `A R = 1` and `‖A' - A‖ ‖R‖ ≤ 1/2`, then `A' R = 1 + (A' - A) R` is invertible by a
Neumann series, and `R' = R (1 + (A' - A) R)⁻¹` is a right inverse of `A'` of norm at most
`2‖R‖`. The operator `chainOp S G B Rr` maps `(e, y)` to `y - S y - G e - B Rr y`, with
`‖S‖ < 1`. Solving for `y` gives `y = (1 - S)⁻¹ (g + G e + B ζ)` with `ζ = Rr y`, and `ζ` has
to satisfy the reduced equation
`ζ - Rr (1 - S)⁻¹ B ζ - Rr (1 - S)⁻¹ G e = Rr (1 - S)⁻¹ g` on the intermediate space. A right
inverse of `chainOp S G B Rr` gives a right inverse of the reduced operator on `(e, ζ)`. The
reduced operators of the two sides differ by at most `2δ`, so the first statement gives a
right inverse of the second reduced operator. From it the module builds a right inverse of
`chainOp St Gt Bt Rt` with an explicit bound.

## Main results

* **general lemma** `Breakdown.Periodic.rightInversePerturb`: for bounded operators `A`, `A'` from
  `E` to `F` and `R` from `F` to `E` between Banach spaces, if `A R = 1`, `‖R‖ ≤ K` and
  `‖A' - A‖ K ≤ 1/2`, then there is `R'` with `A' R' = 1` and `‖R'‖ ≤ 2K`.
* **general lemma** `Breakdown.Periodic.shellInverseTransfer`: let `‖S‖, ‖St‖ ≤ q < 1`, let
  `chainOp S G B Rr` have a right inverse of norm at most `Kf`, and let
  `‖Rt (1 - St)⁻¹ Bt - Rr (1 - S)⁻¹ B‖ ≤ δ` and `‖Rt (1 - St)⁻¹ Gt - Rr (1 - S)⁻¹ G‖ ≤ δ`
  with `4 δ (1 + Kf ‖B‖ (1 + ‖Rr‖)) ≤ 1`. Then `chainOp St Gt Bt Rt` has a right inverse of
  norm at most `(1 - q)⁻¹ (1 + (‖Bt‖ + ‖Gt‖ + 1) · 2 (1 + Kf ‖B‖ (1 + ‖Rr‖)) ‖Rt‖ (1 - q)⁻¹)`.
  Hypothesis: `RightInversePerturb`.
* **general lemma** `PDE.Analysis.inverse_one_sub_apply_sub` (in
  `PDE.Analysis.LinearAlgebra.LinearMap`), `PDE.Analysis.inverse_one_sub_apply_sub_apply_inverse` (in
  `PDE.Analysis.LinearAlgebra.LinearMap`): for `‖T‖ < 1`, `(1 - T)⁻¹` is a left and a right inverse of `1 -
  T`, applied to a vector.

## Relations

The two propositions and `Breakdown.Periodic.chainOp` are defined in
`NavierStokes.Unforced.Torus.StatementsSeqOps`. `Breakdown.Periodic.torusBlowup_of_parts`
uses the first statement twice, to pass from the profile pieces to an approximant and from
the transplanted approximant to the approximate solution, and the second once, with the
closeness from `Breakdown.Periodic.comparisonSmall`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusBlowupExports` uses both.

The module uses the shared lemmas `PDE.Analysis.norm_inverse_one_sub_le` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

The module uses the shared lemmas `isUnit_one_sub_of_norm_lt_one` of
`Mathlib.Analysis.SpecificLimits.Normed`.

## What stays open

Nothing: the two lemmas are proved for all Banach spaces and operators as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace InverseAlgebra.Internal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end InverseAlgebra.Internal

open InverseAlgebra.Internal

/-- A right inverse survives a small perturbation of the operator. For bounded operators `A`, `A'`
from `E` to `F` and `R` from `F` to `E` between Banach spaces, if `A R = 1`, `‖R‖ ≤ K` and
`‖A' - A‖ K ≤ 1/2`, then there is `R'` with `A' R' = 1` and `‖R'‖ ≤ 2K`. The proof sets
`Q = (A' - A) R`, of norm at most `1/2`, bounds the norm of `(1 + Q)⁻¹` by `2` with
`PDE.Analysis.norm_inverse_one_sub_le`, and takes `R' = R (1 + Q)⁻¹`, so that
`A' R' = (1 + Q)(1 + Q)⁻¹ = 1`. -/
theorem rightInversePerturb : RightInversePerturb := by
  intro E F _ _ _ _ _ _ A A' R K hAR hR hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hR
  set Q : F →L[ℝ] F := (A' - A).comp R with hQdef
  have hQ : ‖-Q‖ ≤ 1 / 2 := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans hK)
  have hQ1 : ‖-Q‖ < 1 := hQ.trans_lt (by norm_num)
  set U : F →L[ℝ] F := Ring.inverse (1 - -Q) with hUdef
  have hU : ‖U‖ ≤ 2 := by
    calc ‖U‖ ≤ (1 - 1 / 2)⁻¹ := norm_inverse_one_sub_le (-Q) (1 / 2) hQ (by norm_num)
      _ = 2 := by norm_num
  refine ⟨R.comp U, ?_, ?_⟩
  · ext y
    have h1 := inverse_one_sub_apply_sub_apply_inverse (-Q) hQ1 y
    have h2 : A (R (U y)) = U y := by
      simpa using DFunLike.congr_fun hAR (U y)
    rw [← hUdef] at h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have h3 : A' (R (U y)) = A (R (U y)) + Q (U y) := by
      simp [hQdef]
    rw [h3, h2]
    simpa [sub_eq_add_neg] using h1
  · calc ‖R.comp U‖ ≤ ‖R‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * 2 := mul_le_mul hR hU (norm_nonneg _) hK0
      _ = 2 * K := by ring

/-- A right inverse passes between two operators `chainOp` whose reduced operators are close. If
`RightInversePerturb` holds, `‖S‖, ‖St‖ ≤ q < 1`, `chainOp S G B Rr` has a right inverse of norm at
most `Kf`, and `Rt (1 - St)⁻¹ Bt`, `Rt (1 - St)⁻¹ Gt` are within `δ` of `Rr (1 - S)⁻¹ B`,
`Rr (1 - S)⁻¹ G` with `4 δ (1 + Kf ‖B‖ (1 + ‖Rr‖)) ≤ 1`, then `chainOp St Gt Bt Rt` has a right
inverse with an explicit bound. The proof passes to the reduced operators on `(e, ζ)`, which differ
by at most `2δ`, applies `RightInversePerturb` there and lifts the result. -/
theorem shellInverseTransfer (hP : RightInversePerturb) : ShellInverseTransfer := by
  intro E Y Yt Z _ _ _ _ _ _ _ _ _ _ _ _ S G B Rr St Gt Bt Rt Rf q Kf δ hq0 hq1 hS hSt hRf hKf
    hδB hδG hδ
  have hS1 : ‖S‖ < 1 := hS.trans_lt hq1
  have hSt1 : ‖St‖ < 1 := hSt.trans_lt hq1
  have hKf0 : 0 ≤ Kf := (norm_nonneg _).trans hKf
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδB
  -- Notation: `Gi` and `Gti` are the inverses of `1 - S` and `1 - St`, `c = (1 - q)⁻¹` bounds
  -- `‖Gti‖`, and `Cst = 1 + Kf * ‖B‖ * (1 + ‖Rr‖)`.
  set Gi : Y →L[ℝ] Y := Ring.inverse (1 - S) with hGi
  set Gti : Yt →L[ℝ] Yt := Ring.inverse (1 - St) with hGti
  set c : ℝ := (1 - q)⁻¹ with hc
  have hc0 : 0 < 1 - q := by linarith
  have hc1 : 1 ≤ c := (one_le_inv₀ hc0).2 (by linarith)
  have hGtin : ‖Gti‖ ≤ c := norm_inverse_one_sub_le St q hSt hq1
  set Cst : ℝ := 1 + Kf * ‖B‖ * (1 + ‖Rr‖) with hCst
  have hCst1 : 1 ≤ Cst := by
    have : 0 ≤ Kf * ‖B‖ * (1 + ‖Rr‖) := by positivity
    linarith
  -- On `E × Z`: `Sop x` is `x.2 - Rr (Gi (B x.2)) - Rr (Gi (G x.1))`, `Stop` is the same with `Rt`,
  -- `Gti`, `Bt`, `Gt`, and `RS` is built from `Rf`.
  set Sop : E × Z →L[ℝ] Z := ContinuousLinearMap.snd ℝ E Z -
    (Rr.comp (Gi.comp B)).comp (ContinuousLinearMap.snd ℝ E Z) -
    (Rr.comp (Gi.comp G)).comp (ContinuousLinearMap.fst ℝ E Z) with hSop
  set Stop : E × Z →L[ℝ] Z := ContinuousLinearMap.snd ℝ E Z -
    (Rt.comp (Gti.comp Bt)).comp (ContinuousLinearMap.snd ℝ E Z) -
    (Rt.comp (Gti.comp Gt)).comp (ContinuousLinearMap.fst ℝ E Z) with hStop
  set RS : Z →L[ℝ] E × Z := ((ContinuousLinearMap.fst ℝ E Y).comp (Rf.comp B)).prod
    (ContinuousLinearMap.id ℝ Z + Rr.comp ((ContinuousLinearMap.snd ℝ E Y).comp (Rf.comp B)))
    with hRS
  -- The map `RS` is a right inverse of `Sop`: with `p = Rf (B ζ)`, the hypothesis `hRf` gives
  -- `p.2 - S p.2 = G p.1 + B (ζ + Rr p.2)` (`hv`).
  have hRSinv : Sop.comp RS = ContinuousLinearMap.id ℝ Z := by
    ext ζ
    have hp := DFunLike.congr_fun hRf (B ζ)
    simp only [chainOp, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply] at hp
    set p := Rf (B ζ) with hpdef
    have hv : p.2 - S p.2 = G p.1 + B (ζ + Rr p.2) := by
      rw [map_add, ← hp]; abel
    have hv2 : p.2 = Gi (G p.1 + B (ζ + Rr p.2)) := by
      rw [← hv, hGi, inverse_one_sub_apply_sub S hS1]
    have hRv : Rr p.2 = Rr (Gi (G p.1)) + Rr (Gi (B ζ)) + Rr (Gi (B (Rr p.2))) := by
      conv_lhs => rw [hv2]
      simp only [map_add]
      abel
    simp only [hSop, hRS, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply, ← hpdef, map_add]
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at hRv
    rw [← hRv]
    abel
  -- The norm of `RS` is at most `Cst`, since `‖Rf (B ζ)‖ ≤ Kf * ‖B‖ * ‖ζ‖` bounds both components
  -- of `RS ζ`.
  have hRSn : ‖RS‖ ≤ Cst := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun ζ => ?_)
    have hp : ‖Rf (B ζ)‖ ≤ Kf * ‖B‖ * ‖ζ‖ := by
      calc ‖Rf (B ζ)‖ ≤ ‖Rf‖ * (‖B‖ * ‖ζ‖) :=
            (Rf.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
        _ ≤ Kf * (‖B‖ * ‖ζ‖) := by gcongr
        _ = Kf * ‖B‖ * ‖ζ‖ := by ring
    have hp1 := (norm_fst_le (Rf (B ζ))).trans hp
    have hp2 := (norm_snd_le (Rf (B ζ))).trans hp
    have hX : 0 ≤ Kf * ‖B‖ * ‖ζ‖ := by positivity
    have hR2 : ‖Rr (Rf (B ζ)).2‖ ≤ ‖Rr‖ * (Kf * ‖B‖ * ‖ζ‖) :=
      (Rr.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _))
    have hRX : 0 ≤ ‖Rr‖ * (Kf * ‖B‖ * ‖ζ‖) := by positivity
    have hζ := norm_nonneg ζ
    rw [norm_prod_le_iff]
    constructor
    · simp only [hRS, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst']
      nlinarith
    · simp only [hRS, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_snd']
      have := norm_add_le ζ (Rr (Rf (B ζ)).2)
      nlinarith
  -- The operators are close, `‖Stop - Sop‖ ≤ 2 * δ`, by the hypotheses `hδB` and `hδG`. Then the
  -- hypothesis `hP` gives a right inverse `RSt` of `Stop`.
  have hdiff : ‖Stop - Sop‖ ≤ 2 * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun x => ?_)
    have hx : (Stop - Sop) x =
        -((Rt.comp (Gti.comp Bt) - Rr.comp (Gi.comp B)) x.2 +
          (Rt.comp (Gti.comp Gt) - Rr.comp (Gi.comp G)) x.1) := by
      simp only [hStop, hSop, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      abel
    rw [hx, norm_neg]
    have h1 := ((Rt.comp (Gti.comp Bt) - Rr.comp (Gi.comp B)).le_opNorm x.2).trans
      (mul_le_mul hδB (norm_snd_le x) (norm_nonneg _) hδ0)
    have h2 := ((Rt.comp (Gti.comp Gt) - Rr.comp (Gi.comp G)).le_opNorm x.1).trans
      (mul_le_mul hδG (norm_fst_le x) (norm_nonneg _) hδ0)
    linarith [norm_add_le ((Rt.comp (Gti.comp Bt) - Rr.comp (Gi.comp B)) x.2)
      ((Rt.comp (Gti.comp Gt) - Rr.comp (Gi.comp G)) x.1)]
  have hK : ‖Stop - Sop‖ * Cst ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hdiff (by linarith : (0 : ℝ) ≤ Cst)
    linarith
  obtain ⟨RSt, hRSt, hRStn⟩ := hP (E × Z) Z Sop Stop RS Cst hRSinv hRSn hK
  -- The candidate `Rp`: with `w = RSt (Rt (Gti h))` and `y = h + Bt w.2 + Gt w.1`,
  -- `Rp h = (w.1, Gti y)`. The number `a` is `2 * Cst * ‖Rt‖ * c`.
  set W : Yt →L[ℝ] E × Z := RSt.comp (Rt.comp Gti) with hW
  set Rp : Yt →L[ℝ] E × Yt := ((ContinuousLinearMap.fst ℝ E Z).comp W).prod
    (Gti.comp (ContinuousLinearMap.id ℝ Yt + Bt.comp ((ContinuousLinearMap.snd ℝ E Z).comp W) +
      Gt.comp ((ContinuousLinearMap.fst ℝ E Z).comp W))) with hRp
  set a : ℝ := 2 * Cst * ‖Rt‖ * c with ha
  have ha0 : 0 ≤ a := by
    have : 0 ≤ Cst := by linarith
    have : 0 ≤ c := by linarith
    positivity
  refine ⟨Rp, ?_, ?_⟩
  -- First part: `Rp` is a right inverse of `chainOp St Gt Bt Rt`, because `Gti y - St (Gti y) = y`
  -- (`key`) and `Rt (Gti y) = w.2` (`hz`).
  · ext h
    have hw := DFunLike.congr_fun hRSt (Rt (Gti h))
    simp only [hStop, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply] at hw
    have hWh : W h = RSt (Rt (Gti h)) := rfl
    set w := RSt (Rt (Gti h)) with hwdef
    set y : Yt := h + Bt w.2 + Gt w.1 with hy
    have key : Gti y - St (Gti y) = y := by
      rw [hGti]; exact inverse_one_sub_apply_sub_apply_inverse St hSt1 y
    have hz : Rt (Gti y) = w.2 := by
      rw [hy, map_add, map_add, map_add, map_add]
      rw [← sub_eq_zero, ← neg_eq_zero]
      rw [← sub_eq_zero] at hw
      rw [← hw]
      abel
    have hRph : Rp h = (w.1, Gti y) := by
      simp only [hRp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hWh, hy]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hRph, chainOp,
      sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    rw [key, hz, hy]
    abel
  -- Second part: `‖Rp‖ ≤ c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a)`, the bound of the statement (`htar`),
  -- from `‖w‖ ≤ a * ‖h‖` and the bound `hvn` of `‖Gti y‖`.
  · have hM0 : 0 ≤ c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) :=
      mul_nonneg (by linarith) (add_nonneg zero_le_one (mul_nonneg (by positivity) ha0))
    have htar : (1 - q)⁻¹ * (1 + (‖Bt‖ + ‖Gt‖ + 1) * 2 * (1 + Kf * ‖B‖ * (1 + ‖Rr‖)) * ‖Rt‖ *
        (1 - q)⁻¹) = c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) := by
      rw [← hc, ← hCst, ha]; ring
    rw [htar]
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun h => ?_)
    have hWh : W h = RSt (Rt (Gti h)) := rfl
    set w := RSt (Rt (Gti h)) with hwdef
    set y : Yt := h + Bt w.2 + Gt w.1 with hy
    have hRph : Rp h = (w.1, Gti y) := by
      simp only [hRp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hWh, hy]
    have hh := norm_nonneg h
    have hwn : ‖w‖ ≤ a * ‖h‖ := by
      calc ‖w‖ ≤ ‖RSt‖ * (‖Rt‖ * (‖Gti‖ * ‖h‖)) :=
            (RSt.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Rt.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (Gti.le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (2 * Cst) * (‖Rt‖ * (c * ‖h‖)) := by gcongr
        _ = a * ‖h‖ := by rw [ha]; ring
    have hw1 := (norm_fst_le w).trans hwn
    have hw2 := (norm_snd_le w).trans hwn
    have hyn : ‖y‖ ≤ ‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖) := by
      calc ‖y‖ ≤ ‖h‖ + ‖Bt w.2‖ + ‖Gt w.1‖ := norm_add₃_le
        _ ≤ ‖h‖ + ‖Bt‖ * ‖w.2‖ + ‖Gt‖ * ‖w.1‖ := by
            gcongr
            · exact Bt.le_opNorm _
            · exact Gt.le_opNorm _
        _ ≤ ‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖) := by gcongr
    have hvn : ‖Gti y‖ ≤ c * (‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖)) :=
      (Gti.le_opNorm _).trans (mul_le_mul hGtin hyn (norm_nonneg _) (by linarith))
    rw [hRph, norm_prod_le_iff]
    have hBt := norm_nonneg Bt
    have hGt := norm_nonneg Gt
    have hah : 0 ≤ a * ‖h‖ := mul_nonneg ha0 hh
    constructor
    · have h1 : a ≤ c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) := by
        have hpos : (0 : ℝ) ≤ 1 + (‖Bt‖ + ‖Gt‖ + 1) * a :=
          add_nonneg zero_le_one (mul_nonneg (by positivity) ha0)
        have e : c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) =
            (c - 1) * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) + (1 + (‖Bt‖ + ‖Gt‖) * a) + a := by ring
        rw [e]
        have := mul_nonneg (sub_nonneg.2 hc1) hpos
        have := mul_nonneg (add_nonneg hBt hGt) ha0
        linarith
      exact hw1.trans (mul_le_mul_of_nonneg_right h1 hh)
    · refine hvn.trans ?_
      have h2 : ‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖) ≤ (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) * ‖h‖ := by
        have e2 : (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) * ‖h‖ =
            (‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖)) + a * ‖h‖ := by ring
        rw [e2]
        linarith
      calc c * (‖h‖ + ‖Bt‖ * (a * ‖h‖) + ‖Gt‖ * (a * ‖h‖))
          ≤ c * ((1 + (‖Bt‖ + ‖Gt‖ + 1) * a) * ‖h‖) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = c * (1 + (‖Bt‖ + ‖Gt‖ + 1) * a) * ‖h‖ := by ring

end Breakdown.Periodic
