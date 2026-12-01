/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.PotentialShape
public import NavierStokes.Unforced.CertCell.ShapeSplineSlope
public import NavierStokes.Unforced.CertCell.ShapeSplineSmooth
public import NavierStokes.Unforced.CertCell.ShapeJetValid
public import NavierStokes.Unforced.CertCell.ShapeJetJoin
public import NavierStokes.Unforced.CertCell.ShapeSplineDeriv
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayPhase
public import NavierStokes.Unforced.CertCell.InstanceSlope
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Inequalities

/-!
# The profile of a pressure key: a bound by `(1 - t)²` and Lipschitz bounds in `t` and `x`

The decay of the pressure potential rests on the profile `(1 - x²)^k t^l (1 - t)^h A(t, x)` of each
key, where the spline `A` vanishes at `t = 1` to order `z` and `h + z ≥ 2`. The main result is
`Breakdown.PotentialShape.Internal.PressureDecay.axisProfile_bounds`: the profile is at most
`Cv (1 - t)² (1 - x²)^k` and Lipschitz in `t` and `x`, with factors `max(1 - t, 1 - t')` and
`(1 - t)²`. `NavierStokes.Unforced.CellReduction.PotPressureDecay` uses these bounds.

## Motivation

The decay of the pressure potential and of its gradient rests on the profile
`(1 - x²)^k t^l (1 - t)^h A(t, x)` of each key, a function of the chart coordinate and the
height ratio. How large is it near `t = 1`, and how fast does it vary? This module answers.
It serves the potentials of the adjoint defect in the cell layer, for the clause
`adjoint_defect` of the extended certificate (question `unforced`).

## The idea

Let the spline `A` vanish to order `z` at `t = 1` with `h + z ≥ 2` (`EndOrderBound`). On the
last cell in `t` the weighted spline `t^l (1 - t)^h A` is then `t^l (1 - t)^n Q(t, x)` with
`n ≥ 2` and a polynomial `Q` on each cell in `x`, because the basis polynomials of the last
cell are divisible by `(1 - t)^z`. This gives the bound `C (1 - t)²`, a Lipschitz bound in
`t` with the factor `1 - t'` for `t' ≤ t`, and a Lipschitz bound in `x` with the factor
`(1 - t)²`. On the other cells `1 - t` is bounded below, and the spline is continuous, so
the bounds on the cells combine. The factor `(1 - x²)^k` is Lipschitz with constant `2k`.

## Main results

* **all** `Breakdown.PotentialShape.Internal.PressureDecay.axisProfile_bounds`: for a scalar
  with a spline of class `IsJetClass 0 0` and `EndOrderBound`, there are `Cv`, `Ct`, `Cx`
  with `|Ψ(t, x)| ≤ Cv (1 - t)² (1 - x²)^k`,
  `|Ψ(t, x) - Ψ(t', x)| ≤ Ct max(1 - t, 1 - t') |t - t'|` and
  `|Ψ(t, x) - Ψ(t, x')| ≤ Cx (1 - t)² |x - x'|`, for `t`, `t'` in `[0, 1]` and
  `|x|, |x'| ≤ 1`, where `Ψ` is `axisProfile`.
* **all** `Breakdown.PotentialShape.Internal.PressureDecay.weightedSpline_value`,
  `Breakdown.PotentialShape.Internal.PressureDecay.weightedSpline_slope_t`,
  `Breakdown.PotentialShape.Internal.PressureDecay.weightedSpline_slope_x`: the three bounds
  for the weighted spline, without the factor `(1 - x²)^k`.
* **all** `Breakdown.PotentialShape.Internal.PressureDecay.weightedSpline_lastForm`: the form
  `t^l (1 - t)^n Q` of the weighted spline for `t ≥ m`, with some `m < 1` and `n ≥ 2`.
* **all** `Breakdown.PotentialShape.Internal.PressureDecay.lastPiece_factor`: a piece of the
  last cell in `t` of a spline with `EndVanishOrder H z` is `(1 - X₀)^z` times a polynomial.
* **definition** `Breakdown.PotentialShape.Internal.PressureDecay.weightedSpline`,
  `Breakdown.PotentialShape.Internal.PressureDecay.axisProfile`,
  `Breakdown.PotentialShape.Internal.PressureDecay.EndOrderBound`: the weighted spline, the
  profile, and the condition on the order at `t = 1`.

There are 20 further lemmas, on divisibility of the basis polynomials and on the weight.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotentialShape` and seven modules of
the folder `CertCell` on splines and jets. Only
`NavierStokes.Unforced.CellReduction.PotPressureDecay` uses the results.

The module uses the shared lemmas `PDE.Analysis.abs_one_sub_sq_pow_sub_le` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing: the bounds are proved for all scalars with the two stated conditions, which a valid
potential series gives for its pressure scalars.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown

namespace PotentialShape

namespace Internal.PressureDecay

open CertCell CertCell.GivenShape
open CellCert.GivenFields (Spline cellIndex cellCount weightPoly heightRatio)

theorem dvd_nodalLeft (n p : ℕ) {a b : ℝ} (hb : b = 1) (ha : a ≠ 1) :
    (1 - Polynomial.X : Polynomial ℂ) ^ n ∣ nodalLeft n p a b := by
  subst hb
  have hR : jetUnit n p = (1 - Polynomial.X) ^ n * (Polynomial.C ((p.factorial : ℂ)⁻¹) * Polynomial.X ^ p *
      ∑ s ∈ Finset.range (n - p), Polynomial.C ((Nat.choose (n - 1 + s) s : ℕ) : ℂ) * Polynomial.X ^ s) := by
    unfold jetUnit
    ring
  unfold nodalLeft
  rw [hR, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, one_sub_C_mul_X_sub_C ha, mul_pow]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _

theorem dvd_nodalRight (n p : ℕ) {a b : ℝ} (hb : b = 1) :
    (1 - Polynomial.X : Polynomial ℂ) ^ p ∣ nodalRight n p a b := by
  subst hb
  unfold nodalRight jetUnit
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Complex.ofReal_one, map_one]
  rw [mul_pow]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_mul_left _ _) _) _) _) _

theorem dvd_bubble (n s : ℕ) (a : ℝ) {b : ℝ} (hb : b = 1) :
    (1 - Polynomial.X : Polynomial ℂ) ^ n ∣ bubblePoly n s a b := by
  subst hb
  unfold bubblePoly
  simp only [Complex.ofReal_one, map_one]
  rw [mul_pow]
  exact Dvd.dvd.mul_right (dvd_mul_left _ _) _

theorem dvd_dofPoly_last (A : JetAxis) (hA : IsJetAxis A 0 1) {z : ℕ} (hz : z ≤ A.depth) (d : JetDof)
    (hd : ∀ p, d = JetDof.node (cellCount A.breaks) p → z ≤ p) :
    (1 - Polynomial.X : Polynomial ℂ) ^ z ∣ A.dofPoly (cellCount A.breaks - 1) d := by
  have hlen := two_le_length_of_head_ne_getLast A.breaks (by norm_num) hA.first hA.last
  have hN : cellCount A.breaks - 1 + 1 = cellCount A.breaks := by unfold cellCount; omega
  have hb : A.breaks.getD (cellCount A.breaks - 1 + 1) 0 = 1 := by
    rw [hN]
    have hl := hA.last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hl
    obtain ⟨h, e⟩ := hl
    unfold cellCount
    rw [List.getD_eq_getElem _ _ h, e]
  have ha : A.breaks.getD (cellCount A.breaks - 1) 0 ≠ 1 := by
    have hlt := getD_lt_getD_of_pairwise_lt hA.sorted
      (i := cellCount A.breaks - 1) (j := cellCount A.breaks - 1 + 1) (by omega) (by unfold cellCount; omega)
    rw [hb] at hlt
    exact hlt.ne
  cases d with
  | node k p =>
    simp only [JetAxis.dofPoly]
    split_ifs with h1 h2 h3
    · exact (pow_dvd_pow _ hz).trans (dvd_nodalLeft _ _ hb ha)
    · exact (pow_dvd_pow _ (hd p (by rw [h3, hN]))).trans (dvd_nodalRight _ _ hb)
    · exact dvd_zero _
    · exact dvd_zero _
  | bubble i s =>
    simp only [JetAxis.dofPoly]
    split_ifs
    · exact (pow_dvd_pow _ hz).trans (dvd_bubble _ _ _ hb)
    · exact dvd_zero _

/-- A piece of the last cell in `t` of a jet spline `H` with `EndVanishOrder H z` is `(1 - X₀)^z`
times a polynomial. The hypotheses are that the axis of `H` in `t` is a valid axis from `0` to `1`
and that `z ≤ H.tAxis.depth`. -/
theorem lastPiece_factor (H : JetSpline) (hA : IsJetAxis H.tAxis 0 1) {z : ℕ} (hz : z ≤ H.tAxis.depth)
    (hv : EndVanishOrder H z) (j : ℕ) :
    ∃ Q : MvPolynomial (Fin 2) ℂ,
      H.toSpline.piece (cellCount H.tAxis.breaks - 1) j = (1 - MvPolynomial.X 0) ^ z * Q := by
  have hdiv : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ z ∣
      H.toSpline.piece (cellCount H.tAxis.breaks - 1) j := by
    rw [GivenShape.Internal.toSpline_piece]
    refine Finset.dvd_sum fun d _ => Finset.dvd_sum fun e _ => ?_
    by_cases hc : H.coef d e = 0
    · rw [hc]
      simp
    · have hd : ∀ p, d = JetDof.node (cellCount H.tAxis.breaks) p → z ≤ p := by
        intro p hp
        by_contra hlt
        exact hc (by rw [hp]; exact hv p (not_le.1 hlt) e)
      have h1 := map_dvd (Polynomial.aeval (R := ℂ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
        (dvd_dofPoly_last H.tAxis hA hz d hd)
      have e1 : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
          ((1 - Polynomial.X : Polynomial ℂ) ^ z) = (1 - MvPolynomial.X 0) ^ z := by simp
      rw [e1] at h1
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 _) _
  exact hdiv


def weightedSpline (S : PotScalar) (t x : ℝ) : ℂ := weightPoly S.lowOrder S.highOrder t * S.amp.toSpline.evalHalf t x

def EndOrderBound (S : PotScalar) : Prop :=
  ∃ z ≤ S.amp.tAxis.depth, 2 ≤ S.highOrder + z ∧ EndVanishOrder S.amp z

/-- For a potential scalar `S` whose spline has `IsJetClass 0 0` and with `EndOrderBound S`, the
weighted spline has the form `s^l (1 - s)^n Q(s, x)` for `s ≥ m`. Here `m < 1`, `n ≥ 2`,
`l = S.lowOrder`, and `Q` is a polynomial on each cell in `x`. -/
theorem weightedSpline_lastForm (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) (hend : EndOrderBound S) :
    ∃ m < 1, ∃ n : ℕ, ∃ Qf : ℕ → MvPolynomial (Fin 2) ℂ, 2 ≤ n ∧
      ∀ s x, m ≤ s → weightedSpline S s x = ((s ^ S.lowOrder * (1 - s) ^ n : ℝ) : ℂ) *
        MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (Qf (cellIndex S.amp.xAxis.breaks x)) := by
  obtain ⟨z, hz, hn, hv⟩ := hend
  have hlt := lt_getLast_of_mem_dropLast_drop hcl.t_axis.sorted hcl.t_axis.last
  obtain ⟨m, hm, hgap⟩ := exists_lt_one_forall_mem_le _ hlt
  choose Qf hQf using lastPiece_factor S.amp hcl.t_axis hz hv
  refine ⟨m, hm, S.highOrder + z, Qf, hn, fun s x hs => ?_⟩
  have hc : cellIndex S.amp.tAxis.breaks s = cellCount S.amp.tAxis.breaks - 1 :=
    CellCert.GivenFields.cellIndex_top _ _ fun b hb => (hgap b hb).trans hs
  unfold weightedSpline
  change weightPoly S.lowOrder S.highOrder s * MvPolynomial.eval ![(s : ℂ), (x : ℂ)]
    (S.amp.toSpline.piece (cellIndex S.amp.tAxis.breaks s) (cellIndex S.amp.xAxis.breaks x)) = _
  rw [hc, hQf]
  simp only [weightPoly, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero]
  push_cast
  ring

theorem evalHalf_continuous (H : JetSpline) (hcl : IsJetClass 0 0 H) :
    Continuous fun z : ℝ × ℝ => H.toSpline.evalHalf z.1 z.2 :=
  (joinedSplineSmooth 0 0 _ (GivenShape.Internal.joinedSpline_of_jetClass jetSplineJoined hcl)).continuous

theorem weightedSpline_continuous (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) :
    Continuous fun z : ℝ × ℝ => weightedSpline S z.1 z.2 := by
  unfold weightedSpline weightPoly
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (evalHalf_continuous S.amp hcl)

theorem weightedSpline_value (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) (hend : EndOrderBound S) :
    ∃ C, 0 ≤ C ∧ ∀ t x, 0 ≤ t → t ≤ 1 → |x| ≤ 1 → ‖weightedSpline S t x‖ ≤ C * (1 - t) ^ 2 := by
  obtain ⟨m, hm, n, Qf, hn, hform⟩ := weightedSpline_lastForm S hcl hend
  obtain ⟨M0, hM0, hb0⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    S.amp.toSpline.piece 1
  obtain ⟨Mq, hMq, hbq⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun _ j => Qf j) 1
  have hm1 : 0 < 1 - m := by linarith
  refine ⟨Mq + M0 / (1 - m) ^ 2, by positivity, fun t x ht0 ht1 hx => ?_⟩
  have htR : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  have hu0 : 0 ≤ 1 - t := by linarith
  have hsq : 0 ≤ (1 - t) ^ 2 := by positivity
  by_cases hmt : m ≤ t
  · rw [hform t x hmt, norm_mul]
    have e1 := norm_ofReal_pow_mul_pow_le S.lowOrder n ht0 ht1
    have e2 : ‖MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (Qf (cellIndex S.amp.xAxis.breaks x))‖ ≤ Mq :=
      hbq t x htR hx
    have e3 := pow_le_pow_of_le_one hu0 (by linarith) hn
    calc _ ≤ (1 - t) ^ n * Mq := mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ ≤ (1 - t) ^ 2 * Mq := mul_le_mul_of_nonneg_right e3 hMq
      _ ≤ (Mq + M0 / (1 - m) ^ 2) * (1 - t) ^ 2 := by
        have : 0 ≤ M0 / (1 - m) ^ 2 * (1 - t) ^ 2 := by positivity
        nlinarith
  · have hlt : t < m := not_le.1 hmt
    have e0 : ‖weightedSpline S t x‖ ≤ M0 := by
      unfold weightedSpline
      rw [norm_mul]
      calc _ ≤ 1 * M0 := mul_le_mul (CellCert.GivenFields.weight_norm_le _ _ ht0 ht1) (hb0 t x htR hx) (norm_nonneg _) zero_le_one
        _ = M0 := one_mul _
    have hq : (1 - m) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ hm1.le (by linarith) 2
    have e4 : M0 ≤ M0 / (1 - m) ^ 2 * (1 - t) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hq hM0
    calc _ ≤ M0 := e0
      _ ≤ M0 / (1 - m) ^ 2 * (1 - t) ^ 2 := e4
      _ ≤ (Mq + M0 / (1 - m) ^ 2) * (1 - t) ^ 2 := by nlinarith

theorem weightedSpline_slope_t (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) (hend : EndOrderBound S) :
    ∃ C, 0 ≤ C ∧ ∀ x, |x| ≤ 1 → ∀ t' t, 0 ≤ t' → t' ≤ t → t ≤ 1 →
      ‖weightedSpline S t x - weightedSpline S t' x‖ ≤ C * (1 - t') * (t - t') := by
  obtain ⟨m, hm, n, Qf, hn, hform⟩ := weightedSpline_lastForm S hcl hend
  obtain ⟨M0, hM0, hb0⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    S.amp.toSpline.piece 1
  obtain ⟨M0t, hM0t, hb0t⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun i j => MvPolynomial.pderiv 0 (S.amp.toSpline.piece i j)) 1
  obtain ⟨Mq, hMq, hbq⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun _ j => Qf j) 1
  obtain ⟨Mqt, hMqt, hbqt⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun _ j => MvPolynomial.pderiv 0 (Qf j)) 1
  have hm1 : 0 < 1 - m := by linarith
  set e0 := S.lowOrder with he0
  set e1 := S.highOrder with he1
  set K1 : ℝ := ((e0 : ℝ) + n) * Mq + Mqt with hK1
  set K2 : ℝ := ((e0 : ℝ) + e1) * M0 + M0t with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2 / (1 - m), by positivity, fun x hx t' t ht0 htt ht1 => ?_⟩
  have hcont : Continuous fun s => weightedSpline S s x :=
    (weightedSpline_continuous S hcl).comp (continuous_id.prodMk continuous_const)
  let D : ℝ → ℂ := fun s => if m ≤ s then
      (((weightPolyDeriv e0 n s : ℝ) : ℂ) *
        MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (Qf (cellIndex S.amp.xAxis.breaks x)) +
      ((s ^ e0 * (1 - s) ^ n : ℝ) : ℂ) *
        MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (MvPolynomial.pderiv 0 (Qf (cellIndex S.amp.xAxis.breaks x))))
    else
      (((weightPolyDeriv e0 e1 s : ℝ) : ℂ) *
        GivenShape.Internal.pieceEval S.amp.tAxis.breaks S.amp.xAxis.breaks S.amp.toSpline.piece s x +
      ((s ^ e0 * (1 - s) ^ e1 : ℝ) : ℂ) * GivenShape.Internal.pieceEval S.amp.tAxis.breaks S.amp.xAxis.breaks
        (fun i j => MvPolynomial.pderiv 0 (S.amp.toSpline.piece i j)) s x)
  have hderiv : ∀ s ∈ Ico t' t, HasDerivWithinAt (fun s => weightedSpline S s x) (D s) (Ici s) s := by
    intro s _
    by_cases hms : m ≤ s
    · simp only [D, ite_eq_left hms]
      have h1 := ((hasDerivAt_pow_mul_one_sub_pow e0 n s).ofReal_comp.mul
        (hasDerivAt_eval_ofReal_pderiv_zero (Qf (cellIndex S.amp.xAxis.breaks x)) x s))
      exact h1.hasDerivWithinAt.congr (fun u hu => hform u x (hms.trans hu)) (hform s x hms)
    · simp only [D, ite_eq_right hms]
      have h1 := ((hasDerivAt_pow_mul_one_sub_pow e0 e1 s).ofReal_comp).hasDerivWithinAt (s := Ici s)
      have h2 := GivenShape.Internal.pieceEval_right_first S.amp.tAxis.breaks S.amp.xAxis.breaks
        S.amp.toSpline.piece x s
      exact h1.mul h2
  have hbound : ∀ s ∈ Ico t' t, ‖D s‖ ≤ (K1 + K2 / (1 - m)) * (1 - t') := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hs1 : s ≤ 1 := hs.2.le.trans ht1
    have hsR : |s| ≤ 1 := abs_le.2 ⟨by linarith, hs1⟩
    have hu : 0 ≤ 1 - s := by linarith
    have hus : 1 - s ≤ 1 - t' := by linarith [hs.1]
    have ht'1 : 0 ≤ 1 - t' := by linarith
    by_cases hms : m ≤ s
    · simp only [D, ite_eq_left hms]
      have w1 := norm_weightPolyDeriv_le e0 n hs0 hs1
      have q1 : ‖MvPolynomial.eval ![(s : ℂ), (x : ℂ)] (Qf (cellIndex S.amp.xAxis.breaks x))‖ ≤ Mq :=
        hbq s x hsR hx
      have q2 : ‖MvPolynomial.eval ![(s : ℂ), (x : ℂ)]
          (MvPolynomial.pderiv 0 (Qf (cellIndex S.amp.xAxis.breaks x)))‖ ≤ Mqt := hbqt s x hsR hx
      have w2 := norm_ofReal_pow_mul_pow_le e0 n hs0 hs1
      have pn1 : (1 - s) ^ (n - 1) ≤ 1 - s := by
        calc (1 - s) ^ (n - 1) ≤ (1 - s) ^ 1 := pow_le_pow_of_le_one hu (by linarith) (by omega)
          _ = 1 - s := pow_one _
      have pn : (1 - s) ^ n ≤ 1 - s := by
        calc (1 - s) ^ n ≤ (1 - s) ^ 1 := pow_le_pow_of_le_one hu (by linarith) (by omega)
          _ = 1 - s := pow_one _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h3 := mul_le_mul w1 q1 (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul w2 q2 (norm_nonneg _) (by positivity)
      have h5 : ((e0 : ℝ) + n) * (1 - s) ^ (n - 1) * Mq ≤ ((e0 : ℝ) + n) * (1 - t') * Mq := by
        gcongr
        exact pn1.trans hus
      have h6 : (1 - s) ^ n * Mqt ≤ (1 - t') * Mqt := by
        gcongr
        exact pn.trans hus
      have h7 : 0 ≤ K2 / (1 - m) * (1 - t') := by positivity
      have e : (K1 + K2 / (1 - m)) * (1 - t') = ((e0 : ℝ) + n) * (1 - t') * Mq + (1 - t') * Mqt +
          K2 / (1 - m) * (1 - t') := by rw [hK1]; ring
      rw [e]
      linarith
    · simp only [D, ite_eq_right hms]
      have hlt : s < m := not_le.1 hms
      have w1 : ‖((weightPolyDeriv e0 e1 s : ℝ) : ℂ)‖ ≤ (e0 + e1) := by
        refine (norm_weightPolyDeriv_le e0 e1 hs0 hs1).trans ?_
        have : (1 - s) ^ (e1 - 1) ≤ 1 := pow_le_one₀ hu (by linarith)
        have : (0 : ℝ) ≤ e0 + e1 := by positivity
        nlinarith
      have q1 : ‖GivenShape.Internal.pieceEval S.amp.tAxis.breaks S.amp.xAxis.breaks S.amp.toSpline.piece s x‖ ≤ M0 :=
        hb0 s x hsR hx
      have q2 : ‖GivenShape.Internal.pieceEval S.amp.tAxis.breaks S.amp.xAxis.breaks
          (fun i j => MvPolynomial.pderiv 0 (S.amp.toSpline.piece i j)) s x‖ ≤ M0t := hb0t s x hsR hx
      have w2 : ‖((s ^ e0 * (1 - s) ^ e1 : ℝ) : ℂ)‖ ≤ 1 := CellCert.GivenFields.weight_norm_le e0 e1 hs0 hs1
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h3 := mul_le_mul w1 q1 (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul w2 q2 (norm_nonneg _) (by positivity)
      have h5 : K2 ≤ K2 / (1 - m) * (1 - t') := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm1]
        exact mul_le_mul_of_nonneg_left (by linarith) hK2p
      have h6 : 0 ≤ K1 * (1 - t') := by positivity
      have e : (K1 + K2 / (1 - m)) * (1 - t') = K1 * (1 - t') + K2 / (1 - m) * (1 - t') := by ring
      rw [e]
      have : ((e0 : ℝ) + e1) * M0 + 1 * M0t = K2 := by rw [hK2]; ring
      linarith
  exact norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => weightedSpline S s x) hcont.continuousOn hderiv
    hbound t ⟨htt, le_rfl⟩

theorem weightedSpline_slope_x (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) (hend : EndOrderBound S) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
      ‖weightedSpline S t x - weightedSpline S t x'‖ ≤ C * (1 - t) ^ 2 * |x - x'| := by
  obtain ⟨m, hm, n, Qf, hn, hform⟩ := weightedSpline_lastForm S hcl hend
  obtain ⟨M0x, hM0x, hb0x⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun i j => MvPolynomial.pderiv 1 (S.amp.toSpline.piece i j)) 1
  obtain ⟨Mqx, hMqx, hbqx⟩ := GivenShape.Internal.pieceEval_bounded S.amp.tAxis.breaks S.amp.xAxis.breaks
    (fun _ j => MvPolynomial.pderiv 1 (Qf j)) 1
  have hm1 : 0 < 1 - m := by linarith
  refine ⟨Mqx + M0x / (1 - m) ^ 2, by positivity, fun t ht0 ht1 x x' hx hx' => ?_⟩
  have htR : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  have hu : 0 ≤ 1 - t := by linarith
  have hcont : Continuous fun s => weightedSpline S t s :=
    (weightedSpline_continuous S hcl).comp (continuous_const.prodMk continuous_id)
  have hsq : 0 ≤ (1 - t) ^ 2 := by positivity
  by_cases hmt : m ≤ t
  · have hd : ∀ s : ℝ, HasDerivWithinAt (fun s => weightedSpline S t s)
        (((t ^ S.lowOrder * (1 - t) ^ n : ℝ) : ℂ) * MvPolynomial.eval ![(t : ℂ), (s : ℂ)]
          (MvPolynomial.pderiv 1 (Qf (cellIndex S.amp.xAxis.breaks s)))) (Ici s) s := by
      intro s
      have h1 := ((hasDerivAt_eval_ofReal_pderiv_one (Qf (cellIndex S.amp.xAxis.breaks s)) t s).const_mul
        (((t ^ S.lowOrder * (1 - t) ^ n : ℝ) : ℂ))).hasDerivWithinAt (s := Ici s)
      refine h1.congr_of_eventuallyEq ?_ (hform t s hmt)
      filter_upwards [CellCert.GivenFields.cellIndex_right S.amp.xAxis.breaks s] with u hu
      rw [hform t u hmt, hu]
    have hb : ∀ s : ℝ, |s| ≤ 1 → ‖((t ^ S.lowOrder * (1 - t) ^ n : ℝ) : ℂ) * MvPolynomial.eval ![(t : ℂ), (s : ℂ)]
        (MvPolynomial.pderiv 1 (Qf (cellIndex S.amp.xAxis.breaks s)))‖ ≤ (Mqx + M0x / (1 - m) ^ 2) * (1 - t) ^ 2 := by
      intro s hs
      rw [norm_mul]
      have w := norm_ofReal_pow_mul_pow_le S.lowOrder n ht0 ht1
      have q : ‖MvPolynomial.eval ![(t : ℂ), (s : ℂ)] (MvPolynomial.pderiv 1 (Qf (cellIndex S.amp.xAxis.breaks s)))‖ ≤ Mqx :=
        hbqx t s htR hs
      have e3 := pow_le_pow_of_le_one hu (by linarith) hn
      have h1 := mul_le_mul w q (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right e3 hMqx
      have h3 : 0 ≤ M0x / (1 - m) ^ 2 * (1 - t) ^ 2 := by positivity
      have e : (Mqx + M0x / (1 - m) ^ 2) * (1 - t) ^ 2 = (1 - t) ^ 2 * Mqx + M0x / (1 - m) ^ 2 * (1 - t) ^ 2 := by ring
      rw [e]
      linarith
    exact norm_sub_le_of_deriv_right_le hcont hd hb x x' hx hx'
  · have hlt : t < m := not_le.1 hmt
    have hd : ∀ s : ℝ, HasDerivWithinAt (fun s => weightedSpline S t s)
        (weightPoly S.lowOrder S.highOrder t * GivenShape.Internal.pieceEval S.amp.tAxis.breaks S.amp.xAxis.breaks
          (fun i j => MvPolynomial.pderiv 1 (S.amp.toSpline.piece i j)) t s) (Ici s) s := fun s =>
      (GivenShape.Internal.pieceEval_right_second S.amp.tAxis.breaks S.amp.xAxis.breaks
        S.amp.toSpline.piece t s).const_mul _
    have hq : (1 - m) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ hm1.le (by linarith) 2
    have hb : ∀ s : ℝ, |s| ≤ 1 → ‖weightPoly S.lowOrder S.highOrder t * GivenShape.Internal.pieceEval
        S.amp.tAxis.breaks S.amp.xAxis.breaks (fun i j => MvPolynomial.pderiv 1 (S.amp.toSpline.piece i j)) t s‖ ≤
        (Mqx + M0x / (1 - m) ^ 2) * (1 - t) ^ 2 := by
      intro s hs
      rw [norm_mul]
      have h1 := mul_le_mul (CellCert.GivenFields.weight_norm_le S.lowOrder S.highOrder ht0 ht1) (hb0x t s htR hs) (norm_nonneg _)
        zero_le_one
      have e4 : M0x ≤ M0x / (1 - m) ^ 2 * (1 - t) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hq hM0x
      have h3 : 0 ≤ Mqx * (1 - t) ^ 2 := by positivity
      have e : (Mqx + M0x / (1 - m) ^ 2) * (1 - t) ^ 2 = Mqx * (1 - t) ^ 2 + M0x / (1 - m) ^ 2 * (1 - t) ^ 2 := by ring
      rw [e]
      linarith
    exact norm_sub_le_of_deriv_right_le hcont hd hb x x' hx hx'

def axisProfile (S : PotScalar) (t x : ℝ) : ℂ := (((1 - x ^ 2) ^ S.axisPower : ℝ) : ℂ) * weightedSpline S t x

/-- The profile `Ψ = axisProfile S` of a pressure key is bounded by `Cv (1 - t)² (1 - x²)^k` and
Lipschitz in `t` and `x`. For a scalar with a spline of class `IsJetClass 0 0` and `EndOrderBound`,
`|Ψ(t, x) - Ψ(t', x)| ≤ Ct max(1 - t, 1 - t') |t - t'|` and
`|Ψ(t, x) - Ψ(t, x')| ≤ Cx (1 - t)² |x - x'|` for `t`, `t'` in `[0, 1]` and `|x|, |x'| ≤ 1`. The
proof multiplies `weightedSpline_value`, `weightedSpline_slope_t` and `weightedSpline_slope_x` by
`(1 - x²)^k`, `k` the axis power, which is at most one and Lipschitz with constant `2k`. -/
theorem axisProfile_bounds (S : PotScalar) (hcl : IsJetClass 0 0 S.amp) (hend : EndOrderBound S) :
    ∃ Cv Ct Cx : ℝ, 0 ≤ Cv ∧ 0 ≤ Ct ∧ 0 ≤ Cx ∧
      (∀ t x, 0 ≤ t → t ≤ 1 → |x| ≤ 1 → ‖axisProfile S t x‖ ≤ Cv * (1 - t) ^ 2 * (1 - x ^ 2) ^ S.axisPower) ∧
      (∀ x, |x| ≤ 1 → ∀ t t', 0 ≤ t → t ≤ 1 → 0 ≤ t' → t' ≤ 1 →
        ‖axisProfile S t x - axisProfile S t' x‖ ≤ Ct * max (1 - t) (1 - t') * |t - t'|) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
        ‖axisProfile S t x - axisProfile S t x'‖ ≤ Cx * (1 - t) ^ 2 * |x - x'|) := by
  obtain ⟨Cv, hCv, hv⟩ := weightedSpline_value S hcl hend
  obtain ⟨Ct, hCt, ht⟩ := weightedSpline_slope_t S hcl hend
  obtain ⟨Cx, hCx, hx⟩ := weightedSpline_slope_x S hcl hend
  refine ⟨Cv, Ct, 2 * S.axisPower * Cv + Cx, hCv, hCt, by positivity, ?_, ?_, ?_⟩
  · intro t x ht0 ht1 hx1
    unfold axisProfile
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_sub_sq_pow_nonneg _ hx1)]
    have := mul_le_mul_of_nonneg_left (hv t x ht0 ht1 hx1) (one_sub_sq_pow_nonneg S.axisPower hx1)
    linarith
  · intro x hx1 t t' ht0 ht1 ht0' ht1'
    unfold axisProfile
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_sub_sq_pow_nonneg _ hx1)]
    have hA := one_sub_sq_pow_le_one S.axisPower hx1
    have hA0 := one_sub_sq_pow_nonneg S.axisPower hx1
    have key : ‖weightedSpline S t x - weightedSpline S t' x‖ ≤ Ct * max (1 - t) (1 - t') * |t - t'| := by
      rcases le_total t' t with h | h
      · have := ht x hx1 t' t ht0' h ht1
        rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        exact this
      · have := ht x hx1 t t' ht0 h ht1'
        rw [norm_sub_rev, max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h0 : 0 ≤ ‖weightedSpline S t x - weightedSpline S t' x‖ := norm_nonneg _
    nlinarith
  · intro t ht0 ht1 x x' hx1 hx1'
    unfold axisProfile
    have e : (((1 - x ^ 2) ^ S.axisPower : ℝ) : ℂ) * weightedSpline S t x - (((1 - x' ^ 2) ^ S.axisPower : ℝ) : ℂ) * weightedSpline S t x' =
        ((((1 - x ^ 2) ^ S.axisPower - (1 - x' ^ 2) ^ S.axisPower : ℝ)) : ℂ) * weightedSpline S t x +
          (((1 - x' ^ 2) ^ S.axisPower : ℝ) : ℂ) * (weightedSpline S t x - weightedSpline S t x') := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (one_sub_sq_pow_nonneg _ hx1')]
    have a1 := abs_one_sub_sq_pow_sub_le S.axisPower hx1 hx1'
    have a2 := one_sub_sq_pow_le_one S.axisPower hx1'
    have a3 := one_sub_sq_pow_nonneg S.axisPower hx1'
    have v1 := hv t x ht0 ht1 hx1
    have v2 := hx t ht0 ht1 x x' hx1 hx1'
    have p1 := mul_le_mul a1 v1 (norm_nonneg _) (by positivity)
    have p2 := mul_le_mul a2 v2 (norm_nonneg _) zero_le_one
    have e2 : (2 * S.axisPower * Cv + Cx) * (1 - t) ^ 2 * |x - x'| =
        2 * S.axisPower * |x - x'| * (Cv * (1 - t) ^ 2) + 1 * (Cx * (1 - t) ^ 2 * |x - x'|) := by ring
    rw [e2]
    linarith

end Internal.PressureDecay

end PotentialShape

end Breakdown
