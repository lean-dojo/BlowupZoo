/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoOriginScale
public import NavierStokes.Unforced.CertCell.ShapeSplineDeriv
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Order.MinMax
public import PDE.Analysis.Scalar.Discrete

/-!
# The reduced components of a type two key near `t = 0`: leading term and remainder

Near `t = 0` the reduced components of a key of type two with axis coefficient `α` are
`t · leadComp(α, x) + t² · remComp(t, x)`, with `leadComp(α, x) = (-α (1 - 3 x²), -3 α x, 0)`.
`Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.reduced_split` proves this for `t < T₀` if
`JoinedSplineSmooth` holds, `T₀ ≤ P.origin.edge`, and the stream and swirl splines are `t S1` and
`t G1` there. It also asks that the stream spline and `S1` be joined to the orders `(2, 2)`.
`Breakdown.CertCell.GivenShape.typeTwoKey_near_origin_of` uses it, with quotients from
`Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.first_row_quotient`.

## Motivation

To study a key field of type two (angular wavenumber zero) at the origin one needs its
reduced components to first order in the chart time `t`, with a remainder of order `t²` that
is still regular. This module proves this splitting. It serves the shape step of the cell
layer (question `unforced`), namely the regularity of the key fields of type two.

## The idea

Valid field data say that the stream and swirl splines vanish at `t = 0`. A polynomial piece
that vanishes at `t = 0` is divisible by `t`, so near `t = 0`, on the first row of cells, a
spline `S` equals `t S₁` for a joined spline `S₁` made of the quotients. The origin profile
has the value one at zero, so it is `1 + t q(t)` near zero. The weight is
`t (1 - t)^e`, and `(1 - t)^e = 1 - t (1 + (1 - t) + … + (1 - t)^(e-1))`. The phase slope is
`t` times a regular function. Inserting these expansions into the three reduced components
of a type two key and collecting powers of `t` gives
`reducedComps = t · leadComp(α, x) + t² · remComp(t, x)` for small `t`, where
`leadComp(α, x) = (-α (1 - 3 x²), -3 α x, 0)` depends only on the axis coefficient `α`.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.first_row_quotient`: if `S`
  is joined to the orders `(a, b)` and the pieces of its first row vanish at `t = 0`, there
  are a spline `T` joined to the orders `(2, b)` and `c > 0` with
  `S.evalHalf t x = t · T.evalHalf t x` for all `t < c` and all `x`.
* **definition** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.leadComp`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.remComp`: the leading term and the
  remainder of the reduced components.
* **all** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.reduced_split`: assume
  `JoinedSplineSmooth`. For a key with `κ.label.1 = 0`, a stream spline joined to `(2, 2)`, a
  polynomial `gq` with `P.origin.poly = 1 + t gq`, and quotient splines `S1`, `G1` of the
  stream and the swirl below a time `T₀ ≤ P.origin.edge`: for `t < T₀`,
  `reducedComps P κ A t x k = t · leadComp A.axisCoef x k + t² · remComp … t x k`.
* **all** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.spline_tame`: under
  `JoinedSplineSmooth` and `JoinedSplineGradSlopeBound`, a joined spline of orders at least
  one is tame at every point `(t, x)`.
* **definition** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.profQuot`,
  `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.slopeQuot`, `PDE.Analysis.geomSumOneSub` (in
  `PDE.Analysis.Complex.Definitions`): the quotient by `t` of `(1 - t)^e (1 + t q(t)) - 1`, the
  quotient by `t` of the phase slope, and the geometric sum `1 + (1 - t) + … + (1 - t)^(e-1)`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.TypeTwoNear.first_cell_zero`: for sorted
  breaks that start at zero, the cell index is zero for all `t` below some `c > 0`.

And 12 further declarations: a positive lower bound for finitely many positive numbers,
divisibility by the first variable, its compatibility with the derivative in `x` and with
the restriction to a line, the differentiability and the two partial derivatives of a joined
spline, and the auxiliary functions `wt`, `wtDeriv`, `streamFull`, `streamFullT`.

## Relations

The module uses the tame class of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOriginScale` and
`Breakdown.CertCell.GivenShape.splineDerivatives_holds` of
`NavierStokes.Unforced.CertCell.ShapeSplineDeriv`. Its results are used by
`Breakdown.CertCell.GivenShape.typeTwoKey_near_origin_of` in
`NavierStokes.Unforced.CertCell.ShapeTypeTwoOrigin`.

## What stays open

The splitting is proved for all amplitudes that satisfy its hypotheses. That the stream and
swirl splines vanish at `t = 0` is a condition on the data (`IsTimeFieldData`).
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline TensorMesh cellCount cellIndex atFirst atSecond tDeriv xDeriv weightPoly
  radialScale heightDeriv heightRatio qOf radialVec polarVecQ azimVecQ)

namespace Internal

namespace TypeTwoNear

/-- For sorted breaks that start at zero, the cell index is zero for all `t` below some `c > 0`. -/
theorem first_cell_zero (l : List ℝ) (hs : l.Pairwise (· < ·)) (h0 : l.head? = some 0) :
    ∃ c > 0, ∀ t < c, cellIndex l t = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, l = 0 :: r := by
    cases l with
    | nil => simp at h0
    | cons a r => simp at h0; exact ⟨r, by rw [h0]⟩
  obtain ⟨c, hc, hcr⟩ := exists_pos_forall_mem_list_le r (fun b hb => List.rel_of_pairwise_cons hs hb)
  refine ⟨c, hc, fun t ht => ?_⟩
  unfold cellIndex
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb
  have hb' : b ∈ r := by simpa using List.mem_of_mem_dropLast hb
  simpa using lt_of_lt_of_le ht (hcr b hb')

/-- A joined spline whose first row of pieces vanishes at `t = 0` is `t` times a joined spline near
`t = 0`. If `S` is joined to the orders `(a, b)` and `atFirst 0 (S.piece 0 j) = 0` for every `j`,
there are a spline `T` joined to the orders `(2, b)` and `c > 0` with
`S.evalHalf t x = t · T.evalHalf t x` for all `t < c` and all `x`. -/
theorem first_row_quotient {a b : ℕ} (S : Spline) (hS : IsJoinedSpline a b S)
    (h0 : ∀ j < cellCount S.mesh.xBreaks, atFirst 0 (S.piece 0 j) = 0) :
    ∃ T : Spline, IsJoinedSpline 2 b T ∧ ∃ c > 0, ∀ t < c, ∀ x : ℝ, S.evalHalf t x = (t : ℂ) * T.evalHalf t x := by
  have hQ : ∀ j, ∃ Q : MvPolynomial (Fin 2) ℂ, S.piece 0 j - atFirst 0 (S.piece 0 j) = MvPolynomial.X 0 * Q :=
    fun j => CellCert.GivenFields.sub_atFirst_dvd (S.piece 0 j)
  choose Q hQ using hQ
  have hP : ∀ j < cellCount S.mesh.xBreaks, S.piece 0 j = MvPolynomial.X 0 * Q j := by
    intro j hj
    have := hQ j
    rwa [h0 j hj, sub_zero] at this
  have htl := two_le_length_of_head_ne_getLast S.mesh.tBreaks (by norm_num) hS.mesh.t_first hS.mesh.t_last
  have hxl := two_le_length_of_head_ne_getLast S.mesh.xBreaks (by norm_num) hS.mesh.x_first hS.mesh.x_last
  have hct : 0 < cellCount S.mesh.tBreaks := by unfold cellCount; omega
  obtain ⟨c, hc, hci⟩ := first_cell_zero _ hS.mesh.t_sorted hS.mesh.t_first
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 0
  refine ⟨⟨⟨[0, 1], S.mesh.xBreaks⟩, fun _ j => Q j⟩, ⟨⟨by simp, hS.mesh.x_sorted, by simp, by simp,
    hS.mesh.x_first, hS.mesh.x_last⟩, ?_, ?_⟩, c, hc, ?_⟩
  · intro i hi1 hi2
    simp [cellCount] at hi2
    omega
  · intro j hj1 hj2 i _ o ho
    have hj2' : j < cellCount S.mesh.xBreaks := hj2
    have h := hS.x_joins j hj1 hj2' 0 hct o ho
    rw [hP (j - 1) (by omega), hP j hj2', CellCert.GivenFields.xDeriv_X0_mul, CellCert.GivenFields.xDeriv_X0_mul, CellCert.GivenFields.atSecond_X0_mul, CellCert.GivenFields.atSecond_X0_mul] at h
    exact mul_left_cancel₀ hX h
  · intro t ht x
    have hj := Internal.cellIndex_lt_count _ hxl x
    have hT0 : cellIndex [0, 1] t = 0 := by simp [cellIndex]
    simp only [Spline.evalHalf, hci t ht, hP _ hj, map_mul, MvPolynomial.eval_X]
    simp

/-- If `JoinedSplineSmooth` and `JoinedSplineGradSlopeBound` hold, a spline joined to orders
`a, b ≥ 1` is tame at every point `(t, x)`. Tame at a point (`TameAt`) means that on some ball about
the point the function has a derivative that is Lipschitz. The two hypotheses say that a spline
joined to the orders `(a, b)` is of class `C^(min a b)`, and that its derivative is Lipschitz on
every closed ball if `a, b ≥ 1`. -/
theorem spline_tame (hsm : JoinedSplineSmooth) (hsl : JoinedSplineGradSlopeBound) {a b : ℕ} {S : Spline}
    (hS : IsJoinedSpline a b S) (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℝ × ℝ) :
    TameAt (fun p : ℝ × ℝ => S.evalHalf p.1 p.2) q :=
  tame_of_slope (spline_differentiable hsm hS ha hb) (hsl a b S hS ha hb) q

def wt (e : ℕ) (t : ℝ) : ℂ := (((1 - t) ^ e : ℝ) : ℂ)

def wtDeriv (e : ℕ) (t : ℝ) : ℂ := (((e : ℝ) * (1 - t) ^ (e - 1) * (-1) : ℝ) : ℂ)

def profQuot (gq : Polynomial ℝ) (e : ℕ) (t : ℝ) : ℂ :=
  ((gq.eval t : ℝ) : ℂ) - geomSumOneSub e t - (t : ℂ) * geomSumOneSub e t * ((gq.eval t : ℝ) : ℂ)

def slopeQuot (P : ShapeParams) (t : ℝ) : ℝ :=
  2 * (P.chartLength / (1 - t)) ^ 2 * t * deriv P.radialPhase ((P.chartLength * t / (1 - t)) ^ 2)

def streamFull (P : ShapeParams) (A : KeyAmp) (t x : ℝ) : ℂ :=
  A.axisCoef * ((P.origin.poly.eval t * x : ℝ) : ℂ) + A.stream.evalHalf t x

def streamFullT (P : ShapeParams) (A : KeyAmp) (t x : ℝ) : ℂ :=
  A.axisCoef * ((P.origin.poly.derivative.eval t * x : ℝ) : ℂ) + (tDerivSpline A.stream).evalHalf t x

def leadComp (α : ℂ) (x : ℝ) : Fin 3 → ℂ := ![-(α * ((1 - 3 * x ^ 2 : ℝ) : ℂ)), -(3 * α * (x : ℂ)), 0]

def remComp (P : ShapeParams) (A : KeyAmp) (j : ℤ) (gq : Polynomial ℝ) (S1 G1 : Spline) (t x : ℝ) : Fin 3 → ℂ :=
  ![-(A.axisCoef * ((1 - 3 * x ^ 2 : ℝ) : ℂ) * profQuot gq A.highOrder t +
      wt A.highOrder t * (((-2 * x : ℝ) : ℂ) * S1.evalHalf t x + ((1 - x ^ 2 : ℝ) : ℂ) * (xDerivSpline S1).evalHalf t x)),
    -(3 * A.axisCoef * (x : ℂ) * profQuot gq A.highOrder t -
      A.axisCoef * (x : ℂ) * wt A.highOrder t * ((P.origin.poly.eval t : ℝ) : ℂ) +
      ((3 - t : ℝ) : ℂ) * wt A.highOrder t * S1.evalHalf t x +
      ((1 - t : ℝ) : ℂ) * (wtDeriv A.highOrder t * streamFull P A t x + wt A.highOrder t * streamFullT P A t x) +
      Complex.I * (((j : ℝ) * slopeQuot P t : ℝ) : ℂ) * (wt A.highOrder t * streamFull P A t x)),
    wt A.highOrder t * G1.evalHalf t x]

/-- If `JoinedSplineSmooth` holds, the reduced components of a key with `κ.label.1 = 0` are
`t · leadComp + t² · remComp` for `t < T0`. Precisely, `reducedComps P κ A t x k = t · leadComp
A.axisCoef x k + t² · remComp P A κ.phaseIndex gq S1 G1 t x k`. It assumes `A.stream` and `S1`
joined to `(2, 2)`, `P.origin.poly = 1 + t gq`, `T0 ≤ P.origin.edge`, and
`A.stream.evalHalf t x = t · S1.evalHalf t x`, `A.swirl.evalHalf t x = t · G1.evalHalf t x` for
`t < T0`. -/
theorem reduced_split (hsm : JoinedSplineSmooth) (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (h0 : κ.label.1 = 0) (hstream : IsJoinedSpline 2 2 A.stream) (gq : Polynomial ℝ)
    (hgq : ∀ t, P.origin.poly.eval t = 1 + t * gq.eval t) (S1 G1 : Spline) (hS1 : IsJoinedSpline 2 2 S1)
    (T0 : ℝ) (hTe : T0 ≤ P.origin.edge)
    (hsS : ∀ t < T0, ∀ x, A.stream.evalHalf t x = (t : ℂ) * S1.evalHalf t x)
    (hsG : ∀ t < T0, ∀ x, A.swirl.evalHalf t x = (t : ℂ) * G1.evalHalf t x) (t : ℝ) (ht : t < T0) (x : ℝ)
    (k : Fin 3) :
    reducedComps P κ A t x k = (t : ℂ) * leadComp A.axisCoef x k +
      ((t ^ 2 : ℝ) : ℂ) * remComp P A κ.phaseIndex gq S1 G1 t x k := by
  have hg : ∀ t' < T0, P.origin.eval t' = P.origin.poly.eval t' := fun t' h' => by
    unfold OriginProfile.eval
    rw [ite_eq_left (h'.le.trans hTe)]
  have hwgeom : ((1 - t) ^ A.highOrder : ℝ) = 1 - t * ∑ i ∈ Finset.range A.highOrder, (1 - t) ^ i := by
    have := geom_sum_mul (1 - t) A.highOrder
    linear_combination -this
  have hw : wt A.highOrder t = 1 - (t : ℂ) * geomSumOneSub A.highOrder t := by
    unfold wt geomSumOneSub
    rw [hwgeom]
    push_cast
    ring
  have hgc : ((P.origin.poly.eval t : ℝ) : ℂ) = 1 + (t : ℂ) * ((gq.eval t : ℝ) : ℂ) := by
    rw [hgq]
    push_cast
    ring
  have hwp : weightPoly 1 A.highOrder t = (t : ℂ) * wt A.highOrder t := by
    unfold weightPoly wt
    push_cast
    ring
  fin_cases k
  · have hS1x := spline_hasDerivAt_x hsm hS1 (by norm_num) (by norm_num) t x
    have hd1 : HasDerivAt (fun x' : ℝ => (((P.origin.poly.eval t) * (x' - x' ^ 3) : ℝ) : ℂ))
        (((P.origin.poly.eval t) * (1 - 3 * x ^ 2) : ℝ) : ℂ) x := by
      have h1 := (((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).const_mul (P.origin.poly.eval t)).ofReal_comp
      refine h1.congr_deriv ?_
      push_cast
      ring
    have hd2 : HasDerivAt (fun x' : ℝ => ((1 - x' ^ 2 : ℝ) : ℂ)) ((-2 * x : ℝ) : ℂ) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_sub 1).ofReal_comp
      refine h1.congr_deriv ?_
      push_cast
      ring
    have hd := (hd1.const_mul A.axisCoef).add ((hd2.mul hS1x).const_mul (t : ℂ))
    have ef : (fun x' : ℝ => polarFactor x' * streamValue P A t x') =
        fun x' => A.axisCoef * (((P.origin.poly.eval t) * (x' - x' ^ 3) : ℝ) : ℂ) +
          (t : ℂ) * (((1 - x' ^ 2 : ℝ) : ℂ) * S1.evalHalf t x') := by
      funext x'
      simp only [polarFactor, streamValue, hg t ht, hsS t ht x']
      push_cast
      ring
    have hder : heightDeriv (fun t' x' => polarFactor x' * streamValue P A t' x') t x =
        A.axisCoef * (((P.origin.poly.eval t) * (1 - 3 * x ^ 2) : ℝ) : ℂ) +
          (t : ℂ) * (((-2 * x : ℝ) : ℂ) * S1.evalHalf t x + ((1 - x ^ 2 : ℝ) : ℂ) * (xDerivSpline S1).evalHalf t x) := by
      show deriv (fun x' => polarFactor x' * streamValue P A t x') x = _
      rw [ef]
      exact hd.deriv
    simp only [reducedComps, ite_eq_left h0, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, leadComp, remComp]
    rw [hder, hwp]
    unfold profQuot
    push_cast
    linear_combination (-(A.axisCoef * (1 - 3 * (x : ℂ) ^ 2) * (t : ℂ) * ((P.origin.poly.eval t : ℝ) : ℂ))) * hw +
      (-(A.axisCoef * (1 - 3 * (x : ℂ) ^ 2) * (t : ℂ) * (1 - (t : ℂ) * geomSumOneSub A.highOrder t))) * hgc
  · have hev : (fun t' => weightPoly 1 A.highOrder t' * streamValue P A t' x) =ᶠ[nhds t]
        (fun t' => weightPoly 1 A.highOrder t' * streamFull P A t' x) := by
      filter_upwards [Iio_mem_nhds ht] with t' ht'
      simp only [streamValue, streamFull, hg t' ht']
    have hp : HasDerivAt (fun t' : ℝ => weightPoly 1 A.highOrder t')
        (wt A.highOrder t + (t : ℂ) * wtDeriv A.highOrder t) t := by
      have h1 := ((hasDerivAt_pow 1 t).mul (((hasDerivAt_id t).const_sub 1).pow A.highOrder)).ofReal_comp
      convert h1 using 1
      · funext t'
        simp [weightPoly]
      · simp only [wt, wtDeriv, id, Pi.pow_apply]
        push_cast
        ring
    have hΨ : HasDerivAt (fun t' => streamFull P A t' x) (streamFullT P A t x) t := by
      have h1 := (((Polynomial.hasDerivAt P.origin.poly t).mul_const x).ofReal_comp).const_mul A.axisCoef
      have h2 := spline_hasDerivAt_t hsm hstream (by norm_num) (by norm_num) t x
      exact h1.add h2
    have hder : deriv (fun t' => weightPoly 1 A.highOrder t' * streamValue P A t' x) t =
        (wt A.highOrder t + (t : ℂ) * wtDeriv A.highOrder t) * streamFull P A t x +
          weightPoly 1 A.highOrder t * streamFullT P A t x := by
      rw [hev.deriv_eq]
      exact (hp.mul hΨ).deriv
    have hph : ((phaseSlope P t : ℝ) : ℂ) = (t : ℂ) * (slopeQuot P t : ℂ) := by
      unfold phaseSlope chartRadius slopeQuot
      push_cast
      ring
    have hΨv : streamFull P A t x = A.axisCoef * (((P.origin.poly.eval t : ℝ) : ℂ) * (x : ℂ)) + (t : ℂ) * S1.evalHalf t x := by
      unfold streamFull
      rw [hsS t ht x]
      push_cast
      ring
    have hsv : streamValue P A t x = streamFull P A t x := by simp only [streamValue, streamFull, hg t ht]
    simp only [reducedComps, ite_eq_left h0, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      shiftedScale, radialScale, leadComp, remComp]
    rw [hder, hsv, hwp]
    unfold profQuot
    push_cast
    linear_combination (-((t : ℂ) * (3 - (t : ℂ)) * wt A.highOrder t)) * hΨv +
      (-(Complex.I * (κ.phaseIndex : ℂ) * (t : ℂ) * wt A.highOrder t * streamFull P A t x)) * hph +
      (-(3 * A.axisCoef * (x : ℂ) * (t : ℂ) * ((P.origin.poly.eval t : ℝ) : ℂ))) * hw +
      (-(3 * A.axisCoef * (x : ℂ) * (t : ℂ) * (1 - (t : ℂ) * geomSumOneSub A.highOrder t))) * hgc
  · simp only [reducedComps, ite_eq_left h0, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, leadComp, remComp]
    rw [hwp, hsG t ht x]
    push_cast
    ring

end TypeTwoNear

end Internal

end GivenShape

end CertCell

end Breakdown
