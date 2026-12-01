/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StatementDefs

/-!
# Basic lemmas on the definitions of `FracCell/StatementDefs.lean`: namespace `Breakdown.CellCert.CellFormula`

We collect small facts about a cell layout: modes and moments of the zero tuple, moments under a
change of sign, and rows paired with the true data. The one used most is
`Breakdown.CellCert.CellFormula.test_continuous`: each test function `S.test d` of a face segment
`S`, a polynomial in one variable, is continuous on `ℝ`. `Breakdown.CellCert.CellFormula.value_add`
says that `quadFormValue (A + B) u = quadFormValue A u + quadFormValue B u` for complex matrices on
a finite index type. `NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CertCell.AssemblyTreeStateZero` use the most of them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCell.StatementDefs`
(Definitions of the fractional cell system: data, cell calculus and the twelve conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespace `Breakdown.CellCert.CellFormula`.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are
`Breakdown.CellCert.CellFormula.CellLayout`, `Breakdown.CellCert.CellFormula.CellLayout.modes`,
`Breakdown.CellCert.CellFormula.CellLayout.degCoef`,
`Breakdown.CellCert.CellFormula.CellLayout.segCount`,
`Breakdown.CellCert.CellFormula.CellLayout.Datum` and
`Breakdown.CellCert.CellFormula.CellLayout.instFintypeDatum`.

## Main results

* **general lemma** `Breakdown.CellCert.CellFormula.test_continuous`: each test function `S.test d`
  of a face segment `S`, the polynomial `s ↦ ∑ i ∈ range (d + 1), S.testCoef d i * s ^ i`, is
  continuous on `ℝ` (used in 15 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.value_add`: for complex matrices `A`, `B` on a
  finite index type with decidable equality and a vector `u`,
  `quadFormValue (A + B) u = quadFormValue A u + quadFormValue B u` (used in 7 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.pair_extra`: if `l < L.degCoef + 1`, the pairing
  of the row `L.extraAt n e a l` with the true data `L.trueData x` of a field tuple `x` is
  `L.extraValue n x e a l` (used in 6 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.qfv_add`: the value
  `quadFormValue M x = Re (star x ⬝ᵥ (M *ᵥ x))` of a complex matrix on a finite index type is
  additive in the matrix: `quadFormValue (M + N) x = quadFormValue M x + quadFormValue N x` (used in
  6 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.pair_unit`: the unit function `L.unitAt d₀`, one
  at the datum `d₀` and zero at the others, picks out the value at `d₀`:
  `∑ d, L.unitAt d₀ d * T d = T d₀` for every function `T` on the data of the layout `L` (used in 5
  modules).
* **general lemma** `Breakdown.CellCert.CellFormula.coef_of_trace`: if the test functions
  `S.test d`, `d < q`, of a face segment are orthonormal on `[S.lo, S.hi]`, then for complex
  coefficients `cf` and every `dd : Fin q` the integral over `[S.lo, S.hi]` of
  `(∑ d : Fin q, cf d * S.test d u) * S.test dd u` is `cf dd` (used in 3 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.corner_neg`: the corner moment changes sign when
  its four functions change sign:
  `cornerMoment cr orr cz oz (-F) (-Fr) (-Fz) (-Frz) = -cornerMoment cr orr cz oz F Fr Fz Frz` (used
  in 3 modules).
* **general lemma** `Breakdown.CellCert.CellFormula.height_neg`: the height strip moment changes
  sign when its two functions change sign:
  `heightStripMoment c o lo hi wt (-F) (-dF) t = -heightStripMoment c o lo hi wt F dF t` (used in 3
  modules).

There are 25 further lemmas of the same kind. Each has its own docstring.
* **definition** `Breakdown.CellCert.CellFormula.rowValue`; **general lemma**
  `Breakdown.CellCert.CellFormula.rowValue_sub`, `Breakdown.CellCert.CellFormula.rowValue_smul`,
  `Breakdown.CellCert.CellFormula.rowValue_neg`, `Breakdown.CellCert.CellFormula.rowValue_add`,
  `Breakdown.CellCert.CellFormula.rowValue_unitAt`, in the last section of the file: definitions and
  basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StatementDefs`. 51 modules of the library use at
least one of its lemmas; those that use the most are `NavierStokes.Unforced.CertCell.TopStatements`,
`NavierStokes.Unforced.CertCell.AssemblyTreeStateZero` and
`NavierStokes.Unforced.CertCell.RowsMatchConj`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.CellFormula

open Matrix MeasureTheory in
/-- The value `quadFormValue M x = Re (star x ⬝ᵥ (M *ᵥ x))` of a complex matrix on a finite index
type is additive in the matrix:
`quadFormValue (M + N) x = quadFormValue M x + quadFormValue N x`. -/
theorem qfv_add {ι : Type} [Fintype ι] (M N : Matrix ι ι ℂ) (x : ι → ℂ) :
    quadFormValue (M + N) x = quadFormValue M x + quadFormValue N x := by
  simp [quadFormValue, add_mulVec, dotProduct_add]

section

open MeasureTheory

/-- For a finite set `T` of segments, weights `w s d'` and data `D s d'` with `d' < m`, the pairing
of `∑ s ∈ T, ∑ d' : Fin m, w s d' • L.unitAt (D s d')` with the true data `L.trueData x` is
`∑ s ∈ T, ∑ d' ∈ range m, w s d' * L.trueData x (D s d')`, written with a dependent `if d' < m`.
The sums are exchanged and each unit function picks out one datum. -/
theorem row_sum {L : CellLayout} {k : ℕ} (x : Assembly.FieldTuple k) (T : Finset (Fin L.segCount)) (m : ℕ)
    (w : Fin L.segCount → ℕ → ℂ) (D : Fin L.segCount → Fin m → L.Datum) :
    ∑ d, (∑ s ∈ T, ∑ d' : Fin m, w s d' • L.unitAt (D s d')) d * L.trueData x d =
      ∑ s ∈ T, ∑ d' ∈ Finset.range m, (if h : d' < m then w s d' * L.trueData x (D s ⟨d', h⟩) else 0) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro d' _
  rw [dite_eq_left d'.isLt]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (D s d')]
  · rw [CellLayout.unitAt, Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [CellLayout.unitAt, Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For the zero tuple `(0, 0, 0, 0, 0)` of `Assembly.FieldTuple 0`, every mode of the second
derivative is the zero function: `L.secondModeOf n (0, 0, 0, 0, 0) a b c = fun _ => 0`. -/
theorem secondModeOf_of_zero (L : CellLayout) (n : ℤ) (a b c : Fin 3) :
    L.secondModeOf n ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) a b c = fun _ => 0 := by
  funext p
  simp [CellLayout.secondModeOf, CellAnalysis.modeThird, CellAnalysis.frameThird]

/-- For the zero tuple `(0, 0, 0, 0, 0)` of `Assembly.FieldTuple 0`, every velocity mode is the zero
function: `L.velMode n (0, 0, 0, 0, 0) a = fun _ => 0`. -/
theorem velMode_of_zero (L : CellLayout) (n : ℤ) (a : Fin 3) :
    L.velMode n ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) a = fun _ => 0 := by
  funext p
  fin_cases a <;> simp [CellLayout.velMode, CellAnalysis.modeVec, CellAnalysis.frameVec]

/-- The moment of a face segment `S` at three zero functions is zero:
`S.moment w (fun _ => 0) (fun _ => 0) (fun _ => 0) d = 0` for both values of `w` and every `d`. -/
theorem moment_of_zero (S : FaceSegment) (w : Bool) (d : ℕ) :
    S.moment w (fun _ => 0) (fun _ => 0) (fun _ => 0) d = 0 := by
  unfold FaceSegment.moment radialStripMoment heightStripMoment
  split_ifs <;> simp

/-- For the zero tuple `(0, 0, 0, 0, 0)` of `Assembly.FieldTuple 0`, every gradient mode is the zero
function: `L.gradModeOf n (0, 0, 0, 0, 0) a b = fun _ => 0`. -/
theorem gradModeOf_of_zero (L : CellLayout) (n : ℤ) (a b : Fin 3) :
    L.gradModeOf n ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) a b = fun _ => 0 := by
  funext p
  simp [CellLayout.gradModeOf, CellAnalysis.gradMode, CellAnalysis.modeMat, CellAnalysis.frameMat]

/-- For the zero tuple `(0, 0, 0, 0, 0)` of `Assembly.FieldTuple 0`, every mode of the pressure
gradient is the zero function: `L.pressureGradMode n (0, 0, 0, 0, 0) a = fun _ => 0`. -/
theorem pressureGradMode_of_zero (L : CellLayout) (n : ℤ) (a : Fin 3) :
    L.pressureGradMode n ((0, 0, 0, 0, 0) : Assembly.FieldTuple 0) a = fun _ => 0 := by
  funext p
  fin_cases a <;> simp [CellLayout.pressureGradMode, CellAnalysis.modeVec, CellAnalysis.frameVec]

/-- If the potential `potentialOf 0` of the zero vector field on `ℝ³` equals a constant `C` almost
everywhere, then its mean over the open unit ball about the origin is `C`. The mean of a
constant over a set of positive finite measure is the constant. -/
theorem ballMean_of_const {C : ℝ} (hC : potentialOf (0 : Space → Space) =ᵐ[volume] fun _ => C) :
    ⨍ z in Metric.ball (0 : Space) 1, potentialOf (0 : Space → Space) z = C := by
  rw [setAverage_congr_fun measurableSet_ball (hC.mono fun y hy _ => hy)]
  exact setAverage_const (Metric.measure_ball_pos volume (0 : Space) one_pos).ne' measure_ball_lt_top.ne C

/-- If `F` and `F'` are equal almost everywhere on `ℝ × ℝ`, then
`S.moment w F dFr dFz d = S.moment w F' dFr dFz d` for every face segment `S`. The integrands of
the strip moment agree almost everywhere on the strip. -/
theorem moment_ae_congr (S : FaceSegment) (w : Bool) {F F' : ℝ × ℝ → ℂ} (dFr dFz : ℝ × ℝ → ℂ)
    (h : F =ᵐ[volume] F') (d : ℕ) : S.moment w F dFr dFz d = S.moment w F' dFr dFz d := by
  unfold FaceSegment.moment radialStripMoment heightStripMoment
  split_ifs
  all_goals
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with p hp
    rw [hp]

/-- The Fourier coefficient in the angle of the constant function one does not depend on the point:
as a function of `p` in `ℝ × ℝ`, `presMode m n (fun _ => 1) p.1 p.2` is the constant
`presMode m n (fun _ => 1) 0 0`. -/
theorem presMode_one_const (m : ℕ) (n : ℤ) :
    (fun p : ℝ × ℝ => presMode m n (fun _ => (1 : ℝ)) p.1 p.2) = fun _ => presMode m n (fun _ => (1 : ℝ)) 0 0 :=
  rfl

/-- If the mode `n` of a cell layout `L` is the integer zero, then `L.negMode n = n`. The opposite
`-0 = 0` lies in `L.modes`, so the first case of the definition applies. -/
theorem negMode_zero (L : CellLayout) (n : L.modes) (h : (n : ℤ) = 0) : L.negMode n = n := by
  unfold CellLayout.negMode
  have hm : -(n : ℤ) ∈ L.modes := by rw [h, neg_zero, ← h]; exact n.2
  rw [dite_eq_left hm]
  exact Subtype.ext (by simp [h])

end

section

open MeasureTheory ComplexConjugate

/-- The corner moment changes sign when its four functions change sign:
`cornerMoment cr orr cz oz (-F) (-Fr) (-Fz) (-Frz) = -cornerMoment cr orr cz oz F Fr Fz Frz`. -/
theorem corner_neg (cr orr cz oz : ℝ) (F Fr Fz Frz : ℝ × ℝ → ℂ) :
    cornerMoment cr orr cz oz (-F) (-Fr) (-Fz) (-Frz) = -cornerMoment cr orr cz oz F Fr Fz Frz := by
  simp only [cornerMoment, Pi.neg_apply, mul_neg, ← neg_add, integral_neg]

/-- If `F' p = F p` for almost every `p` in `ℝ × ℝ`, then
`S.moment w F' dFr dFz d = S.moment w F dFr dFz d` for every face segment `S`. The moment is an
integral over a rectangle, and the two integrands agree almost everywhere on it. -/
theorem moment_congr_ae (S : FaceSegment) (w : Bool) {F F' : ℝ × ℝ → ℂ} (hF : ∀ᵐ p ∂volume, F' p = F p)
    (dFr dFz : ℝ × ℝ → ℂ) (d : ℕ) : S.moment w F' dFr dFz d = S.moment w F dFr dFz d := by
  unfold FaceSegment.moment radialStripMoment heightStripMoment
  split_ifs <;>
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hF] with p hp
    rw [hp]

/-- The height strip moment changes sign when its two functions change sign:
`heightStripMoment c o lo hi wt (-F) (-dF) t = -heightStripMoment c o lo hi wt F dF t`. -/
theorem height_neg (c o lo hi : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) :
    heightStripMoment c o lo hi wt (-F) (-dF) t = -heightStripMoment c o lo hi wt F dF t := by
  simp only [heightStripMoment, Pi.neg_apply, mul_neg, ← neg_add, neg_mul, integral_neg]

/-- The radial strip moment changes sign when its two functions change sign:
`radialStripMoment c o lo hi (-F) (-dF) t = -radialStripMoment c o lo hi F dF t`. -/
theorem radial_neg (c o lo hi : ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) :
    radialStripMoment c o lo hi (-F) (-dF) t = -radialStripMoment c o lo hi F dF t := by
  simp only [radialStripMoment, Pi.neg_apply, mul_neg, ← neg_add, neg_mul, integral_neg]

end

section

open MeasureTheory Matrix

/-- For complex matrices `A`, `B` on a finite index type with decidable equality and a vector `u`,
`quadFormValue (A + B) u = quadFormValue A u + quadFormValue B u`. -/
theorem value_add {D : Type} [Fintype D] [DecidableEq D] (A B : Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue (A + B) u = quadFormValue A u + quadFormValue B u := by
  unfold quadFormValue
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

/-- The row `L.sideGradientRow n e a f` of a cell layout `L` is zero at every side pressure datum,
that is at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`. -/
theorem sideGradientRow_pres (L : CellLayout) (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.sideGradientRow n e a f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  simp [CellLayout.sideGradientRow, CellLayout.unitAt, CellDatum.sideGradient]

/-- The row `L.cornerAt n i j a` of a cell layout `L` is zero at every side pressure datum, that is
at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`. The row
is zero if `L.cellCorner i j` is `none`, and otherwise the unit function at a corner velocity
datum. -/
theorem cornerAt_pres (L : CellLayout) (n : L.modes) (i j : Fin 2) (a : Fin 3)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.cornerAt n i j a (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  unfold CellLayout.cornerAt
  rcases h : L.cellCorner i j with _ | c
  · rfl
  · simp [CellLayout.unitAt, CellDatum.cornerVelocity]

/-- The free part `P.freePart u` of a vector, zero at the solved indices of the parameter data `P`
and equal to `u` at the others, is additive: `P.freePart (u + v) = P.freePart u + P.freePart v`. -/
theorem freePart_add {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) (u v : D → ℂ) :
    P.freePart (u + v) = P.freePart u + P.freePart v := by
  funext d
  simp only [ParamData.freePart, Pi.add_apply]
  split_ifs <;> simp

/-- The row `L.sideVelocityRow n e a f` of a cell layout `L` is zero at every side pressure datum,
that is at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`. -/
theorem sideVelocityRow_pres (L : CellLayout) (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.sideVelocityRow n e a f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  simp [CellLayout.sideVelocityRow, CellLayout.unitAt, CellDatum.sideVelocity]

/-- Pairing the unit function at a datum `d0` of a cell layout `L` with a function `T` on the data
gives the value of `T` at `d0`: `∑ d, L.unitAt d0 d * T d = T d0`. -/
theorem pairUnit (L : CellLayout) (T : L.Datum → ℂ) (d0 : L.Datum) : ∑ d, L.unitAt d0 d * T d = T d0 := by
  simp [CellLayout.unitAt, Pi.single_apply]

/-- Each test function `S.test d` of a face segment `S`, the polynomial
`s ↦ ∑ i ∈ range (d + 1), S.testCoef d i * s ^ i`, is continuous on `ℝ`. -/
theorem test_continuous (S : FaceSegment) (d : ℕ) : Continuous (S.test d) := by
  unfold FaceSegment.test; fun_prop

end

open MeasureTheory Matrix Set in
/-- For functions `f`, `g`, `T` on the data of a cell layout, the pairing with `T` of the difference
`f - g` is the difference of the pairings:
`∑ d, (f - g) d * T d = ∑ d, f d * T d - ∑ d, g d * T d`. -/
theorem pairSub (L : CellLayout) (T f g : L.Datum → ℂ) :
    ∑ d, (f - g) d * T d = ∑ d, f d * T d - ∑ d, g d * T d := by
  simp [sub_mul, Finset.sum_sub_distrib]

open MeasureTheory Polynomial in
/-- The unit function `L.unitAt d₀`, one at the datum `d₀` and zero at the others, picks out the
value at `d₀`: `∑ d, L.unitAt d₀ d * T d = T d₀` for every function `T` on the data of the
layout `L`. -/
theorem pair_unit (L : CellLayout) (d₀ : L.Datum) (T : L.Datum → ℂ) : ∑ d, L.unitAt d₀ d * T d = T d₀ := by
  simp [CellLayout.unitAt, Pi.single_apply]

open MeasureTheory ComplexConjugate in
/-- The moment of a face segment changes sign when its three functions change sign:
`S.moment w (-F) (-dFr) (-dFz) d = -S.moment w F dFr dFz d`. The moment is a radial or a height
strip moment, and each of these changes sign. -/
theorem moment_negField (S : FaceSegment) (w : Bool) (F dFr dFz : ℝ × ℝ → ℂ) (d : ℕ) :
    S.moment w (-F) (-dFr) (-dFz) d = -S.moment w F dFr dFz d := by
  unfold FaceSegment.moment
  split_ifs <;> first
    | exact radial_neg _ _ _ _ _ _ _
    | exact height_neg _ _ _ _ _ _ _ _

section

open MeasureTheory Matrix

/-- If `j < L.degCoef + 1` and `l < L.degCoef + 1`, the pairing of the row `L.strainAt n a b j l`
with the true data `L.trueData x` of a field tuple `x` is
`L.bases.coef L.box (L.gradModeOf n x a b) j l`. The row is the unit function at the datum that
holds this coefficient. -/
theorem ev_strain (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : L.modes) (a b : Fin 3) (j l : ℕ)
    (hj : j < L.degCoef + 1) (hl : l < L.degCoef + 1) :
    ∑ d, L.strainAt n a b j l d * L.trueData x d = L.bases.coef L.box (L.gradModeOf n x a b) j l := by
  simp only [CellLayout.strainAt, dite_eq_left (And.intro hj hl)]
  rw [pairUnit]
  rfl

/-- If `l < L.degCoef + 1`, the pairing of the row `L.extraAt n e a l` with the true data
`L.trueData x` of a field tuple `x` is `L.extraValue n x e a l`. The row is the unit function at
the datum that holds this value. -/
theorem pair_extra (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : L.modes) (e : Fin 4) (a : Fin 3) (l : ℕ)
    (hl : l < L.degCoef + 1) :
    ∑ d, L.extraAt n e a l d * L.trueData x d = L.extraValue n x e a l := by
  simp only [CellLayout.extraAt, dite_eq_left hl]
  rw [pairUnit]
  rfl

/-- The row `L.turnSideRow n e a f` of a cell layout `L` is zero at every side pressure datum, that
is at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`. It
is a combination of side velocity rows, which are zero there. -/
theorem turnSideRow_pres (L : CellLayout) (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.turnSideRow n e a f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  unfold CellLayout.turnSideRow
  split_ifs <;> simp [sideVelocityRow_pres]

/-- The parametrization `P.param` of the parameter data `P`, which keeps the free part of a vector
and fills the solved entries from the relations, is additive:
`P.param (u + v) = P.param u + P.param v`. -/
theorem param_add {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) (u v : D → ℂ) : P.param (u + v) = P.param u + P.param v := by
  simp only [ParamData.param, freePart_add, Matrix.mulVec_add, Pi.add_apply, Pi.single_add,
    Finset.sum_add_distrib]
  abel

/-- If the test functions `S.test d`, `d < q`, of a face segment are orthonormal on `[S.lo, S.hi]`,
then for complex coefficients `cf` and every `dd : Fin q` the integral over `[S.lo, S.hi]` of
`(∑ d : Fin q, cf d * S.test d u) * S.test dd u` is `cf dd`. The integral of the finite sum is
taken term by term. -/
theorem coef_of_trace (S : FaceSegment) (q : ℕ)
    (horth : ∀ d d', d < q → d' < q →
      ∫ u in Set.Icc S.lo S.hi, S.test d u * S.test d' u = if d = d' then 1 else 0)
    (cf : Fin q → ℂ) (dd : Fin q) :
    ∫ u in Set.Icc S.lo S.hi, (∑ d : Fin q, cf d * (S.test d u : ℂ)) * (S.test dd u : ℂ) = cf dd := by
  have hc := test_continuous S
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · have h1 : ∀ d : Fin q, ∫ u in Set.Icc S.lo S.hi, cf d * (S.test d u : ℂ) * (S.test dd u : ℂ) =
        cf d * (if d = dd then 1 else 0) := by
      intro d
      simp_rw [mul_assoc, ← Complex.ofReal_mul]
      rw [integral_const_mul, integral_complex_ofReal, horth d dd d.2 dd.2]
      by_cases h : d = dd
      · simp [h]
      · have h' : (d : ℕ) ≠ dd := fun e => h (Fin.ext e)
        simp [h, h']
    simp_rw [h1, mul_ite, mul_one, mul_zero]
    simp
  · intro d _
    exact (by fun_prop : Continuous fun u => cf d * (S.test d u : ℂ) * (S.test dd u : ℂ)).integrableOn_Icc

end

open MeasureTheory Matrix Finset in
/-- The value of a complex quadratic form commutes with finite sums of matrices:
`quadFormValue (∑ i ∈ s, M i) u = ∑ i ∈ s, quadFormValue (M i) u`. By induction on the finite
set `s`, with additivity for two matrices. -/
theorem qfv_sum {D : Type} [Fintype D] {ι : Type} (s : Finset ι) (M : ι → Matrix D D ℂ) (u : D → ℂ) :
    quadFormValue (∑ i ∈ s, M i) u = ∑ i ∈ s, quadFormValue (M i) u := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [quadFormValue]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, qfv_add, ih]

open MeasureTheory Matrix in
/-- The row `L.faceBaseRow n e a b l` of a cell layout `L` is zero at every side pressure datum,
that is at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`.
In each case of its definition it is a combination of corner rows, side velocity rows, side
gradient rows and turned side rows, which are zero there. -/
theorem faceBaseRow_pres (L : CellLayout) (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.faceBaseRow n e a b l (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  unfold CellLayout.faceBaseRow
  split_ifs <;> simp [cornerAt_pres, sideVelocityRow_pres, sideGradientRow_pres, turnSideRow_pres]

open MeasureTheory Matrix in
/-- The row `L.strainFaceRow n e a b l` of a cell layout `L` is zero at every side pressure datum,
that is at each element of the summand `L.modes × Fin L.presCount × Fin L.degSide` of `L.Datum`.
It is a face base row or minus the sum of two face base rows, which are zero there. -/
theorem strainFaceRow_pres (L : CellLayout) (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ)
    (d : L.modes × Fin L.presCount × Fin L.degSide) :
    L.strainFaceRow n e a b l (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) = 0 := by
  unfold CellLayout.strainFaceRow
  split_ifs <;> simp [faceBaseRow_pres]

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellFormula

open MeasureTheory Matrix Set in
/-- The value of the row `R` on the data of the tuple of fields `x` in the layout `L`:
`rowValue L x R = ∑ d, R d * L.trueData x d`. -/
def rowValue (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (R : L.Datum → ℂ) : ℂ := ∑ d, R d * L.trueData x d

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory Matrix Set

/-- The value of a row of the layout `L` on a field tuple `x` respects differences:
`rowValue L x (R₁ - R₂) = rowValue L x R₁ - rowValue L x R₂`. -/
theorem rowValue_sub (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (R₁ R₂ : L.Datum → ℂ) :
    rowValue L x (R₁ - R₂) = rowValue L x R₁ - rowValue L x R₂ := by
  simp only [rowValue, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The value of a row of the layout `L` on a field tuple `x` respects scalar multiples:
`rowValue L x (s • R) = s * rowValue L x R`. -/
theorem rowValue_smul (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (s : ℂ) (R : L.Datum → ℂ) :
    rowValue L x (s • R) = s * rowValue L x R := by
  simp only [rowValue, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The unit row at the datum `d` picks that datum: `rowValue L x (L.unitAt d) = L.trueData x d`. -/
theorem rowValue_unitAt (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (d : L.Datum) :
    rowValue L x (L.unitAt d) = L.trueData x d := by
  unfold rowValue
  rw [Finset.sum_eq_single d]
  · rw [CellLayout.unitAt, Pi.single_eq_same, one_mul]
  · intro d' _ hd
    rw [CellLayout.unitAt, Pi.single_eq_of_ne hd, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ d) h

/-- The value of a row of the layout `L` on a field tuple `x` respects negatives:
`rowValue L x (-R) = -rowValue L x R`. -/
theorem rowValue_neg (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (R : L.Datum → ℂ) :
    rowValue L x (-R) = -rowValue L x R := by
  simp only [rowValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- The value of a row of the layout `L` on a field tuple `x` respects sums:
`rowValue L x (R₁ + R₂) = rowValue L x R₁ + rowValue L x R₂`. -/
theorem rowValue_add (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (R₁ R₂ : L.Datum → ℂ) :
    rowValue L x (R₁ + R₂) = rowValue L x R₁ + rowValue L x R₂ := by
  simp only [rowValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]

end

end Breakdown.CellCert.CellFormula
