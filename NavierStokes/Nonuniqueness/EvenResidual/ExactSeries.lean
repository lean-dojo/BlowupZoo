/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ExactStage
public import NavierStokes.Nonuniqueness.EvenResidual.ExactFamilies
public import NavierStokes.Nonuniqueness.EvenResidual.SeriesBounds
public import NavierStokes.Nonuniqueness.EvenResidual.NodeConstBounds
public import NavierStokes.Nonuniqueness.EvenResidual.ResidualLaurent
public import NavierStokes.Nonuniqueness.EvenResidual.TableRows

/-!
# The exact field series of the even kernel are the analytic rows

On the real first stage `evStage a` of the paper even field `a` and the real node constants
`evNodeConstReal` at `β`, the exact field series `evSeriesEx` of the even kernel is, at the
coefficient `u`, the Laurent slot `2u + evSeriesPar p` of an analytic row on the window `300`
(`evSeriesEx_eq_evSeriesRow`): the field-only parts of the residual less the components of the
subtracted table (series `0`, `3`, `8`, the angular Laplacian of the swirl apart in `9`), the
velocity tables (`1`, `4`, `10`), their weighted `β` derivatives (`2`, `5`, `11`) and `θ`
derivatives (`6`, `7`, `12`), the swirl quotient (`13`) and the reduced pressure gradients
(`14`, `15`). The subtracted table is the negated intermediate table (`tabRow`), and the factors
`-2μ_l` of the polar first stage meet the polar families over `-2μ_l`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis Finset NavierStokes.Nonuniqueness.Determinant NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)

/-- The swirl field-only part without its angular Laplacian. -/
def evFieldSwirlOnly {M L : ℕ} (B : DecayingCoefficients M L) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ coefU B.scale β * fieldRow B 2 evenMode l β +
    coefD1 B.scale β * fieldRow B 2 evenModeDeriv l β +
    coefD2 B.scale β * fieldRow B 2 evenModeDeriv2 l β) (profSwirlLaurent L)

/-- The angular Laplacian part of the swirl field-only part. -/
def evFieldSwirlLap {M L : ℕ} (B : DecayingCoefficients M L) (β : ℝ) : ℕ → ℝ :=
  coefNq B.scale β • rowCombination (fieldRow B 2 evenModeQuot · β) (evenSwirlLapLaurent L)

/-- The swirl field-only row splits into its drift/radial-derivative part and its quotient-row
angular-Laplacian part, matching the two separate kernel series. -/
theorem evFieldF_two_eq_add {M L : ℕ} (B : DecayingCoefficients M L) (β : ℝ) :
    evFieldF B 2 β = evFieldSwirlOnly B β + evFieldSwirlLap B β := rfl

/-- The analytic rows on the window `300` of the even field series `p` of the field `a` at `β`. -/
def evSeriesRow (a : ℕ) (β : ℝ) (p : ℕ) : ℕ → ℝ :=
  match p with
  | 0 => evFieldF (paperEvenFieldN a) 0 β - tabRow (interCoeffsN a) 0 β
  | 1 => evFieldU (paperEvenFieldN a) 0 β
  | 2 => evFieldW (paperEvenFieldN a) 0 β
  | 3 => evFieldF (paperEvenFieldN a) 1 β - tabRow (interCoeffsN a) 1 β
  | 4 => evFieldU (paperEvenFieldN a) 1 β
  | 5 => evFieldW (paperEvenFieldN a) 1 β
  | 6 => evFieldDθ (paperEvenFieldN a) 0 β
  | 7 => evFieldDθ (paperEvenFieldN a) 1 β
  | 8 => evFieldSwirlOnly (paperEvenFieldN a) β - tabRow (interCoeffsN a) 2 β
  | 9 => evFieldSwirlLap (paperEvenFieldN a) β
  | 10 => evFieldU (paperEvenFieldN a) 2 β
  | 11 => evFieldW (paperEvenFieldN a) 2 β
  | 12 => evFieldDθ (paperEvenFieldN a) 2 β
  | 13 => evFieldQ (paperEvenFieldN a) β
  | 14 => evPressRow0 (paperEvenFieldN a) β
  | _ => evPressRow1 (paperEvenFieldN a) β

/-- The parity of the Laurent slots of the even field series `p`: odd for the series `8` to
`12`. -/
def evSeriesPar (p : ℕ) : ℕ := if 8 ≤ p ∧ p ≤ 12 then 1 else 0

/-! ### Transforms of the first-stage rows -/

section Transforms

variable {M L : ℕ} (B : DecayingCoefficients M L) (s : ℕ) (l : Fin L) (β : ℝ)

/-- Transform 0 is the even sine mode transform, so its first-stage row is the velocity row without
additional scaling. -/
theorem fieldRow_evTransform_zero : fieldRow B s (evTransform 0) l β = fieldRow B s evenMode l β :=
  rfl

/-- Transform 1 gives the first derivative of each even radial sine mode, hence the first β
derivative of the source row. -/
theorem fieldRow_evTransform_one :
    fieldRow B s (evTransform 1) l β = fieldRow B s evenModeDeriv l β := rfl

/-- Transform 2 represents the second β derivative divided by `2^12`; the field-series program
restores this factor when forming the operator. -/
theorem fieldRow_evTransform_two :
    fieldRow B s (evTransform 2) l β = fieldRow B s evenModeDeriv2 l β / 2 ^ 12 := by
  rcases s with _ | _ | s <;> simp only [fieldRow, evTransform, sum_div, mul_div_assoc]

/-- Transform 3 is the regularized quotient of the even modes by `sin β`, including the radial
poles. -/
theorem fieldRow_evTransform_three :
    fieldRow B s (evTransform 3) l β = fieldRow B s evenModeQuot l β := rfl

end Transforms

/-! ### The series -/

/-- The real first stage of the field `a` at `β`. -/
abbrev evHs (a : ℕ) (β : ℝ) : ℕ → ℕ → ℝ := fun v l ↦ evStage a v l β

/-- The real node constants at `β`. -/
abbrev evκs (β : ℝ) : ℕ → ℝ := fun n ↦ evNodeConstReal n β

section Series

variable {a : ℕ} (ha : a < 19) (β : ℝ) (u : ℕ)
include ha


/-- For `a < 19`, exact field series 0 is the radial field-only residual minus its intermediate
table at Laurent slot `2*u`. The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_zero :
    evSeriesEx (evHs a β) (evκs β) 0 u = evSeriesRow a β 0 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 0 =
      [([(evκs β 4, 0), (evκs β 5, 1), (2 ^ 12 * evκs β 6, 2), (-2 * evκs β 13, 3),
        (evκs β 13, 7)], 0), ([(-evκs β 13, 3)], 9), ([(-1, 14)], 7)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 0 = 0 from rfl, show evFamPar 9 = 0 from rfl, show evFamPar 7 = 0 from rfl,
    ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldF_zero, tabRow, rowCombination, Pi.sub_apply]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  have e7 : evStage a 7 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenModeQuot l β :=
    evStage_polar ha l.isLt β (tr := 3) (by norm_num)
  have e14 : evStage a 14 l β = -∑ m : Fin 301, interCoeffsN a 0 m l *
      Real.cos (2 * m * β) := evStage_table ha l.isLt β (k := 0) (by norm_num)
  simp only [evHs, evκs]
  rw [evStage_radial ha l.isLt β (tr := 0) (by norm_num),
    evStage_radial ha l.isLt β (tr := 1) (by norm_num),
    evStage_radial ha l.isLt β (tr := 2) (by norm_num),
    evStage_radial ha l.isLt β (tr := 3) (by norm_num), e7, e14,
    evFamExactAt_eq l.isLt _ (f := 0) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 9) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 7) (by norm_num), fieldRow_evTransform_zero,
    fieldRow_evTransform_one, fieldRow_evTransform_two, fieldRow_evTransform_three]
  simp only [evFamRow, pressLaurent, tabTheta, evNodeConstReal, resNodeConst,
    Nat.reduceEqDiff, ↓reduceIte, coefNq,
    paperEvenFieldN_scale, evMuR, evenAngularEigenvalue, Fin.eta]
  ring

omit ha in
/-- At the coefficient level, the scalar derivative row is the negative polar row, so the exact
series can use the normalized polar family for this derivative. -/
theorem profScalarDerivLaurent_eq_neg (L : ℕ) (l : Fin L) (i : ℕ) :
    profScalarDerivLaurent L l i = -profPolarLaurent L l i := by
  unfold profScalarDerivLaurent profPolarLaurent
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold sinLaurent
  split_ifs <;> ring

omit ha in
/-- Every even angular eigenvalue is nonzero, including `l = 0`, so the polar normalization by
`2*μ_l` is legitimate. -/
theorem evMuR_ne (l : ℕ) : evMuR l ≠ 0 := by unfold evMuR; positivity

/-- For `a < 19`, exact field series 1 is the radial velocity at Laurent slot `2*u`. The first-stage
and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_one :
    evSeriesEx (evHs a β) (evκs β) 1 u = evSeriesRow a β 1 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 1 = [([(1, 0)], 0)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 0 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldU, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [evHs]
  rw [evStage_radial ha l.isLt β (tr := 0) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 0) (by norm_num), fieldRow_evTransform_zero]
  simp only [evFamRow, Fin.eta]
  ring

/-- For `a < 19`, exact field series 2 is the radial weighted β derivative at Laurent slot `2*u`.
The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_two :
    evSeriesEx (evHs a β) (evκs β) 2 u = evSeriesRow a β 2 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 2 = [([(evκs β 1, 1), (-evκs β 0, 0)], 0)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 0 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldW_zero, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [evHs, evκs]
  rw [evStage_radial ha l.isLt β (tr := 0) (by norm_num),
    evStage_radial ha l.isLt β (tr := 1) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 0) (by norm_num), fieldRow_evTransform_zero,
    fieldRow_evTransform_one]
  simp only [evFamRow, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte, Fin.eta]
  ring

/-- For `a < 19`, exact field series 3 is the polar field-only residual minus its intermediate table
at Laurent slot `2*u`. The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_three :
    evSeriesEx (evHs a β) (evκs β) 3 u = evSeriesRow a β 3 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 3 =
      [([(evκs β 4, 4), (evκs β 5, 5), (2 ^ 12 * evκs β 6, 6)], 1),
        ([(-evκs β 13, 7), (4 * evκs β 13, 3)], 10), ([(-1, 15)], 11)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 1 = 0 from rfl, show evFamPar 10 = 0 from rfl, show evFamPar 11 = 0 from rfl,
    ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldF_one, tabRow, rowCombination, Pi.sub_apply]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  have e4 : evStage a 4 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenMode l β :=
    evStage_polar ha l.isLt β (tr := 0) (by norm_num)
  have e5 : evStage a 5 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenModeDeriv l β :=
    evStage_polar ha l.isLt β (tr := 1) (by norm_num)
  have e6 : evStage a 6 l β = -2 * evenAngularEigenvalue l *
      (fieldRow (paperEvenFieldN a) 1 evenModeDeriv2 l β / 2 ^ 12) := by
    rw [← fieldRow_evTransform_two]; exact evStage_polar ha l.isLt β (tr := 2) (by norm_num)
  have e7 : evStage a 7 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenModeQuot l β :=
    evStage_polar ha l.isLt β (tr := 3) (by norm_num)
  have e15 : evStage a 15 l β = -∑ m : Fin 301, interCoeffsN a 1 m l *
      Real.cos (2 * m * β) := evStage_table ha l.isLt β (k := 1) (by norm_num)
  have hμ := evMuR_ne l
  simp only [evHs, evκs]
  rw [e4, e5, e6, e7, e15, evStage_radial ha l.isLt β (tr := 3) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 1) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 10) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 11) (by norm_num), fieldRow_evTransform_three]
  simp only [evFamRow, tabTheta, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte,
    coefNq, paperEvenFieldN_scale,
    evenAngularEigenvalue, Fin.eta]
  simp only [evMuR] at hμ ⊢
  generalize (∑ m : Fin 301, interCoeffsN a 1 m l * Real.cos (2 * m * β)) = S
  field_simp
  ring

/-- For `a < 19`, exact field series 4 is the polar velocity at Laurent slot `2*u`. The first-stage
and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_four :
    evSeriesEx (evHs a β) (evκs β) 4 u = evSeriesRow a β 4 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 4 = [([(1, 4)], 1)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 1 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldU, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e4 : evStage a 4 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenMode l β :=
    evStage_polar ha l.isLt β (tr := 0) (by norm_num)
  have hμ := evMuR_ne l
  simp only [evHs]
  rw [e4, evFamExactAt_eq l.isLt _ (f := 1) (by norm_num)]
  simp only [evFamRow, evenAngularEigenvalue, Fin.eta]
  simp only [evMuR] at hμ ⊢
  field_simp

/-- For `a < 19`, exact field series 5 is the polar weighted β derivative at Laurent slot `2*u`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_five :
    evSeriesEx (evHs a β) (evκs β) 5 u = evSeriesRow a β 5 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 5 = [([(evκs β 1, 5), (-evκs β 0, 4)], 1)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 1 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldW_one, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e4 : evStage a 4 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenMode l β :=
    evStage_polar ha l.isLt β (tr := 0) (by norm_num)
  have e5 : evStage a 5 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenModeDeriv l β :=
    evStage_polar ha l.isLt β (tr := 1) (by norm_num)
  have hμ := evMuR_ne l
  simp only [evHs, evκs]
  rw [e4, e5, evFamExactAt_eq l.isLt _ (f := 1) (by norm_num)]
  simp only [evFamRow, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte,
    evenAngularEigenvalue, Fin.eta]
  simp only [evMuR] at hμ ⊢
  field_simp
  ring

/-- For `a < 19`, exact field series 6 is the radial angular derivative at Laurent slot `2*u`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_six :
    evSeriesEx (evHs a β) (evκs β) 6 u = evSeriesRow a β 6 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 6 = [([(2, 0)], 10)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 10 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldDθ, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [evHs]
  rw [evStage_radial ha l.isLt β (tr := 0) (by norm_num),
    evFamExactAt_eq l.isLt _ (f := 10) (by norm_num), fieldRow_evTransform_zero,
    profScalarDerivLaurent_eq_neg]
  simp only [evFamRow, Fin.eta]
  ring

/-- For `a < 19`, exact field series 7 is the polar angular derivative at Laurent slot `2*u`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_seven :
    evSeriesEx (evHs a β) (evκs β) 7 u = evSeriesRow a β 7 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 7 = [([(1, 4)], 2)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 2 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldDθ, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e4 : evStage a 4 l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 evenMode l β :=
    evStage_polar ha l.isLt β (tr := 0) (by norm_num)
  have hμ := evMuR_ne l
  simp only [evHs]
  rw [e4, evFamExactAt_eq l.isLt _ (f := 2) (by norm_num)]
  simp only [evFamRow, evenAngularEigenvalue, Fin.eta]
  simp only [evMuR] at hμ ⊢
  field_simp

/-- For `a < 19`, exact field series 8 is the swirl drift/radial-derivative residual minus its
intermediate table at Laurent slot `2*u+1`. The first-stage and angular-family normalizations
cancel exactly. -/
theorem evSeriesEx_row_eight :
    evSeriesEx (evHs a β) (evκs β) 8 u = evSeriesRow a β 8 (2 * u + 1) := by
  have hp : evFieldProgramEx (evκs β) 8 =
      [([(evκs β 4, 8), (evκs β 5, 9), (2 ^ 12 * evκs β 6, 10), (-1, 16)], 3)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 3 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldSwirlOnly, tabRow, rowCombination, Pi.sub_apply]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  have e8 : evStage a 8 l β = fieldRow (paperEvenFieldN a) 2 evenMode l β :=
    evStage_swirl ha l.isLt β (tr := 0) (by norm_num)
  have e9 : evStage a 9 l β = fieldRow (paperEvenFieldN a) 2 evenModeDeriv l β :=
    evStage_swirl ha l.isLt β (tr := 1) (by norm_num)
  have e10 : evStage a 10 l β = fieldRow (paperEvenFieldN a) 2 evenModeDeriv2 l β / 2 ^ 12 := by
    rw [← fieldRow_evTransform_two]; exact evStage_swirl ha l.isLt β (tr := 2) (by norm_num)
  have e16 : evStage a 16 l β = -∑ m : Fin 301, interCoeffsN a 2 m l *
      Real.cos (2 * m * β) := evStage_table ha l.isLt β (k := 2) (by norm_num)
  simp only [evHs, evκs]
  rw [e8, e9, e10, e16, evFamExactAt_eq l.isLt _ (f := 3) (by norm_num)]
  simp only [evFamRow, tabTheta, profSwirlLaurent, evNodeConstReal, resNodeConst,
    Nat.reduceEqDiff, ↓reduceIte, paperEvenFieldN_scale]
  ring

/-- For `a < 19`, exact field series 9 is the swirl angular-Laplacian correction at Laurent slot
`2*u+1`. The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_nine :
    evSeriesEx (evHs a β) (evκs β) 9 u = evSeriesRow a β 9 (2 * u + 1) := by
  have hp : evFieldProgramEx (evκs β) 9 = [([(evκs β 13, 11)], 4)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 4 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldSwirlLap, rowCombination, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have e11 : evStage a 11 l β = fieldRow (paperEvenFieldN a) 2 evenModeQuot l β :=
    evStage_swirl ha l.isLt β (tr := 3) (by norm_num)
  simp only [evHs, evκs]
  rw [e11, evFamExactAt_eq l.isLt _ (f := 4) (by norm_num)]
  simp only [evFamRow, evNodeConstReal, ↓reduceIte, coefNq, paperEvenFieldN_scale, Fin.eta]
  ring

/-- For `a < 19`, exact field series 10 is the swirl velocity at Laurent slot `2*u+1`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_ten :
    evSeriesEx (evHs a β) (evκs β) 10 u = evSeriesRow a β 10 (2 * u + 1) := by
  have hp : evFieldProgramEx (evκs β) 10 = [([(1, 8)], 3)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 3 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldU, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e8 : evStage a 8 l β = fieldRow (paperEvenFieldN a) 2 evenMode l β :=
    evStage_swirl ha l.isLt β (tr := 0) (by norm_num)
  simp only [evHs]
  rw [e8, evFamExactAt_eq l.isLt _ (f := 3) (by norm_num)]
  simp only [evFamRow, Fin.eta]
  ring

/-- For `a < 19`, exact field series 11 is the swirl weighted β derivative at Laurent slot `2*u+1`.
The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_eleven :
    evSeriesEx (evHs a β) (evκs β) 11 u = evSeriesRow a β 11 (2 * u + 1) := by
  have hp : evFieldProgramEx (evκs β) 11 = [([(evκs β 1, 9), (-evκs β 0, 8)], 3)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 3 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldW_two, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e8 : evStage a 8 l β = fieldRow (paperEvenFieldN a) 2 evenMode l β :=
    evStage_swirl ha l.isLt β (tr := 0) (by norm_num)
  have e9 : evStage a 9 l β = fieldRow (paperEvenFieldN a) 2 evenModeDeriv l β :=
    evStage_swirl ha l.isLt β (tr := 1) (by norm_num)
  simp only [evHs, evκs]
  rw [e8, e9, evFamExactAt_eq l.isLt _ (f := 3) (by norm_num)]
  simp only [evFamRow, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte, Fin.eta]
  ring

/-- For `a < 19`, exact field series 12 is the swirl angular derivative at Laurent slot `2*u+1`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_twelve :
    evSeriesEx (evHs a β) (evκs β) 12 u = evSeriesRow a β 12 (2 * u + 1) := by
  have hp : evFieldProgramEx (evκs β) 12 = [([(1, 8)], 5)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 5 = 1 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldDθ, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e8 : evStage a 8 l β = fieldRow (paperEvenFieldN a) 2 evenMode l β :=
    evStage_swirl ha l.isLt β (tr := 0) (by norm_num)
  simp only [evHs]
  rw [e8, evFamExactAt_eq l.isLt _ (f := 5) (by norm_num)]
  simp only [evFamRow, Fin.eta]
  ring

/-- For `a < 19`, exact field series 13 is the regularized swirl quotient at Laurent slot `2*u`. The
first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_thirteen :
    evSeriesEx (evHs a β) (evκs β) 13 u = evSeriesRow a β 13 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 13 = [([(1, 8)], 6)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 6 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evFieldQ, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  have e8 : evStage a 8 l β = fieldRow (paperEvenFieldN a) 2 evenMode l β :=
    evStage_swirl ha l.isLt β (tr := 0) (by norm_num)
  simp only [evHs]
  rw [e8, evFamExactAt_eq l.isLt _ (f := 6) (by norm_num)]
  simp only [evFamRow, Fin.eta]
  ring

/-- For `a < 19`, exact field series 14 is the radial reduced pressure gradient at Laurent slot
`2*u`. The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_fourteen :
    evSeriesEx (evHs a β) (evκs β) 14 u = evSeriesRow a β 14 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 14 = [([(evκs β 10, 12), (-evκs β 11, 13)], 7)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 7 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evPressRow0, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [evHs, evκs]
  rw [evStage_pressDeriv ha l.isLt β, evStage_pressQuot ha l.isLt β,
    evFamExactAt_eq l.isLt _ (f := 7) (by norm_num)]
  simp only [evFamRow, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte,
    paperEvenFieldN_scale, Fin.eta]
  ring

/-- For `a < 19`, exact field series 15 is the polar reduced pressure gradient at Laurent slot
`2*u`. The first-stage and angular-family normalizations cancel exactly. -/
theorem evSeriesEx_row_fifteen :
    evSeriesEx (evHs a β) (evκs β) 15 u = evSeriesRow a β 15 (2 * u) := by
  have hp : evFieldProgramEx (evκs β) 15 = [([(evκs β 12, 13)], 8)] := rfl
  rw [evSeriesEx, hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show evFamPar 8 = 0 from rfl, ← Fin.sum_univ_eq_sum_range]
  simp only [evSeriesRow, evPressRow1, rowCombination]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [evHs, evκs]
  rw [evStage_pressQuot ha l.isLt β, evFamExactAt_eq l.isLt _ (f := 8) (by norm_num)]
  simp only [evFamRow, evNodeConstReal, resNodeConst, Nat.reduceEqDiff, ↓reduceIte,
    paperEvenFieldN_scale, Fin.eta]

/-- **The exact even field series are the analytic rows.** -/
theorem evSeriesEx_eq_evSeriesRow {p : ℕ} (hp : p < 16) :
    evSeriesEx (evHs a β) (evκs β) p u = evSeriesRow a β p (2 * u + evSeriesPar p) := by
  interval_cases p
  · exact evSeriesEx_row_zero ha β u
  · exact evSeriesEx_row_one ha β u
  · exact evSeriesEx_row_two ha β u
  · exact evSeriesEx_row_three ha β u
  · exact evSeriesEx_row_four ha β u
  · exact evSeriesEx_row_five ha β u
  · exact evSeriesEx_row_six ha β u
  · exact evSeriesEx_row_seven ha β u
  · exact evSeriesEx_row_eight ha β u
  · exact evSeriesEx_row_nine ha β u
  · exact evSeriesEx_row_ten ha β u
  · exact evSeriesEx_row_eleven ha β u
  · exact evSeriesEx_row_twelve ha β u
  · exact evSeriesEx_row_thirteen ha β u
  · exact evSeriesEx_row_fourteen ha β u
  · exact evSeriesEx_row_fifteen ha β u

end Series

end NavierStokes.Nonuniqueness.EvenResidual
