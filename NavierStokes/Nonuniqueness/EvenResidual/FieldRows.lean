/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ProfileLaurent
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.DecayingTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2QuotientParity

/-!
# The tables of an even field at a fixed `β` as series in `θ`

At a fixed `β` every velocity table of a decaying (even) field, its `β` and `θ` derivatives and its
quotients by `sin β` and `sin θ` are combinations `∑_l H_l(β) K_l` of the angular rows of the
profile on the window `2L` (`rowCombination`, `profScalarLaurent` and its companions), since the
even fields have the angular parities of the profile. The coefficients are the first-stage rows
`fieldRow src κ l β = ∑_m a_{m l} κ_m(β)` of the radial, overwritten polar and swirl arrays with
the modes `sin ((2m+2)β)` (`evenMode`), their first and second derivatives (`evenModeDeriv`,
`evenModeDeriv2`) or their quotients by `sin β`, the cosine sums
`sin ((2m+2)β) / sin β = 2 ∑_{i ≤ m} cos ((2i+1)β)` (`evenModeQuot`, `sin_mul_evenModeQuot`),
which hold at every `β`, so that the quotient tables are series at `β = 0` too
(`eval_divSinβ_velocityTrig_zero` and its companions).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination
  laurentCos_rowCombination laurentSin_rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingTrig (radialTable polarTable swirlTable)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent profSwirlLaurent profSwirlDerivLaurent
  profSwirlQuotLaurent laurentCos_profScalarLaurent laurentSin_profPolarLaurent
  laurentSin_profScalarDerivLaurent laurentCos_profPolarDerivLaurent laurentSin_profSwirlLaurent
  laurentCos_profSwirlDerivLaurent laurentCos_profSwirlQuotLaurent sin_mul_profSwirlQuot)
open NavierStokes.SpectralProfile.CompactifiedTrig (Supported swirlDivSinθ)

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-! ### Modes -/

/-- The radial modes `sin ((2m+2) β)` of an even field. -/
def evenMode (m : ℕ) (β : ℝ) : ℝ := Real.sin ((2 * (m : ℝ) + 2) * β)

/-- Their derivatives `(2m+2) cos ((2m+2) β)`. -/
def evenModeDeriv (m : ℕ) (β : ℝ) : ℝ := (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)

/-- Their second derivatives `-(2m+2)² sin ((2m+2) β)`. -/
def evenModeDeriv2 (m : ℕ) (β : ℝ) : ℝ :=
  -(2 * (m : ℝ) + 2) ^ 2 * Real.sin ((2 * (m : ℝ) + 2) * β)

/-- Their quotients by `sin β`, the sums `2 ∑_{i ≤ m} cos ((2i+1) β)`. -/
def evenModeQuot (m : ℕ) (β : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), 2 * Real.cos ((2 * (i : ℝ) + 1) * β)

/-- `sin β · 2 ∑_{i ≤ m} cos ((2i+1) β) = sin ((2m+2) β)`. -/
theorem sin_mul_evenModeQuot (m : ℕ) (β : ℝ) : Real.sin β * evenModeQuot m β = evenMode m β := by
  unfold evenModeQuot evenMode
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, one_mul]
    rw [Real.sin_two_mul]
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    set a := (2 * ((n : ℝ) + 1) + 1) * β
    have key : Real.sin β * (2 * Real.cos a) = Real.sin (a + β) - Real.sin (a - β) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have e1 : (2 * (n : ℝ) + 2) * β = a - β := by simp only [a]; ring
    have e2 : (2 * ((n + 1 : ℕ) : ℝ) + 2) * β = a + β := by simp only [a]; push_cast; ring
    have e3 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * β = a := by simp only [a]; push_cast; ring
    rw [e1, e2, e3, key]
    ring

/-- The quotient mode extends continuously through the zeros of `sin β`, since its chosen
representative is a finite sum of odd-frequency cosines. -/
theorem continuous_evenModeQuot (m : ℕ) : Continuous (evenModeQuot m) := by
  unfold evenModeQuot; fun_prop

/-! ### First-stage rows -/

/-- The first-stage coefficient of the source `src` (radial, overwritten polar, swirl) at the
angular index `l` with the mode transform `κ`. -/
def fieldRow (src : ℕ) (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  match src with
  | 0 => ∑ m : Fin M, B.radial m l * κ m β
  | 1 => ∑ m : Fin (M + 1), B.overwrittenPolar m l * κ m β
  | _ => ∑ m : Fin M, B.swirl m l * κ m β

/-- Multiplying any source row built from the regularized quotient modes by `sin β` recovers its
even sine-mode row, including at the radial poles. -/
theorem sin_mul_fieldRow_evenModeQuot (src : ℕ) (l : Fin L) (β : ℝ) :
    Real.sin β * fieldRow B src evenModeQuot l β = fieldRow B src evenMode l β := by
  rcases src with _ | _ | src <;>
  · simp only [fieldRow, mul_sum]
    exact sum_congr rfl fun m _ ↦ by rw [← sin_mul_evenModeQuot]; ring

/-- Continuous mode transforms give continuous first-stage rows for every source, including the
extra overwritten polar mode. -/
theorem continuous_fieldRow (src : ℕ) {κ : ℕ → ℝ → ℝ} (hκ : ∀ m, Continuous (κ m)) (l : Fin L) :
    Continuous (fieldRow B src κ l) := by
  rcases src with _ | _ | src <;>
  · exact continuous_finsetSum _ fun m _ ↦ continuous_const.mul (hκ m)

/-- The radial velocity is synthesized on center `2*L` from first-stage rows using even sine modes
and the scalar cosine angular family. -/
theorem eval_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 0 evenMode l β)
        (profScalarLaurent L)) θ := by
  rw [show B.velocityTrig 0 = B.radialTrig from rfl]
  simp only [DecayingCoefficients.radialTrig, radialTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, trigMode_zero,
    laurentCos_rowCombination, laurentCos_profScalarLaurent, fieldRow, evenMode, sum_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The polar velocity is synthesized on center `2*L` from first-stage rows using even sine modes
and the polar sine angular family. -/
theorem eval_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 1 evenMode l β)
        (profPolarLaurent L)) θ := by
  rw [show B.velocityTrig 1 = B.polarTrig from rfl]
  simp only [DecayingCoefficients.polarTrig, polarTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, laurentSin_rowCombination,
    laurentSin_profPolarLaurent, fieldRow, evenMode, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The swirl velocity is synthesized on center `2*L` from first-stage rows using even sine modes
and the swirl sine angular family. -/
theorem eval_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenMode l β)
        (profSwirlLaurent L)) θ := by
  rw [show B.velocityTrig 2 = B.swirlTrig from rfl]
  simp only [DecayingCoefficients.swirlTrig, swirlTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, laurentSin_rowCombination,
    laurentSin_profSwirlLaurent, fieldRow, evenMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The radial first β derivative is synthesized on center `2*L` from first-stage rows using first
derivatives of the even modes and the scalar cosine angular family. -/
theorem eval_dβ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dβ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 0 evenModeDeriv l β)
        (profScalarLaurent L)) θ := by
  rw [show B.velocityTrig 0 = B.radialTrig from rfl]
  simp only [DecayingCoefficients.radialTrig, radialTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero,
    laurentCos_rowCombination, laurentCos_profScalarLaurent, fieldRow, evenModeDeriv, sum_mul,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The polar first β derivative is synthesized on center `2*L` from first-stage rows using first
derivatives of the even modes and the polar sine angular family. -/
theorem eval_dβ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 1 evenModeDeriv l β)
        (profPolarLaurent L)) θ := by
  rw [show B.velocityTrig 1 = B.polarTrig from rfl]
  simp only [DecayingCoefficients.polarTrig, polarTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentSin_rowCombination, laurentSin_profPolarLaurent, fieldRow, evenModeDeriv, mul_sum,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The swirl first β derivative is synthesized on center `2*L` from first-stage rows using first
derivatives of the even modes and the swirl sine angular family. -/
theorem eval_dβ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenModeDeriv l β)
        (profSwirlLaurent L)) θ := by
  rw [show B.velocityTrig 2 = B.swirlTrig from rfl]
  simp only [DecayingCoefficients.swirlTrig, swirlTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentSin_rowCombination, laurentSin_profSwirlLaurent, fieldRow, evenModeDeriv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The radial second β derivative is synthesized on center `2*L` from first-stage rows using second
derivatives of the even modes and the scalar cosine angular family. -/
theorem eval_dβ_dβ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dβ.dβ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 0 evenModeDeriv2 l β)
        (profScalarLaurent L)) θ := by
  rw [show B.velocityTrig 0 = B.radialTrig from rfl]
  simp only [DecayingCoefficients.radialTrig, radialTable, dβ_sum, dβ_monomial_one,
    dβ_monomial_zero, eval_sum, eval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    trigMode_one, trigMode_zero, laurentCos_rowCombination, laurentCos_profScalarLaurent, fieldRow,
    evenModeDeriv2, sum_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The polar second β derivative is synthesized on center `2*L` from first-stage rows using second
derivatives of the even modes and the polar sine angular family. -/
theorem eval_dβ_dβ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dβ.dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 1 evenModeDeriv2 l β)
        (profPolarLaurent L)) θ := by
  rw [show B.velocityTrig 1 = B.polarTrig from rfl]
  simp only [DecayingCoefficients.polarTrig, polarTable, dβ_sum, dβ_monomial_one,
    dβ_monomial_zero, eval_sum, eval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    trigMode_one, laurentSin_rowCombination, laurentSin_profPolarLaurent, fieldRow,
    evenModeDeriv2, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The swirl second β derivative is synthesized on center `2*L` from first-stage rows using second
derivatives of the even modes and the swirl sine angular family. -/
theorem eval_dβ_dβ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dβ.dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenModeDeriv2 l β)
        (profSwirlLaurent L)) θ := by
  rw [show B.velocityTrig 2 = B.swirlTrig from rfl]
  simp only [DecayingCoefficients.swirlTrig, swirlTable, dβ_sum, dβ_monomial_one,
    dβ_monomial_zero, eval_sum, eval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    trigMode_one, laurentSin_rowCombination, laurentSin_profSwirlLaurent, fieldRow,
    evenModeDeriv2, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The radial angular derivative is synthesized on center `2*L` from first-stage rows using even
sine modes and the scalar-derivative sine angular family. -/
theorem eval_dθ_velocityTrig_zero (β θ : ℝ) :
    (B.velocityTrig 0).dθ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ fieldRow B 0 evenMode l β)
        (profScalarDerivLaurent L)) θ := by
  rw [show B.velocityTrig 0 = B.radialTrig from rfl]
  simp only [DecayingCoefficients.radialTrig, radialTable, dθ_sum, dθ_monomial_zero, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_one,
    laurentSin_rowCombination, laurentSin_profScalarDerivLaurent, fieldRow, evenMode, sum_mul,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The polar angular derivative is synthesized on center `2*L` from first-stage rows using even
sine modes and the polar-derivative cosine angular family. -/
theorem eval_dθ_velocityTrig_one (β θ : ℝ) :
    (B.velocityTrig 1).dθ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 1 evenMode l β)
        (profPolarDerivLaurent L)) θ := by
  rw [show B.velocityTrig 1 = B.polarTrig from rfl]
  simp only [DecayingCoefficients.polarTrig, polarTable, dθ_sum, dθ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentCos_rowCombination, laurentCos_profPolarDerivLaurent, fieldRow, evenMode, mul_sum,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The swirl angular derivative is synthesized on center `2*L` from first-stage rows using even
sine modes and the swirl-derivative cosine angular family. -/
theorem eval_dθ_velocityTrig_two (β θ : ℝ) :
    (B.velocityTrig 2).dθ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenMode l β)
        (profSwirlDerivLaurent L)) θ := by
  rw [show B.velocityTrig 2 = B.swirlTrig from rfl]
  simp only [DecayingCoefficients.swirlTrig, swirlTable, dθ_sum, dθ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentCos_rowCombination, laurentCos_profSwirlDerivLaurent, fieldRow, evenMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The regularized swirl quotient by `sin θ` is the cosine synthesis of the swirl quotient angular
rows. The identity extends to the angular poles by continuity. -/
theorem eval_swirlDivSinθ (β θ : ℝ) :
    (swirlDivSinθ B.velocityTrig).eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ fieldRow B 2 evenMode l β)
        (profSwirlQuotLaurent L)) θ := by
  have hcont : Continuous fun θ ↦ laurentCos (2 * L) (rowCombination
      (fun l ↦ fieldRow B 2 evenMode l β) (profSwirlQuotLaurent L)) θ :=
    FiniteRank.OddCoefficients.continuous_laurentCos _ _
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((swirlDivSinθ B.velocityTrig).continuous_eval_θ β) hcont fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  rw [swirlDivSinθ, show B.velocityTrig 2 = B.swirlTrig from rfl,
    eval_divSinθ_eq_div _ (fun i k l ↦ B.swirlTrig_coeff_cos_θ i k l) β hθ,
    ← show B.velocityTrig 2 = B.swirlTrig from rfl,
    eval_velocityTrig_two, div_eq_iff hθ, laurentSin_rowCombination,
    laurentCos_rowCombination, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_profSwirlLaurent, laurentCos_profSwirlQuotLaurent, mul_assoc,
    mul_comm _ (Real.sin θ), sin_mul_profSwirlQuot]
  push_cast
  ring_nf

end NavierStokes.Nonuniqueness.EvenResidual
