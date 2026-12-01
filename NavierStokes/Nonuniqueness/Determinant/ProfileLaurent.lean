/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable

/-!
# The tables of a candidate at a fixed `β` as series in `θ`

At a fixed `β` the velocity tables of a candidate, their derivatives in `β` and `θ` and the
swirl quotient by `sin θ` are combinations `∑_l H_l(β) K_l` of angular rows on the window `2L`
(`rowCombination`): the first-stage coefficients `profRow src κ l β = ∑_m a_{m l} κ_m(β)` of the
radial, overwritten polar and swirl arrays with the modes `sin ((2m+1)β)` (`sinMode`) or their
derivatives (`sinModeDeriv`), and the angular rows of the even Legendre cosine series
(`profScalarLaurent`), their polar sine series (`profPolarLaurent`), the swirl sines
(`profSwirlLaurent`), their `θ` derivatives and the swirl quotient
`sin ((2l+1)θ) / sin θ = 1 + 2 ∑_{k ≤ l} cos (2kθ)` (`profSwirlQuotLaurent`):
`eval_profileVelocity_zero` to `eval_profileVelocity_two`, `eval_dβ_profileVelocity_zero` to
`eval_dβ_profileVelocity_two`, `eval_dθ_profileVelocity_zero` to `eval_dθ_profileVelocity_two`
and `eval_profileSwirlDivSinθ`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig (radialTable polarTable swirlTable swirlDivSinθ)
open FiniteRank (rowCombination laurentCos_rowCombination laurentSin_rowCombination)
open FiniteRank.OddCoefficients (laurentEval)

variable {M L : ℕ} (A : CandidateCoefficients M L)

/-! ### Modes and first-stage rows -/

/-- The radial modes `sin ((2m+1) β)` of a candidate. -/
def sinMode (m : ℕ) (β : ℝ) : ℝ := Real.sin ((2 * (m : ℝ) + 1) * β)

/-- Their derivatives `(2m+1) cos ((2m+1) β)`. -/
def sinModeDeriv (m : ℕ) (β : ℝ) : ℝ := (2 * (m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 1) * β)

/-- The first-stage coefficient of the source `src` (radial, overwritten polar, swirl) at the
angular index `l` with the mode transform `κ`. -/
def profRow (src : ℕ) (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  match src with
  | 0 => ∑ m : Fin M, A.radial m l * κ m β
  | 1 => ∑ m : Fin (M + 1), A.overwrittenPolar m l * κ m β
  | _ => ∑ m : Fin M, A.swirl m l * κ m β

/-! ### Angular rows -/

/-- The even Legendre cosine series `∑_j conv_{l j} cos (2jθ)`. -/
def profScalarLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), cosLaurent (2 * L) (2 * j) (evenAngularConversion L l j : ℝ) i

/-- Its `θ` derivative `-∑_j 2j conv_{l j} sin (2jθ)`. -/
def profScalarDerivLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), sinLaurent (2 * L) (2 * j) (-(2 * (j : ℝ)) * evenAngularConversion L l j) i

/-- The polar sine series `∑_j 2j conv_{l j} sin (2jθ)`. -/
def profPolarLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), sinLaurent (2 * L) (2 * j) (2 * (j : ℝ) * evenAngularConversion L l j) i

/-- Its `θ` derivative `∑_j (2j)² conv_{l j} cos (2jθ)`. -/
def profPolarDerivLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin (L + 1),
    cosLaurent (2 * L) (2 * j) (2 * (j : ℝ) * (2 * (j : ℝ) * evenAngularConversion L l j)) i

/-- The swirl sine `sin ((2l+1)θ)`. -/
def profSwirlLaurent (L : ℕ) (l : Fin L) : ℕ → ℝ := sinLaurent (2 * L) (2 * l + 1) 1

/-- Its `θ` derivative `(2l+1) cos ((2l+1)θ)`. -/
def profSwirlDerivLaurent (L : ℕ) (l : Fin L) : ℕ → ℝ :=
  cosLaurent (2 * L) (2 * l + 1) (2 * (l : ℝ) + 1)

/-- The swirl quotient `sin ((2l+1)θ) / sin θ = 1 + 2 ∑_{1 ≤ k ≤ l} cos (2kθ)`. -/
def profSwirlQuotLaurent (L : ℕ) (l : Fin L) (i : ℕ) : ℝ :=
  ∑ k ∈ range (l + 1), cosLaurent (2 * L) (2 * k) (if k = 0 then 1 else 2) i

/-- The angular rows of the velocity tables. -/
def profVelocityLaurent (L : ℕ) : ℕ → Fin L → ℕ → ℝ
  | 0 => profScalarLaurent L
  | 1 => profPolarLaurent L
  | _ => profSwirlLaurent L

/-- The angular rows of the `θ` derivatives of the velocity tables. -/
def profDerivLaurent (L : ℕ) : ℕ → Fin L → ℕ → ℝ
  | 0 => profScalarDerivLaurent L
  | 1 => profPolarDerivLaurent L
  | _ => profSwirlDerivLaurent L

/-- Multiplying the finite even-cosine quotient series by `sin θ` recovers the odd swirl sine at
every angle, including the poles where division by `sin θ` is unavailable. -/
theorem sin_mul_profSwirlQuot (l : ℕ) (θ : ℝ) :
    Real.sin θ * ∑ k ∈ range (l + 1), (if k = 0 then 1 else 2) * Real.cos ((2 * k : ℕ) * θ) =
      Real.sin ((2 * (l : ℝ) + 1) * θ) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, ite_eq_right (by omega)]
    set a := (2 * ((n : ℝ) + 1)) * θ
    have key : Real.sin θ * (2 * Real.cos a) = Real.sin (a + θ) - Real.sin (a - θ) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have e1 : (2 * (n : ℝ) + 1) * θ = a - θ := by simp only [a]; ring
    have e2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ = a + θ := by simp only [a]; push_cast; ring
    have e3 : ((2 * (n + 1) : ℕ) : ℝ) * θ = a := by simp only [a]; push_cast; ring
    rw [e1, e2, e3, key]
    ring

/-- The centered scalar coefficient row synthesizes the even Legendre cosine expansion, including
its unsplit constant term. -/
theorem laurentCos_profScalarLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (profScalarLaurent L l) θ =
      ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * Real.cos ((2 * j : ℕ) * θ) := by
  rw [show profScalarLaurent L l = fun i ↦ ∑ j : Fin (L + 1),
    cosLaurent (2 * L) (2 * j) (evenAngularConversion L l j : ℝ) i from rfl, laurentCos_sum]
  exact sum_congr rfl fun j _ ↦ laurentCos_cosLaurent (by omega) _ θ

/-- At fixed β, the candidate's radial velocity table is the cosine synthesis of its radial
sine-mode combinations against the even Legendre rows. -/
theorem eval_profileVelocity_zero (β θ : ℝ) :
    (A.velocityTrig 0).eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ profRow A 0 sinMode l β)
        (profScalarLaurent L)) θ := by
  rw [show A.velocityTrig 0 = A.radialTrig from rfl]
  simp only [CandidateCoefficients.radialTrig, radialTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, trigMode_zero,
    laurentCos_rowCombination, laurentCos_profScalarLaurent, profRow, sinMode, sum_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The centered polar coefficient row synthesizes the positive frequency-weighted even sine
expansion. -/
theorem laurentSin_profPolarLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (profPolarLaurent L l) θ = ∑ j : Fin (L + 1),
      2 * (j : ℝ) * (evenAngularConversion L l j : ℝ) * Real.sin ((2 * j : ℕ) * θ) := by
  rw [show profPolarLaurent L l = fun i ↦ ∑ j : Fin (L + 1),
    sinLaurent (2 * L) (2 * j) (2 * (j : ℝ) * evenAngularConversion L l j) i from rfl,
    laurentSin_sum]
  exact sum_congr rfl fun j _ ↦ laurentSin_sinLaurent (by omega) _ θ

/-- The scalar angular derivative row synthesizes the negative frequency-weighted even sine
expansion. -/
theorem laurentSin_profScalarDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (profScalarDerivLaurent L l) θ = ∑ j : Fin (L + 1),
      -(2 * (j : ℝ)) * (evenAngularConversion L l j : ℝ) * Real.sin ((2 * j : ℕ) * θ) := by
  rw [show profScalarDerivLaurent L l = fun i ↦ ∑ j : Fin (L + 1),
    sinLaurent (2 * L) (2 * j) (-(2 * (j : ℝ)) * evenAngularConversion L l j) i from rfl,
    laurentSin_sum]
  exact sum_congr rfl fun j _ ↦ laurentSin_sinLaurent (by omega) _ θ

/-- The polar angular derivative row synthesizes the squared-frequency even cosine expansion. -/
theorem laurentCos_profPolarDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (profPolarDerivLaurent L l) θ = ∑ j : Fin (L + 1),
      2 * (j : ℝ) * (2 * (j : ℝ) * (evenAngularConversion L l j : ℝ)) *
        Real.cos ((2 * j : ℕ) * θ) := by
  rw [show profPolarDerivLaurent L l = fun i ↦ ∑ j : Fin (L + 1), cosLaurent (2 * L) (2 * j)
    (2 * (j : ℝ) * (2 * (j : ℝ) * evenAngularConversion L l j)) i from rfl, laurentCos_sum]
  exact sum_congr rfl fun j _ ↦ laurentCos_cosLaurent (by omega) _ θ

/-- The centered swirl row synthesizes the single sine mode of frequency `2*l+1`. -/
theorem laurentSin_profSwirlLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (profSwirlLaurent L l) θ = Real.sin ((2 * l + 1 : ℕ) * θ) := by
  rw [profSwirlLaurent, laurentSin_sinLaurent (by omega), one_mul]

/-- The centered derivative of the swirl row synthesizes its frequency times the matching cosine
mode. -/
theorem laurentCos_profSwirlDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (profSwirlDerivLaurent L l) θ =
      (2 * (l : ℝ) + 1) * Real.cos ((2 * l + 1 : ℕ) * θ) := by
  rw [profSwirlDerivLaurent, laurentCos_cosLaurent (by omega)]

/-- The regularized swirl quotient row synthesizes its finite even-cosine series, with constant
coefficient one and positive-frequency coefficients two. -/
theorem laurentCos_profSwirlQuotLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (profSwirlQuotLaurent L l) θ =
      ∑ k ∈ range (l + 1), (if k = 0 then 1 else 2) * Real.cos ((2 * k : ℕ) * θ) := by
  rw [show profSwirlQuotLaurent L l = fun i ↦ ∑ k ∈ range (l + 1),
    cosLaurent (2 * L) (2 * k) (if k = 0 then 1 else 2) i from rfl, laurentCos_sum]
  exact sum_congr rfl fun k hk ↦ laurentCos_cosLaurent (by have := mem_range.mp hk; omega) _ θ

/-- At fixed β, the candidate's polar velocity table is the sine synthesis of its overwritten-polar
combinations against the frequency-weighted even Legendre rows. -/
theorem eval_profileVelocity_one (β θ : ℝ) :
    (A.velocityTrig 1).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ profRow A 1 sinMode l β)
        (profPolarLaurent L)) θ := by
  rw [show A.velocityTrig 1 = A.polarTrig from rfl]
  simp only [CandidateCoefficients.polarTrig, polarTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, laurentSin_rowCombination,
    laurentSin_profPolarLaurent, profRow, sinMode, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- At fixed β, the candidate's swirl velocity table is the sine synthesis of its radial sine-mode
combinations against the odd angular swirl modes. -/
theorem eval_profileVelocity_two (β θ : ℝ) :
    (A.velocityTrig 2).eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ profRow A 2 sinMode l β)
        (profSwirlLaurent L)) θ := by
  rw [show A.velocityTrig 2 = A.swirlTrig from rfl]
  simp only [CandidateCoefficients.swirlTrig, swirlTable, eval_sum, eval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, trigMode_one, laurentSin_rowCombination,
    laurentSin_profSwirlLaurent, profRow, sinMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- Differentiating the candidate radial table in β replaces each radial sine mode by its
frequency-weighted cosine, while retaining the scalar angular row. -/
theorem eval_dβ_profileVelocity_zero (β θ : ℝ) :
    (A.velocityTrig 0).dβ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ profRow A 0 sinModeDeriv l β)
        (profScalarLaurent L)) θ := by
  rw [show A.velocityTrig 0 = A.radialTrig from rfl]
  simp only [CandidateCoefficients.radialTrig, radialTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero,
    laurentCos_rowCombination, laurentCos_profScalarLaurent, profRow, sinModeDeriv, sum_mul,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The β derivative of the polar table uses differentiated radial modes against the same
overwritten-polar angular sine rows. -/
theorem eval_dβ_profileVelocity_one (β θ : ℝ) :
    (A.velocityTrig 1).dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ profRow A 1 sinModeDeriv l β)
        (profPolarLaurent L)) θ := by
  rw [show A.velocityTrig 1 = A.polarTrig from rfl]
  simp only [CandidateCoefficients.polarTrig, polarTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentSin_rowCombination, laurentSin_profPolarLaurent, profRow, sinModeDeriv, mul_sum,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The β derivative of the swirl table uses differentiated radial modes against its unchanged odd
angular sine rows. -/
theorem eval_dβ_profileVelocity_two (β θ : ℝ) :
    (A.velocityTrig 2).dβ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ profRow A 2 sinModeDeriv l β)
        (profSwirlLaurent L)) θ := by
  rw [show A.velocityTrig 2 = A.swirlTrig from rfl]
  simp only [CandidateCoefficients.swirlTrig, swirlTable, dβ_sum, dβ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentSin_rowCombination, laurentSin_profSwirlLaurent, profRow, sinModeDeriv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The angular derivative of the radial table keeps its radial sine combinations and synthesizes
the differentiated scalar angular rows as sines. -/
theorem eval_dθ_profileVelocity_zero (β θ : ℝ) :
    (A.velocityTrig 0).dθ.eval β θ =
      laurentSin (2 * L) (rowCombination (fun l ↦ profRow A 0 sinMode l β)
        (profScalarDerivLaurent L)) θ := by
  rw [show A.velocityTrig 0 = A.radialTrig from rfl]
  simp only [CandidateCoefficients.radialTrig, radialTable, dθ_sum, dθ_monomial_zero, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_one,
    laurentSin_rowCombination, laurentSin_profScalarDerivLaurent, profRow, sinMode, sum_mul,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The angular derivative of the polar table keeps its overwritten-polar combinations and
synthesizes the differentiated polar rows as cosines. -/
theorem eval_dθ_profileVelocity_one (β θ : ℝ) :
    (A.velocityTrig 1).dθ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ profRow A 1 sinMode l β)
        (profPolarDerivLaurent L)) θ := by
  rw [show A.velocityTrig 1 = A.polarTrig from rfl]
  simp only [CandidateCoefficients.polarTrig, polarTable, dθ_sum, dθ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentCos_rowCombination, laurentCos_profPolarDerivLaurent, profRow, sinMode, mul_sum,
    sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_comm.trans (sum_congr rfl fun m _ ↦
    sum_congr rfl fun j _ ↦ ?_)
  push_cast
  ring

/-- The angular derivative of the swirl table keeps its radial combinations and replaces each odd
sine by its frequency-weighted cosine. -/
theorem eval_dθ_profileVelocity_two (β θ : ℝ) :
    (A.velocityTrig 2).dθ.eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ profRow A 2 sinMode l β)
        (profSwirlDerivLaurent L)) θ := by
  rw [show A.velocityTrig 2 = A.swirlTrig from rfl]
  simp only [CandidateCoefficients.swirlTrig, swirlTable, dθ_sum, dθ_monomial_one, eval_sum,
    eval_monomial, Algebra.algebraMap_self, RingHom.id_apply, trigMode_zero, trigMode_one,
    laurentCos_rowCombination, laurentCos_profSwirlDerivLaurent, profRow, sinMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The regularized swirl quotient is the cosine synthesis of its finite quotient rows at every
angle, including the poles by continuity. -/
theorem eval_profileSwirlDivSinθ (β θ : ℝ) :
    (swirlDivSinθ A.velocityTrig).eval β θ =
      laurentCos (2 * L) (rowCombination (fun l ↦ profRow A 2 sinMode l β)
        (profSwirlQuotLaurent L)) θ := by
  have hcont : Continuous fun θ ↦ laurentCos (2 * L) (rowCombination
      (fun l ↦ profRow A 2 sinMode l β) (profSwirlQuotLaurent L)) θ :=
    FiniteRank.OddCoefficients.continuous_laurentCos _ _
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    ((swirlDivSinθ A.velocityTrig).continuous_eval_θ β) hcont fun θ (hθ : Real.sin θ ≠ 0) ↦ ?_) θ
  rw [swirlDivSinθ, show A.velocityTrig 2 = A.swirlTrig from rfl,
    eval_divSinθ_eq_div _ (fun i k l ↦ A.swirlTrig_coeff_cos_θ i k l) β hθ,
    ← show A.velocityTrig 2 = A.swirlTrig from rfl,
    eval_profileVelocity_two, div_eq_iff hθ, laurentSin_rowCombination,
    laurentCos_rowCombination, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_profSwirlLaurent, laurentCos_profSwirlQuotLaurent, mul_assoc,
    mul_comm _ (Real.sin θ), sin_mul_profSwirlQuot]
  push_cast
  ring_nf

/-! ### Symmetry and parity of the angular rows -/

/-- The scalar velocity coefficient row is symmetric under reflection about its center `2*L`, as
required by its cosine synthesis. -/
theorem isLaurentSymm_profScalarLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (profScalarLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The scalar velocity row is supported only at even positions, matching the parity of its angular
frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profScalarLaurent (l : Fin L) :
    HasLaurentParity 0 (profScalarLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

/-- The polar velocity coefficient row is antisymmetric under reflection about its center `2*L`, as
required by its sine synthesis. -/
theorem isLaurentAnti_profPolarLaurent (l : Fin L) :
    IsLaurentAnti (2 * L) (profPolarLaurent L l) :=
  isLaurentAnti_sum _ fun _ _ ↦ isLaurentAnti_sinLaurent _ _ _

/-- The polar velocity row is supported only at even positions, matching the parity of its angular
frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profPolarLaurent (l : Fin L) :
    HasLaurentParity 0 (profPolarLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_sinLaurent_of (by omega) _

/-- The swirl velocity coefficient row is antisymmetric under reflection about its center `2*L`, as
required by its sine synthesis. -/
theorem isLaurentAnti_profSwirlLaurent (l : Fin L) :
    IsLaurentAnti (2 * L) (profSwirlLaurent L l) := isLaurentAnti_sinLaurent _ _ _

/-- The swirl velocity row is supported only at odd positions, matching the parity of its angular
frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profSwirlLaurent (l : Fin L) :
    HasLaurentParity 1 (profSwirlLaurent L l) := hasLaurentParity_sinLaurent_of (by omega) _

/-- The scalar angular derivative coefficient row is antisymmetric under reflection about its center
`2*L`, as required by its sine synthesis. -/
theorem isLaurentAnti_profScalarDerivLaurent (l : Fin L) :
    IsLaurentAnti (2 * L) (profScalarDerivLaurent L l) :=
  isLaurentAnti_sum _ fun _ _ ↦ isLaurentAnti_sinLaurent _ _ _

/-- The scalar angular derivative row is supported only at even positions, matching the parity of
its angular frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profScalarDerivLaurent (l : Fin L) :
    HasLaurentParity 0 (profScalarDerivLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_sinLaurent_of (by omega) _

/-- The polar angular derivative coefficient row is symmetric under reflection about its center
`2*L`, as required by its cosine synthesis. -/
theorem isLaurentSymm_profPolarDerivLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (profPolarDerivLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The polar angular derivative row is supported only at even positions, matching the parity of its
angular frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profPolarDerivLaurent (l : Fin L) :
    HasLaurentParity 0 (profPolarDerivLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

/-- The swirl angular derivative coefficient row is symmetric under reflection about its center
`2*L`, as required by its cosine synthesis. -/
theorem isLaurentSymm_profSwirlDerivLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (profSwirlDerivLaurent L l) := isLaurentSymm_cosLaurent _ _ _

/-- The swirl angular derivative row is supported only at odd positions, matching the parity of its
angular frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profSwirlDerivLaurent (l : Fin L) :
    HasLaurentParity 1 (profSwirlDerivLaurent L l) := hasLaurentParity_cosLaurent_of (by omega) _

/-- The regularized swirl quotient coefficient row is symmetric under reflection about its center
`2*L`, as required by its cosine synthesis. -/
theorem isLaurentSymm_profSwirlQuotLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (profSwirlQuotLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The regularized swirl quotient row is supported only at even positions, matching the parity of
its angular frequencies about the even center `2*L`. -/
theorem hasLaurentParity_profSwirlQuotLaurent (l : Fin L) :
    HasLaurentParity 0 (profSwirlQuotLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

end NavierStokes.Nonuniqueness.Determinant
