/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.DecayingTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable

/-!
# The velocity factor tables of a decaying field with replaced modes

The velocity tables of a decaying field and their partial derivatives and angular quotients are
separable: with the modes replaced by arbitrary values `A` in `β` and `B` in `θ`
(`TrigPoly2.approxEval`), each factor table is `∑_l (∑_m c_{ml} α_m(A)) Θ_l(B)` with the
coefficient array `c` of its component (radial, overwritten polar, swirl), a `β` part
`α_m(A)` (`sinPart`: `A 1 (2m+2)`, `dsinPart`: `(2m+2) A 0 (2m+2)`) and an angular part
`Θ_l(B)` (`radialPart`, `radialDθPart`, `polarPart`, `polarDθPart`, `swirlPart`,
`swirlDθPart`, `swirlDivSinPart`). With the stored trigonometric values as `A` and `B` the
right sides are what the packed rows compute: first the sums over `m` for every `l`, then the
sums over `l` at every angular node.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile (evenAngularConversion)

/-! ### The parts in `β` and `θ` -/

/-- The `β` part `A 1 (2m+2)` of the even sines. -/
def sinPart (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ := A 1 (2 * m + 2)

/-- The `β` part `(2m+2) A 0 (2m+2)` of the derivative of the even sines. -/
def dsinPart (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ := (2 * (m : ℝ) + 2) * A 0 (2 * m + 2)

/-- The angular part of the radial component, `∑_j conv l j · B 0 (2j)`. -/
def radialPart (L : ℕ) (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * B 0 (2 * j)

/-- The angular part of `∂_θ` of the radial component, `∑_j conv l j · (-2j) B 1 (2j)`. -/
def radialDθPart (L : ℕ) (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * (-(2 * (j : ℝ)) * B 1 (2 * j))

/-- The angular part of the polar component, `∑_j 2j conv l j · B 1 (2j)`. -/
def polarPart (L : ℕ) (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  ∑ j : Fin (L + 1), 2 * (j : ℝ) * (evenAngularConversion L l j : ℝ) * B 1 (2 * j)

/-- The angular part of `∂_θ` of the polar component, `∑_j (2j)² conv l j · B 0 (2j)`. -/
def polarDθPart (L : ℕ) (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  ∑ j : Fin (L + 1), 2 * (j : ℝ) * (evenAngularConversion L l j : ℝ) * (2 * (j : ℝ) * B 0 (2 * j))

/-- The angular part of the swirl component, `B 1 (2l+1)`. -/
def swirlPart {L : ℕ} (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ := B 1 (2 * l + 1)

/-- The angular part of `∂_θ` of the swirl component, `(2l+1) B 0 (2l+1)`. -/
def swirlDθPart {L : ℕ} (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  (2 * (l : ℝ) + 1) * B 0 (2 * l + 1)

/-- The angular part of the swirl component divided by `sin θ`,
`∑_{n < 2l+1} w(n, 2l+1) B 0 n`. -/
def swirlDivSinPart {L : ℕ} (B : Fin 2 → ℕ → ℝ) (l : Fin L) : ℝ :=
  ∑ n ∈ range (2 * l + 1), (trigQuotientWeight n (2 * l + 1) : ℝ) * B 0 n

/-! ### The factor tables -/

variable {M L : ℕ}

private theorem sum_sum_sum_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (a : κ → ι → ℝ) (α : κ → ℝ) (θ : ι → μ → ℝ) :
    ∑ l, ∑ m, ∑ j, a m l * α m * θ l j = ∑ l, (∑ m, a m l * α m) * ∑ j, θ l j := by
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul_sum]

/-! ### Polar tables of arbitrary arrays -/

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L) (A Θ : Fin 2 → ℕ → ℝ)

/-- The approximate radial table separates into β sine combinations and radial angular factors. -/
theorem approxEval_radialTrig : B.radialTrig.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.radial m l * sinPart A m) * radialPart L Θ l := by
  simp only [radialTrig, DecayingTrig.radialTable, approxEval_sum, approxEval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, radialPart, sinPart]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- The approximate radial β derivative replaces the sine combinations by their differentiated β
modes. -/
theorem approxEval_dβ_radialTrig : B.radialTrig.dβ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.radial m l * dsinPart A m) * radialPart L Θ l := by
  simp only [approxEval_dβ, radialTrig, DecayingTrig.radialTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, radialPart, dsinPart,
    derivModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The approximate radial θ derivative replaces the radial angular factors by their θ
derivatives. -/
theorem approxEval_dθ_radialTrig : B.radialTrig.dθ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.radial m l * sinPart A m) * radialDθPart L Θ l := by
  simp only [approxEval_dθ, radialTrig, DecayingTrig.radialTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, radialDθPart, sinPart,
    derivModes, Fin.isValue, ↓reduceIte]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The approximate polar table separates into sine combinations of overwritten polar rows and polar
angular factors. -/
theorem approxEval_polarTrig : B.polarTrig.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * sinPart A m) *
      polarPart L Θ l := by
  simp only [polarTrig, DecayingTrig.polarTable, approxEval_sum, approxEval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, polarPart, sinPart]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- The approximate polar β derivative uses differentiated sine combinations of the overwritten
polar coefficients. -/
theorem approxEval_dβ_polarTrig : B.polarTrig.dβ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * dsinPart A m) *
      polarPart L Θ l := by
  simp only [approxEval_dβ, polarTrig, DecayingTrig.polarTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, polarPart, dsinPart,
    derivModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The approximate polar θ derivative uses the differentiated polar angular factors. -/
theorem approxEval_dθ_polarTrig : B.polarTrig.dθ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * sinPart A m) *
      polarDθPart L Θ l := by
  simp only [approxEval_dθ, polarTrig, DecayingTrig.polarTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, polarDθPart, sinPart,
    derivModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [← sum_sum_sum_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The approximate swirl table separates into β sine combinations and swirl angular factors. -/
theorem approxEval_swirlTrig : B.swirlTrig.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * sinPart A m) * swirlPart Θ l := by
  simp only [swirlTrig, DecayingTrig.swirlTable, approxEval_sum, approxEval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, swirlPart, sinPart, sum_mul]
  rw [sum_comm]

/-- The approximate swirl β derivative uses differentiated sine combinations. -/
theorem approxEval_dβ_swirlTrig : B.swirlTrig.dβ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * dsinPart A m) * swirlPart Θ l := by
  simp only [approxEval_dβ, swirlTrig, DecayingTrig.swirlTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, swirlPart, dsinPart,
    derivModes, Fin.isValue, one_ne_zero, ↓reduceIte, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The approximate swirl θ derivative uses differentiated swirl angular factors. -/
theorem approxEval_dθ_swirlTrig : B.swirlTrig.dθ.approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * sinPart A m) * swirlDθPart Θ l := by
  simp only [approxEval_dθ, swirlTrig, DecayingTrig.swirlTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, swirlDθPart, sinPart,
    derivModes, Fin.isValue, one_ne_zero, ↓reduceIte, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- The sine-divided approximate swirl table uses the division-free swirl quotient angular
factors. -/
theorem approxEval_divSinθ_swirlTrig : (divSinθ B.swirlTrig).approxEval A Θ =
    ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * sinPart A m) * swirlDivSinPart Θ l := by
  simp only [approxEval_divSinθ, swirlTrig, DecayingTrig.swirlTable, approxEval_sum,
    approxEval_monomial, Algebra.algebraMap_self, RingHom.id_apply, swirlDivSinPart, sinPart,
    divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte, sum_mul]
  rw [sum_comm]

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
