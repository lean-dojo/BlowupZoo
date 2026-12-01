/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorModes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Multiplier

/-!
# The gradient tables of a decaying field with replaced modes

The entries of `DecayingCoefficients.gradientTrig` are products of `cos β`, `sin β` and `cos θ`
with derivatives and quotients of the velocity tables. With the modes replaced by `A` in `β` and
`Θ` in `θ`, every entry is a separable sum `∑_l (∑_m c_{ml} β_m(A)) τ_l(Θ)` over a coefficient
array of the field (radial, overwritten polar or swirl), or a sum of two such
(`approxEval_gradientTrig_zero_zero` and its companions).

Only two parts in `β` occur. With `Z n` the replaced mode of `cos² β cos (n β)`,
`gradientSqMode A n = (A 0 (n + 2) + 2 A 0 n + A 0 |n - 2|) / 4`, they are
`gradientRadialPart A m = ((2m+3) Z (2m+3) + (2m+1) Z (2m+1)) / 2`, the mode of
`cos² β ((2m+2) cos β cos ((2m+2) β) - sin β sin ((2m+2) β))`, and
`gradientQuotPart A m = 2 ∑_{i ≤ m} Z (2i+1)`, the mode of `cos² β sin ((2m+2) β) / sin β`.
Both read only the cosines of odd multiples of `β`. The parts in `θ` are the angular parts of
`FactorModes`; the quotient by `sin θ` of the entry `(1, 2)` carries `cos θ` through
`mulModes 0 1`, which at the true modes is the factor `cos θ`
(`swirlDivSinPart_mulModes_trigModes`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

/-! ### The parts in `β` -/

/-- The replaced mode of `cos² β cos (n β)` for odd `n`. -/
def gradientSqMode (A : Fin 2 → ℕ → ℝ) (n : ℕ) : ℝ :=
  (A 0 (n + 2) + 2 * A 0 n + A 0 (Nat.dist n 2)) / 4

/-- The replaced mode of `cos² β ((2m+2) cos β cos ((2m+2) β) - sin β sin ((2m+2) β))`. -/
def gradientRadialPart (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 3) * gradientSqMode A (2 * m + 3) +
    (2 * (m : ℝ) + 1) * gradientSqMode A (2 * m + 1)) / 2

/-- The replaced mode of `cos² β sin ((2m+2) β) / sin β`. -/
def gradientQuotPart (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ :=
  2 * ∑ i ∈ range (m + 1), gradientSqMode A (2 * i + 1)

/-- Applying two cosine-mode multiplications at an odd frequency gives the squared-cosine gradient
mode. -/
theorem mulModes_cos_cos_odd (A : Fin 2 → ℕ → ℝ) (i : ℕ) :
    mulModes 0 1 (mulModes 0 1 A) 0 (2 * i + 1) = gradientSqMode A (2 * i + 1) := by
  rw [mulModes_cos_cos, mulModes_cos_cos, mulModes_cos_cos, gradientSqMode]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · norm_num [Nat.dist]
    ring
  · have h1 : Nat.dist 1 (2 * i + 1) = 2 * i := by unfold Nat.dist; omega
    have h2 : Nat.dist 1 (2 * i) = 2 * i - 1 := by unfold Nat.dist; omega
    have h3 : Nat.dist 1 (2 * i + 1 + 1) = 2 * i + 1 := by unfold Nat.dist; omega
    have h4 : Nat.dist (2 * i + 1) 2 = 2 * i - 1 := by unfold Nat.dist; omega
    rw [h1, h2, h3, h4, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 2 by ring]
    ring

/-- The radial gradient β factor equals the differentiated triple-cosine mode minus the
sine/cosine-weighted velocity mode. -/
theorem gradientRadialPart_eq (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    dsinPart (mulModes 0 1 (mulModes 0 1 (mulModes 0 1 A))) m -
        sinPart (mulModes 1 1 (mulModes 0 1 (mulModes 0 1 A))) m = gradientRadialPart A m := by
  have h1 : Nat.dist 1 (2 * m + 2) = 2 * m + 1 := by unfold Nat.dist; omega
  rw [dsinPart, sinPart, mulModes_cos_cos, mulModes_sin_sin, h1,
    show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, mulModes_cos_cos_odd, mulModes_cos_cos_odd,
    gradientRadialPart, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
  ring

/-- The quotient gradient β factor equals the sine-mode expression after two cosine multiplications
and sine division. -/
theorem gradientQuotPart_eq (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    sinPart (divSinModes (mulModes 0 1 (mulModes 0 1 A))) m = gradientQuotPart A m := by
  rw [sinPart, gradientQuotPart]
  induction m with
  | zero =>
    rw [show 2 * 0 + 2 = 0 + 2 by ring, divSinModes_one_add_two, divSinModes_one_zero,
      sum_range_one, show 0 + 1 = 2 * 0 + 1 by ring, mulModes_cos_cos_odd]
    ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by ring, divSinModes_one_add_two, ih,
      sum_range_succ (n := m + 1), show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring,
      mulModes_cos_cos_odd]
    ring

/-! ### The parts in `θ` after a derivative or a product with `cos θ` -/

variable {L : ℕ}

/-- Applying differentiated modes to the radial angular factor gives its θ derivative. -/
theorem radialPart_derivModes (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) :
    radialPart L (derivModes Θ) l = radialDθPart L Θ l := by
  simp only [radialPart, radialDθPart, derivModes_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Applying differentiated modes to the polar angular factor gives its θ derivative. -/
theorem polarPart_derivModes (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) :
    polarPart L (derivModes Θ) l = polarDθPart L Θ l := by
  simp only [polarPart, polarDθPart, derivModes_one]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Applying differentiated modes to the swirl angular factor gives its θ derivative. -/
theorem swirlPart_derivModes (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) :
    swirlPart (derivModes Θ) l = swirlDθPart Θ l := by
  simp only [swirlPart, swirlDθPart, derivModes_one]
  push_cast
  ring

/-- Applying sine-divided modes gives the division-free swirl quotient factor. -/
theorem swirlPart_divSinModes (Θ : Fin 2 → ℕ → ℝ) (l : Fin L) :
    swirlPart (divSinModes Θ) l = swirlDivSinPart Θ l := by
  simp [swirlPart, swirlDivSinPart, divSinModes]

/-- At the true modes the product with `cos θ` is the factor `cos θ`. -/
theorem mulModes_cos_trigModes (θ : ℝ) (n : ℕ) :
    mulModes 0 1 (trigModes θ) 0 n = Real.cos θ * trigModes θ 0 n := by
  rw [mulModes_cos_cos]
  simp only [trigModes, trigMode, Fin.isValue, ↓reduceIte]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [Nat.dist]
  · have h : Nat.dist 1 n = n - 1 := by unfold Nat.dist; omega
    rw [h, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    rw [show ((n : ℝ) + 1) * θ = n * θ + θ by ring, show ((n : ℝ) - 1) * θ = n * θ - θ by ring,
      Real.cos_add, Real.cos_sub]
    ring

/-- For exact modes, cosine multiplication commutes with the swirl sine quotient. -/
theorem swirlDivSinPart_mulModes_trigModes (θ : ℝ) (l : Fin L) :
    swirlDivSinPart (mulModes 0 1 (trigModes θ)) l =
      Real.cos θ * swirlDivSinPart (trigModes θ) l := by
  simp only [swirlDivSinPart, mulModes_cos_trigModes, mul_sum]
  exact sum_congr rfl fun n _ ↦ by ring

/-! ### The nine entries -/

variable {M : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L) (A Θ : Fin 2 → ℕ → ℝ)

private theorem velocityTrig_zero : B.velocityTrig 0 = B.radialTrig := rfl
private theorem velocityTrig_one : B.velocityTrig 1 = B.polarTrig := rfl
private theorem velocityTrig_two : B.velocityTrig 2 = B.swirlTrig := rfl

/-- The radial diagonal gradient table separates into radial gradient β factors and radial angular
factors, divided by spatial scale. -/
theorem approxEval_gradientTrig_zero_zero : (B.gradientTrig 0 0).approxEval A Θ =
    B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientRadialPart A m) *
      radialPart L Θ l := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    approxEval_smul, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, velocityTrig_zero,
    approxEval_radialTrig, approxEval_radialTrig]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sub_mul, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← gradientRadialPart_eq, mul_sub]
  simp only [dsinPart, sinPart, derivModes_one]
  push_cast
  ring

/-- The polar/radial gradient table separates into radial gradient β factors of the overwritten
polar rows and polar angular factors. -/
theorem approxEval_gradientTrig_one_zero : (B.gradientTrig 1 0).approxEval A Θ =
    B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientRadialPart A m) *
      polarPart L Θ l := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_one, approxEval_smul, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, velocityTrig_one,
    approxEval_polarTrig, approxEval_polarTrig]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sub_mul, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← gradientRadialPart_eq, mul_sub]
  simp only [dsinPart, sinPart, derivModes_one]
  push_cast
  ring

/-- The swirl/radial gradient table separates into radial gradient β factors and swirl angular
factors. -/
theorem approxEval_gradientTrig_two_zero : (B.gradientTrig 2 0).approxEval A Θ =
    B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientRadialPart A m) *
      swirlPart Θ l := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, approxEval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, velocityTrig_two,
    approxEval_swirlTrig, approxEval_swirlTrig]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sub_mul, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← gradientRadialPart_eq, mul_sub]
  simp only [dsinPart, sinPart, derivModes_one]
  push_cast
  ring

/-- The radial/polar gradient table is the radial angular-derivative contribution minus the polar
contribution, both using quotient β factors. -/
theorem approxEval_gradientTrig_zero_one : (B.gradientTrig 0 1).approxEval A Θ =
    B.scale⁻¹ * (∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientQuotPart A m) *
        radialDθPart L Θ l -
      ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientQuotPart A m) *
        polarPart L Θ l) := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_one, approxEval_smul, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_dθ, approxEval_divSinβ, approxEval_divSinβ, velocityTrig_zero,
    velocityTrig_one, approxEval_radialTrig, approxEval_polarTrig]
  simp only [gradientQuotPart_eq, radialPart_derivModes]

/-- The radial/swirl gradient table is the negative swirl contribution with quotient β factors,
divided by spatial scale. -/
theorem approxEval_gradientTrig_zero_two : (B.gradientTrig 0 2).approxEval A Θ =
    -(B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) *
      swirlPart Θ l) := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, approxEval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_divSinβ, velocityTrig_two, approxEval_swirlTrig]
  simp only [gradientQuotPart_eq]
  ring

/-- The polar diagonal gradient table adds the polar angular-derivative and radial contributions
with quotient β factors. -/
theorem approxEval_gradientTrig_one_one : (B.gradientTrig 1 1).approxEval A Θ =
    B.scale⁻¹ * (∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientQuotPart A m) *
        polarDθPart L Θ l +
      ∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientQuotPart A m) * radialPart L Θ l) := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_one, approxEval_smul, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_add, approxEval_dθ, approxEval_divSinβ, approxEval_divSinβ, velocityTrig_zero,
    velocityTrig_one, approxEval_radialTrig, approxEval_polarTrig]
  simp only [gradientQuotPart_eq, polarPart_derivModes]

/-- The polar/swirl gradient table uses the negative cosine-weighted swirl quotient with quotient β
factors. -/
theorem approxEval_gradientTrig_one_two : (B.gradientTrig 1 2).approxEval A Θ =
    -(B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) *
      swirlDivSinPart (mulModes 0 1 Θ) l) := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient,
    SpectralProfile.CompactifiedTrig.swirlDivSinβθ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, approxEval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_cosθ_mul, approxEval_divSinθ, approxEval_divSinβ, velocityTrig_two,
    approxEval_swirlTrig]
  simp only [gradientQuotPart_eq, swirlPart_divSinModes]
  ring

/-- The swirl/polar gradient table uses the swirl angular derivative and quotient β factors. -/
theorem approxEval_gradientTrig_two_one : (B.gradientTrig 2 1).approxEval A Θ =
    B.scale⁻¹ * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) *
      swirlDθPart Θ l := by
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    approxEval_smul, Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_dθ, approxEval_divSinβ, velocityTrig_two, approxEval_swirlTrig]
  simp only [gradientQuotPart_eq, swirlPart_derivModes]

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
