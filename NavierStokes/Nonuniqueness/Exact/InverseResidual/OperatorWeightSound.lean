/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorWeightPrograms

/-!
# The integer coefficients of the three forms bound the coefficients of the polarized row

## Motivation

`OperatorWeightPrograms.lean` defines, for a mesh, natural numbers `coefV`, `coefG`, `coefCH`,
`coefCL` over denominators `dV`, `dG`, `dC`. The sum over the mesh rows
(`integral_sq_fieldOperator_sub_le_sq_of_opTotal`) needs that they bound the coefficients
`τ + τ² + M²`, `P + P² + M²` and `2M + 2τM + 2PM` of the polarized bound of a row with the
parameter `1`. From what do they?

## The idea

From enclosures of the three weights by the numerators of the record: `tauL / dTau ≤ τ ≤
tauH / dTau`, and the same for `P` and `M`. The lower numerators are natural numbers, so the
weights are nonnegative, and the three coefficients are polynomials in the weights with
nonnegative coefficients: they are monotone. What is left is the identity between a quotient
of the integer numerators and the polynomial in the quotients of the weights, which is algebra.

## Main results

All for every record with positive denominators (scope: all).

* `WeightKernel.cast_coefV`, `cast_coefG`, `cast_coefCH`, `cast_coefCL`: the quotients of the
  integer coefficients as polynomials in the quotients of the weights.
* `WeightKernel.cos_mem`, `cast_pressH`, `cast_pressL`, `press_mem`: the cosine of a node between
  its numerators from its word, and the second weight `τ cos²` between its numerators.
* `coef_bounds` (scope: all real numbers): the monotone bounds of the three coefficients.
* `WeightKernel.coef_mem`: from the enclosures of the three weights at a node, the bounds of
  the three coefficients that `integral_sq_fieldOperator_sub_le_sq_of_opTotal` takes.

## Relations

`WeightKernel` and its numerators (`OperatorWeightPrograms.lean`); the hypotheses `haV0`, `haV`,
`haG0`, `haG`, `haC0`, `haCl`, `haCh` of `integral_sq_fieldOperator_sub_le_sq_of_opTotal`
(`OperatorTotal.lean`) with the coefficients of `polar_program_row_le` for `c = 1`
(`OperatorRowProgram.lean`).

## What stays open

Nothing here. The enclosures of the weights of a mesh are hypotheses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **The monotone bounds of the three coefficients**, for all real numbers: if the weights
`τ`, `P`, `M` lie between nonnegative lower bounds and upper bounds, then `τ + (τ² + M²)` and
`P + (P² + M²)` are nonnegative and at most the same polynomials in the upper bounds, and
`2M + (2τM + 2PM)` is nonnegative and lies between `2 ml (1 + tl + pl)` and
`2 mh (1 + th + ph)`. -/
theorem coef_bounds {τ P M tl th pl ph ml mh : ℝ} (htl : 0 ≤ tl) (hpl : 0 ≤ pl) (hml : 0 ≤ ml)
    (hτ : tl ≤ τ ∧ τ ≤ th) (hP : pl ≤ P ∧ P ≤ ph) (hM : ml ≤ M ∧ M ≤ mh) :
    (0 ≤ τ + 1 * (τ ^ 2 + M ^ 2) ∧ τ + 1 * (τ ^ 2 + M ^ 2) ≤ th + th ^ 2 + mh ^ 2) ∧
      (0 ≤ P + 1 * (P ^ 2 + M ^ 2) ∧ P + 1 * (P ^ 2 + M ^ 2) ≤ ph + ph ^ 2 + mh ^ 2) ∧
      (0 ≤ 2 * M + 1 * (2 * τ * M + 2 * P * M) ∧
        2 * ml * (1 + tl + pl) ≤ 2 * M + 1 * (2 * τ * M + 2 * P * M) ∧
        2 * M + 1 * (2 * τ * M + 2 * P * M) ≤ 2 * mh * (1 + th + ph)) := by
  have h0τ : 0 ≤ τ := htl.trans hτ.1
  have h0P : 0 ≤ P := hpl.trans hP.1
  have h0M : 0 ≤ M := hml.trans hM.1
  have hτ2 : τ ^ 2 ≤ th ^ 2 := pow_le_pow_left₀ h0τ hτ.2 2
  have hP2 : P ^ 2 ≤ ph ^ 2 := pow_le_pow_left₀ h0P hP.2 2
  have hM2 : M ^ 2 ≤ mh ^ 2 := pow_le_pow_left₀ h0M hM.2 2
  have sτ := sq_nonneg τ
  have sP := sq_nonneg P
  have sM := sq_nonneg M
  have e : 2 * M + 1 * (2 * τ * M + 2 * P * M) = 2 * M * (1 + τ + P) := by ring
  have hlo : 2 * ml * (1 + tl + pl) ≤ 2 * M * (1 + τ + P) :=
    mul_le_mul (by linarith [hM.1]) (by linarith [hτ.1, hP.1]) (by linarith) (by linarith)
  have hhi : 2 * M * (1 + τ + P) ≤ 2 * mh * (1 + th + ph) :=
    mul_le_mul (by linarith [hM.2]) (by linarith [hτ.2, hP.2]) (by linarith)
      (by linarith [hM.2])
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [e]
    exact mul_nonneg (by linarith) (by linarith)
  · rw [e]
    exact hlo
  · rw [e]
    exact hhi

namespace WeightKernel

variable (K : WeightKernel)

/-- The quotient of the integer coefficient of the form `V` is `t + t² + m²` in the upper
quotients `t`, `m` of the first and the third weight. -/
theorem cast_coefV (hT : 0 < K.dTau) (hM : 0 < K.dMix) (i : ℕ) :
    (K.coefV i : ℝ) / K.dV =
      (K.tauH i : ℝ) / K.dTau + ((K.tauH i : ℝ) / K.dTau) ^ 2 +
        ((K.mixH i : ℝ) / K.dMix) ^ 2 := by
  have hT' : (K.dTau : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hM' : (K.dMix : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold coefV dV
  simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq]
  push_cast
  generalize (K.tauH i : ℝ) = t
  generalize (K.mixH i : ℝ) = m
  generalize (K.dTau : ℝ) = a at hT' ⊢
  generalize (K.dMix : ℝ) = c at hM' ⊢
  field_simp

/-- The quotient of the integer coefficient of the form `G` is `p + p² + m²` in the upper
quotients `p`, `m` of the second and the third weight. -/
theorem cast_coefG (hP : 0 < K.dPress) (hM : 0 < K.dMix) (i : ℕ) :
    (K.coefG i : ℝ) / K.dG =
      (K.pressH i : ℝ) / K.dPress + ((K.pressH i : ℝ) / K.dPress) ^ 2 +
        ((K.mixH i : ℝ) / K.dMix) ^ 2 := by
  have hP' : (K.dPress : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hM' : (K.dMix : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold coefG dG
  simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq]
  push_cast
  generalize (K.pressH i : ℝ) = p
  generalize (K.mixH i : ℝ) = m
  generalize (K.dPress : ℝ) = b at hP' ⊢
  generalize (K.dMix : ℝ) = c at hM' ⊢
  field_simp

/-- The quotient of the upper integer coefficient of the form `C` is `2 m (1 + t + p)` in the
upper quotients of the three weights. -/
theorem cast_coefCH (hT : 0 < K.dTau) (hP : 0 < K.dPress) (hM : 0 < K.dMix) (i : ℕ) :
    (K.coefCH i : ℝ) / K.dC =
      2 * ((K.mixH i : ℝ) / K.dMix) *
        (1 + (K.tauH i : ℝ) / K.dTau + (K.pressH i : ℝ) / K.dPress) := by
  have hT' : (K.dTau : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hP' : (K.dPress : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hM' : (K.dMix : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold coefCH dC
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  generalize (K.mixH i : ℝ) = m
  generalize (K.tauH i : ℝ) = t
  generalize (K.pressH i : ℝ) = p
  generalize (K.dTau : ℝ) = a at hT' ⊢
  generalize (K.dPress : ℝ) = b at hP' ⊢
  generalize (K.dMix : ℝ) = c at hM' ⊢
  field_simp

/-- The quotient of the lower integer coefficient of the form `C` is `2 m (1 + t + p)` in the
lower quotients of the three weights. -/
theorem cast_coefCL (hT : 0 < K.dTau) (hP : 0 < K.dPress) (hM : 0 < K.dMix) (i : ℕ) :
    (K.coefCL i : ℝ) / K.dC =
      2 * ((K.mixL i : ℝ) / K.dMix) *
        (1 + (K.tauL i : ℝ) / K.dTau + (K.pressL i : ℝ) / K.dPress) := by
  have hT' : (K.dTau : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hP' : (K.dPress : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hM' : (K.dMix : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold coefCL dC
  simp only [Nat.mul_eq, Nat.add_eq]
  push_cast
  generalize (K.mixL i : ℝ) = m
  generalize (K.tauL i : ℝ) = t
  generalize (K.pressL i : ℝ) = p
  generalize (K.dTau : ℝ) = a at hT' ⊢
  generalize (K.dPress : ℝ) = b at hP' ⊢
  generalize (K.dMix : ℝ) = c at hM' ⊢
  field_simp

/-- The upper quotient of the second weight is the upper quotient of the first times the square
of the upper quotient of the cosine. -/
theorem cast_pressH (hT : 0 < K.dTau) (i : ℕ) :
    (K.pressH i : ℝ) / K.dPress = (K.tauH i : ℝ) / K.dTau * ((K.cosH i : ℝ) / 2 ^ 62) ^ 2 := by
  have hT' : (K.dTau : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold pressH dPress
  simp only [Nat.mul_eq, Nat.pow_eq]
  push_cast
  generalize (K.tauH i : ℝ) = t
  generalize (K.cosH i : ℝ) = x
  generalize (K.dTau : ℝ) = a at hT' ⊢
  field_simp
  ring

/-- The lower quotient of the second weight is the lower quotient of the first times the square
of the lower quotient of the cosine. -/
theorem cast_pressL (hT : 0 < K.dTau) (i : ℕ) :
    (K.pressL i : ℝ) / K.dPress = (K.tauL i : ℝ) / K.dTau * ((K.cosL i : ℝ) / 2 ^ 62) ^ 2 := by
  have hT' : (K.dTau : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold pressL dPress
  simp only [Nat.mul_eq, Nat.pow_eq]
  push_cast
  generalize (K.tauL i : ℝ) = t
  generalize (K.cosL i : ℝ) = x
  generalize (K.dTau : ℝ) = a at hT' ⊢
  field_simp
  ring

/-- **The cosine of a node between its numerators**, for every record: a number `x ≥ 0` within
`2^-62` of the word of the node without its offset `2^63`, over `2^62`, lies between
`cosL / 2^62` and `cosH / 2^62`. -/
theorem cos_mem {x : ℝ} (i : ℕ) (hx0 : 0 ≤ x)
    (h : |x - ((K.cw i : ℝ) - 2 ^ 63) / 2 ^ 62| ≤ 1 / 2 ^ 62) :
    (K.cosL i : ℝ) / 2 ^ 62 ≤ x ∧ x ≤ (K.cosH i : ℝ) / 2 ^ 62 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have p62 : (0 : ℝ) < 2 ^ 62 := by positivity
  have eH : K.cosH i = K.cw i + 1 - 2 ^ 63 := rfl
  have eL : K.cosL i = K.cw i - (2 ^ 63 + 1) := rfl
  have hH : (K.cw i : ℝ) + 1 - 2 ^ 63 ≤ (K.cosH i : ℝ) := by
    have h0 : K.cw i + 1 ≤ K.cosH i + 2 ^ 63 := by
      rw [eH]
      exact le_tsub_add
    have h' : ((K.cw i + 1 : ℕ) : ℝ) ≤ ((K.cosH i + 2 ^ 63 : ℕ) : ℝ) := Nat.cast_le.mpr h0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h'
    linarith
  have hx1 : (K.cw i : ℝ) - 2 ^ 63 - 1 ≤ x * 2 ^ 62 := by
    have h1 : ((K.cw i : ℝ) - 2 ^ 63) / 2 ^ 62 - 1 / 2 ^ 62 ≤ x := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 p62.le
    rw [sub_mul, div_mul_cancel₀ _ p62.ne', div_mul_cancel₀ _ p62.ne'] at h2
    linarith
  have hx2 : x * 2 ^ 62 ≤ (K.cw i : ℝ) - 2 ^ 63 + 1 := by
    have h1 : x ≤ ((K.cw i : ℝ) - 2 ^ 63) / 2 ^ 62 + 1 / 2 ^ 62 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 p62.le
    rw [add_mul, div_mul_cancel₀ _ p62.ne', div_mul_cancel₀ _ p62.ne'] at h2
    linarith
  constructor
  · rw [div_le_iff₀ p62]
    by_cases h1 : 2 ^ 63 + 1 ≤ K.cw i
    · rw [eL, Nat.cast_sub h1, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith
    · rw [eL, Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp h1)), Nat.cast_zero]
      positivity
  · rw [le_div_iff₀ p62]
    linarith

/-- **The second weight between its numerators**, for every record: if `τ` lies between the
quotients of the first weight and `x ≥ 0` between the quotients of the cosine, then `τ x²` lies
between the quotients of the second weight. -/
theorem press_mem (hT : 0 < K.dTau) {τ x : ℝ} (i : ℕ)
    (hτ : (K.tauL i : ℝ) / K.dTau ≤ τ ∧ τ ≤ (K.tauH i : ℝ) / K.dTau)
    (hx : (K.cosL i : ℝ) / 2 ^ 62 ≤ x ∧ x ≤ (K.cosH i : ℝ) / 2 ^ 62) :
    (K.pressL i : ℝ) / K.dPress ≤ τ * x ^ 2 ∧ τ * x ^ 2 ≤ (K.pressH i : ℝ) / K.dPress := by
  have h0t : (0 : ℝ) ≤ (K.tauL i : ℝ) / K.dTau :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h0x : (0 : ℝ) ≤ (K.cosL i : ℝ) / 2 ^ 62 := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hτ0 : 0 ≤ τ := h0t.trans hτ.1
  have hx0 : 0 ≤ x := h0x.trans hx.1
  rw [K.cast_pressL hT, K.cast_pressH hT]
  exact ⟨mul_le_mul hτ.1 (pow_le_pow_left₀ h0x hx.1 2) (by positivity) hτ0,
    mul_le_mul hτ.2 (pow_le_pow_left₀ hx0 hx.2 2) (by positivity) (hτ0.trans hτ.2)⟩

/-- **The integer coefficients bound the coefficients of the three forms at a node**, for every
record with positive denominators: from the enclosures of the three weights by the numerators
of the record, the coefficients `τ + (τ² + M²)` and `P + (P² + M²)` are nonnegative and at most
`coefV / dV` and `coefG / dG`, and `2M + (2τM + 2PM)` is nonnegative and lies between
`coefCL / dC` and `coefCH / dC`. -/
theorem coef_mem (hT : 0 < K.dTau) (hPd : 0 < K.dPress) (hMd : 0 < K.dMix) {τ P M : ℝ} (i : ℕ)
    (hτ : (K.tauL i : ℝ) / K.dTau ≤ τ ∧ τ ≤ (K.tauH i : ℝ) / K.dTau)
    (hP : (K.pressL i : ℝ) / K.dPress ≤ P ∧ P ≤ (K.pressH i : ℝ) / K.dPress)
    (hM : (K.mixL i : ℝ) / K.dMix ≤ M ∧ M ≤ (K.mixH i : ℝ) / K.dMix) :
    (0 ≤ τ + 1 * (τ ^ 2 + M ^ 2) ∧ τ + 1 * (τ ^ 2 + M ^ 2) ≤ (K.coefV i : ℝ) / K.dV) ∧
      (0 ≤ P + 1 * (P ^ 2 + M ^ 2) ∧ P + 1 * (P ^ 2 + M ^ 2) ≤ (K.coefG i : ℝ) / K.dG) ∧
      (0 ≤ 2 * M + 1 * (2 * τ * M + 2 * P * M) ∧
        (K.coefCL i : ℝ) / K.dC ≤ 2 * M + 1 * (2 * τ * M + 2 * P * M) ∧
        2 * M + 1 * (2 * τ * M + 2 * P * M) ≤ (K.coefCH i : ℝ) / K.dC) := by
  rw [K.cast_coefV hT hMd, K.cast_coefG hPd hMd, K.cast_coefCL hT hPd hMd,
    K.cast_coefCH hT hPd hMd]
  exact coef_bounds (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hτ hP hM

end WeightKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
