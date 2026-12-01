/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientThetaModes
public import NavierStokes.Nonuniqueness.Profile.PolarStencil

/-!
# The symmetric gradient with replaced modes as converted sums

For coefficient arrays `a` (radial) and `c` (swirl) with `1200` radial and `150` angular modes and
the polar overwrite `b` of `a`, the six entries of the symmetric part of the gradient tables of
`velocityTables a b c` at scale `22`, with replaced modes `A` and `B`, are sums over the converted
angular modes: entry `e` times `22` is `∑_j (∑_l H l · conv l j) · T j` with the angular sums
`fluidStageValue` (the coefficient arrays against the two radial modes of `GradientModes`), the
conversion values `fluidConvValue` and the modes `T j` (`fluidSymmetricGradient_eq_zero` and its
companions). The polar coefficients enter through the divergence stencil
`b m l = -D m l / (2 μ_l)` (`fluidDivergenceValue`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CompactifiedTrig Finset

variable (a c : Fin 1200 → Fin 150 → ℚ) (A B : Fin 2 → ℕ → ℝ)

/-- The conversion numerator `conv l j = conversionNumerator 150 l j / 2 ^ 600`. -/
def fluidConv (l j : ℕ) : ℝ := (conversionNumerator 150 l j : ℝ) / 2 ^ 600

/-- The tail `∑_{k ≤ j ≤ 150} 2 j conv l j`. -/
def fluidConvTail (l k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 151, if k ≤ j then 2 * (j : ℝ) * fluidConv l j else 0

/-- The rational value of entry `(l, j)` of conversion table `t`: `0` `Y`, `1` `DY`, `2` `Pol`,
`3` `DPol`, `4` `CPolS`, `5` `SwD`. -/
def fluidConvValue (t l j : ℕ) : ℝ :=
  if t = 0 then fluidConv l j
  else if t = 1 then -(j * fluidConv l j)
  else if t = 2 then -(j * fluidConv l j) / (2 * ((2 * l + 2) * (2 * l + 3)))
  else if t = 3 then -(2 * j ^ 2 * fluidConv l j) / ((2 * l + 2) * (2 * l + 3))
  else if t = 4 then -((if j = 0 then 0 else fluidConvTail l j) + fluidConvTail l (j + 1)) /
    (2 * ((2 * l + 2) * (2 * l + 3)))
  else (((2 * l + 1 : ℝ) * if j = l then 1 else 0) - (if j ≤ l then 1 else 0) -
    (if j < l then 1 else 0)) / 2

/-- The divergence stencil `3 x m + m x (m - 1) - (m + 1) x (m + 1)` of the radial column `l`. -/
def fluidDivergenceValue (m : ℕ) (l : Fin 150) : ℝ :=
  3 * radialExtend (fun k ↦ (a k l : ℝ)) m + m * radialExtend (fun k ↦ (a k l : ℝ)) (m - 1) -
    (m + 1) * radialExtend (fun k ↦ (a k l : ℝ)) (m + 1)

/-- The real polar overwrite is the negative divergence stencil divided by twice its angular
eigenvalue. -/
theorem polarOverwrite_eq_divergenceValue (m : Fin 1201) (l : Fin 150) :
    ((polarOverwrite a m l : ℚ) : ℝ) =
      -fluidDivergenceValue a m l / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3))) := by
  rw [polarOverwrite_eq]
  have hx : ∀ i, ((radialExtend (fun k ↦ a k l) i : ℚ) : ℝ) =
      radialExtend (fun k ↦ (a k l : ℝ)) i := by
    intro i
    unfold radialExtend
    split_ifs <;> simp
  push_cast
  simp only [hx, fluidDivergenceValue]

/-- The angular sums of a node: `0` radial with the radial derivative modes, `1` radial with the
quotient modes, `2` divergence stencil with their difference, `3` divergence stencil with the
quotient modes, `4` swirl with the difference, `5` swirl with the quotient modes. -/
def fluidStageValue (h : ℕ) (l : Fin 150) : ℝ :=
  if h = 0 then ∑ m : Fin 1200, (a m l : ℝ) * gradientRadialMode A m
  else if h = 1 then ∑ m : Fin 1200, (a m l : ℝ) * gradientQuotientMode A m
  else if h = 2 then ∑ m : Fin 1201, fluidDivergenceValue a m l *
    (gradientRadialMode A m - gradientQuotientMode A m)
  else if h = 3 then ∑ m : Fin 1201, fluidDivergenceValue a m l * gradientQuotientMode A m
  else if h = 4 then ∑ m : Fin 1200, (c m l : ℝ) *
    (gradientRadialMode A m - gradientQuotientMode A m)
  else ∑ m : Fin 1200, (c m l : ℝ) * gradientQuotientMode A m

/-- Converting a double sum with one inner series: the coefficient of `T j`. -/
theorem sum_sum_mul_sum_eq {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (x : ι → κ → ℝ) (g : ι → ℝ) (d : κ → τ → ℝ) (T : τ → ℝ) :
    ∑ m, ∑ l, x m l * g m * ∑ j, d l j * T j = ∑ j, (∑ l, (∑ m, x m l * g m) * d l j) * T j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The gradient table `(i, j)` of the arrays at scale `22`. -/
def fluidGradientTable (i j : Fin 3) : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ :=
  gradient (22 : ℚ) (velocityTables a (polarOverwrite a) c) i j

/-- The first diagonal symmetric-gradient entry, multiplied by spatial scale 22, is the stage-0
even-cosine conversion sum. -/
theorem fluidSymmetricGradient_eq_zero :
    22 * (fluidGradientTable a c 0 0).approxEval A B =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 0 l * fluidConvValue 0 l j) *
        B 0 (2 * j) := by
  rw [fluidGradientTable, approxEval_gradient_zero_zero (22 : ℚ) a (polarOverwrite a) c A B
    (by norm_num) (by norm_num)]
  have h22 : (22 : ℝ) * ((22 : ℚ) : ℝ)⁻¹ = 1 := by norm_num
  rw [← mul_assoc, h22, one_mul]
  simp only [fluidStageValue, fluidConvValue, fluidConv, gradientThetaY, ↓reduceIte,
    show 4 * 150 = 600 by norm_num, Finset.mul_sum, Finset.sum_mul]
  generalize (2 : ℝ) ^ 600 = K
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The radial/polar symmetric entry uses stages 1 and 2 in the even-sine conversion sum, after
multiplication by 22. -/
theorem fluidSymmetricGradient_eq_one :
    22 * (((fluidGradientTable a c 0 1).approxEval A B +
        (fluidGradientTable a c 1 0).approxEval A B) / 2) =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 1 l * fluidConvValue 1 l j +
        ∑ l : Fin 150, fluidStageValue a c A 2 l * fluidConvValue 2 l j) * B 1 (2 * j) := by
  rw [fluidGradientTable, fluidGradientTable,
    approxEval_gradient_zero_one (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num),
    approxEval_gradient_one_zero (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num)]
  set Sa := ∑ m : Fin 1200, ∑ l : Fin 150,
    (a m l : ℝ) * gradientQuotientMode A m * gradientThetaY 150 l (derivModes B)
  set Sq := ∑ m : Fin (1200 + 1), ∑ l : Fin 150,
    ((polarOverwrite a m l : ℚ) : ℝ) * gradientQuotientMode A m * gradientThetaPol 150 l B
  set Sr := ∑ m : Fin (1200 + 1), ∑ l : Fin 150,
    ((polarOverwrite a m l : ℚ) : ℝ) * gradientRadialMode A m * gradientThetaPol 150 l B
  have h22 : (22 : ℝ) * (((22 : ℚ) : ℝ)⁻¹ * (Sa - Sq) + ((22 : ℚ) : ℝ)⁻¹ * Sr) / 2 =
      (Sa + (Sr - Sq)) / 2 := by push_cast; field_simp; ring
  rw [mul_div_assoc', h22]
  have hSa : Sa = ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 1 l *
      (fluidConv l j * (-(2 * (j : ℝ))))) * B 1 (2 * j) := by
    calc Sa = ∑ m : Fin 1200, ∑ l : Fin 150, (a m l : ℝ) * gradientQuotientMode A m *
        ∑ j : Fin 151, (fluidConv l j * (-(2 * (j : ℝ)))) * B 1 (2 * j) := by
          simp only [Sa, gradientThetaY_derivModes, fluidConv, show 4 * 150 = 600 by norm_num]
          generalize (2 : ℝ) ^ 600 = K
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  have hSrq : Sr - Sq = ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 2 l *
      (-(fluidConv l j * (2 * (j : ℝ))) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3))))) *
        B 1 (2 * j) := by
    calc Sr - Sq = ∑ m : Fin 1201, ∑ l : Fin 150, fluidDivergenceValue a m l *
        (gradientRadialMode A m - gradientQuotientMode A m) * ∑ j : Fin 151,
          (-(fluidConv l j * (2 * (j : ℝ))) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))) *
            B 1 (2 * j) := by
          simp only [Sr, Sq, ← Finset.sum_sub_distrib, polarOverwrite_eq_divergenceValue,
            gradientThetaPol, fluidConv, show 4 * 150 = 600 by norm_num]
          generalize (2 : ℝ) ^ 600 = K
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  rw [hSa, hSrq, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fluidConvValue, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
  have e₁ : ∑ l : Fin 150, fluidStageValue a c A 1 l * (fluidConv l j * (-(2 * (j : ℝ)))) =
      2 * ∑ l : Fin 150, fluidStageValue a c A 1 l * (-((j : ℝ) * fluidConv l j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have e₂ : ∑ l : Fin 150, fluidStageValue a c A 2 l *
      (-(fluidConv l j * (2 * (j : ℝ))) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))) =
      2 * ∑ l : Fin 150, fluidStageValue a c A 2 l *
        (-((j : ℝ) * fluidConv l j) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e₁, e₂]
  ring

/-- The radial/swirl symmetric entry is the odd-sine series of half the stage-4 values, after
multiplication by 22. -/
theorem fluidSymmetricGradient_eq_two :
    22 * (((fluidGradientTable a c 0 2).approxEval A B +
        (fluidGradientTable a c 2 0).approxEval A B) / 2) =
      ∑ l : Fin 150, (fluidStageValue a c A 4 l / 2) * B 1 (2 * l + 1) := by
  rw [fluidGradientTable, fluidGradientTable,
    approxEval_gradient_zero_two (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num),
    approxEval_gradient_two_zero (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num)]
  set Sq := ∑ m : Fin 1200, ∑ l : Fin 150, (c m l : ℝ) * gradientQuotientMode A m *
    gradientThetaSw l B
  set Sr := ∑ m : Fin 1200, ∑ l : Fin 150, (c m l : ℝ) * gradientRadialMode A m *
    gradientThetaSw l B
  have h22 : (22 : ℝ) * (-(((22 : ℚ) : ℝ)⁻¹ * Sq) + ((22 : ℚ) : ℝ)⁻¹ * Sr) / 2 =
      (Sr - Sq) / 2 := by push_cast; field_simp; ring
  rw [mul_div_assoc', h22]
  simp only [Sr, Sq, ← Finset.sum_sub_distrib, Finset.sum_div, fluidStageValue,
    show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 2 by norm_num,
    show (4 : ℕ) ≠ 3 by norm_num, ↓reduceIte, gradientThetaSw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The polar diagonal entry combines stages 3 and 1 in the even-cosine conversion sum, after
multiplication by 22. -/
theorem fluidSymmetricGradient_eq_three :
    22 * (fluidGradientTable a c 1 1).approxEval A B =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 3 l * fluidConvValue 3 l j +
        ∑ l : Fin 150, fluidStageValue a c A 1 l * fluidConvValue 0 l j) * B 0 (2 * j) := by
  rw [fluidGradientTable,
    approxEval_gradient_one_one (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num)]
  have h22 : ∀ x y : ℝ, (22 : ℝ) * (((22 : ℚ) : ℝ)⁻¹ * (x + y)) = x + y := by
    intro x y; push_cast; field_simp
  rw [h22]
  have hP : ∑ m : Fin (1200 + 1), ∑ l : Fin 150, ((polarOverwrite a m l : ℚ) : ℝ) *
      gradientQuotientMode A m * gradientThetaPol 150 l (derivModes B) =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 3 l *
        (-((2 * (j : ℝ)) ^ 2 * fluidConv l j) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3))))) *
          B 0 (2 * j) := by
    calc _ = ∑ m : Fin 1201, ∑ l : Fin 150, fluidDivergenceValue a m l *
        gradientQuotientMode A m * ∑ j : Fin 151,
          (-((2 * (j : ℝ)) ^ 2 * fluidConv l j) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))) *
            B 0 (2 * j) := by
          simp only [polarOverwrite_eq_divergenceValue, gradientThetaPol_derivModes, fluidConv,
            show 4 * 150 = 600 by norm_num]
          generalize (2 : ℝ) ^ 600 = K
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  have hY : ∑ m : Fin 1200, ∑ l : Fin 150, (a m l : ℝ) * gradientQuotientMode A m *
      gradientThetaY 150 l B = ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 1 l *
        fluidConv l j) * B 0 (2 * j) := by
    calc _ = ∑ m : Fin 1200, ∑ l : Fin 150, (a m l : ℝ) * gradientQuotientMode A m *
        ∑ j : Fin 151, fluidConv l j * B 0 (2 * j) := by
          simp only [gradientThetaY, fluidConv, show 4 * 150 = 600 by norm_num]
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  rw [hP, hY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e₃ : ∑ l : Fin 150, fluidStageValue a c A 3 l *
      (-((2 * (j : ℝ)) ^ 2 * fluidConv l j) / (2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))) =
      ∑ l : Fin 150, fluidStageValue a c A 3 l * fluidConvValue 3 l j :=
    Finset.sum_congr rfl fun l _ ↦ by
      simp only [fluidConvValue, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
        show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
      have hμ : (2 * (l : ℝ) + 2) * (2 * l + 3) ≠ 0 := by positivity
      field_simp
  have e₁ : ∑ l : Fin 150, fluidStageValue a c A 1 l * fluidConv l j =
      ∑ l : Fin 150, fluidStageValue a c A 1 l * fluidConvValue 0 l j := by
    simp only [fluidConvValue, ↓reduceIte]
  rw [e₃, e₁]
  ring

/-- The polar/swirl symmetric entry is the stage-5 odd-cosine conversion sum, after multiplication
by 22. -/
theorem fluidSymmetricGradient_eq_four :
    22 * (((fluidGradientTable a c 1 2).approxEval A B +
        (fluidGradientTable a c 2 1).approxEval A B) / 2) =
      ∑ k : Fin 150, (∑ l : Fin 150, fluidStageValue a c A 5 l * fluidConvValue 5 l k) *
        B 0 (2 * k + 1) := by
  rw [fluidGradientTable, fluidGradientTable,
    approxEval_gradient_one_two (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num),
    approxEval_gradient_two_one (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num)]
  have h22 : ∀ x y : ℝ, (22 : ℝ) * ((-(((22 : ℚ) : ℝ)⁻¹ * x) + ((22 : ℚ) : ℝ)⁻¹ * y) / 2) =
      (y - x) / 2 := by intro x y; push_cast; field_simp; ring
  rw [h22, ← Finset.sum_sub_distrib]
  calc _ = (∑ m : Fin 1200, ∑ l : Fin 150, (c m l : ℝ) * gradientQuotientMode A m *
      ∑ k : Fin 150, ((((2 * (l : ℝ) + 1) * if k = l then 1 else 0) -
        (if (k : ℕ) ≤ l then 1 else 0) - (if (k : ℕ) < l then 1 else 0)) / 2) *
          B 0 (2 * k + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_sub, gradientThetaSw_derivModes_sub, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = _ := by
        rw [sum_sum_mul_sum_eq]
        simp [fluidStageValue, fluidConvValue, Fin.val_inj]

/-- The swirl diagonal entry combines stages 1 and 3 with the trace-related angular conversion rows,
after multiplication by 22. -/
theorem fluidSymmetricGradient_eq_five :
    22 * (fluidGradientTable a c 2 2).approxEval A B =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 1 l * fluidConvValue 0 l j +
        ∑ l : Fin 150, fluidStageValue a c A 3 l * fluidConvValue 4 l j) * B 0 (2 * j) := by
  rw [fluidGradientTable,
    approxEval_gradient_two_two (22 : ℚ) a (polarOverwrite a) c A B (by norm_num) (by norm_num)]
  have h22 : ∀ x y : ℝ, (22 : ℝ) * (((22 : ℚ) : ℝ)⁻¹ * (x + y)) = x + y := by
    intro x y; push_cast; field_simp
  rw [h22]
  have htail : ∀ (l : Fin 150) (k : ℕ),
      gradientConversionTail 150 l k = fluidConvTail l k := by
    intro l k
    rw [gradientConversionTail, fluidConvTail, Fin.sum_univ_eq_sum_range
      (fun j ↦ if k ≤ j then 2 * (j : ℝ) * ((conversionNumerator 150 l j : ℝ) / 2 ^ (4 * 150))
        else 0)]
    simp [fluidConv]
  have hP : ∑ m : Fin (1200 + 1), ∑ l : Fin 150, ((polarOverwrite a m l : ℚ) : ℝ) *
      gradientQuotientMode A m * gradientThetaPol 150 l (divSinModes (mulModes 0 1 B)) =
      ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 3 l * fluidConvValue 4 l j) *
          B 0 (2 * j) := by
    calc _ = ∑ m : Fin 1201, ∑ l : Fin 150, fluidDivergenceValue a m l *
        gradientQuotientMode A m * ∑ k : Fin 151, fluidConvValue 4 l k * B 0 (2 * k) := by
          simp only [polarOverwrite_eq_divergenceValue, gradientThetaPol_divSinModes_mulModes,
            htail]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [fluidConvValue, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
            show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, ↓reduceIte]
          ring
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  have hY : ∑ m : Fin 1200, ∑ l : Fin 150, (a m l : ℝ) * gradientQuotientMode A m *
      gradientThetaY 150 l B = ∑ j : Fin 151, (∑ l : Fin 150, fluidStageValue a c A 1 l *
        fluidConvValue 0 l j) * B 0 (2 * j) := by
    calc _ = ∑ m : Fin 1200, ∑ l : Fin 150, (a m l : ℝ) * gradientQuotientMode A m *
        ∑ j : Fin 151, fluidConvValue 0 l j * B 0 (2 * j) := by
          simp only [gradientThetaY, fluidConvValue, fluidConv, ↓reduceIte,
            show 4 * 150 = 600 by norm_num]
      _ = _ := by rw [sum_sum_mul_sum_eq]; simp [fluidStageValue]
  rw [hY, hP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end NavierStokes.SpectralProfile
