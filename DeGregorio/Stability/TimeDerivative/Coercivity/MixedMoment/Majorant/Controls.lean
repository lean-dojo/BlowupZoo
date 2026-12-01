/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Algebra
public import DeGregorio.Certificates.WeightFloor.IntegerControls
public import PDE.Analysis.Approximation.Splines.HermiteFactorLowerBounds

/-!
# Quadratic Bernstein bounds for the normalized canonical factors

The divisor `x(10-x)` has nonnegative cubic Bernstein controls on every paper
panel. Comparing the exact factor controls with multiples of these controls
bounds the normalized factor throughout the closed panel. Both endpoint zeros
are retained exactly. The integer predicates include the full slope-error
radius, including the two slope-dependent controls of the profile itself.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open Profiles Profiles.TimeMargin Profiles.FactorCertificate Profiles.GlobalReplay
  CAS.Splines Set Polynomial _root_.DeGregorio.LinearStability

/-- Integer cubic Bernstein controls of `1920000*x*(10-x)` on paper panel `i`. -/
def quadraticControl (i : ℕ) : Fin 4 → ℤ :=
  let j := (i : ℤ)
  ![3 * j * (8000 - j), 3 * j * (8000 - j) + 8000 - 2 * j,
    3 * j * (8000 - j) + 16000 - 4 * j - 1, 3 * (j + 1) * (7999 - j)]

/-- Lower controls of the profile, with denominator `2400*2^66`. -/
def valueLowerControl (i : ℕ) : Fin 4 → ℤ :=
  ![2400 * valueInteger i,
    2400 * valueInteger i + slopeInteger i - residualBudget,
    2400 * valueInteger (i + 1) - slopeInteger (i + 1) - residualBudget,
    2400 * valueInteger (i + 1)]

/-- Outward-rounded bounds for the normalized profile and canonical denominator,
all with denominator one million. -/
structure Row where
  /-- Upper bound for the normalized negative profile. -/
  profileUpper : ℤ
  /-- Positive lower bound for the normalized negative denominator. -/
  denominatorLower : ℤ
  /-- Upper bound for the normalized negative denominator. -/
  denominatorUpper : ℤ
  deriving Inhabited

/-- Cleared bounds on one factor, with the certified slope radius in both directions. -/
def FactorCheck (q center : ℤ) (i : ℕ) (row : Row) : Prop :=
  ∀ k : Fin 4,
    -row.denominatorUpper * quadraticControl i k * q * (denominator : ℤ) ≤
      800000000 * integerFactorLower q center i k ∧
    800000000 * integerFactorUpper q center i k ≤
      -row.denominatorLower * quadraticControl i k * q * (denominator : ℤ)

instance (q center : ℤ) (i : ℕ) (row : Row) : Decidable (FactorCheck q center i row) := by
  unfold FactorCheck
  infer_instance

/-- One row bounds the value and every factor active on this paper panel. -/
def PanelCheck (i : ℕ) (row : Row) : Prop :=
  0 ≤ row.profileUpper ∧ 0 < row.denominatorLower ∧
    row.denominatorLower ≤ row.denominatorUpper ∧
    (∀ k : Fin 4,
      -row.profileUpper * quadraticControl i k * (denominator : ℤ) ≤
        800000000 * valueLowerControl i k) ∧
    (i < 4800 → FactorCheck 5 0 i row) ∧
    (3200 ≤ i → FactorCheck 3 8000 i row)

instance (i : ℕ) (row : Row) : Decidable (PanelCheck i row) := by
  unfold PanelCheck
  infer_instance

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes

/-- The quadratic controls reproduce the divisor exactly on each physical panel. -/
private theorem quadraticControl_identity (i : ℕ) (z : ℝ) :
    let x := ((i : ℝ) + z) / 800
    (quadraticControl i 0 : ℝ) * (bernsteinPolynomial ℝ 3 0).eval z +
      (quadraticControl i 1 : ℝ) * (bernsteinPolynomial ℝ 3 1).eval z +
      (quadraticControl i 2 : ℝ) * (bernsteinPolynomial ℝ 3 2).eval z +
      (quadraticControl i 3 : ℝ) * (bernsteinPolynomial ℝ 3 3).eval z =
      1920000 * x * (10 - x) := by
  simp only [quadraticControl, bernsteinPolynomial, eval_mul, eval_natCast,
    eval_pow, eval_X, eval_sub, eval_one]
  norm_num
  cas

/-- Comparing each cubic control with the quadratic divisor bounds the cubic
at every point of the panel. -/
private theorem quadratic_bound_of_controls (i : ℕ) {z m : ℝ} {c : Fin 4 → ℝ}
    (hz : z ∈ Icc 0 1)
    (hc : ∀ k, m * (quadraticControl i k : ℝ) / 1920000 ≤ c k) :
    m * (((i : ℝ) + z) / 800) * (10 - ((i : ℝ) + z) / 800) ≤
      c 0 * (bernsteinPolynomial ℝ 3 0).eval z +
      c 1 * (bernsteinPolynomial ℝ 3 1).eval z +
      c 2 * (bernsteinPolynomial ℝ 3 2).eval z +
      c 3 * (bernsteinPolynomial ℝ 3 3).eval z := by
  have h := le_bernstein_cubic_of_le_controls (m := 0) hz
    (c := fun k ↦ c k - m * (quadraticControl i k : ℝ) / 1920000)
    (fun k ↦ sub_nonneg.mpr (hc k))
  have he := quadraticControl_identity i z
  dsimp only at he
  have he' := congrArg (fun t : ℝ ↦ m * t / 1920000) he
  nlinarith only [h, he']

/-- Exact canonical factor controls lie below the certified integer upper controls. -/
private theorem exact_control_le_integer (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) :
    factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k ≤
      (integerFactorUpper q center i.val k : ℝ) / (2400 * q * denominator) := by
  rw [← factorUpper_eq_integer q center hq i k]
  have hpoint (j : Fin 8001) :
      |exactSlopes j - candidateSlopes j| ≤ GlobalReplay.slopeError := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm (candidateSlopes - exactSlopes) j).trans global_slope_error
  exact hermiteFactorControl_le_of_slope_error _ _ _ _ _ _ _ _ _ _ k
    (hpoint _) (hpoint _)

/-- Control inequalities pass to the canonical spline, including interior knots. -/
private theorem quadratic_le_signed_factor (κ center m sign : ℝ) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hc : ∀ k, m * (quadraticControl i.val k : ℝ) / 1920000 ≤
      sign * factorControl κ center exactSlopes i k) :
    m * x * (10 - x) ≤ sign * (f₀ x - κ * (x - center) * deriv f₀ x) := by
  unfold interpolatedProfile
  rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hpanel,
    (referenceInput exactSlopes).deriv_compactOddProfile_eq_panel referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i
      (by simpa only [referenceMesh_endpoints.2] using hx) hpanel]
  change _ ≤ sign * ((hermitePolynomial _ _ _ _ _ _).eval x -
    κ * (x - center) * polynomialJet 1 (hermitePolynomial _ _ _ _ _ _) x)
  rw [hermitePolynomial_factor_eq_bernstein]
  · rw [referenceMesh_panel_width]
    have hz : (x - referenceMesh.panelLeft i) / (1 / 800) ∈ Icc 0 1 := by
      have hp : (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val : ℝ) + 1) / 800 := by
        constructor
        · exact hpanel.1
        · have hr := hpanel.2
          change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hr
          simpa only [Nat.cast_add, Nat.cast_one] using hr
      change 0 ≤ (x - (i.val : ℝ) / 800) / (1 / 800) ∧
        (x - (i.val : ℝ) / 800) / (1 / 800) ≤ 1
      constructor <;> linarith only [hp.1, hp.2]
    have he : ((i.val : ℝ) + (x - referenceMesh.panelLeft i) / (1 / 800)) / 800 = x := by
      change ((i.val : ℝ) + (x - (i.val : ℝ) / 800) / (1 / 800)) / 800 = x
      cas
    have h := quadratic_bound_of_controls i.val hz hc
    rw [he] at h
    simp only [factorControl, referenceInput, EndpointReplay.sourceRoundedValues] at h ⊢
    convert h using 1
    ring
  · exact (sub_pos.mpr (referenceMesh.panelLeft_lt_panelRight i)).ne'

/-- The stored lower value controls include the same slope uncertainty as the factors. -/
private theorem valueLowerControl_le_exact (i : Fin 8000) (k : Fin 4) :
    (valueLowerControl i.val k : ℝ) / (2400 * denominator) ≤
      factorControl 0 0 exactSlopes i k := by
  have hpoint (j : Fin 8001) :
      |exactSlopes j - candidateSlopes j| ≤ GlobalReplay.slopeError := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm (candidateSlopes - exactSlopes) j).trans global_slope_error
  have h := abs_hermiteFactorControl_sub_le 0 (referenceMesh.panelLeft i) (1 / 800)
    (EndpointReplay.sourceRoundedValues i.castSucc)
    (EndpointReplay.sourceRoundedValues i.succ)
    (exactSlopes i.castSucc) (exactSlopes i.succ)
    (candidateSlopes i.castSucc) (candidateSlopes i.succ)
    (GlobalReplay.slopeError) k (hpoint _) (hpoint _)
  have hdecode (a b da db : ℤ) (left : ℝ) (r : Fin 4) :
      hermiteFactorControl 0 left (1 / 800)
        ((a : ℝ) / denominator) ((b : ℝ) / denominator)
        ((da : ℝ) / denominator) ((db : ℝ) / denominator) r -
        hermiteFactorRadius 0 left (1 / 800) r * (GlobalReplay.slopeError) =
      ((![2400 * a, 2400 * a + da - residualBudget,
        2400 * b - db - residualBudget, 2400 * b] r : ℤ) : ℝ) /
        (2400 * denominator) := by
    fin_cases r <;>
      simp [hermiteFactorControl, hermiteFactorConstant, hermiteFactorLeftSlope,
        hermiteFactorRightSlope, hermiteFactorRadius, GlobalReplay.slopeError,
        denominator, residualBudget] <;> ring
  have he :
      factorControl 0 0 candidateSlopes i k -
        factorRadius 0 0 i k * (GlobalReplay.slopeError) =
      (valueLowerControl i.val k : ℝ) / (2400 * denominator) := by
    simp only [factorControl, factorRadius, EndpointReplay.sourceRoundedValues,
      all_values_eq, candidateSlopes, certifiedValues, realVector, rationalVector,
      valueLowerControl,
      Fin.val_castSucc, Fin.val_succ, sub_zero]
    exact hdecode _ _ _ _ _ k
  rw [← he]
  unfold factorControl factorRadius
  simp only [sub_zero]
  linarith only [(abs_le.mp h).1]

/-- Cleared integer bounds imply bounds on the negative factor divided by `x(10-x)`. -/
theorem FactorCheck.bounds (q center : ℤ) (hq : 0 < q) (i : Fin 8000) (r : Row)
    (h : FactorCheck q center i.val r) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (r.denominatorLower : ℝ) / 1000000 ≤
        -(f₀ x - (1 / q) * (x - (center : ℝ) / 800) * deriv f₀ x) /
          (x * (10 - x)) ∧
      -(f₀ x - (1 / q) * (x - (center : ℝ) / 800) * deriv f₀ x) /
          (x * (10 - x)) ≤ (r.denominatorUpper : ℝ) / 1000000 := by
  have hd : (0 : ℝ) < 2400 * q * denominator :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq)) (by norm_num [denominator])
  have hw : 0 < x * (10 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hl (k : Fin 4) :
      (-(r.denominatorUpper : ℝ) / 1000000) *
        (quadraticControl i.val k : ℝ) / 1920000 ≤
      factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k := by
    apply le_trans _ (integerFactorLower_le_exact q center hq i k)
    apply (le_div_iff₀ hd).mpr
    have hn := (Int.cast_le (R := ℝ)).mpr (h k).1
    push_cast at hn
    nlinarith only [hn]
  have hu (k : Fin 4) :
      ((r.denominatorLower : ℝ) / 1000000) *
        (quadraticControl i.val k : ℝ) / 1920000 ≤
      -1 * factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k := by
    have he := exact_control_le_integer q center hq i k
    have hn := (Int.cast_le (R := ℝ)).mpr (h k).2
    push_cast at hn
    have hh :
        (integerFactorUpper q center i.val k : ℝ) / (2400 * q * denominator) ≤
        -(r.denominatorLower : ℝ) / 1000000 *
          (quadraticControl i.val k : ℝ) / 1920000 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hn]
    linarith only [he, hh]
  have hlo := quadratic_le_signed_factor (1 / q) ((center : ℝ) / 800)
    ((r.denominatorLower : ℝ) / 1000000) (-1) i hx hpanel hu
  have hhi := quadratic_le_signed_factor (1 / q) ((center : ℝ) / 800)
    (-(r.denominatorUpper : ℝ) / 1000000) 1 i hx hpanel
    (fun k ↦ by simpa only [one_mul] using hl k)
  constructor
  · apply (le_div_iff₀ hw).mpr
    linarith only [hlo]
  · apply (div_le_iff₀ hw).mpr
    linarith only [hhi]

/-- The integer value part of a row controls the normalized profile. -/
theorem PanelCheck.profile_bound (i : Fin 8000) (r : Row)
    (h : PanelCheck i.val r) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    normalizedProfile x ≤ (r.profileUpper : ℝ) / 1000000 := by
  have hd : (0 : ℝ) < 2400 * denominator := by norm_num [denominator]
  have hc (k : Fin 4) :
      (-(r.profileUpper : ℝ) / 1000000) *
        (quadraticControl i.val k : ℝ) / 1920000 ≤
      factorControl 0 0 exactSlopes i k := by
    apply le_trans _ (valueLowerControl_le_exact i k)
    apply (le_div_iff₀ hd).mpr
    have hn := (Int.cast_le (R := ℝ)).mpr (h.2.2.2.1 k)
    push_cast at hn
    nlinarith only [hn]
  have hh := quadratic_le_signed_factor 0 0 (-(r.profileUpper : ℝ) / 1000000)
    1 i hx hpanel (fun k ↦ by simpa only [one_mul] using hc k)
  simp only [zero_mul, sub_zero, one_mul] at hh
  apply (div_le_iff₀ (mul_pos hx.1 (sub_pos.mpr hx.2))).mpr
  linarith only [hh]

/-- The same row encloses the cutoff-weighted denominator. On the transition,
the two factor enclosures combine by positivity and the partition of unity. -/
theorem PanelCheck.denominator_bounds (i : Fin 8000) (r : Row)
    (h : PanelCheck i.val r) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (r.denominatorLower : ℝ) / 1000000 ≤ normalizedDenominator x ∧
      normalizedDenominator x ≤ (r.denominatorUpper : ℝ) / 1000000 := by
  by_cases hleft : i.val < 3200
  · have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
      have hp := hpanel.2
      change x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hp
      simpa only [Nat.cast_add, Nat.cast_one] using hp
    have hi : (i.val : ℝ) ≤ 3199 := by exact_mod_cast (by omega : i.val ≤ 3199)
    have hx4 : x ≤ 4 := by linarith only [hr, hi]
    have hf := (h.2.2.2.2.1 (by omega)).bounds 5 0 (by norm_num) i r hx hpanel
    simpa only [normalizedDenominator, profileCombination, originCutoff_eq_one hx4,
      rightCutoff_eq_zero hx4, one_mul, zero_mul, add_zero, originProfileFactor,
      Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero] using hf
  by_cases hright : 4800 ≤ i.val
  · have hl : (i.val : ℝ) / 800 ≤ x := hpanel.1
    have hi : (4800 : ℝ) ≤ i.val := by exact_mod_cast hright
    have hx6 : 6 ≤ x := by linarith only [hl, hi]
    have hf := (h.2.2.2.2.2 (by omega)).bounds 3 8000 (by norm_num) i r hx hpanel
    norm_num only [normalizedDenominator, profileCombination, originCutoff_eq_zero hx6,
      rightCutoff_eq_one hx6, zero_mul, one_mul, zero_add, rightProfileFactor,
      Int.cast_ofNat] at hf ⊢
    exact hf
  have h₀ := (h.2.2.2.2.1 (by omega)).bounds 5 0 (by norm_num) i r hx hpanel
  have hL := (h.2.2.2.2.2 (by omega)).bounds 3 8000 (by norm_num) i r hx hpanel
  norm_num only [Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero] at h₀ hL
  have hχ := originCutoff_nonneg x
  have hχ' : 0 ≤ 1 - originCutoff x := sub_nonneg.mpr (originCutoff_le_one x)
  have he : normalizedDenominator x =
      originCutoff x * (-(f₀ x - (1 / 5) * x * deriv f₀ x) / (x * (10 - x))) +
      (1 - originCutoff x) *
        (-(f₀ x - (1 / 3) * (x - 10) * deriv f₀ x) / (x * (10 - x))) := by
    unfold normalizedDenominator profileCombination originProfileFactor rightProfileFactor
      rightCutoff
    ring
  rw [he]
  have hlo := add_le_add (mul_le_mul_of_nonneg_left h₀.1 hχ)
    (mul_le_mul_of_nonneg_left hL.1 hχ')
  have hhi := add_le_add (mul_le_mul_of_nonneg_left h₀.2 hχ)
    (mul_le_mul_of_nonneg_left hL.2 hχ')
  constructor <;> nlinarith only [hlo, hhi]

end

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
