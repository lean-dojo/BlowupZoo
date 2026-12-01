/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialSeries
public import CAS.Numerics.PackedPowerSeries
public import Mathlib.Data.Nat.Dist

/-!
# Integer coefficients of the reduced radial factors

A stored root `α₀ = a / 2 ^ E` turns every term of the polynomial coefficients of
`NavierStokes.Nonuniqueness.Ball.RadialSeries` into a quotient of integers: the Bessel terms of `Ỹ`
and `X̃` are `ySignedNum / yDen` (`radialCoeffY_mul_scaledTerm_eq`), the terms of `l Ã` are
`aSignedNum / aDen` (`radialCoeffATrunc_eq_sum`) and those of `Z̃` are `zSignedNum / zDen`
(`scaledTerm_eq_zSignedNum`). `signedRound P x D` rounds `2 ^ P x / D` towards zero with
natural-number division only, within one unit (`abs_signedRound_sub_le`). The computation
itself carries sign and magnitude separately (`signedRoundNM`, `yNeg`/`yMag`, `aNeg`/`aMag`):
the kernel performs integer arithmetic on numbers of twenty thousand bits about eight times
slower than natural-number arithmetic. The rounded coefficient `radialCoeffInt E P md c p` of
component `c` of the mode `md` at the power `p` is within `md.terms + 2` units of `2 ^ P` times
the real coefficient (`abs_radialCoeffInt_sub_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset Nat
open PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball CAS.Numerics

/-- `n!` by a natural-number recursion. -/
def natFactorial (n : ℕ) : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 1 (fun k acc ↦ Nat.mul (k + 1) acc) n

/-- The integer-program factorial recursion equals the standard natural factorial. -/
theorem natFactorial_eq (n : ℕ) : natFactorial n = n ! := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.mul (n + 1) (natFactorial n) = (n + 1)!
    rw [ih, Nat.factorial_succ]
    rfl

/-- `(2n + 1)‼` by a natural-number recursion. -/
def oddDoubleFactorial (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 1 (fun k acc ↦ Nat.mul (2 * k + 3) acc) n

/-- The odd-factorial recursion equals the standard double factorial `(2n + 1)‼`. -/
theorem oddDoubleFactorial_eq (n : ℕ) : oddDoubleFactorial n = (2 * n + 1)‼ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.mul (2 * n + 3) (oddDoubleFactorial n) = (2 * (n + 1) + 1)‼
    rw [ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    rfl

/-- `2 ^ P x / D` rounded towards zero by natural division. -/
def signedRound (P : ℕ) (x : ℤ) (D : ℕ) : ℤ :=
  if x < 0 then -((Nat.div (Nat.mul x.natAbs (Nat.pow 2 P)) D : ℕ) : ℤ)
  else ((Nat.div (Nat.mul x.natAbs (Nat.pow 2 P)) D : ℕ) : ℤ)

/-- Truncation toward zero approximates `2^P * x/D` within one unit when the natural denominator is
positive. -/
theorem abs_signedRound_sub_le (P : ℕ) (x : ℤ) {D : ℕ} (hD : 0 < D) :
    |(signedRound P x D : ℝ) - 2 ^ P * ((x : ℝ) / D)| ≤ 1 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  set y : ℕ := x.natAbs * 2 ^ P / D with hy
  have hfl : (y : ℝ) ≤ (x.natAbs : ℝ) * 2 ^ P / D ∧ (x.natAbs : ℝ) * 2 ^ P / D < y + 1 := by
    constructor
    · have := Nat.cast_div_le (α := ℝ) (m := x.natAbs * 2 ^ P) (n := D)
      push_cast at this
      exact this
    · rw [div_lt_iff₀ hDR]
      have := Nat.lt_div_mul_add (a := x.natAbs * 2 ^ P) hD
      have h' : ((x.natAbs * 2 ^ P : ℕ) : ℝ) < (y : ℝ) * D + D := by exact_mod_cast this
      push_cast at h'
      linarith
  have hyeq : (Nat.div (Nat.mul x.natAbs (Nat.pow 2 P)) D : ℕ) = y := rfl
  have habs : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  unfold signedRound
  rw [hyeq]
  rcases lt_or_ge x 0 with hx | hx
  · have hxR : (x : ℝ) < 0 := by exact_mod_cast hx
    have he : 2 ^ P * ((x : ℝ) / D) = -((x.natAbs : ℝ) * 2 ^ P / D) := by
      rw [habs, abs_of_neg hxR]; ring
    simp only [hx, ↓reduceIte]
    rw [he, abs_le]
    push_cast
    constructor <;> linarith [hfl.1, hfl.2]
  · have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have he : 2 ^ P * ((x : ℝ) / D) = (x.natAbs : ℝ) * 2 ^ P / D := by
      rw [habs, abs_of_nonneg hxR]; ring
    simp only [not_lt.mpr hx, ↓reduceIte]
    rw [he, abs_le]
    push_cast
    constructor <;> linarith [hfl.1, hfl.2]

/-! ### The terms as integer quotients -/

/-- The signed numerator of `β_Y(α₀) τ_{m,t}(α₀)` for `α₀ = a / 2 ^ E`. -/
def ySignedNum (E l a m t : ℕ) : ℤ :=
  let base : ℤ := (Nat.pow a 2 : ℤ) - ((l * (l - 1) * (l + 2) * Nat.pow 2 (2 * E) : ℕ) : ℤ)
  (if t % 2 = 1 then -base else base) * (Nat.pow a (m + 2 * t) : ℤ)

/-- The denominator of `β_Y(α₀) τ_{m,t}(α₀)`. -/
def yDen (E l m t : ℕ) : ℕ :=
  (2 * l + 1) * natFactorial t * oddDoubleFactorial (m + t) *
    Nat.pow 2 (2 * E + E * (m + 2 * t) + t)

/-- The signed numerator of the `t`-th term of `l Ã` (truncated) for `α₀ = a / 2 ^ E`. -/
def aSignedNum (E l a t : ℕ) : ℤ :=
  let base : ℤ := (Nat.pow a 2 : ℤ) - (((l + 2) * (l - 1) * Nat.pow 2 (2 * E) : ℕ) : ℤ)
  (if t % 2 = 1 then base else -base) * (Nat.pow a (l + 2 * t - 1) : ℤ)

/-- The denominator of the `t`-th term of `Ã`. -/
def aDen (E l t : ℕ) : ℕ :=
  natFactorial t * oddDoubleFactorial (l + t) * Nat.pow 2 (E * (l + 2 * t + 1) + t)

/-- The signed numerator of `τ_{l,t}(α₀)`. -/
def zSignedNum (a l t : ℕ) : ℤ :=
  if t % 2 = 1 then -(Nat.pow a (l + 2 * t) : ℤ) else (Nat.pow a (l + 2 * t) : ℤ)

/-- The denominator of `τ_{l,t}(α₀)`. -/
def zDen (E l t : ℕ) : ℕ :=
  natFactorial t * oddDoubleFactorial (l + t) * Nat.pow 2 (E * (l + 2 * t) + t)

private theorem neg_one_pow_eq (t : ℕ) : ((-1 : ℝ) ^ t) = if t % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd t with h | h
  · have h' : ¬ t % 2 = 1 := by rw [Nat.even_iff] at h; omega
    simp only [h.neg_one_pow, h', ↓reduceIte]
  · simp only [h.neg_one_pow, Nat.odd_iff.mp h, ↓reduceIte]

private theorem cast_sub_l (l : ℕ) (hl : 1 ≤ l) : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
  rw [Nat.cast_sub hl, Nat.cast_one]

/-- The Y coefficient multiplies the Bessel denominator by its quadratic scale. -/
private theorem yDen_eq_mul_zDen (E l m t : ℕ) :
    yDen E l m t = (2 * l + 1) * 2 ^ (2 * E) * zDen E m t := by
  unfold yDen zDen
  simp only [Nat.pow_eq]
  rw [show 2 * E + E * (m + 2 * t) + t = 2 * E + (E * (m + 2 * t) + t) by omega,
    pow_add]
  ring

/-- The A coefficient adds one root-scale factor to the Bessel denominator. -/
private theorem aDen_eq_mul_zDen (E l t : ℕ) :
    aDen E l t = 2 ^ E * zDen E l t := by
  unfold aDen zDen
  simp only [Nat.pow_eq]
  rw [show E * (l + 2 * t + 1) + t = E + (E * (l + 2 * t) + t) by ring, pow_add]
  ring

/-- Every denominator of a spherical-Bessel series term is strictly positive. -/
theorem zDen_pos (E l t : ℕ) : 0 < zDen E l t := by
  unfold zDen
  rw [natFactorial_eq, oddDoubleFactorial_eq]
  simp only [Nat.pow_eq]
  have := Nat.factorial_pos t
  have := Nat.doubleFactorial_pos (2 * (l + t) + 1)
  positivity

/-- Every denominator of a scaled radial-Y series term is strictly positive. -/
theorem yDen_pos (E l m t : ℕ) : 0 < yDen E l m t := by
  rw [yDen_eq_mul_zDen]
  exact Nat.mul_pos (by positivity) (zDen_pos E m t)

/-- Every denominator of a truncated radial coefficient-A term is strictly positive. -/
theorem aDen_pos (E l t : ℕ) : 0 < aDen E l t := by
  rw [aDen_eq_mul_zDen]
  exact Nat.mul_pos (by positivity) (zDen_pos E l t)

/-! ### Signs and magnitudes in natural-number arithmetic -/

/-- `sgn(x) ⌊2 ^ P |x| / D⌋` for `x = ±mag`, without integer arithmetic before the sign. -/
def signedRoundNM (P : ℕ) (neg : Bool) (mag D : ℕ) : ℤ :=
  if neg then -((Nat.div (Nat.mul mag (Nat.pow 2 P)) D : ℕ) : ℤ)
  else ((Nat.div (Nat.mul mag (Nat.pow 2 P)) D : ℕ) : ℤ)

/-- Rounding a signed magnitude equals the natural sign/magnitude program, including zero magnitude
and zero denominator. -/
theorem signedRound_eq_signedRoundNM (P : ℕ) (neg : Bool) (mag D : ℕ) :
    signedRound P (if neg then -(mag : ℤ) else (mag : ℤ)) D = signedRoundNM P neg mag D := by
  unfold signedRound signedRoundNM
  cases neg
  · simp
  · by_cases h : mag = 0
    · subst h
      have h0 : Nat.div 0 D = 0 := Nat.zero_div D
      simp [h0]
    · have hlt : -(mag : ℤ) < 0 := by omega
      simp only [↓reduceIte, hlt, Int.natAbs_neg, Int.natAbs_natCast]

/-- The sign of `ySignedNum`. -/
def yNeg (E l a t : ℕ) : Bool :=
  xor (t % 2 == 1) (Nat.blt (Nat.pow a 2) (l * (l - 1) * (l + 2) * Nat.pow 2 (2 * E)))

/-- The magnitude of `ySignedNum`. -/
def yMag (E l a m t : ℕ) : ℕ :=
  Nat.mul (Nat.dist (Nat.pow a 2) (l * (l - 1) * (l + 2) * Nat.pow 2 (2 * E)))
    (Nat.pow a (m + 2 * t))

private theorem signed_base_eq (x y : ℕ) :
    (x : ℤ) - y =
      if Nat.blt x y then -((Nat.dist x y : ℕ) : ℤ) else ((Nat.dist x y : ℕ) : ℤ) := by
  unfold Nat.dist
  by_cases h : x < y
  · simp only [Nat.blt_eq, h, ↓reduceIte]
    rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_add]
    omega
  · simp only [Nat.blt_eq, h, ↓reduceIte]
    rw [Nat.sub_eq_zero_of_le (not_lt.mp h), Nat.add_zero]
    omega

/-- The radial-Y numerator equals its natural magnitude with the sign selected by `yNeg`. -/
theorem ySignedNum_eq (E l a m t : ℕ) :
    ySignedNum E l a m t =
      if yNeg E l a t then -(yMag E l a m t : ℤ) else (yMag E l a m t : ℤ) := by
  unfold ySignedNum yNeg yMag
  simp only []
  rw [signed_base_eq]
  generalize Nat.blt (Nat.pow a 2) (l * (l - 1) * (l + 2) * Nat.pow 2 (2 * E)) = b
  generalize Nat.dist (Nat.pow a 2) (l * (l - 1) * (l + 2) * Nat.pow 2 (2 * E)) = d
  generalize Nat.pow a (m + 2 * t) = q
  by_cases ht : t % 2 = 1 <;> cases b <;> simp [ht, Nat.mul_eq]

/-- The sign of `aSignedNum`. -/
def aNeg (E l a t : ℕ) : Bool :=
  xor (t % 2 == 0) (Nat.blt (Nat.pow a 2) ((l + 2) * (l - 1) * Nat.pow 2 (2 * E)))

/-- The magnitude of `aSignedNum`. -/
def aMag (E l a t : ℕ) : ℕ :=
  Nat.mul (Nat.dist (Nat.pow a 2) ((l + 2) * (l - 1) * Nat.pow 2 (2 * E)))
    (Nat.pow a (l + 2 * t - 1))

/-- The coefficient-A numerator equals its natural magnitude with the sign selected by `aNeg`. -/
theorem aSignedNum_eq (E l a t : ℕ) :
    aSignedNum E l a t = if aNeg E l a t then -(aMag E l a t : ℤ) else (aMag E l a t : ℤ) := by
  unfold aSignedNum aNeg aMag
  simp only []
  rw [signed_base_eq]
  generalize Nat.blt (Nat.pow a 2) ((l + 2) * (l - 1) * Nat.pow 2 (2 * E)) = b
  generalize Nat.dist (Nat.pow a 2) ((l + 2) * (l - 1) * Nat.pow 2 (2 * E)) = d
  generalize Nat.pow a (l + 2 * t - 1) = q
  by_cases ht : t % 2 = 1
  · have ht' : ¬ t % 2 = 0 := by omega
    cases b <;> simp [ht', Nat.mul_eq]
  · have ht' : t % 2 = 0 := by omega
    cases b <;> simp [ht', Nat.mul_eq]

/-- The spherical-Bessel numerator is `a^(l+2t)` with alternating sign determined by the parity of
`t`. -/
theorem zSignedNum_eq (a l t : ℕ) :
    zSignedNum a l t = if t % 2 == 1 then -((Nat.pow a (l + 2 * t) : ℕ) : ℤ)
      else ((Nat.pow a (l + 2 * t) : ℕ) : ℤ) := by
  unfold zSignedNum
  by_cases ht : t % 2 = 1 <;> simp [ht]

private theorem two_pow_split (E k t : ℕ) :
    (2 : ℝ) ^ (E * k + t) = ((2 : ℝ) ^ E) ^ k * 2 ^ t := by
  rw [pow_add, pow_mul]

/-- The terms of `Z̃` as integer quotients. -/
theorem scaledTerm_eq_zSignedNum (E l a t : ℕ) :
    sphericalBesselScaledTerm l t ((a : ℝ) / 2 ^ E) = (zSignedNum a l t : ℝ) / zDen E l t := by
  unfold sphericalBesselScaledTerm zSignedNum zDen
  rw [natFactorial_eq, oddDoubleFactorial_eq, show 2 * (l + t) + 1 = 2 * l + 2 * t + 1 by ring]
  have hf : (0 : ℝ) < t ! := by exact_mod_cast Nat.factorial_pos t
  have hd : (0 : ℝ) < ((2 * l + 2 * t + 1)‼ : ℕ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * l + 2 * t + 1)
  simp only [Nat.pow_eq]
  rw [neg_one_pow_eq]
  split_ifs <;>
  · push_cast
    rw [two_pow_split]
    set q : ℝ := (2 : ℝ) ^ E with hq
    have hq0 : q ≠ 0 := by positivity
    rw [div_pow]
    field_simp

/-- The Bessel terms of `Ỹ` as integer quotients. -/
theorem radialCoeffY_mul_scaledTerm_eq {E l : ℕ} (hl : 1 ≤ l) (a m t : ℕ) :
    radialCoeffY l ((a : ℝ) / 2 ^ E) * sphericalBesselScaledTerm m t ((a : ℝ) / 2 ^ E) =
      (ySignedNum E l a m t : ℝ) / yDen E l m t := by
  rw [scaledTerm_eq_zSignedNum, yDen_eq_mul_zDen]
  unfold radialCoeffY ySignedNum zSignedNum
  have hz : (zDen E m t : ℝ) ≠ 0 := by exact_mod_cast (zDen_pos E m t).ne'
  have hq : (2 : ℝ) ^ E ≠ 0 := by positivity
  have hl2 : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.pow_eq]
  split_ifs <;> push_cast <;>
    rw [cast_sub_l l hl,
      show (2 : ℝ) ^ (2 * E) = ((2 : ℝ) ^ E) ^ 2 by rw [Nat.mul_comm 2 E, pow_mul]] <;>
    field_simp

/-- The terms of `l Ã` with `j_l(α₀)` truncated, as integer quotients. -/
theorem mul_radialCoeffATrunc_eq {E l : ℕ} (hl : 1 ≤ l) {a : ℕ} (ha : 0 < a) (K : ℕ) :
    l * radialCoeffATrunc l K ((a : ℝ) / 2 ^ E) =
      l * ∑ t ∈ range K, (aSignedNum E l a t : ℝ) / aDen E l t := by
  congr 1
  unfold radialCoeffATrunc
  rw [div_eq_mul_inv, mul_sum, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [scaledTerm_eq_zSignedNum, aDen_eq_mul_zDen]
  unfold aSignedNum zSignedNum
  have hz : (zDen E l t : ℝ) ≠ 0 := by exact_mod_cast (zDen_pos E l t).ne'
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hq : (2 : ℝ) ^ E ≠ 0 := by positivity
  have hpow : (a : ℝ) ^ (l + 2 * t) = (a : ℝ) ^ (l + 2 * t - 1) * a := by
    rw [← pow_succ, show l + 2 * t - 1 + 1 = l + 2 * t by omega]
  simp only [Nat.pow_eq]
  split_ifs <;> push_cast <;>
    rw [cast_sub_l l hl, hpow,
      show (2 : ℝ) ^ (2 * E) = ((2 : ℝ) ^ E) ^ 2 by rw [Nat.mul_comm 2 E, pow_mul]] <;>
    field_simp

/-- The truncated `Ã` as a sum of integer quotients. -/
theorem radialCoeffATrunc_eq_sum {E l : ℕ} (hl : 1 ≤ l) {a : ℕ} (ha : 0 < a) (K : ℕ) :
    radialCoeffATrunc l K ((a : ℝ) / 2 ^ E) =
      ∑ t ∈ range K, (aSignedNum E l a t : ℝ) / aDen E l t := by
  have h := mul_radialCoeffATrunc_eq (E := E) hl ha K
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  exact mul_left_cancel₀ hl0 h

/-! ### Rounded coefficients -/

/-- A sum of integers by a natural-number recursion. -/
def intSum (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec (motive := fun _ ↦ ℤ) 0 (fun j s ↦ s + f j) n

/-- The recursive integer sum equals the finite sum over its initial interval. -/
theorem intSum_eq_sum (n : ℕ) (f : ℕ → ℤ) : intSum n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change intSum n f + f n = _
    rw [ih, sum_range_succ]

/-- A mode of the radial evaluation: kind, degree `l`, the numerator `a` of the stored root
`α₀ = a / 2 ^ E` (`0` for `e_z`), and the number of series terms. -/
structure RadialMode where
  /-- The family of the mode. -/
  kind : ModeKind
  /-- The degree `l`. -/
  degree : ℕ
  /-- The numerator of the stored root. -/
  numerator : ℕ
  /-- The number of terms of every Bessel series. -/
  terms : ℕ

instance : Inhabited RadialMode := ⟨⟨.meridional, 0, 0, 0⟩⟩

/-- `t = (p - m) / 2` is a term index of the series of `j_m` when the test holds. -/
def SeriesIndex (m K p : ℕ) : Prop := m ≤ p ∧ (p - m) % 2 = 0 ∧ (p - m) / 2 < K

instance (m K p : ℕ) : Decidable (SeriesIndex m K p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The truncated series coefficient is the scaled spherical-Bessel term on `SeriesIndex` and zero
outside that degree/parity support. -/
theorem seriesCoeff_eq (m K : ℕ) (α : ℝ) (p : ℕ) :
    seriesCoeff m K α p =
      if SeriesIndex m K p then sphericalBesselScaledTerm m ((p - m) / 2) α else 0 := rfl

/-- The rounded Bessel term `2 ^ P β τ_{m,t}(α₀)` of `j_m` at the power `p`, with
`β = β_Y / d` and the sign `neg`. -/
def seriesRound (P E l a m K p d : ℕ) (neg : Bool) : ℤ :=
  if SeriesIndex m K p then
    signedRoundNM P (xor neg (yNeg E l a ((p - m) / 2))) (yMag E l a m ((p - m) / 2))
      (yDen E l m ((p - m) / 2) * d)
  else 0

/-- The integer radial series program rounds the supported term with the selected overall sign and
denominator factor `d`, and returns zero off support. -/
theorem seriesRound_eq (P E l a m K p d : ℕ) (neg : Bool) :
    seriesRound P E l a m K p d neg = if SeriesIndex m K p then
      signedRound P
        (if neg then -ySignedNum E l a m ((p - m) / 2) else ySignedNum E l a m ((p - m) / 2))
        (yDen E l m ((p - m) / 2) * d)
    else 0 := by
  unfold seriesRound
  by_cases hs : SeriesIndex m K p
  · simp only [hs, ↓reduceIte]
    rw [← signedRound_eq_signedRoundNM, ySignedNum_eq]
    congr 1
    generalize yNeg E l a ((p - m) / 2) = b
    cases neg <;> cases b <;> simp
  · simp only [hs, ↓reduceIte]

/-- The rounded terms of `λ Ã` for `λ = c`. -/
def aRound (P E l a K c : ℕ) : ℤ :=
  intSum K fun t ↦ signedRoundNM P (aNeg E l a t) (Nat.mul c (aMag E l a t)) (aDen E l t)

/-- The rounded coefficient-A program sums the separately rounded signed series terms multiplied by
the natural coefficient `c`. -/
theorem aRound_eq (P E l a K c : ℕ) :
    aRound P E l a K c =
      intSum K fun t ↦ signedRound P ((c : ℤ) * aSignedNum E l a t) (aDen E l t) := by
  unfold aRound
  congr 1
  funext t
  rw [← signedRound_eq_signedRoundNM, aSignedNum_eq]
  congr 1
  cases aNeg E l a t <;> simp [Nat.mul_eq]

/-- The rounded coefficient of `s ^ p` in component `c` (`0`: `Ỹ` or `Z̃`, `1`: `X̃`) of a
mode. -/
def radialCoeffInt (E P : ℕ) (md : RadialMode) (c p : ℕ) : ℤ :=
  match md.kind with
  | .azimuthal =>
    if c = 0 then
      (if SeriesIndex md.degree md.terms p then
        signedRoundNM P ((p - md.degree) / 2 % 2 == 1)
          (Nat.pow md.numerator (md.degree + 2 * ((p - md.degree) / 2)))
          (zDen E md.degree ((p - md.degree) / 2)) else 0)
    else 0
  | .meridional =>
    if md.numerator = 0 then (if p = 0 then ((2 ^ P : ℕ) : ℤ) else 0)
    else if c = 0 then
      (if p = md.degree - 1 then
        aRound P E md.degree md.numerator md.terms md.degree else 0) +
      seriesRound P E md.degree md.numerator (md.degree - 1) md.terms p 1 false +
      seriesRound P E md.degree md.numerator (md.degree + 1) md.terms p 1 false
    else
      (if p = md.degree - 1 then aRound P E md.degree md.numerator md.terms 1 else 0) +
      seriesRound P E md.degree md.numerator (md.degree - 1) md.terms p md.degree false +
      seriesRound P E md.degree md.numerator (md.degree + 1) md.terms p (md.degree + 1) true

/-- The stored root `a / 2 ^ E` of a mode. -/
noncomputable def RadialMode.root (E : ℕ) (md : RadialMode) : ℝ := (md.numerator : ℝ) / 2 ^ E

/-- The real coefficient of `s ^ p` in component `c` of a mode. -/
noncomputable def radialCoeffReal (E : ℕ) (md : RadialMode) (c p : ℕ) : ℝ :=
  match md.kind with
  | .azimuthal => if c = 0 then seriesCoeff md.degree md.terms (md.root E) p else 0
  | .meridional =>
    if md.numerator = 0 then (if p = 0 then 1 else 0)
    else if c = 0 then reducedRadialYCoeff md.degree md.terms (md.root E) p
    else reducedRadialXCoeff md.degree md.terms (md.root E) p

/-- Component `c` of the reduced radial factor of a mode with root `α` at `s`. -/
noncomputable def radialFactorReduced (md : RadialMode) (α : ℝ) (c : ℕ) (s : ℝ) : ℝ :=
  match md.kind with
  | .azimuthal => if c = 0 then sphericalBesselJ md.degree (α * s) else 0
  | .meridional =>
    if md.numerator = 0 then 1
    else if c = 0 then reducedRadialY md.degree α s else reducedRadialX md.degree α s

private theorem abs_ite_sub_le {p : Prop} [Decidable p] {x : ℤ} {y : ℝ} {P : ℕ} {b : ℝ}
    (h : p → |(x : ℝ) - 2 ^ P * y| ≤ b) (hb : 0 ≤ b) :
    |((if p then x else 0 : ℤ) : ℝ) - 2 ^ P * (if p then y else 0)| ≤ b := by
  split_ifs with hp
  · exact h hp
  · simpa using hb

private theorem abs_seriesRound_sub_le {P E l : ℕ} (hl : 1 ≤ l) (a m K p d : ℕ) (hd : 0 < d)
    (neg : Bool) :
    |(seriesRound P E l a m K p d neg : ℝ) - 2 ^ P * ((if neg then -1 else 1) / d *
      (radialCoeffY l ((a : ℝ) / 2 ^ E) * seriesCoeff m K ((a : ℝ) / 2 ^ E) p))| ≤ 1 := by
  rw [seriesRound_eq]
  rw [seriesCoeff_eq]
  by_cases hs : SeriesIndex m K p
  · simp only [hs, ↓reduceIte]
    rw [radialCoeffY_mul_scaledTerm_eq hl]
    have hD := Nat.mul_pos (yDen_pos E l m ((p - m) / 2)) hd
    have h := abs_signedRound_sub_le P
      (if neg then -ySignedNum E l a m ((p - m) / 2) else ySignedNum E l a m ((p - m) / 2)) hD
    convert h using 3
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hYR : (yDen E l m ((p - m) / 2) : ℝ) ≠ 0 := by exact_mod_cast (yDen_pos E l m _).ne'
    cases neg <;> · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp
  · simp [hs]

private theorem abs_aRound_sub_le {P E l : ℕ} (hl : 1 ≤ l) {a : ℕ} (ha : 0 < a) (K c : ℕ) :
    |(aRound P E l a K c : ℝ) - 2 ^ P * (c * radialCoeffATrunc l K ((a : ℝ) / 2 ^ E))| ≤ K := by
  rw [radialCoeffATrunc_eq_sum hl ha, aRound_eq, intSum_eq_sum, mul_sum, mul_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range K, |(signedRound P (c * aSignedNum E l a t) (aDen E l t) : ℝ) -
        2 ^ P * (c * ((aSignedNum E l a t : ℝ) / aDen E l t))|
      ≤ ∑ _t ∈ range K, (1 : ℝ) := sum_le_sum fun t _ ↦ by
        have h := abs_signedRound_sub_le P ((c : ℤ) * aSignedNum E l a t) (aDen_pos E l t)
        push_cast at h
        rwa [mul_div_assoc] at h
    _ = K := by simp

private theorem abs_add3_sub_le {x₀ x₁ x₂ : ℤ} {y₀ y₁ y₂ b₀ b₁ b₂ : ℝ} {P : ℕ}
    (h₀ : |(x₀ : ℝ) - 2 ^ P * y₀| ≤ b₀) (h₁ : |(x₁ : ℝ) - 2 ^ P * y₁| ≤ b₁)
    (h₂ : |(x₂ : ℝ) - 2 ^ P * y₂| ≤ b₂) :
    |((x₀ + x₁ + x₂ : ℤ) : ℝ) - 2 ^ P * (y₀ + y₁ + y₂)| ≤ b₀ + b₁ + b₂ := by
  have : ((x₀ + x₁ + x₂ : ℤ) : ℝ) - 2 ^ P * (y₀ + y₁ + y₂) =
      ((x₀ : ℝ) - 2 ^ P * y₀) + ((x₁ : ℝ) - 2 ^ P * y₁) + ((x₂ : ℝ) - 2 ^ P * y₂) := by
    push_cast; ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)

/-- The rounded coefficients are within `terms + 2` units of `2 ^ P` times the real ones. -/
theorem abs_radialCoeffInt_sub_le (E P : ℕ) (md : RadialMode) (hl : 1 ≤ md.degree) (c p : ℕ) :
    |(radialCoeffInt E P md c p : ℝ) - 2 ^ P * radialCoeffReal E md c p| ≤ md.terms + 2 := by
  obtain ⟨k, l, a, K⟩ := md
  simp only at hl
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  cases k with
  | azimuthal =>
    simp only [radialCoeffInt, radialCoeffReal, RadialMode.root]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      rw [seriesCoeff_eq]
      refine abs_ite_sub_le (fun _ ↦ ?_) (by positivity)
      rw [show ((p - l) / 2 % 2 == 1) = ((p - l) / 2 % 2 == 1) from rfl,
        ← signedRound_eq_signedRoundNM]
      have hz := zSignedNum_eq a l ((p - l) / 2)
      rw [← hz, scaledTerm_eq_zSignedNum]
      exact (abs_signedRound_sub_le P _ (zDen_pos E l _)).trans (by linarith)
    · simp only [hc, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
  | meridional =>
    simp only [radialCoeffInt, radialCoeffReal, RadialMode.root]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      by_cases hp : p = 0
      · simp only [hp, ↓reduceIte, mul_one]
        push_cast
        simp only [sub_self, abs_zero]
        positivity
      · simp only [hp, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero, abs_zero]
        positivity
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    simp only [ha, ↓reduceIte]
    have hA (c : ℕ) : |((if p = l - 1 then aRound P E l a K c else 0 : ℤ) : ℝ) -
        2 ^ P * (if p = l - 1 then c * radialCoeffATrunc l K ((a : ℝ) / 2 ^ E) else 0)| ≤ K :=
      abs_ite_sub_le (fun _ ↦ abs_aRound_sub_le hl ha' K c) hK0
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      have h₁ := abs_seriesRound_sub_le (P := P) (E := E) hl a (l - 1) K p 1 one_pos false
      have h₂ := abs_seriesRound_sub_le (P := P) (E := E) hl a (l + 1) K p 1 one_pos false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, div_one, one_mul] at h₁ h₂
      have hY : reducedRadialYCoeff l K ((a : ℝ) / 2 ^ E) p =
          (if p = l - 1 then (l : ℝ) * radialCoeffATrunc l K ((a : ℝ) / 2 ^ E) else 0) +
            radialCoeffY l ((a : ℝ) / 2 ^ E) * seriesCoeff (l - 1) K ((a : ℝ) / 2 ^ E) p +
            radialCoeffY l ((a : ℝ) / 2 ^ E) * seriesCoeff (l + 1) K ((a : ℝ) / 2 ^ E) p := by
        unfold reducedRadialYCoeff; ring
      rw [hY]
      have := abs_add3_sub_le (hA l) h₁ h₂
      linarith
    · simp only [hc, ↓reduceIte]
      have hl0 : 0 < l := hl
      have h₁ := abs_seriesRound_sub_le (P := P) (E := E) hl a (l - 1) K p l hl0 false
      have h₂ := abs_seriesRound_sub_le (P := P) (E := E) hl a (l + 1) K p (l + 1)
        (Nat.succ_pos l) true
      have h₀ := hA 1
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul] at h₁ h₂ h₀
      have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl0.ne'
      have hl1R : (l : ℝ) + 1 ≠ 0 := by positivity
      have hX : reducedRadialXCoeff l K ((a : ℝ) / 2 ^ E) p =
          (if p = l - 1 then radialCoeffATrunc l K ((a : ℝ) / 2 ^ E) else 0) +
            1 / (l : ℝ) * (radialCoeffY l ((a : ℝ) / 2 ^ E) *
              seriesCoeff (l - 1) K ((a : ℝ) / 2 ^ E) p) +
            -1 / ((l + 1 : ℕ) : ℝ) * (radialCoeffY l ((a : ℝ) / 2 ^ E) *
              seriesCoeff (l + 1) K ((a : ℝ) / 2 ^ E) p) := by
        unfold reducedRadialXCoeff radialCoeffX
        rw [add_assoc]
        congr 1
        push_cast
        field_simp
        ring
      rw [hX]
      have := abs_add3_sub_le h₀ h₁ h₂
      linarith

end NavierStokes.Nonuniqueness.Ball
