/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import NavierStokes.Nonuniqueness.Determinant.FieldLaurent
public import NavierStokes.Nonuniqueness.Determinant.ResidualPressure
public import NavierStokes.Nonuniqueness.Determinant.ProfileLaurent
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The residual families are the analytic rows

`resFamExact f l` is the exact Laurent row on the window `300` of the family `f` at the angular
index `l < 150`, read from the analytic definitions: the odd field rows (`scalarLaurent`,
`polarLaurent`, the swirl and pressure rows, `swirlLapLaurent`, `swirlDivLaurent`,
`pressureDerivLaurent`) and the even profile rows (`profScalarLaurent` and its companions). Every
row at every slot is the quotient `resNum f l t / resDen f l` of the integer tables
(`resFamExact_eq`), with the stored central binomial coefficients in place of
`Nat.centralBinom` (`oddCosineFast_eq_int`, `evenCosineFast_eq_int`), so the rounded rows
`resRowInt f l t / 2^52` are within `2^-53` of the exact ones (`abs_resRowInt_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset FiniteRank
open NavierStokes.SpectralProfile (evenAngularConversion centralBinomLiteral
  centralBinomLiteral_check)
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)

/-- The exact Laurent rows of the residual families at the angular index `l < 150`: field
families `0..10`, profile families `11..17`. -/
def resFamExact (f l : ℕ) : ℕ → ℝ :=
  if hl : l < 150 then
    match f with
    | 0 => scalarLaurent 150 ⟨l, hl⟩
    | 1 => fun t ↦ -(2 * angularMu l)⁻¹ * polarLaurent 150 ⟨l, hl⟩ t
    | 2 => fun t ↦ -(2 * angularMu l)⁻¹ * polarDerivLaurent 150 ⟨l, hl⟩ t
    | 3 => swirlLaurent 150 ⟨l, hl⟩
    | 4 => swirlLapLaurent 150 ⟨l, hl⟩
    | 5 => swirlDerivLaurent 150 ⟨l, hl⟩
    | 6 => swirlDivLaurent 150 ⟨l, hl⟩
    | 7 => pressureLaurent 150 ⟨l, hl⟩
    | 8 => pressureDerivLaurent 150 ⟨l, hl⟩
    | 9 => fun t ↦ angularMu l * scalarLaurent 150 ⟨l, hl⟩ t
    | 10 => fun t ↦ -(1 / 2) * polarLaurent 150 ⟨l, hl⟩ t
    | 11 => profScalarLaurent 150 ⟨l, hl⟩
    | 12 => profScalarDerivLaurent 150 ⟨l, hl⟩
    | 13 => fun t ↦ -(2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))⁻¹ * profPolarLaurent 150 ⟨l, hl⟩ t
    | 14 => fun t ↦ -(2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))⁻¹ *
        profPolarDerivLaurent 150 ⟨l, hl⟩ t
    | 15 => profSwirlLaurent 150 ⟨l, hl⟩
    | 16 => profSwirlDerivLaurent 150 ⟨l, hl⟩
    | _ => profSwirlQuotLaurent 150 ⟨l, hl⟩
  else 0

/-! ### Distances, sides and coefficient tables -/

/-- The integer family distance decoder is exactly the absolute distance from Laurent center 300,
including slots on either side of the center. -/
theorem resDist_eq (t : ℕ) : resDist t = tDist (2 * 150) t := by
  unfold resDist tDist
  simp only [Nat.add_eq, Nat.sub_eq]
  split_ifs <;> omega

/-- The integer family side decoder is positive at and above center 300 and negative below it,
fixing the signs of sine coefficients. -/
theorem resSide_eq (t : ℕ) : resSide t = if 2 * 150 ≤ t then 1 else -1 := by
  unfold resSide
  simp only [Bool.cond_eq_ite, Nat.ble_eq]

/-- Cosine coefficients by the distance to the middle. -/
theorem cosLaurent_eq_ite (T f : ℕ) (a : ℝ) (t : ℕ) :
    cosLaurent T f a t = if tDist T t = f then (if f = 0 then a else a / 2) else 0 := by
  unfold cosLaurent tDist
  split_ifs <;> first | rfl | omega

/-- Sine coefficients by the distance to the middle. -/
theorem sinLaurent_eq_ite (T f : ℕ) (a : ℝ) (t : ℕ) :
    sinLaurent T f a t =
      if tDist T t = f ∧ f ≠ 0 then (if T ≤ t then a / 2 else -(a / 2)) else 0 := by
  unfold sinLaurent tDist
  split_ifs <;> first | rfl | omega

/-- A sum of cosine coefficients over `range N` whose frequencies meet the distance of `t` at most
at `k₀`. -/
theorem sum_range_cosLaurent (T N : ℕ) (e : ℕ → ℕ) (a : ℕ → ℝ) (t k₀ : ℕ)
    (he : ∀ k < N, (tDist T t = e k ↔ k = k₀)) :
    ∑ k ∈ range N, cosLaurent T (e k) (a k) t =
      if k₀ < N then (if e k₀ = 0 then a k₀ else a k₀ / 2) else 0 := by
  simp only [cosLaurent_eq_ite]
  by_cases h : k₀ < N
  · rw [ite_eq_left h, sum_eq_single k₀]
    · rw [ite_eq_left ((he k₀ h).2 rfl)]
    · intro k hk hne
      rw [ite_eq_right fun h' ↦ hne ((he k (mem_range.mp hk)).1 h')]
    · intro h'
      exact absurd (mem_range.mpr h) h'
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k hk ↦ ite_eq_right fun h' ↦ h ?_
    have := (he k (mem_range.mp hk)).1 h'
    have := mem_range.mp hk
    omega

/-- A sum of sine coefficients over `range N` whose frequencies meet the distance of `t` at most
at `k₀`. -/
theorem sum_range_sinLaurent (T N : ℕ) (e : ℕ → ℕ) (a : ℕ → ℝ) (t k₀ : ℕ)
    (he : ∀ k < N, (tDist T t = e k ∧ e k ≠ 0 ↔ k = k₀)) :
    ∑ k ∈ range N, sinLaurent T (e k) (a k) t =
      if k₀ < N then (if T ≤ t then a k₀ / 2 else -(a k₀ / 2)) else 0 := by
  simp only [sinLaurent_eq_ite]
  by_cases h : k₀ < N
  · rw [ite_eq_left h, sum_eq_single k₀]
    · rw [ite_eq_left ((he k₀ h).2 rfl)]
    · intro k hk hne
      rw [ite_eq_right fun h' ↦ hne ((he k (mem_range.mp hk)).1 h')]
    · intro h'
      exact absurd (mem_range.mpr h) h'
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k hk ↦ ite_eq_right fun h' ↦ h ?_
    have := (he k (mem_range.mp hk)).1 h'
    have := mem_range.mp hk
    omega

/-- A sum of cosine coefficients over `Fin N` whose frequencies meet the distance of `t` at most
at `k₀`. -/
theorem sum_fin_cosLaurent (T N : ℕ) (e : Fin N → ℕ) (a : Fin N → ℝ) (t k₀ : ℕ)
    (he : ∀ j : Fin N, (tDist T t = e j ↔ (j : ℕ) = k₀)) :
    ∑ j, cosLaurent T (e j) (a j) t =
      if h : k₀ < N then (if e ⟨k₀, h⟩ = 0 then a ⟨k₀, h⟩ else a ⟨k₀, h⟩ / 2) else 0 := by
  simp only [cosLaurent_eq_ite]
  by_cases h : k₀ < N
  · rw [dite_eq_left h, sum_eq_single ⟨k₀, h⟩]
    · rw [ite_eq_left ((he _).2 rfl)]
    · intro j _ hne
      rw [ite_eq_right fun h' ↦ hne (Fin.ext ((he j).1 h'))]
    · intro h'
      exact absurd (mem_univ _) h'
  · rw [dite_eq_right h]
    exact sum_eq_zero fun j _ ↦ ite_eq_right fun h' ↦ h ((he j).1 h' ▸ j.isLt)

/-- A sum of sine coefficients over `Fin N` whose frequencies meet the distance of `t` at most
at `k₀`. -/
theorem sum_fin_sinLaurent (T N : ℕ) (e : Fin N → ℕ) (a : Fin N → ℝ) (t k₀ : ℕ)
    (he : ∀ j : Fin N, (tDist T t = e j ∧ e j ≠ 0 ↔ (j : ℕ) = k₀)) :
    ∑ j, sinLaurent T (e j) (a j) t =
      if h : k₀ < N then (if T ≤ t then a ⟨k₀, h⟩ / 2 else -(a ⟨k₀, h⟩ / 2)) else 0 := by
  simp only [sinLaurent_eq_ite]
  by_cases h : k₀ < N
  · rw [dite_eq_left h, sum_eq_single ⟨k₀, h⟩]
    · rw [ite_eq_left ((he _).2 rfl)]
    · intro j _ hne
      rw [ite_eq_right fun h' ↦ hne (Fin.ext ((he j).1 h'))]
    · intro h'
      exact absurd (mem_univ _) h'
  · rw [dite_eq_right h]
    exact sum_eq_zero fun j _ ↦ ite_eq_right fun h' ↦ h ((he j).1 h' ▸ j.isLt)

/-- The odd angular conversion coefficient vanishes beyond angular degree `l`, supplying zero
padding in the fixed family window. -/
theorem oddCosineInt_eq_zero {l j : ℕ} (h : l < j) : oddCosineInt l j = 0 := by
  rw [oddCosineInt, ite_eq_right (by omega)]

/-- The even angular conversion coefficient vanishes beyond degree `N`, supplying the finite support
of the profile rows. -/
theorem evenCosineInt_eq_zero {N j : ℕ} (h : N < j) : evenCosineInt N j = 0 := by
  rw [evenCosineInt, ite_eq_right (by omega)]

/-- `oddCosineFast` reads `oddCosineInt` from the stored central binomial coefficients. -/
theorem oddCosineFast_eq_int {l : ℕ} (hl : l < 151) (j : ℕ) :
    oddCosineFast l j = oddCosineInt l j :=
  oddCosineFast_eq (fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩) hl j

/-- `evenCosineFast` reads `evenCosineInt` from the stored central binomial coefficients. -/
theorem evenCosineFast_eq_int {N : ℕ} (hN : N ≤ 151) (j : ℕ) :
    evenCosineFast N j = evenCosineInt N j := by
  have hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n :=
    fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩
  unfold evenCosineFast evenCosineInt
  by_cases h : j ≤ N
  · rw [show Nat.ble j N = true from Nat.ble_eq.mpr h, Bool.cond_true, hcb _ (by omega),
      hcb _ (by omega), centralBinomRec_eq, centralBinomRec_eq, ite_eq_left h]
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.mul_eq, mul_assoc]
  · rw [show Nat.ble j N = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false, ite_eq_right h]

private theorem cond_pos {b : Bool} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 < cond b x y := by
  cases b <;> assumption

/-- Every residual-family denominator is positive, including the conversion and eigenvalue factors,
so its exact rational coefficient formula is well-defined. -/
theorem resDen_pos (f l : ℕ) : 0 < resDen f l := by
  unfold resDen convDen muDen evenConvDen
  repeat' apply cond_pos
  all_goals positivity

private theorem two_mul_half_even {d : ℕ} (h : d % 2 = 0) : 2 * ((d / 2 : ℕ) : ℝ) = d := by
  have : 2 * (d / 2) = d := by omega
  exact_mod_cast this

private theorem cast_half_even {d : ℕ} (h : d % 2 = 0) : ((d / 2 : ℕ) : ℝ) = d / 2 := by
  have := two_mul_half_even h
  linarith

private theorem cast_half_sub_one {d : ℕ} (h : d % 2 = 0) (h2 : 2 ≤ d) :
    ((d / 2 - 1 : ℕ) : ℝ) = d / 2 - 1 := by
  have h' : 2 * (d / 2 - 1) + 2 = d := by omega
  have : 2 * ((d / 2 - 1 : ℕ) : ℝ) + 2 = d := by exact_mod_cast h'
  linarith

/-- The even conversion coefficients as integers over `4^(2l+2)`. -/
theorem evenAngularConversion_eq_int (L : ℕ) (l : Fin L) (j : Fin (L + 1)) :
    (evenAngularConversion L l j : ℝ) =
      (evenCosineInt (l + 1) j : ℝ) / 4 ^ (2 * (l : ℕ) + 2) := by
  rw [evenAngularConversion, evenCosineCoefficient_eq, show 2 * ((l : ℕ) + 1) = 2 * l + 2 by ring]
  push_cast
  rfl

/-! ### The field families -/

section Field

variable {l : ℕ} (hl : l < 150) (t : ℕ)
include hl

/-- For `l < 150`, the odd scalar Legendre cosine row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_zero : resFamExact 0 l t = resNum 0 l t / resDen 0 l := by
  simp only [resFamExact, hl, ↓reduceDIte, scalarLaurent, resNum, resDen, Bool.cond_eq_ite,
    Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    resSide_eq, oddCosineFast_eq_int (show l < 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_fin_cosLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150
    · rw [dite_eq_left h2, ite_eq_right (by omega), angularConversion_eq_int]
      simp only [convDen]
      push_cast
      field_simp
    · rw [dite_eq_right h2, oddCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_cosLaurent _ _ _ _ _ 150 fun j ↦ by have := j.isLt; omega, ite_eq_right h1]
    simp

/-- For `l < 150`, the odd polar row normalized by `-1/(2*μ_l)` has, at every Laurent slot, exactly
the integer numerator over denominator given by `resNum` and `resDen`. This identifies its
analytic normalization with the stored-family formula. -/
theorem resFamExact_one : resFamExact 1 l t = resNum 1 l t / resDen 1 l := by
  simp only [resFamExact, hl, ↓reduceDIte, polarLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq,
    oddCosineFast_eq_int (show l < 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_fin_sinLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150
    · rw [dite_eq_left h2, angularConversion_eq_int]
      dsimp only
      rw [two_mul_half_add_one h1]
      simp only [convDen, muDen, angularMu]
      split_ifs <;> push_cast <;> field_simp
    · rw [dite_eq_right h2, oddCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_sinLaurent _ _ _ _ _ 150 fun j ↦ by have := j.isLt; omega, ite_eq_right h1]
    simp

/-- For `l < 150`, the odd polar-derivative row normalized by `-1/(2*μ_l)` has, at every Laurent
slot, exactly the integer numerator over denominator given by `resNum` and `resDen`. This
identifies its analytic normalization with the stored-family formula. -/
theorem resFamExact_two : resFamExact 2 l t = resNum 2 l t / resDen 2 l := by
  simp only [resFamExact, hl, ↓reduceDIte, polarDerivLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    oddCosineFast_eq_int (show l < 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_fin_cosLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150
    · rw [dite_eq_left h2, ite_eq_right (by omega), angularConversion_eq_int]
      dsimp only
      rw [two_mul_half_add_one h1]
      simp only [convDen, muDen, angularMu]
      push_cast
      field_simp
    · rw [dite_eq_right h2, oddCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_cosLaurent _ _ _ _ _ 150 fun j ↦ by have := j.isLt; omega, ite_eq_right h1]
    simp

/-- For `l < 150`, the even-frequency odd-field swirl sine row has, at every Laurent slot, exactly
the integer numerator over denominator given by `resNum` and `resDen`. This identifies its
analytic normalization with the stored-family formula. -/
theorem resFamExact_three : resFamExact 3 l t = resNum 3 l t / resDen 3 l := by
  simp only [resFamExact, hl, ↓reduceDIte, swirlLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq, sinLaurent_eq_ite]
  split_ifs <;> first | omega | norm_num

/-- For `l < 150`, the odd-field swirl angular-Laplacian row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_four : resFamExact 4 l t = resNum 4 l t / resDen 4 l := by
  simp only [resFamExact, hl, ↓reduceDIte, swirlLapLaurent, sum_add_distrib, resNum, resDen,
    Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.reduceEqDiff, ↓reduceIte,
    resDist_eq, resSide_eq]
  by_cases h1 : tDist (2 * 150) t % 2 = 0 ∧ 2 ≤ tDist (2 * 150) t
  · rw [sum_range_sinLaurent _ _ (fun k ↦ 2 * k + 2) _ _ (tDist (2 * 150) t / 2 - 1)
        fun k _ ↦ by omega,
      sum_range_sinLaurent _ _ (fun k ↦ 2 * k) _ _ (tDist (2 * 150) t / 2) fun k _ ↦ by omega,
      cast_half_sub_one h1.1 h1.2, cast_half_even h1.1]
    generalize tDist (2 * 150) t = d at *
    split_ifs <;> first | omega | (subst_vars; push_cast; ring)
  · rw [sum_range_sinLaurent _ _ (fun k ↦ 2 * k + 2) _ _ (l + 1) fun k _ ↦ by omega,
      sum_range_sinLaurent _ _ (fun k ↦ 2 * k) _ _ (l + 1) fun k _ ↦ by omega]
    split_ifs <;> first | omega | simp

/-- For `l < 150`, the odd-field swirl derivative cosine row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_five : resFamExact 5 l t = resNum 5 l t / resDen 5 l := by
  simp only [resFamExact, hl, ↓reduceDIte, swirlDerivLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, cosLaurent_eq_ite]
  split_ifs <;> first | omega | (push_cast; ring)

/-- For `l < 150`, the regularized odd-field swirl quotient cosine row has, at every Laurent slot,
exactly the integer numerator over denominator given by `resNum` and `resDen`. This identifies
its analytic normalization with the stored-family formula. -/
theorem resFamExact_six : resFamExact 6 l t = resNum 6 l t / resDen 6 l := by
  simp only [resFamExact, hl, ↓reduceDIte, swirlDivLaurent, resNum, resDen, Bool.cond_eq_ite,
    Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_range_cosLaurent _ _ (fun k ↦ 2 * k + 1) _ _ (tDist (2 * 150) t / 2)
      fun k _ ↦ by omega]
    split_ifs <;> first | omega | contradiction | norm_num
  · rw [sum_range_cosLaurent _ _ (fun k ↦ 2 * k + 1) _ _ (l + 1) fun k _ ↦ by omega]
    split_ifs <;> first | omega | norm_num

/-- For `l < 150`, the odd-field pressure cosine row has, at every Laurent slot, exactly the integer
numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_seven : resFamExact 7 l t = resNum 7 l t / resDen 7 l := by
  simp only [resFamExact, hl, ↓reduceDIte, pressureLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, cosLaurent_eq_ite]
  split_ifs <;> first | omega | norm_num

/-- For `l < 150`, the odd-field pressure angular derivative sine row has, at every Laurent slot,
exactly the integer numerator over denominator given by `resNum` and `resDen`. This identifies
its analytic normalization with the stored-family formula. -/
theorem resFamExact_eight : resFamExact 8 l t = resNum 8 l t / resDen 8 l := by
  simp only [resFamExact, hl, ↓reduceDIte, pressureDerivLaurent, resNum, resDen,
    Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq,
    sinLaurent_eq_ite]
  split_ifs <;> first | omega | (push_cast; ring)

/-- For `l < 150`, the odd scalar row multiplied by its angular eigenvalue has, at every Laurent
slot, exactly the integer numerator over denominator given by `resNum` and `resDen`. This
identifies its analytic normalization with the stored-family formula. -/
theorem resFamExact_nine : resFamExact 9 l t = resNum 9 l t / resDen 9 l := by
  simp only [resFamExact, hl, ↓reduceDIte, scalarLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    oddCosineFast_eq_int (show l < 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_fin_cosLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150
    · rw [dite_eq_left h2, ite_eq_right (by omega), angularConversion_eq_int]
      simp only [convDen, angularMu]
      push_cast
      field_simp
    · rw [dite_eq_right h2, oddCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_cosLaurent _ _ _ _ _ 150 fun j ↦ by have := j.isLt; omega, ite_eq_right h1]
    simp

/-- For `l < 150`, the odd polar row multiplied by `-1/2` has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_ten : resFamExact 10 l t = resNum 10 l t / resDen 10 l := by
  simp only [resFamExact, hl, ↓reduceDIte, polarLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq,
    oddCosineFast_eq_int (show l < 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 1
  · rw [sum_fin_sinLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150
    · rw [dite_eq_left h2, angularConversion_eq_int]
      dsimp only
      rw [two_mul_half_add_one h1]
      simp only [convDen]
      split_ifs <;> push_cast <;> field_simp
    · rw [dite_eq_right h2, oddCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_sinLaurent _ _ _ _ _ 150 fun j ↦ by have := j.isLt; omega, ite_eq_right h1]
    simp

end Field

/-! ### The profile families -/

section Profile

variable {l : ℕ} (hl : l < 150) (t : ℕ)
include hl

/-- For `l < 150`, the even profile scalar cosine row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_eleven : resFamExact 11 l t = resNum 11 l t / resDen 11 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profScalarLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    evenCosineFast_eq_int (show l + 1 ≤ 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 0
  · rw [sum_fin_cosLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150 + 1
    · rw [dite_eq_left h2, evenAngularConversion_eq_int]
      dsimp only
      simp only [evenConvDen]
      split_ifs <;> first | omega | (push_cast; field_simp)
    · rw [dite_eq_right h2, evenCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_cosLaurent _ _ _ _ _ (150 + 1) fun j ↦ by have := j.isLt; omega,
      ite_eq_right h1]
    simp

/-- For `l < 150`, the even profile scalar-derivative sine row has, at every Laurent slot, exactly
the integer numerator over denominator given by `resNum` and `resDen`. This identifies its
analytic normalization with the stored-family formula. -/
theorem resFamExact_twelve : resFamExact 12 l t = resNum 12 l t / resDen 12 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profScalarDerivLaurent, resNum, resDen,
    Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq,
    evenCosineFast_eq_int (show l + 1 ≤ 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 0 ∧ tDist (2 * 150) t ≠ 0
  · rw [sum_fin_sinLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega,
      ite_eq_left h1.1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150 + 1
    · rw [dite_eq_left h2, evenAngularConversion_eq_int]
      dsimp only
      rw [two_mul_half_even h1.1]
      simp only [evenConvDen]
      split_ifs <;> push_cast <;> field_simp
    · rw [dite_eq_right h2, evenCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_sinLaurent _ _ _ _ _ (150 + 1) fun j ↦ by have := j.isLt; omega]
    by_cases h3 : tDist (2 * 150) t % 2 = 0
    · rw [ite_eq_left h3, show tDist (2 * 150) t = 0 by omega]
      simp
    · rw [ite_eq_right h3]
      simp

/-- For `l < 150`, the even profile polar row normalized by its negative doubled eigenvalue has, at
every Laurent slot, exactly the integer numerator over denominator given by `resNum` and
`resDen`. This identifies its analytic normalization with the stored-family formula. -/
theorem resFamExact_thirteen : resFamExact 13 l t = resNum 13 l t / resDen 13 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profPolarLaurent, resNum, resDen,
    Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq,
    evenCosineFast_eq_int (show l + 1 ≤ 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 0 ∧ tDist (2 * 150) t ≠ 0
  · rw [sum_fin_sinLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega,
      ite_eq_left h1.1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150 + 1
    · rw [dite_eq_left h2, evenAngularConversion_eq_int]
      dsimp only
      rw [two_mul_half_even h1.1]
      simp only [evenConvDen]
      split_ifs <;> push_cast <;> field_simp
    · rw [dite_eq_right h2, evenCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_sinLaurent _ _ _ _ _ (150 + 1) fun j ↦ by have := j.isLt; omega]
    by_cases h3 : tDist (2 * 150) t % 2 = 0
    · rw [ite_eq_left h3, show tDist (2 * 150) t = 0 by omega]
      simp
    · rw [ite_eq_right h3]
      simp

/-- For `l < 150`, the even profile polar-derivative row with the same eigenvalue normalization has,
at every Laurent slot, exactly the integer numerator over denominator given by `resNum` and
`resDen`. This identifies its analytic normalization with the stored-family formula. -/
theorem resFamExact_fourteen : resFamExact 14 l t = resNum 14 l t / resDen 14 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profPolarDerivLaurent, resNum, resDen,
    Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq,
    evenCosineFast_eq_int (show l + 1 ≤ 151 by omega)]
  by_cases h1 : tDist (2 * 150) t % 2 = 0
  · rw [sum_fin_cosLaurent _ _ _ _ _ (tDist (2 * 150) t / 2) fun j ↦ by omega, ite_eq_left h1]
    by_cases h2 : tDist (2 * 150) t / 2 < 150 + 1
    · rw [dite_eq_left h2, evenAngularConversion_eq_int]
      dsimp only
      rw [two_mul_half_even h1]
      simp only [evenConvDen]
      split_ifs with h3
      · rw [show tDist (2 * 150) t = 0 by omega]
        simp
      · push_cast
        field_simp
    · rw [dite_eq_right h2, evenCosineInt_eq_zero (by omega)]
      simp
  · rw [sum_fin_cosLaurent _ _ _ _ _ (150 + 1) fun j ↦ by have := j.isLt; omega,
      ite_eq_right h1]
    simp

/-- For `l < 150`, the odd-frequency profile swirl sine row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_fifteen : resFamExact 15 l t = resNum 15 l t / resDen 15 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profSwirlLaurent, resNum, resDen, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, resSide_eq, sinLaurent_eq_ite]
  split_ifs <;> first | omega | norm_num

/-- For `l < 150`, the profile swirl derivative cosine row has, at every Laurent slot, exactly the
integer numerator over denominator given by `resNum` and `resDen`. This identifies its analytic
normalization with the stored-family formula. -/
theorem resFamExact_sixteen : resFamExact 16 l t = resNum 16 l t / resDen 16 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profSwirlDerivLaurent, resNum, resDen,
    Bool.cond_eq_ite, Nat.beq_eq, Nat.reduceEqDiff, ↓reduceIte, resDist_eq, cosLaurent_eq_ite]
  split_ifs <;> first | omega | (push_cast; ring)

/-- For `l < 150`, the regularized profile swirl quotient cosine row has, at every Laurent slot,
exactly the integer numerator over denominator given by `resNum` and `resDen`. This identifies
its analytic normalization with the stored-family formula. -/
theorem resFamExact_seventeen : resFamExact 17 l t = resNum 17 l t / resDen 17 l := by
  simp only [resFamExact, hl, ↓reduceDIte, profSwirlQuotLaurent, resNum, resDen,
    Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.reduceEqDiff, ↓reduceIte,
    resDist_eq]
  by_cases h1 : tDist (2 * 150) t % 2 = 0
  · rw [sum_range_cosLaurent _ _ (fun k ↦ 2 * k) _ _ (tDist (2 * 150) t / 2) fun k _ ↦ by omega]
    split_ifs <;> first | omega | norm_num
  · rw [sum_range_cosLaurent _ _ (fun k ↦ 2 * k) _ _ (l + 1) fun k _ ↦ by omega]
    split_ifs <;> first | omega | norm_num

end Profile

/-! ### The rows -/

/-- **The residual families.** Every family at every index `l < 150` and slot is
`resNum / resDen`. -/
theorem resFamExact_eq {f l : ℕ} (hf : f < 18) (hl : l < 150) (t : ℕ) :
    resFamExact f l t = (resNum f l t : ℝ) / resDen f l := by
  interval_cases f
  · exact resFamExact_zero hl t
  · exact resFamExact_one hl t
  · exact resFamExact_two hl t
  · exact resFamExact_three hl t
  · exact resFamExact_four hl t
  · exact resFamExact_five hl t
  · exact resFamExact_six hl t
  · exact resFamExact_seven hl t
  · exact resFamExact_eight hl t
  · exact resFamExact_nine hl t
  · exact resFamExact_ten hl t
  · exact resFamExact_eleven hl t
  · exact resFamExact_twelve hl t
  · exact resFamExact_thirteen hl t
  · exact resFamExact_fourteen hl t
  · exact resFamExact_fifteen hl t
  · exact resFamExact_sixteen hl t
  · exact resFamExact_seventeen hl t

/-- **The rounded rows.** `resRowInt f l t / 2^52` is within `2^-53` of the exact row. -/
theorem abs_resRowInt_sub_le {f l : ℕ} (hf : f < 18) (hl : l < 150) (t : ℕ) :
    |(resRowInt f l t : ℝ) / 2 ^ 52 - resFamExact f l t| ≤ 1 / 2 ^ 53 := by
  have h := abs_div_sub_symRound_le ((2 ^ 52 : ℕ) * resNum f l t) (resDen_pos f l)
  have hb : (0 : ℝ) < resDen f l := by exact_mod_cast resDen_pos f l
  rw [resFamExact_eq hf hl t]
  have e : (resRowInt f l t : ℝ) / 2 ^ 52 - (resNum f l t : ℝ) / resDen f l =
      -(((((2 ^ 52 : ℕ) * resNum f l t : ℤ) : ℝ) / resDen f l -
        (symRound ((2 ^ 52 : ℕ) * resNum f l t) (resDen f l) : ℝ)) / 2 ^ 52) := by
    unfold resRowInt
    push_cast
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)]
  calc _ ≤ (1 / 2) / (2 : ℝ) ^ 52 := div_le_div_of_nonneg_right h (by positivity)
    _ = 1 / 2 ^ 53 := by norm_num

end NavierStokes.Nonuniqueness.Determinant
