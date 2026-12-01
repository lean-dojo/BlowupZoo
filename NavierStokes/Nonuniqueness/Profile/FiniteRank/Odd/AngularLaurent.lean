/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularConversion

/-!
# Exponential coefficients of the angular functions of odd fields

The angular functions of an odd field with `L` angular columns have frequencies at most `2L`, so
each is a series `laurentCos (2L) φ` or `laurentSin (2L) φ` with one row of coefficients:

* `scalarLaurent L l`: `scalarAngularBasis L l θ = ∑_j c_{lj} cos ((2j+1)θ)` (radial columns);
* `polarLaurent L l`: `polarAngularBasis L l θ = ∑_j (2j+1) c_{lj} sin ((2j+1)θ)` (polar columns),
  the negative `θ` derivative of the scalar function;
* `polarDerivLaurent L l`: the `θ` derivative `∑_j (2j+1)² c_{lj} cos ((2j+1)θ)` of the polar
  function;
* `polarQuotientLaurent L l`: `cos θ · polarAngularBasis L l θ / sin θ`, the cosine series
  `∑_j (2j+1) c_{lj} (cos ((2j+1)θ) + 2 ∑_{k<j} cos ((2k+1)θ))`;
* `swirlLaurent L l`, `swirlDerivLaurent L l`, `swirlQuotientLaurent L l`: `sin ((2l+2)θ)`, its
  derivative and `cos θ sin ((2l+2)θ) / sin θ = ∑_{k ≤ l} (cos (2kθ) + cos ((2k+2)θ))`;
* `pressureLaurent L l`: `cos ((2l+1)θ)`.

The quotient identities hold multiplied out, at every `θ` (`laurentCos_polarQuotientLaurent`,
`laurentCos_swirlQuotientLaurent`). Every row is symmetric (cosines) or antisymmetric (sines),
with odd frequencies for the radial, polar and pressure functions and even ones for the swirl.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis Finset
open NavierStokes.SpectralProfile.Eigenpair (angularConversion scalarAngularBasis
  polarAngularBasis)

variable (L : ℕ)

/-- The coefficients of `scalarAngularBasis L l`. -/
def scalarLaurent (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin L, cosLaurent (2 * L) (2 * j + 1) (angularConversion L l j) i

/-- The coefficients of `polarAngularBasis L l`. -/
def polarLaurent (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin L, sinLaurent (2 * L) (2 * j + 1) ((2 * (j : ℝ) + 1) * angularConversion L l j) i

/-- The coefficients of the `θ` derivative of `polarAngularBasis L l`. -/
def polarDerivLaurent (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin L, cosLaurent (2 * L) (2 * j + 1) ((2 * (j : ℝ) + 1) ^ 2 * angularConversion L l j) i

/-- The coefficients of `cos θ · polarAngularBasis L l θ / sin θ`. -/
def polarQuotientLaurent (l : Fin L) (i : ℕ) : ℝ :=
  ∑ j : Fin L, (2 * (j : ℝ) + 1) * angularConversion L l j *
    (cosLaurent (2 * L) (2 * j + 1) 1 i +
      ∑ k ∈ range j, cosLaurent (2 * L) (2 * k + 1) 2 i)

/-- The coefficients of `sin ((2l+2)θ)`. -/
def swirlLaurent (l : Fin L) : ℕ → ℝ := sinLaurent (2 * L) (2 * l + 2) 1

/-- The coefficients of `(2l+2) cos ((2l+2)θ)`. -/
def swirlDerivLaurent (l : Fin L) : ℕ → ℝ := cosLaurent (2 * L) (2 * l + 2) (2 * (l : ℝ) + 2)

/-- The coefficients of `cos θ sin ((2l+2)θ) / sin θ`. -/
def swirlQuotientLaurent (l : Fin L) (i : ℕ) : ℝ :=
  ∑ k ∈ range (l + 1), (cosLaurent (2 * L) (2 * k) 1 i + cosLaurent (2 * L) (2 * k + 2) 1 i)

/-- The coefficients of `cos ((2l+1)θ)`. -/
def pressureLaurent (l : Fin L) : ℕ → ℝ := cosLaurent (2 * L) (2 * l + 1) 1

variable {L}

private theorem odd_le (j : Fin L) : 2 * (j : ℕ) + 1 ≤ 2 * L := by omega

/-- The scalar angular Laurent row evaluates to the odd-sector scalar angular basis. -/
theorem laurentCos_scalarLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (scalarLaurent L l) θ = scalarAngularBasis L l θ := by
  rw [show scalarLaurent L l = fun i ↦ ∑ j : Fin L,
      cosLaurent (2 * L) (2 * j + 1) (angularConversion L l j) i from rfl, laurentCos_sum,
    scalarAngularBasis]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [laurentCos_cosLaurent (odd_le j)]
  push_cast
  ring_nf

/-- The polar angular Laurent row evaluates to the odd-sector polar angular basis. -/
theorem laurentSin_polarLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (polarLaurent L l) θ = polarAngularBasis L l θ := by
  rw [show polarLaurent L l = fun i ↦ ∑ j : Fin L, sinLaurent (2 * L) (2 * j + 1)
      ((2 * (j : ℝ) + 1) * angularConversion L l j) i from rfl, laurentSin_sum,
    polarAngularBasis]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [laurentSin_sinLaurent (odd_le j)]
  push_cast
  ring_nf

/-- The polar-derivative Laurent row evaluates to the odd cosine modes weighted by their squared
frequencies. -/
theorem laurentCos_polarDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (polarDerivLaurent L l) θ =
      ∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 * angularConversion L l j *
        Real.cos ((2 * (j : ℝ) + 1) * θ) := by
  rw [show polarDerivLaurent L l = fun i ↦ ∑ j : Fin L, cosLaurent (2 * L) (2 * j + 1)
      ((2 * (j : ℝ) + 1) ^ 2 * angularConversion L l j) i from rfl, laurentCos_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [laurentCos_cosLaurent (odd_le j)]
  push_cast
  ring_nf

/-- The polar functions have the derivative `∑_j (2j+1)² c_{lj} cos ((2j+1)θ)`. -/
theorem hasDerivAt_polarAngularBasis (l : Fin L) (θ : ℝ) :
    HasDerivAt (polarAngularBasis L l) (laurentCos (2 * L) (polarDerivLaurent L l) θ) θ := by
  rw [laurentCos_polarDerivLaurent]
  have h := HasDerivAt.sum (u := univ) (fun (j : Fin L) _ ↦
    (((hasDerivAt_id θ).const_mul (2 * (j : ℝ) + 1)).sin.const_mul
      ((2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ))))
  convert h using 1
  · ext t
    simp only [polarAngularBasis, Finset.sum_apply, id_eq]
  · refine sum_congr rfl fun j _ ↦ ?_
    simp only [id_eq]
    ring

/-- The swirl Laurent row evaluates to the sine mode of frequency `2l + 2`. -/
theorem laurentSin_swirlLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (swirlLaurent L l) θ = Real.sin ((2 * (l : ℝ) + 2) * θ) := by
  have hl := l.isLt
  rw [swirlLaurent, laurentSin_sinLaurent (by omega), one_mul]
  push_cast
  ring_nf

/-- The swirl-derivative Laurent row evaluates to `(2l + 2) cos((2l + 2)θ)`. -/
theorem laurentCos_swirlDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (swirlDerivLaurent L l) θ =
      (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) := by
  have hl := l.isLt
  rw [swirlDerivLaurent, laurentCos_cosLaurent (by omega)]
  push_cast
  ring_nf

/-- The pressure Laurent row evaluates to the cosine mode of frequency `2l + 1`. -/
theorem laurentCos_pressureLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (pressureLaurent L l) θ = Real.cos ((2 * (l : ℝ) + 1) * θ) := by
  rw [pressureLaurent, laurentCos_cosLaurent (odd_le l), one_mul]
  push_cast
  ring_nf

/-- `2 sin θ ∑_{k ≤ l} cos ((2k+1)θ) = sin ((2l+2)θ)`. -/
theorem two_mul_sin_mul_sum_cos (l : ℕ) (θ : ℝ) :
    2 * Real.sin θ * ∑ k ∈ range (l + 1), Real.cos ((2 * (k : ℝ) + 1) * θ) =
      Real.sin ((2 * (l : ℝ) + 2) * θ) := by
  induction l with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, CharP.cast_eq_zero, mul_zero]
    rw [show (2 : ℝ) * θ = θ + θ by ring, Real.sin_add]
    ring_nf
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    set A := (2 * (n : ℝ) + 2) * θ
    rw [show (2 * ((n : ℝ) + 1) + 2) * θ = A + 2 * θ by ring,
      show (2 * ((n : ℝ) + 1) + 1) * θ = A + θ by ring, Real.sin_add,
      Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-2 * Real.sin A) * Real.sin_sq_add_cos_sq θ

/-- Multiplying the swirl-quotient Laurent evaluation by `sin θ` gives `cos θ` times the swirl sine
mode, including at the endpoints. -/
theorem laurentCos_swirlQuotientLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (swirlQuotientLaurent L l) θ * Real.sin θ =
      Real.cos θ * Real.sin ((2 * (l : ℝ) + 2) * θ) := by
  have hl := l.isLt
  rw [show swirlQuotientLaurent L l = fun i ↦ ∑ k ∈ range (l + 1),
      (cosLaurent (2 * L) (2 * k) 1 i + cosLaurent (2 * L) (2 * k + 2) 1 i) from rfl,
    laurentCos_sum, ← two_mul_sin_mul_sum_cos, sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [show (fun i ↦ cosLaurent (2 * L) (2 * k) 1 i + cosLaurent (2 * L) (2 * k + 2) 1 i) =
    cosLaurent (2 * L) (2 * k) 1 + cosLaurent (2 * L) (2 * k + 2) 1 from rfl, laurentCos_add,
    laurentCos_cosLaurent (by omega), laurentCos_cosLaurent (by omega)]
  push_cast
  set x := (2 * (k : ℝ) + 1) * θ
  rw [show 2 * (k : ℝ) * θ = x - θ by ring, show (2 * (k : ℝ) + 2) * θ = x + θ by ring,
    Real.cos_sub, Real.cos_add]
  ring

/-- `sin θ (cos ((2j+1)θ) + 2 ∑_{k<j} cos ((2k+1)θ)) = cos θ sin ((2j+1)θ)`. -/
theorem sin_mul_cos_add_sum (j : ℕ) (θ : ℝ) :
    Real.sin θ * (Real.cos ((2 * (j : ℝ) + 1) * θ) +
      ∑ k ∈ range j, 2 * Real.cos ((2 * (k : ℝ) + 1) * θ)) =
      Real.cos θ * Real.sin ((2 * (j : ℝ) + 1) * θ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul, range_zero, sum_empty,
      add_zero]
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have h := two_mul_sin_mul_sum_cos n θ
    rw [mul_add, show Real.sin θ * ∑ k ∈ range (n + 1), 2 * Real.cos ((2 * (k : ℝ) + 1) * θ) =
      2 * Real.sin θ * ∑ k ∈ range (n + 1), Real.cos ((2 * (k : ℝ) + 1) * θ) by
        rw [← mul_sum]; ring, h]
    push_cast
    set B := (2 * (n : ℝ) + 2) * θ
    rw [show (2 * ((n : ℝ) + 1) + 1) * θ = B + θ by ring, Real.cos_add, Real.sin_add]
    linear_combination (-Real.sin B) * Real.sin_sq_add_cos_sq θ

/-- Multiplying the polar-quotient Laurent evaluation by `sin θ` gives `cos θ` times the polar
angular basis. -/
theorem laurentCos_polarQuotientLaurent (l : Fin L) (θ : ℝ) :
    laurentCos (2 * L) (polarQuotientLaurent L l) θ * Real.sin θ =
      Real.cos θ * polarAngularBasis L l θ := by
  rw [show polarQuotientLaurent L l = fun i ↦ ∑ j : Fin L, (2 * (j : ℝ) + 1) *
      angularConversion L l j * (cosLaurent (2 * L) (2 * j + 1) 1 i +
        ∑ k ∈ range j, cosLaurent (2 * L) (2 * k + 1) 2 i) from rfl, laurentCos_sum,
    polarAngularBasis, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj := j.isLt
  rw [laurentCos_smul, show (fun i ↦ cosLaurent (2 * L) (2 * j + 1) 1 i +
      ∑ k ∈ range j, cosLaurent (2 * L) (2 * k + 1) 2 i) =
      cosLaurent (2 * L) (2 * j + 1) 1 + (fun i ↦ ∑ k ∈ range j,
        cosLaurent (2 * L) (2 * k + 1) 2 i) from rfl, laurentCos_add, laurentCos_sum,
    laurentCos_cosLaurent (odd_le j),
    sum_congr rfl fun k hk ↦ laurentCos_cosLaurent (T := 2 * L) (f := 2 * k + 1)
      (by rw [mem_range] at hk; omega) 2 θ]
  have h := sin_mul_cos_add_sum j θ
  push_cast at h ⊢
  linear_combination (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ) * h

/-! ### Symmetry and parity of the rows -/

/-- The scalar angular Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_scalarLaurent (l : Fin L) : IsLaurentSymm (2 * L) (scalarLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The scalar angular Laurent row is supported on odd slots. -/
theorem hasLaurentParity_scalarLaurent (l : Fin L) : HasLaurentParity 1 (scalarLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

/-- The polar angular Laurent row is antisymmetric about the window center. -/
theorem isLaurentAnti_polarLaurent (l : Fin L) : IsLaurentAnti (2 * L) (polarLaurent L l) :=
  isLaurentAnti_sum _ fun _ _ ↦ isLaurentAnti_sinLaurent _ _ _

/-- The polar angular Laurent row is supported on odd slots. -/
theorem hasLaurentParity_polarLaurent (l : Fin L) : HasLaurentParity 1 (polarLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_sinLaurent_of (by omega) _

/-- The polar-derivative Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_polarDerivLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (polarDerivLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _

/-- The polar-derivative Laurent row is supported on odd slots. -/
theorem hasLaurentParity_polarDerivLaurent (l : Fin L) :
    HasLaurentParity 1 (polarDerivLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _

/-- The polar-quotient Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_polarQuotientLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (polarQuotientLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦ ((isLaurentSymm_cosLaurent _ _ _).add
    (isLaurentSymm_sum _ fun _ _ ↦ isLaurentSymm_cosLaurent _ _ _)).smul _

/-- The polar-quotient Laurent row is supported on odd slots. -/
theorem hasLaurentParity_polarQuotientLaurent (l : Fin L) :
    HasLaurentParity 1 (polarQuotientLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦ ((hasLaurentParity_cosLaurent_of (by omega) _).add
    (hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_cosLaurent_of (by omega) _)).smul _

/-- The swirl Laurent row is antisymmetric about the window center. -/
theorem isLaurentAnti_swirlLaurent (l : Fin L) : IsLaurentAnti (2 * L) (swirlLaurent L l) :=
  isLaurentAnti_sinLaurent _ _ _

/-- The swirl Laurent row is supported on even slots. -/
theorem hasLaurentParity_swirlLaurent (l : Fin L) : HasLaurentParity 0 (swirlLaurent L l) :=
  hasLaurentParity_sinLaurent_of (by omega) _

/-- The swirl-derivative Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_swirlDerivLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (swirlDerivLaurent L l) :=
  isLaurentSymm_cosLaurent _ _ _

/-- The swirl-derivative Laurent row is supported on even slots. -/
theorem hasLaurentParity_swirlDerivLaurent (l : Fin L) :
    HasLaurentParity 0 (swirlDerivLaurent L l) :=
  hasLaurentParity_cosLaurent_of (by omega) _

/-- The swirl-quotient Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_swirlQuotientLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (swirlQuotientLaurent L l) :=
  isLaurentSymm_sum _ fun _ _ ↦
    (isLaurentSymm_cosLaurent _ _ _).add (isLaurentSymm_cosLaurent _ _ _)

/-- The swirl-quotient Laurent row is supported on even slots. -/
theorem hasLaurentParity_swirlQuotientLaurent (l : Fin L) :
    HasLaurentParity 0 (swirlQuotientLaurent L l) :=
  hasLaurentParity_sum _ fun _ _ ↦
    (hasLaurentParity_cosLaurent_of (by omega) _).add (hasLaurentParity_cosLaurent_of (by omega) _)

/-- The pressure Laurent row is symmetric about the window center. -/
theorem isLaurentSymm_pressureLaurent (l : Fin L) :
    IsLaurentSymm (2 * L) (pressureLaurent L l) :=
  isLaurentSymm_cosLaurent _ _ _

/-- The pressure Laurent row is supported on odd slots. -/
theorem hasLaurentParity_pressureLaurent (l : Fin L) :
    HasLaurentParity 1 (pressureLaurent L l) :=
  hasLaurentParity_cosLaurent_of (by omega) _

end NavierStokes.Nonuniqueness.FiniteRank
