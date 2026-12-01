/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.DecayingTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2BlockMoments

/-!
# Moments of the physical velocity tables of a decaying field

The physical tables `cos β · Uᵢ` of a decaying field (`DecayingCoefficients.physTrig`) have the
coefficients `(c_i + c_(i-1)) / 2` at the odd `β` frequencies `2i + 1`, where `c_m` are the
coefficients of `Uᵢ` at `sin ((2m + 2) β)` (`coeffN_radialTable`, `coeffN_polarTable`,
`coeffN_swirlTable`), which gives their moments as finite sums (`moment_physTrig_radial`,
`moment_physTrig_polar`, `moment_physTrig_swirl`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Finset PDE.Analysis PDE.Analysis.TrigPoly2 NavierStokes.SpectralProfile

variable {M L : ℕ}

namespace DecayingTrig

/-- The coefficient of `sin ((2m + 2) β) cos (T θ)` of a radial table. -/
def radialEvenArray (a : Fin M → Fin L → ℝ) (m T : ℕ) : ℝ :=
  if h : m < M ∧ T % 2 = 0 ∧ T / 2 < L + 1 then
    ∑ l : Fin L, a ⟨m, h.1⟩ l * (evenAngularConversion L l ⟨T / 2, h.2.2⟩ : ℝ)
  else 0

/-- The coefficient of `sin ((2m + 2) β) sin (T θ)` of a polar table. -/
def polarEvenArray (a : Fin (M + 1) → Fin L → ℝ) (m T : ℕ) : ℝ :=
  if h : m < M + 1 ∧ T % 2 = 0 ∧ T / 2 < L + 1 then
    ∑ l : Fin L, a ⟨m, h.1⟩ l * (2 * ((T / 2 : ℕ) : ℝ) *
      (evenAngularConversion L l ⟨T / 2, h.2.2⟩ : ℝ))
  else 0

/-- The coefficient of `sin ((2m + 2) β) sin (T θ)` of a swirl table. -/
def swirlEvenArray (a : Fin M → Fin L → ℝ) (m T : ℕ) : ℝ :=
  if h : m < M ∧ T % 2 = 1 ∧ T / 2 < L then a ⟨m, h.1⟩ ⟨T / 2, h.2.2⟩ else 0

private theorem sum_monomial_even_coeffN {K₀ : ℕ} (f : Fin K₀ → Fin (L + 1) → ℝ) (I₀ J₀ : Fin 2)
    (hK : 2 * K₀ ≤ 2 * M + 2) (I J : Fin 2) (K T : ℕ) :
    (∑ m : Fin K₀, ∑ j : Fin (L + 1), monomial (Mβ := 2 * M + 2) (Mθ := 2 * L) I₀ J₀
      ⟨2 * m + 2, by omega⟩ ⟨2 * j, by omega⟩ (f m j)).coeffN I J K T =
    if h : I = I₀ ∧ J = J₀ ∧ K % 2 = 0 ∧ 2 ≤ K ∧ K / 2 - 1 < K₀ ∧ T % 2 = 0 ∧ T / 2 < L + 1
    then f ⟨K / 2 - 1, h.2.2.2.2.1⟩ ⟨T / 2, h.2.2.2.2.2.2⟩ else 0 := by
  simp only [coeffN_sum, coeffN_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨K / 2 - 1, h.2.2.2.2.1⟩ fun m hm ↦ sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hm]
    rw [Fintype.sum_eq_single ⟨T / 2, h.2.2.2.2.2.2⟩ fun j hj ↦ by
      rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hj]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h.1, h.2.1, by simp; omega, by simp; omega⟩ hn]
  · exact sum_eq_zero fun m _ ↦ sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]
      intro hk
      obtain ⟨hI, hJ, hk1, hk2⟩ := hk
      have hm := m.isLt
      have hj := j.isLt
      rw [Fin.val_mk] at hk1 hk2
      exact absurd ⟨hI, hJ, by omega, by omega, by omega, by omega, by omega⟩ h

/-- Radial coefficients occur only in sine β/cosine θ modes with even positive β frequency, where
they equal the radial converted array. -/
theorem coeffN_radialTable (a : Fin M → Fin L → ℝ) (I J : Fin 2) (K T : ℕ) :
    (radialTable a).coeffN I J K T =
      if I = 1 ∧ J = 0 ∧ K % 2 = 0 ∧ 2 ≤ K then radialEvenArray a (K / 2 - 1) T else 0 := by
  unfold radialTable
  rw [coeffN_sum, sum_congr rfl fun l _ ↦ sum_monomial_even_coeffN
    (fun m j ↦ a m l * (evenAngularConversion L l j : ℝ)) 1 0 (by omega) I J K T]
  unfold radialEvenArray
  by_cases h : I = 1 ∧ J = 0 ∧ K % 2 = 0 ∧ 2 ≤ K
  · rw [ite_eq_left h]
    by_cases h' : K / 2 - 1 < M ∧ T % 2 = 0 ∧ T / 2 < L + 1
    · rw [dite_eq_left h']
      exact sum_congr rfl fun l _ ↦ by
        rw [dite_eq_left ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h'⟩]
    · rw [dite_eq_right h']
      exact sum_eq_zero fun l _ ↦ by
        rw [dite_eq_right fun hh ↦ h' ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun l _ ↦ by
      rw [dite_eq_right fun hh ↦ h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩]

/-- Polar coefficients occur only in sine β/sine θ modes with even positive β frequency, where they
equal the polar converted array. -/
theorem coeffN_polarTable (a : Fin (M + 1) → Fin L → ℝ) (I J : Fin 2) (K T : ℕ) :
    (polarTable a).coeffN I J K T =
      if I = 1 ∧ J = 1 ∧ K % 2 = 0 ∧ 2 ≤ K then polarEvenArray a (K / 2 - 1) T else 0 := by
  unfold polarTable
  rw [coeffN_sum, sum_congr rfl fun l _ ↦ sum_monomial_even_coeffN
    (fun m j ↦ a m l * (2 * ((j : ℕ) : ℝ) * (evenAngularConversion L l j : ℝ))) 1 1
    (by omega) I J K T]
  unfold polarEvenArray
  by_cases h : I = 1 ∧ J = 1 ∧ K % 2 = 0 ∧ 2 ≤ K
  · rw [ite_eq_left h]
    by_cases h' : K / 2 - 1 < M + 1 ∧ T % 2 = 0 ∧ T / 2 < L + 1
    · rw [dite_eq_left h']
      exact sum_congr rfl fun l _ ↦ by
        rw [dite_eq_left ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h'⟩]
    · rw [dite_eq_right h']
      exact sum_eq_zero fun l _ ↦ by
        rw [dite_eq_right fun hh ↦ h' ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun l _ ↦ by
      rw [dite_eq_right fun hh ↦ h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩]

/-- Swirl coefficients occur only in sine β/sine θ modes with even positive β frequency, where they
equal the swirl converted array. -/
theorem coeffN_swirlTable (a : Fin M → Fin L → ℝ) (I J : Fin 2) (K T : ℕ) :
    (swirlTable a).coeffN I J K T =
      if I = 1 ∧ J = 1 ∧ K % 2 = 0 ∧ 2 ≤ K then swirlEvenArray a (K / 2 - 1) T else 0 := by
  unfold swirlTable swirlEvenArray
  simp only [coeffN_sum, coeffN_monomial]
  by_cases h : I = 1 ∧ J = 1 ∧ K % 2 = 0 ∧ 2 ≤ K
  · rw [ite_eq_left h]
    by_cases h' : K / 2 - 1 < M ∧ T % 2 = 1 ∧ T / 2 < L
    · rw [dite_eq_left h']
      rw [Fintype.sum_eq_single ⟨K / 2 - 1, h'.1⟩ fun m hm ↦ sum_eq_zero fun l _ ↦ by
        rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hm]
      rw [Fintype.sum_eq_single ⟨T / 2, h'.2.2⟩ fun l hl ↦ by
        rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hl]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h.1, h.2.1, by simp; omega, by simp; omega⟩ hn]
    · rw [dite_eq_right h']
      exact sum_eq_zero fun m _ ↦ sum_eq_zero fun l _ ↦ by
        rw [ite_eq_right_iff]
        intro hk
        obtain ⟨-, -, hk1, hk2⟩ := hk
        have hm := m.isLt
        have hl := l.isLt
        rw [Fin.val_mk] at hk1 hk2
        exact absurd ⟨by omega, by omega, by omega⟩ h'
  · rw [ite_eq_right h]
    exact sum_eq_zero fun m _ ↦ sum_eq_zero fun l _ ↦ by
      rw [ite_eq_right_iff]
      intro hk
      obtain ⟨hI, hJ, hk1, -⟩ := hk
      have hm := m.isLt
      rw [Fin.val_mk] at hk1
      exact absurd ⟨hI, hJ, by omega, by omega⟩ h

end DecayingTrig

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- The physical velocity tables `cos β · Uᵢ`. -/
def physTrig (i : Fin 3) : TrigPoly2 (1 + (2 * M + 2)) (0 + 2 * L) ℝ :=
  (cosβ : TrigPoly2 1 0 ℝ).mul (B.velocityTrig i)

/-- The physical-component table evaluates to `cos β` times the corresponding velocity table. -/
theorem eval_physTrig (i : Fin 3) (β θ : ℝ) :
    (B.physTrig i).eval β θ = Real.cos β * (B.velocityTrig i).eval β θ := by
  simp [physTrig, eval_mul]

private theorem moment_physTrig_of {i : Fin 3} (I₀ J₀ : Fin 2) (g : ℕ → ℕ → ℝ)
    (hp : ∀ I J K T, (B.velocityTrig i).coeffN I J K T =
      if I = I₀ ∧ J = J₀ ∧ K % 2 = 0 ∧ 2 ≤ K then g (K / 2 - 1) T else 0) (a b : ℕ) :
    (B.physTrig i).moment a b = ∑ m ∈ range (M + 1 + 1), ∑ T ∈ range (2 * L + 1),
      |(g m T + (if 1 ≤ m then g (m - 1) T else 0)) / 2| * ((2 * m + 1 : ℕ) : ℝ) ^ a *
        (T : ℝ) ^ b :=
  moment_cosβ_mul_of_evenBlock (B.velocityTrig i) (by ring) I₀ J₀ g hp a b

/-- The radial physical moment sums absolute adjacent converted coefficients, divided by two and
weighted by the odd β and θ frequencies. -/
theorem moment_physTrig_radial (a b : ℕ) :
    (B.physTrig 0).moment a b = ∑ m ∈ range (M + 1 + 1), ∑ T ∈ range (2 * L + 1),
      |(DecayingTrig.radialEvenArray B.radial m T + (if 1 ≤ m then
        DecayingTrig.radialEvenArray B.radial (m - 1) T else 0)) / 2| *
          ((2 * m + 1 : ℕ) : ℝ) ^ a * (T : ℝ) ^ b :=
  B.moment_physTrig_of (i := 0) 1 0 _
    (fun I J K T ↦ DecayingTrig.coeffN_radialTable B.radial I J K T) a b

/-- The polar physical moment sums absolute adjacent converted coefficients, with the zero-index
predecessor omitted. -/
theorem moment_physTrig_polar (a b : ℕ) :
    (B.physTrig 1).moment a b = ∑ m ∈ range (M + 1 + 1), ∑ T ∈ range (2 * L + 1),
      |(DecayingTrig.polarEvenArray B.overwrittenPolar m T + (if 1 ≤ m then
        DecayingTrig.polarEvenArray B.overwrittenPolar (m - 1) T else 0)) / 2| *
          ((2 * m + 1 : ℕ) : ℝ) ^ a * (T : ℝ) ^ b :=
  B.moment_physTrig_of (i := 1) 1 1 _
    (fun I J K T ↦ DecayingTrig.coeffN_polarTable B.overwrittenPolar I J K T) a b

/-- The swirl physical moment sums absolute adjacent converted coefficients with the corresponding
odd β and θ frequency weights. -/
theorem moment_physTrig_swirl (a b : ℕ) :
    (B.physTrig 2).moment a b = ∑ m ∈ range (M + 1 + 1), ∑ T ∈ range (2 * L + 1),
      |(DecayingTrig.swirlEvenArray B.swirl m T + (if 1 ≤ m then
        DecayingTrig.swirlEvenArray B.swirl (m - 1) T else 0)) / 2| *
          ((2 * m + 1 : ℕ) : ℝ) ^ a * (T : ℝ) ^ b :=
  B.moment_physTrig_of (i := 2) 1 1 _
    (fun I J K T ↦ DecayingTrig.coeffN_swirlTable B.swirl I J K T) a b

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
