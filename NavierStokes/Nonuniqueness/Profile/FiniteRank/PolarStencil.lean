/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Candidate
public import NavierStokes.Nonuniqueness.Profile.PolarStencil

/-!
# The polar overwrite of a decaying field as a three-term stencil

The overwritten polar coefficients of a decaying field are
`-(6 c_m + (2m+1) c_{m-1} - (2m+3) c_{m+1}) / (4 (2l+2)(2l+3))` with the radial column
`c = radial (·) l`, extended by zero outside the modes, and the middle term only for `m ≥ 1`
(`DecayingCoefficients.overwrittenPolar_eq_stencil`): the even-sine stencil `div_mat(M, "00")`
has the entries `3/2`, `(2k+3)/4` and `-(2k+1)/4` in column `k`. Integer radial numerators
therefore give the polar numerators `-(6 c_m + (2m+1) c_{m-1} - (2m+3) c_{m+1})` over the
common denominator `4 μ_l`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.SpectralProfile.CompactifiedTrig (radialExtend)
open Finset

variable {M L : ℕ}

private theorem sum_single_apply (c : Fin M → ℝ) (g : Fin M → Fin (M + 1)) (m : Fin (M + 1))
    (i : ℕ) (hg : ∀ k : Fin M, c k ≠ 0 → (g k = m ↔ k.val = i)) :
    ∑ k : Fin M, c k * (Pi.single (g k) (1 : ℝ) : Fin (M + 1) → ℝ) m = radialExtend c i := by
  have hterm : ∀ k : Fin M, k.val ≠ i →
      c k * (Pi.single (g k) (1 : ℝ) : Fin (M + 1) → ℝ) m = 0 := by
    intro k hk
    by_cases hc : c k = 0
    · simp [hc]
    · have : g k ≠ m := fun e ↦ hk ((hg k hc).mp e)
      simp [Ne.symm this]
  unfold radialExtend
  split_ifs with h
  · rw [sum_eq_single ⟨i, h⟩ (fun k _ hk ↦ hterm k fun e ↦ hk (Fin.ext e)) (by simp)]
    by_cases hc : c ⟨i, h⟩ = 0
    · simp [hc]
    · have : g ⟨i, h⟩ = m := (hg _ hc).mpr rfl
      simp [this]
  · exact sum_eq_zero fun k _ ↦ hterm k fun e ↦ h (e ▸ k.isLt)

/-- The even-sine divergence coefficients as a three-term stencil. -/
theorem divergenceCoefficients_evenSineBranch_apply (c : Fin M → ℝ) (m : Fin (M + 1)) :
    Eigenpair.divergenceCoefficients evenSineBranch c m = 3 / 2 * radialExtend c m +
      (if 1 ≤ (m : ℕ) then (2 * (m : ℝ) + 1) / 4 * radialExtend c (m - 1) else 0) -
      (2 * (m : ℝ) + 3) / 4 * radialExtend c (m + 1) := by
  set δ : Fin (M + 1) → ℝ := fun g ↦ (Pi.single g (1 : ℝ) : Fin (M + 1) → ℝ) m
  have h1 : ∑ k : Fin M, c k * δ k.castSucc = radialExtend c m :=
    sum_single_apply c Fin.castSucc m m fun k _ ↦ by rw [Fin.ext_iff, Fin.val_castSucc]
  have h2 : ∑ k : Fin M, c k * ((2 * (k : ℝ) + 3) / 4) * δ k.succ =
      if 1 ≤ (m : ℕ) then (2 * (m : ℝ) + 1) / 4 * radialExtend c (m - 1) else 0 := by
    split_ifs with hm
    · rw [sum_single_apply (fun k ↦ c k * ((2 * (k : ℝ) + 3) / 4)) Fin.succ m (m - 1)
        fun k _ ↦ by rw [Fin.ext_iff, Fin.val_succ]; omega]
      unfold radialExtend
      split_ifs with h
      · have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
        simp only [this]
        ring
      · rw [mul_zero]
    · refine sum_eq_zero fun k _ ↦ ?_
      have : k.succ ≠ m := fun e ↦ hm (by rw [← e, Fin.val_succ]; omega)
      simp [δ, Ne.symm this]
  have h3 : ∑ k : Fin M, c k * (if (k : ℕ) = 0 then 0 else (2 * (k : ℝ) + 1) / 4) *
      δ (lowerRadialIndex k) = (2 * (m : ℝ) + 3) / 4 * radialExtend c (m + 1) := by
    rw [sum_single_apply (fun k ↦ c k * (if (k : ℕ) = 0 then 0 else (2 * (k : ℝ) + 1) / 4))
      lowerRadialIndex m (m + 1) fun k hk ↦ by
        have hk0 : k.val ≠ 0 := fun e ↦ hk (by simp [e])
        simp only [lowerRadialIndex, Fin.ext_iff]
        omega]
    unfold radialExtend
    split_ifs with h
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · rw [mul_zero]
  unfold Eigenpair.divergenceCoefficients Eigenpair.divergenceColumn
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hup : ∀ k : Fin M, upperCoefficient evenSineBranch k = (2 * (k : ℝ) + 3) / 4 := by
    intro k; simp [upperCoefficient, evenSineBranch]
  have hlow : ∀ k : Fin M, lowerCoefficient evenSineBranch k =
      if (k : ℕ) = 0 then 0 else (2 * (k : ℝ) + 1) / 4 := by
    intro k; simp [lowerCoefficient, evenSineBranch]
  simp only [hup, hlow]
  calc _ = 3 / 2 * ∑ k : Fin M, c k * δ k.castSucc +
        ∑ k : Fin M, c k * ((2 * (k : ℝ) + 3) / 4) * δ k.succ -
        ∑ k : Fin M, c k * (if (k : ℕ) = 0 then 0 else (2 * (k : ℝ) + 1) / 4) *
          δ (lowerRadialIndex k) := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ ↦ by simp only [δ]; ring
    _ = _ := by rw [h1, h2, h3]

/-- The overwritten polar coefficients of a decaying field as a three-term stencil of its radial
column over `4 μ_l`. -/
theorem DecayingCoefficients.overwrittenPolar_eq_stencil (B : DecayingCoefficients M L)
    (m : Fin (M + 1)) (l : Fin L) :
    B.overwrittenPolar m l = -(6 * radialExtend (fun k ↦ B.radial k l) m +
      (if 1 ≤ (m : ℕ) then (2 * (m : ℝ) + 1) * radialExtend (fun k ↦ B.radial k l) (m - 1)
        else 0) -
      (2 * (m : ℝ) + 3) * radialExtend (fun k ↦ B.radial k l) (m + 1)) /
        (4 * evenAngularEigenvalue l) := by
  have hμ : evenAngularEigenvalue l ≠ 0 := by unfold evenAngularEigenvalue; positivity
  rw [DecayingCoefficients.overwrittenPolar, evenSinePolarCoefficients, Pi.smul_apply,
    smul_eq_mul, divergenceCoefficients_evenSineBranch_apply]
  field_simp
  split_ifs <;> ring

end NavierStokes.Nonuniqueness.FiniteRank
