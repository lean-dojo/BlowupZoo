/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms

/-!
# Row coefficients in the odd cosines

The column-dependent radial family `κ_m` (first column) and `κ_m - κ_{m+1}` (later columns) of
`oddModeOf κ` is a family in `κ` alone after a summation by parts of the coefficients:
`∑_{m<N} a_m (κ_m - κ_{m+1}) = ∑_{m ≤ N} (a_m - a_{m-1}) κ_m` (`cFormOf`,
`sum_mul_oddModeOf_eq`). The polar coefficients are the overwrite `-(2μ_l)⁻¹ D a` of the radial
column with the integer stencil `D` of `polarStencil` (`two_mul_sum_oddDivergenceColumnOf`), so
every row coefficient of an odd field is a sum `∑_m d_m κ_m(β)` with coefficients `d` read from
the stored arrays by integer operations (`radialRowOf_eq_cForm`, `polarRowOf_eq_cForm`,
`swirlRowOf_eq_cForm`). The weighted transform is a combination of three odd cosines
(`cosModeWeighted_eq`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Finset
open NavierStokes.SpectralProfile (lowerRadialIndex)
open OddTrig (oddDivergenceColumnOf)

/-- A column extended by zero: `a_m` for `m < N`, else `0`. -/
def extCol {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : ℝ := if h : m < N then a ⟨m, h⟩ else 0

/-- The predecessor `a_{m-1}` of a column, `0` at `m = 0`. -/
def predCol {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : ℝ := if 0 < m then extCol a (m - 1) else 0

/-- The coefficients of a column in the family `κ`: the column itself for `l = 0`, its
differences `a_m - a_{m-1}` (with `a_{-1} = a_N = 0`) otherwise. -/
def cFormOf {N : ℕ} (l : ℕ) (a : Fin N → ℝ) (m : ℕ) : ℝ :=
  if l = 0 then extCol a m else extCol a m - predCol a m

private theorem sum_fin_eq_sum_extCol {N : ℕ} (a : Fin N → ℝ) (g : ℕ → ℝ) :
    ∑ m : Fin N, a m * g m = ∑ m ∈ range N, extCol a m * g m := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ extCol a m * g m)]
  exact sum_congr rfl fun m _ ↦ by rw [extCol, dite_eq_left m.isLt]

/-- Summation by parts of the column-dependent family. -/
theorem sum_mul_oddModeOf_eq {N : ℕ} (κ : ℕ → ℝ → ℝ) (l : ℕ) (a : Fin N → ℝ) (β : ℝ) :
    ∑ m : Fin N, a m * oddModeOf κ l m β = ∑ m ∈ range (N + 1), cFormOf l a m * κ m β := by
  have hlast : extCol a N = 0 := by rw [extCol, dite_eq_right (lt_irrefl N)]
  by_cases hl : l = 0
  · simp only [oddModeOf, cFormOf, hl, ↓reduceIte]
    rw [sum_fin_eq_sum_extCol a (fun m ↦ κ m β), sum_range_succ, hlast, zero_mul, add_zero]
  · simp only [oddModeOf, cFormOf, hl, ↓reduceIte]
    rw [sum_fin_eq_sum_extCol a (fun m ↦ κ m β - κ (m + 1) β)]
    simp only [sub_mul, sum_sub_distrib, mul_sub]
    rw [sum_range_succ (fun m ↦ extCol a m * κ m β), hlast, zero_mul, add_zero,
      sum_range_succ' (fun m ↦ predCol a m * κ m β)]
    simp only [predCol, lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos,
      Nat.add_sub_cancel]

/-- The doubled stencil of the polar overwrite: `2 (D a)_m = c a_m + d_{m-1} a_{m-1} -
(m+1) a_{m+1}` with `c = 3, d_k = k + 1` in the first column and `c = 4, d_k = k + 2` later. -/
def polarStencil {N : ℕ} (l : ℕ) (a : Fin N → ℝ) (m : ℕ) : ℝ :=
  (if l = 0 then 3 else 4) * extCol a m +
    ((m : ℝ) - 1 + if l = 0 then 1 else 2) * predCol a m - ((m : ℝ) + 1) * extCol a (m + 1)

/-- A sum `∑_k a_k [m = σ k]` over the indices `k` with `σ k = m` that has at most one term. -/
private theorem sum_mul_single_eq {N : ℕ} (a : Fin N → ℝ) (c : Fin N → ℝ) (σ : Fin N → ℕ)
    (m : ℕ) (k₀ : ℕ) (hσ : ∀ k : Fin N, σ k = m ↔ (k : ℕ) = k₀) :
    ∑ k : Fin N, a k * (c k * if m = σ k then 1 else 0) =
      if h : k₀ < N then a ⟨k₀, h⟩ * c ⟨k₀, h⟩ else 0 := by
  by_cases h : k₀ < N
  · rw [dite_eq_left h, sum_eq_single ⟨k₀, h⟩]
    · rw [ite_eq_left ((hσ ⟨k₀, h⟩).mpr rfl).symm]
      ring
    · intro k _ hk
      rw [ite_eq_right (fun (hm : m = σ k) ↦ hk (Fin.ext ((hσ k).mp hm.symm))), mul_zero, mul_zero]
    · simp
  · rw [dite_eq_right h]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right (fun (hm : m = σ k) ↦ h (((hσ k).mp hm.symm) ▸ k.isLt)), mul_zero, mul_zero]

/-- The doubled divergence stencil of a column. -/
theorem two_mul_sum_oddDivergenceColumnOf {N : ℕ} (l : ℕ) (a : Fin N → ℝ) (m : Fin (N + 1)) :
    2 * (∑ k, a k • oddDivergenceColumnOf (R := ℝ) l k) m = polarStencil l a m := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oddDivergenceColumnOf, Pi.add_apply,
    Pi.sub_apply, Pi.single_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, lowerRadialIndex]
  have hlow : ∀ k : Fin N, a k * ((k : ℝ) / 2 * if (m : ℕ) = (k : ℕ) - 1 then 1 else 0) =
      a k * ((k : ℝ) / 2 * if (m : ℕ) = (if (k : ℕ) = 0 then N + 1 else (k : ℕ) - 1) then 1
        else 0) := by
    intro k
    by_cases hk : (k : ℕ) = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
  rw [sum_congr rfl fun k _ ↦ hlow k,
    sum_mul_single_eq a (fun _ ↦ if l = 0 then (3 / 2 : ℝ) else 2) (fun k ↦ (k : ℕ)) m m
      (fun k ↦ Iff.rfl),
    sum_mul_single_eq a (fun k ↦ if l = 0 then ((k : ℝ) + 1) / 2 else ((k : ℝ) + 2) / 2)
      (fun k ↦ (k : ℕ) + 1) m (if 0 < (m : ℕ) then (m : ℕ) - 1 else N)
      (fun k ↦ by have := k.isLt; split_ifs <;> omega),
    sum_mul_single_eq a (fun k ↦ (k : ℝ) / 2)
      (fun k ↦ if (k : ℕ) = 0 then N + 1 else (k : ℕ) - 1) m (m + 1)
      (fun k ↦ by have := k.isLt; have := m.isLt; split_ifs <;> omega)]
  have hm := m.isLt
  simp only [polarStencil, extCol, predCol]
  by_cases h2 : (m : ℕ) + 1 < N
  · simp only [h2, ↓reduceDIte]
    by_cases h0 : 0 < (m : ℕ)
    · have hc : (((m : ℕ) - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ (m : ℕ) by omega)]
        simp
      simp only [h0, ↓reduceIte, show (m : ℕ) - 1 < N by omega, ↓reduceDIte, hc,
        show (m : ℕ) < N by omega]
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte] <;> push_cast <;> ring
    · have hm0 : (m : ℕ) = 0 := by omega
      simp only [↓reduceIte, hm0, show 0 < N by omega, ↓reduceDIte, lt_self_iff_false]
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte] <;> push_cast <;> ring
  · simp only [h2, ↓reduceDIte]
    by_cases h0 : 0 < (m : ℕ)
    · have hc : (((m : ℕ) - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ (m : ℕ) by omega)]
        simp
      simp only [h0, ↓reduceIte, show (m : ℕ) - 1 < N by omega, ↓reduceDIte, hc]
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte] <;> split_ifs <;> ring
    · have hm0 : (m : ℕ) = 0 := by omega
      simp only [↓reduceIte, hm0, lt_self_iff_false, ↓reduceDIte]
      by_cases hl : l = 0 <;> simp only [hl, ↓reduceIte] <;> split_ifs <;> push_cast <;> ring

/-- The coefficient stencil commutes with multiplication of all input coefficients by a real
scalar. -/
theorem cFormOf_smul {N : ℕ} (l : ℕ) (c : ℝ) (a : Fin N → ℝ) (m : ℕ) :
    cFormOf l (fun k ↦ c * a k) m = c * cFormOf l a m := by
  simp only [cFormOf, extCol, predCol]
  split_ifs <;> ring

/-- The weighted transform as three odd cosines. -/
theorem cosModeWeighted_eq (m : ℕ) (β : ℝ) :
    cosModeWeighted m β = (-(m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * β) -
      Real.cos ((2 * (m : ℝ) + 1) * β) + ((m : ℝ) + 1) * Real.cos ((2 * (m : ℝ) + 3) * β)) / 2 := by
  simp only [cosModeWeighted, cosModeDeriv, cosMode]
  set x := (2 * (m : ℝ) + 1) * β
  rw [show (2 * (m : ℝ) - 1) * β = x - 2 * β by ring,
    show (2 * (m : ℝ) + 3) * β = x + 2 * β by ring, Real.cos_sub, Real.cos_add, Real.cos_two_mul,
    Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq β
  linear_combination (-Real.cos x) * h

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- Summation by parts expresses an odd radial row as the stencil coefficients paired with the
original mode family, including the terminal row. -/
theorem radialRowOf_eq_cForm (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) :
    B.radialRowOf κ l β = ∑ m ∈ range (M + 1), cFormOf l (fun k ↦ B.radial k l) m * κ m β :=
  sum_mul_oddModeOf_eq κ l _ β

/-- Summation by parts expresses an odd swirl row by the `l = 1` coefficient stencil and the
original mode family. -/
theorem swirlRowOf_eq_cForm (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) :
    B.swirlRowOf κ l β = ∑ m ∈ range (M + 1), cFormOf 1 (fun k ↦ B.swirl k l) m * κ m β :=
  sum_mul_oddModeOf_eq κ 1 _ β

/-- The polar row coefficients from the doubled stencil of the radial column. -/
theorem polarRowOf_eq_cForm (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) :
    B.polarRowOf κ l β = -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ *
      ∑ m ∈ range (M + 2), cFormOf l (fun k : Fin (M + 1) ↦
        polarStencil l (fun k ↦ B.radial k l) k) m * κ m β := by
  have hp : (fun k : Fin (M + 1) ↦ B.polar k l) = fun k : Fin (M + 1) ↦
      -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ *
        polarStencil l (fun k ↦ B.radial k l) k := by
    funext k
    rw [B.polar_eq, OddTrig.oddPolarOverwrite, ← two_mul_sum_oddDivergenceColumnOf]
    field_simp
  rw [polarRowOf, show (∑ m : Fin (M + 1), B.polar m l * oddModeOf κ l m β) =
      ∑ m : Fin (M + 1), (fun k : Fin (M + 1) ↦ B.polar k l) m * oddModeOf κ l m β from rfl,
    sum_mul_oddModeOf_eq κ l _ β, hp, mul_sum]
  exact sum_congr rfl fun m _ ↦ by rw [cFormOf_smul]; ring

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
