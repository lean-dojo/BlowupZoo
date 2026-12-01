/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedTrig
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Coefficients
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2BlockMoments

/-!
# Coefficients of the gradient tables as operations on frequency sequences

For a fixed polar frequency, the coefficients of a gradient table in the compactified radius are
obtained from those of a velocity table by three operations on sequences `f : ℕ → ℚ`:
`cosShift σ f` (the product with `cos β`), `sinShift f` (the product of a sine series with
`sin β`, read on the cosines) and `quotShift N f` (the quotient of a sine series by `sin β`).
`gradient_two_zero_coeffN`, `gradient_zero_two_coeffN` and `gradient_two_one_coeffN` write the
entries `(2, 0)`, `(0, 2)` and `(2, 1)` of `CompactifiedTrig.gradient` in these terms, and
`swirlTable_coeffN` gives the coefficients of a swirl table.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

/-- The coefficients of the product with `cos β`: `(f (K+1) + f (K-1) + [K = 1] σ f 0) / 2`. -/
def cosShift (σ : ℚ) (f : ℕ → ℚ) (K : ℕ) : ℚ :=
  (f (K + 1) + (if 1 ≤ K then f (K - 1) else 0) + (if K = 1 then σ * f 0 else 0)) / 2

/-- The cosine coefficients of the product of a sine series with `sin β`. -/
def sinShift (f : ℕ → ℚ) (K : ℕ) : ℚ :=
  (f (K + 1) - (if 1 ≤ K then f (K - 1) else 0) + (if K = 1 then f 0 else 0)) / 2

/-- The cosine coefficients of `cos β ∂_β u - sin β u` for a sine series `u`. -/
def diffShift (f : ℕ → ℚ) (K : ℕ) : ℚ :=
  cosShift 1 (fun k ↦ (k : ℚ) * f k) K - sinShift f K

/-- The cosine coefficients of the quotient by `sin β` of a sine series of degree `N`. -/
def quotShift (N : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (N + 1), (trigQuotientWeight n k : ℚ) * f k

variable {Mβ Mθ : ℕ}

/-- Multiplication by `cos β` acts on the fixed angular coefficient sequence by `cosShift`: the
zero-mode correction has sign `+1` in the cosine block and `-1` in the sine block. The formula
holds for natural indices, including padded coefficients. -/
theorem coeffN_cosβ_mul_eq (p : TrigPoly2 Mβ Mθ ℚ) (I J : Fin 2) (K L : ℕ) :
    ((cosβ : TrigPoly2 1 0 ℚ).mul p).coeffN I J K L =
      cosShift (if I = 0 then 1 else -1) (fun k ↦ p.coeffN I J k L) K := by
  rw [coeffN_cosβ_mul, cosShift]

/-- The cosine block of `sin β * p` is `sinShift` of the sine-block coefficients of `p`, with the
zero-frequency correction included in the definition of that shift. -/
theorem coeffN_sinβ_mul_zero (p : TrigPoly2 Mβ Mθ ℚ) (J : Fin 2) (K L : ℕ) :
    ((sinβ : TrigPoly2 1 0 ℚ).mul p).coeffN 0 J K L = sinShift (fun k ↦ p.coeffN 1 J k L) K := by
  rw [coeffN_sinβ_mul, sinShift]
  simp only [↓reduceIte]

/-- If the cosine block of `p` vanishes at angular frequency `L`, then the sine block of `sin β *
p` also vanishes there, at every natural radial frequency. -/
theorem coeffN_sinβ_mul_one (p : TrigPoly2 Mβ Mθ ℚ) (J : Fin 2) (K L : ℕ)
    (h : ∀ k, p.coeffN 0 J k L = 0) : ((sinβ : TrigPoly2 1 0 ℚ).mul p).coeffN 1 J K L = 0 := by
  rw [coeffN_sinβ_mul]
  simp [h]

/-- The cosine multiplication shift sends the zero coefficient sequence to zero, for every choice
of the zero-mode correction sign. -/
@[simp] theorem cosShift_zero (σ : ℚ) (K : ℕ) : cosShift σ (fun _ ↦ 0) K = 0 := by
  simp [cosShift]

/-- The cosine multiplication shift commutes with multiplication of the entire coefficient
sequence by a rational scalar. -/
theorem cosShift_smul (σ c : ℚ) (f : ℕ → ℚ) (K : ℕ) :
    cosShift σ (fun k ↦ c * f k) K = c * cosShift σ f K := by
  unfold cosShift
  split_ifs <;> ring

variable {Nβ Nθ : ℕ}

/-- The entry `(2, 0)` of the gradient tables lies in the block of `cos (Kβ) sin (tθ)`. -/
theorem gradient_two_zero_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (1 + Mβ)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (hc : ∀ J k t, (U 2).coeffN 0 J k t = 0)
    (hs : ∀ k t, (U 2).coeffN 1 0 k t = 0) (I J : Fin 2) (K t : ℕ) :
    (gradient s U 2 0 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 1 then
        1 / s * cosShift 1 (cosShift 1 (diffShift fun k ↦ (U 2).coeffN 1 1 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_sub, coeffN_dβ]
  fin_cases I <;> fin_cases J
  · simp [coeffN_sinβ_mul_zero, hs, sinShift]
  · simp only [coeffN_sinβ_mul_zero, Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, and_self]
    rfl
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]

/-- The entry `(0, 2)` of the gradient tables lies in the block of `cos (Kβ) sin (tθ)`. -/
theorem gradient_zero_two_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (Mβ - 1)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (hs : ∀ k t, (U 2).coeffN 1 0 k t = 0)
    (I J : Fin 2) (K t : ℕ) :
    (gradient s U 0 2 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 1 then
        -(1 / s) * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦ (U 2).coeffN 1 1 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp [hs]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, and_self, neg_mul]
    rfl
  · simp
  · simp

/-- The entry `(2, 1)` of the gradient tables: `t` times the entry `(0, 2)`, up to sign, in the
block of `cos (Kβ) cos (tθ)`. -/
theorem gradient_two_one_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (Mβ - 1)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (hs : ∀ k t, (U 2).coeffN 1 0 k t = 0)
    (I J : Fin 2) (K t : ℕ) :
    (gradient s U 2 1 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 0 then
        (1 / s) * (t : ℚ) * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦ (U 2).coeffN 1 1 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_one, Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_dθ, coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self, cosShift_smul]
    rw [mul_assoc]
    rfl
  · simp [hs]
  · simp
  · simp

/-! ### Swirl tables -/

/-- The coefficient array of a swirl table at natural frequencies: the entry `a (k / 2) (t / 2)`
at odd `k` and `t` within the degrees, zero elsewhere. -/
def swirlArray {M L : ℕ} (a : Fin M → Fin L → ℚ) (k t : ℕ) : ℚ :=
  if h : k % 2 = 1 ∧ k / 2 < M ∧ t % 2 = 1 ∧ t / 2 < L then a ⟨k / 2, h.2.1⟩ ⟨t / 2, h.2.2.2⟩
  else 0

/-- The swirl table has only the sine–sine block. Its coefficients are the array entries at odd
radial and odd angular frequencies within the table bounds, and zero at all other natural
indices. -/
theorem swirlTable_coeffN {M L : ℕ} (a : Fin M → Fin L → ℚ) (I J : Fin 2) (k t : ℕ) :
    (swirlTable a).coeffN I J k t = if I = 1 ∧ J = 1 then swirlArray a k t else 0 := by
  unfold swirlTable
  simp only [coeffN_sum, coeffN_monomial]
  split_ifs with hIJ
  · simp only [hIJ, true_and, swirlArray]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨k / 2, h.2.1⟩ fun m hm ↦ sum_eq_zero fun l _ ↦ by
        rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hm]
      rw [Fintype.sum_eq_single ⟨t / 2, h.2.2.2⟩ fun l hl ↦ by
        rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hl]
      obtain ⟨hk1, -, ht1, -⟩ := h
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by simp; omega, by simp; omega⟩ hn]
    · exact sum_eq_zero fun m _ ↦ sum_eq_zero fun l _ ↦ by
        rw [ite_eq_right_iff]
        intro hk
        obtain ⟨hk1, hk2⟩ := hk
        have hm := m.isLt
        have hl := l.isLt
        rw [Fin.val_mk] at hk1 hk2
        exact absurd ⟨by omega, by omega, by omega, by omega⟩ h
  · exact sum_eq_zero fun m _ ↦ sum_eq_zero fun l _ ↦ by
      rw [ite_eq_right_iff]
      intro hk
      exact absurd ⟨hk.1, hk.2.1⟩ hIJ

end NavierStokes.SpectralProfile.CompactifiedTrig
