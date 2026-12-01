/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedSlots

/-!
# Grid values of the polar overwrite

The polar overwrite of a radial array is a three-term stencil in the radial index divided by
`2 μ_l`, `μ_l = (2l + 2)(2l + 3)` (`polarOverwrite_eq`): with the array extended by zero outside
its modes,

`a' m l = -(3 a m l + m a (m - 1) l - (m + 1) a (m + 1) l) / (2 μ_l)`.

When the radial array is given by integer numerators on a dyadic grid, the overwrite is a
rational array with denominators `2 μ_l`. A table of integer numerators on the same grid
approximates it within half a grid step exactly when the integer inequality
`|2 μ_l x' + (3 x m + m x (m - 1) - (m + 1) x (m + 1))| ≤ μ_l` holds at every index. The check
`polarStencilCheck` tests these inequalities on biased slots of packed rows with natural-number
operations only (`abs_polarOverwrite_sub_le_of_polarStencilCheck`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open CAS.Numerics Finset

variable {M L : ℕ}

section Field

variable {R : Type} [Field R]

/-- A column of a radial array as a function of the natural index, zero outside the modes. -/
def radialExtend (c : Fin M → R) (i : ℕ) : R := if h : i < M then c ⟨i, h⟩ else 0

private theorem sum_mul_single_eq (c : Fin M → R) (g : Fin M → Fin (M + 1)) (m : Fin (M + 1))
    (i : ℕ) (hg : ∀ k : Fin M, c k ≠ 0 → (g k = m ↔ k.val = i)) :
    ∑ k : Fin M, c k * (Pi.single (g k) (1 : R) : Fin (M + 1) → R) m = radialExtend c i := by
  have hterm : ∀ k : Fin M, k.val ≠ i →
      c k * (Pi.single (g k) (1 : R) : Fin (M + 1) → R) m = 0 := by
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

/-- The divergence coefficients as a three-term stencil. -/
theorem divergenceCoefficientsOf_apply (c : Fin M → R) (m : Fin (M + 1)) :
    divergenceCoefficientsOf c m = 3 / 2 * radialExtend c m +
      (m : R) / 2 * radialExtend c (m - 1) - ((m : R) + 1) / 2 * radialExtend c (m + 1) := by
  set δ : Fin (M + 1) → R := fun g ↦ (Pi.single g (1 : R) : Fin (M + 1) → R) m
  have h1 : ∑ k : Fin M, c k * δ k.castSucc = radialExtend c m :=
    sum_mul_single_eq c Fin.castSucc m m fun k _ ↦ by rw [Fin.ext_iff, Fin.val_castSucc]
  have h2 : ∑ k : Fin M, c k * ((k : R) + 1) * δ k.succ = (m : R) * radialExtend c (m - 1) := by
    rcases Nat.eq_zero_or_pos m.val with hm | hm
    · rw [hm, Nat.cast_zero, zero_mul]
      refine sum_eq_zero fun k _ ↦ ?_
      have : k.succ ≠ m := fun e ↦ by rw [← e, Fin.val_succ] at hm; omega
      simp [δ, Ne.symm this]
    · rw [sum_mul_single_eq (fun k ↦ c k * ((k : R) + 1)) Fin.succ m (m - 1) fun k _ ↦ by
        rw [Fin.ext_iff, Fin.val_succ]; omega]
      unfold radialExtend
      split_ifs with h
      · have : ((m - 1 : ℕ) : R) + 1 = m := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
        change c ⟨m - 1, h⟩ * (((m - 1 : ℕ) : R) + 1) = _
        rw [this, mul_comm]
      · rw [mul_zero]
  have h3 : ∑ k : Fin M, c k * (k : R) * δ (lowerRadialIndex k) =
      ((m : R) + 1) * radialExtend c (m + 1) := by
    rw [sum_mul_single_eq (fun k ↦ c k * (k : R)) lowerRadialIndex m (m + 1) fun k hk ↦ by
      have hk0 : k.val ≠ 0 := fun e ↦ hk (by simp [e])
      simp only [lowerRadialIndex, Fin.ext_iff]
      omega]
    unfold radialExtend
    split_ifs with h
    · push_cast
      ring
    · rw [mul_zero]
  unfold divergenceCoefficientsOf
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = 3 / 2 * ∑ k : Fin M, c k * δ k.castSucc +
        1 / 2 * ∑ k : Fin M, c k * ((k : R) + 1) * δ k.succ -
        1 / 2 * ∑ k : Fin M, c k * (k : R) * δ (lowerRadialIndex k) := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ ↦ by simp only [δ]; ring
    _ = _ := by rw [h1, h2, h3]; ring

/-- The polar overwrite as a three-term stencil divided by `2 μ_l`. -/
theorem polarOverwrite_eq [CharZero R] (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) :
    polarOverwrite a m l = -(3 * radialExtend (fun k ↦ a k l) m +
      (m : R) * radialExtend (fun k ↦ a k l) (m - 1) -
      ((m : R) + 1) * radialExtend (fun k ↦ a k l) (m + 1)) /
        (2 * ((2 * ((l : ℕ) : R) + 2) * (2 * ((l : ℕ) : R) + 3))) := by
  rw [polarOverwrite, divergenceCoefficientsOf_apply]
  have h2 : (2 * ((l : ℕ) : R) + 2) ≠ 0 := by
    rw [show (2 * ((l : ℕ) : R) + 2) = ((2 * l + 2 : ℕ) : R) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h3 : (2 * ((l : ℕ) : R) + 3) ≠ 0 := by
    rw [show (2 * ((l : ℕ) : R) + 3) = ((2 * l + 3 : ℕ) : R) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp

end Field

/-! ### The integer check -/

/-- The biased slot `l` of radial row `m`, and the bias itself outside the modes. -/
def radialSlot (w M : ℕ) (row : ℕ → ℕ) (m l : ℕ) : ℕ :=
  cond (Nat.blt m M) (slot w l (row m)) (slotBias w)

/-- The positive side of the stencil inequality at `(m, l)`, on biased slots. -/
def polarStencilLeft (w w' M : ℕ) (row prow : ℕ → ℕ) (m l : ℕ) : ℕ :=
  2 * ((2 * l + 2) * (2 * l + 3)) * slot w' l (prow m) + 3 * radialSlot w M row m l +
    m * radialSlot w M row (m - 1) l + (m + 1) * slotBias w

/-- The negative side of the stencil inequality at `(m, l)`, on biased slots. -/
def polarStencilRight (w w' M : ℕ) (row : ℕ → ℕ) (m l : ℕ) : ℕ :=
  2 * ((2 * l + 2) * (2 * l + 3)) * slotBias w' + 3 * slotBias w + m * slotBias w +
    (m + 1) * radialSlot w M row (m + 1) l

/-- The stencil inequalities `|2 μ_l x' + (3 x m + m x (m - 1) - (m + 1) x (m + 1))| ≤ μ_l` at
the polar row `m` for `l < L`, with `x` the radial slots of width `w` and `x'` the polar slots of
width `w'`. -/
def polarStencilCheck (w w' M L : ℕ) (row prow : ℕ → ℕ) (m : ℕ) : Bool :=
  natAll L fun l ↦
    Nat.ble (polarStencilLeft w w' M row prow m l)
        (polarStencilRight w w' M row m l + (2 * l + 2) * (2 * l + 3)) &&
      Nat.ble (polarStencilRight w w' M row m l)
        (polarStencilLeft w w' M row prow m l + (2 * l + 2) * (2 * l + 3))

/-- Zero extension of a coefficient row equals the signed decoding of `radialSlot` divided by `2^p`,
with the slot bias subtracted before casting. -/
theorem radialExtend_eq_radialSlot {w M L p : ℕ} {row : ℕ → ℕ} (a : Fin M → Fin L → ℝ)
    (ha : ∀ m l, a m l = (signedSlot w l (row m) : ℝ) / 2 ^ p) (l : Fin L) (i : ℕ) :
    radialExtend (fun k ↦ a k l) i =
      (((radialSlot w M row i l : ℤ) - slotBias w : ℤ) : ℝ) / 2 ^ p := by
  unfold radialExtend radialSlot
  split_ifs with h
  · change a ⟨i, h⟩ l = _
    rw [ha, signedSlot, show Nat.blt i M = true from Nat.blt_eq.mpr h]
    rfl
  · rw [show Nat.blt i M = false from Bool.eq_false_iff.mpr fun h' ↦ h (Nat.blt_eq.mp h')]
    simp

/-- A passing check bounds the distance of the polar slots from the overwrite by half a grid
step. -/
theorem abs_polarOverwrite_sub_le_of_polarStencilCheck {w w' M L p : ℕ} {row prow : ℕ → ℕ}
    (a : Fin M → Fin L → ℝ) (ha : ∀ m l, a m l = (signedSlot w l (row m) : ℝ) / 2 ^ p)
    (m : Fin (M + 1)) (h : polarStencilCheck w w' M L row prow m = true) (l : Fin L) :
    |polarOverwrite a m l - (signedSlot w' l (prow m) : ℝ) / 2 ^ p| ≤ 1 / 2 ^ (p + 1) := by
  have hl := natAll_spec h l.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  set μ : ℕ := (2 * l + 2) * (2 * l + 3)
  set X : ℕ → ℤ := fun i ↦ (radialSlot w M row i l : ℤ) - slotBias w
  have hdiff : ((polarStencilLeft w w' M row prow m l : ℕ) : ℤ) -
      (polarStencilRight w w' M row m l : ℕ) =
      2 * μ * signedSlot w' l (prow m) + (3 * X m + m * X (m - 1) - (m + 1) * X (m + 1)) := by
    simp only [polarStencilLeft, polarStencilRight, signedSlot, X, μ]
    push_cast
    ring
  have hb : |2 * (μ : ℝ) * signedSlot w' l (prow m) +
      (3 * X m + m * X (m - 1) - (m + 1) * X (m + 1))| ≤ μ := by
    have hz : |2 * (μ : ℤ) * signedSlot w' l (prow m) +
        (3 * X m + m * X (m - 1) - (m + 1) * X (m + 1))| ≤ μ := by
      rw [← hdiff, abs_le]
      constructor <;> omega
    exact_mod_cast hz
  have hμ : (0 : ℝ) < μ := by positivity
  have key : ∀ x y z t : ℝ, |2 * (μ : ℝ) * t + (3 * x + (m : ℕ) * y - ((m : ℕ) + 1) * z)| ≤ μ →
      |-(3 * (x / 2 ^ p) + ((m : ℕ) : ℝ) * (y / 2 ^ p) - (((m : ℕ) : ℝ) + 1) * (z / 2 ^ p)) /
        (2 * ((2 * ((l : ℕ) : ℝ) + 2) * (2 * ((l : ℕ) : ℝ) + 3))) - t / 2 ^ p| ≤
        1 / 2 ^ (p + 1) := by
    intro x y z t hxyz
    have hμ' : 2 * ((2 * ((l : ℕ) : ℝ) + 2) * (2 * ((l : ℕ) : ℝ) + 3)) = 2 * (μ : ℝ) := by
      simp only [μ]
      push_cast
      ring
    rw [hμ']
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    rw [show -(3 * (x / 2 ^ p) + ((m : ℕ) : ℝ) * (y / 2 ^ p) - (((m : ℕ) : ℝ) + 1) * (z / 2 ^ p)) /
        (2 * μ) - t / 2 ^ p = -(2 * (μ : ℝ) * t + (3 * x + (m : ℕ) * y - ((m : ℕ) + 1) * z)) /
          (2 * μ * 2 ^ p) by field_simp; ring]
    rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * μ * 2 ^ p by positivity),
      div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith
  rw [polarOverwrite_eq, radialExtend_eq_radialSlot a ha, radialExtend_eq_radialSlot a ha,
    radialExtend_eq_radialSlot a ha]
  exact key _ _ _ _ hb

end NavierStokes.SpectralProfile.CompactifiedTrig
