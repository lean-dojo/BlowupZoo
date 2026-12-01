/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramRemainder
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsError
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters
public import Mathlib.Tactic.Inclusion.Core.Elab
public import Mathlib.Tactic.Inclusion.Extension.Core.Init

/-!
# The amplitudes of the approximate eigenfunctions

The approximate eigenfunction `ψ̄_a` is the combination of the ball modes with the coefficients
`w_k = (4π)^(-1/2) C_{k a}`, and its amplitude `∑ₖ |w_k| ∑ⱼ a_{k j} ‖S_{k j}‖` enters the
remainder of the quadrature of the Gram entries (`oddGramAmplitude`, `evenGramAmplitude`). This
module bounds it by `2000` for the odd fields (`oddGramAmplitude_le`) and by `20000` for the even
ones (`evenGramAmplitude_le`).

For mode `k` the bound of `gramAmplitude_le` is `|w_k| (∑ⱼ a_{k j}) √(l_k + 1)`. The coefficient
is `|C_{k a}| = V_k / 2 ^ 96` with the stored numerator `V_k`, the amplitudes sum to at most
`κ_k A_k / 2 ^ 20` with the frame weight `κ_k` and the stored bound `A_k`
(`sum_basisRadialAmplitude_le`), the frame weight is at most `√(2 / π) W_k (1 + 2 ^ (-63)) / 2 ^ 64`
with the stored weight `W_k ≥ 2 ^ 64` (`abs_wfixOf_sub_le`), and `√(l + 1) ≤ l + 1`
(`radialModeAmplitude_le`). The sum over the modes of `V_k W_k A_k (l_k + 1)` is the second field
sum of `NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData`, at most `4566 · 2 ^ 180` for the odd
fields and `19740 · 2 ^ 180` for the even ones, and the factor `(4π)^(-1/2) √(2 / π)` is at most
`1 / 3`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics PDE.Analysis PDE.Fluid.Stokes.Ball

/-! ### One mode -/

/-- The arithmetic of the amplitude term of one mode: the coefficient `C = V / 2 ^ 96`, the sum
`S` of the radial amplitudes at most `κ A / 2 ^ 20`, and the stored weight `w ≤ W`, at least `1`
on the grid `2 ^ (-64)`, within `2 ^ (-63)` of `κ / s`. -/
theorem amplitudeTerm_le {N C κ s S : ℝ} {V w W A l : ℕ} (hN : 0 ≤ N) (hs : 0 < s)
    (hC : |C| = (V : ℝ) / 2 ^ 96) (hS : S ≤ κ * ((A : ℝ) / 2 ^ 20))
    (hκ : |(w : ℝ) / 2 ^ 64 - κ / s| ≤ 1 / 2 ^ 63) (hw : w ≤ W) (h64 : 2 ^ 64 ≤ w)
    (hκ0 : 0 ≤ κ) :
    |N * C| * (S * √((l : ℝ) + 1)) ≤
      N * s * (1 + 1 / 2 ^ 63) * ((V * (W * A * (l + 1)) : ℕ) : ℝ) / 2 ^ 180 := by
  have hw1 : (1 : ℝ) ≤ (w : ℝ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h64
  have hwW : (w : ℝ) / 2 ^ 64 ≤ (W : ℝ) / 2 ^ 64 := by
    have : (w : ℝ) ≤ W := by exact_mod_cast hw
    gcongr
  have hκs : κ / s ≤ (W : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) := by
    have h1 := (abs_le.mp hκ).1
    nlinarith
  have hκ' : κ ≤ s * ((W : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63)) := by
    rw [div_le_iff₀ hs] at hκs
    linarith
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hsq : √((l : ℝ) + 1) ≤ (l : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hA : (0 : ℝ) ≤ (A : ℝ) / 2 ^ 20 := by positivity
  have hS' : S * √((l : ℝ) + 1) ≤ κ * ((A : ℝ) / 2 ^ 20) * ((l : ℝ) + 1) :=
    calc S * √((l : ℝ) + 1) ≤ κ * ((A : ℝ) / 2 ^ 20) * √((l : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)
      _ ≤ κ * ((A : ℝ) / 2 ^ 20) * ((l : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hκ0 hA)
  have hV : (0 : ℝ) ≤ N * ((V : ℝ) / 2 ^ 96) := by positivity
  rw [abs_mul, abs_of_nonneg hN, hC]
  calc N * ((V : ℝ) / 2 ^ 96) * (S * √((l : ℝ) + 1))
      ≤ N * ((V : ℝ) / 2 ^ 96) * (κ * ((A : ℝ) / 2 ^ 20) * ((l : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hS' hV
    _ ≤ N * ((V : ℝ) / 2 ^ 96) *
          (s * ((W : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63)) * ((A : ℝ) / 2 ^ 20) * ((l : ℝ) + 1)) := by
        gcongr
    _ = N * s * (1 + 1 / 2 ^ 63) * ((V * (W * A * (l + 1)) : ℕ) : ℝ) / 2 ^ 180 := by
        push_cast
        ring

/-- The frame weights are nonnegative. -/
theorem radialFrameWeight_nonneg (k : ModeKind) (α : ℝ) (j : Fin 3) :
    0 ≤ radialFrameWeight k α j := by
  cases k <;> simp only [radialFrameWeight] <;> split_ifs <;> positivity

/-- The frame index of a kind enters the frame components of that kind. -/
theorem entersB_frameIndex (k : ModeKind) :
    entersB k (if k = .meridional then 0 else 2) = true := by
  cases k <;> rfl

/-- **The amplitude term of one mode.** For a checked mode with an exact root `α` within
`2 ^ (-64)` of the stored one, amplitude bound `A / 2 ^ 20` and a weight `W` at least `wfixOf`,
the term `|N C| (∑ⱼ aⱼ) √(l + 1)` is at most `N √(2 / π) (1 + 2 ^ (-63)) V W A (l + 1) / 2 ^ 180`
when `|C| = V / 2 ^ 96`. -/
theorem radialModeAmplitude_le {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) {α : ℝ} (hroot : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError)
    (hzero : md.numerator = 0 → α = 0) (hnum : md.numerator ≠ 0 → 1 < md.numerator) {A : ℕ}
    (hamp : radialAmpBound md ≤ (A : ℚ) / 2 ^ 20) {W : ℕ} (hW : wfixOf md ≤ W) {N C : ℝ} {V : ℕ}
    (hN : 0 ≤ N) (hC : |C| = (V : ℝ) / 2 ^ 96) :
    |N * C| * ((∑ j, basisRadialAmplitude md.kind md.degree α j) * √((md.degree : ℝ) + 1)) ≤
      N * √(2 / π) * (1 + 1 / 2 ^ 63) * ((V * (W * A * (md.degree + 1)) : ℕ) : ℝ) /
        2 ^ 180 := by
  obtain ⟨-, -, hl1, -⟩ := radialModeCheck_numerator hmd
  have hstored : (storedRootQ md : ℝ) = md.root radialRootExponent := by
    rw [storedRootQ, RadialMode.root]; push_cast; rfl
  have hA := sum_basisRadialAmplitude_le hl1 (α := α)
    (fun h ↦ ⟨by rw [hstored]; exact (hroot h).le, hnum h⟩) hzero
    (if md.kind = .meridional then 0 else 2) rfl
  have hamp' : (radialAmpBound md : ℝ) ≤ (A : ℝ) / 2 ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).mpr hamp
    push_cast at this
    exact this
  have hW0 := radialFrameWeight_nonneg md.kind α (if md.kind = .meridional then 0 else 2)
  exact amplitudeTerm_le hN (Real.sqrt_pos.mpr (by positivity)) hC
    (hA.trans (mul_le_mul_of_nonneg_left hamp' hW0))
    (abs_wfixOf_sub_le hmd hroot hzero (entersB_frameIndex md.kind)).1 hW
    (le_wfixOf_of_check hmd) hW0

/-- `(4π)^(-1/2) √(2 / π) ≤ 1 / 3`. -/
theorem eigenvectorNormalization_mul_sqrt_le :
    eigenvectorNormalization * √(2 / π) ≤ 1 / 3 := by
  rw [eigenvectorNormalization]
  cega

/-! ### The odd fields -/

/-- The amplitude term of the odd mode `k` in the odd field `a`. -/
theorem oddModeAmplitude_le (a : Fin 25) (k : Fin 1260) :
    |eigenvectorNormalization * (oddEigenvectors k a : ℝ)| *
      ((∑ j, basisRadialAmplitude (oddMode k).kind (oddMode k).degree (oddRoot k) j) *
        √(((oddMode k).degree : ℝ) + 1)) ≤
      eigenvectorNormalization * √(2 / π) * (1 + 1 / 2 ^ 63) *
        ((oddVAbs a k * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1)) : ℕ) : ℝ) /
          2 ^ 180 := by
  obtain ⟨hmd, hroot, hzero, hkind, hdeg, hamp, -, -, hnum⟩ := oddMode_data k.isLt
  simp only [Fin.eta] at hroot hzero hkind hdeg
  rw [← hkind, ← hdeg]
  exact radialModeAmplitude_le hmd hroot hzero hnum hamp (oddWeight_spec k.isLt).1
    eigenvectorNormalization_pos.le (abs_oddVector_eq k.isLt a)

/-- **The amplitude of the odd approximate eigenfunctions** is at most `2000`. -/
theorem oddGramAmplitude_le (a : Fin 25) :
    oddGramAmplitude (fun k ↦ eigenvectorNormalization * oddEigenvectors k a)
      oddRoot ≤ 2000 := by
  have hsum := (oddFieldSums_le a).2
  have hc := eigenvectorNormalization_mul_sqrt_le
  set G : ℕ → ℕ := fun k ↦ oddVAbs a k * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1))
  set c : ℝ := eigenvectorNormalization * √(2 / π) * (1 + 1 / 2 ^ 63) with hcdef
  have hsumR : ((∑ k ∈ range 1260, G k : ℕ) : ℝ) ≤ 4566 * 2 ^ 180 := by exact_mod_cast hsum
  have hc0 : 0 ≤ c := by
    have := eigenvectorNormalization_pos
    positivity
  calc oddGramAmplitude (fun k ↦ eigenvectorNormalization * oddEigenvectors k a) oddRoot
      ≤ ∑ k : Fin 1260, |eigenvectorNormalization * (oddEigenvectors k a : ℝ)| *
          ((∑ j, basisRadialAmplitude (oddMode k).kind (oddMode k).degree (oddRoot k) j) *
            √(((oddMode k).degree : ℝ) + 1)) :=
        gramAmplitude_le basisParameters_oddRoot _
    _ ≤ ∑ k : Fin 1260, c * ((G k : ℕ) : ℝ) / 2 ^ 180 :=
        sum_le_sum fun k _ ↦ oddModeAmplitude_le a k
    _ = c * ((∑ k ∈ range 1260, G k : ℕ) : ℝ) / 2 ^ 180 := by
        rw [← sum_div, ← mul_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    _ ≤ c * (4566 * 2 ^ 180) / 2 ^ 180 := by gcongr
    _ = eigenvectorNormalization * √(2 / π) * ((1 + 1 / 2 ^ 63) * 4566) := by
        simp only [hcdef]
        ring
    _ ≤ 1 / 3 * ((1 + 1 / 2 ^ 63) * 4566) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 2000 := by norm_num

/-! ### The even fields -/

/-- The amplitude term of the even mode `k` in the even field `a`. -/
theorem evenModeAmplitude_le (a : Fin 19) (k : Fin 1257) :
    |eigenvectorNormalization * (evenEigenvectors k a : ℝ)| *
      ((∑ j, basisRadialAmplitude (evenMode k).kind (evenMode k).degree (evenRoot k) j) *
        √(((evenMode k).degree : ℝ) + 1)) ≤
      eigenvectorNormalization * √(2 / π) * (1 + 1 / 2 ^ 63) *
        ((evenVAbs a k * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1)) : ℕ) : ℝ) /
          2 ^ 180 := by
  obtain ⟨hmd, hroot, hzero, hkind, hdeg, hamp, -, -, hnum⟩ := evenMode_data k.isLt
  simp only [Fin.eta] at hroot hzero hkind hdeg
  rw [← hkind, ← hdeg]
  exact radialModeAmplitude_le hmd hroot hzero hnum hamp (evenWeight_spec k.isLt).1
    eigenvectorNormalization_pos.le (abs_evenVector_eq k.isLt a)

/-- **The amplitude of the even approximate eigenfunctions** is at most `20000`. -/
theorem evenGramAmplitude_le (a : Fin 19) :
    evenGramAmplitude (fun k ↦ eigenvectorNormalization * evenEigenvectors k a)
      evenRoot ≤ 20000 := by
  have hsum := (evenFieldSums_le a).2
  have hc := eigenvectorNormalization_mul_sqrt_le
  set G : ℕ → ℕ := fun k ↦
    evenVAbs a k * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1))
  set c : ℝ := eigenvectorNormalization * √(2 / π) * (1 + 1 / 2 ^ 63) with hcdef
  have hsumR : ((∑ k ∈ range 1257, G k : ℕ) : ℝ) ≤ 19740 * 2 ^ 180 := by exact_mod_cast hsum
  have hc0 : 0 ≤ c := by
    have := eigenvectorNormalization_pos
    positivity
  calc evenGramAmplitude (fun k ↦ eigenvectorNormalization * evenEigenvectors k a)
        evenRoot
      ≤ ∑ k : Fin 1257, |eigenvectorNormalization * (evenEigenvectors k a : ℝ)| *
          ((∑ j, basisRadialAmplitude (evenMode k).kind (evenMode k).degree (evenRoot k) j) *
            √(((evenMode k).degree : ℝ) + 1)) :=
        gramAmplitude_le basisParameters_evenRoot _
    _ ≤ ∑ k : Fin 1257, c * ((G k : ℕ) : ℝ) / 2 ^ 180 :=
        sum_le_sum fun k _ ↦ evenModeAmplitude_le a k
    _ = c * ((∑ k ∈ range 1257, G k : ℕ) : ℝ) / 2 ^ 180 := by
        rw [← sum_div, ← mul_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    _ ≤ c * (19740 * 2 ^ 180) / 2 ^ 180 := by gcongr
    _ = eigenvectorNormalization * √(2 / π) * ((1 + 1 / 2 ^ 63) * 19740) := by
        simp only [hcdef]
        ring
    _ ≤ 1 / 3 * ((1 + 1 / 2 ^ 63) * 19740) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 20000 := by norm_num

end NavierStokes.Nonuniqueness.Ball
