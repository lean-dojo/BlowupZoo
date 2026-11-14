/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.MajorantShift

public import Euler.Packets.Cylinder.Field.Bounds
public import Euler.Packets.Time.Arithmetic.ShiftArithmetic

/-!
# Absorbing finite grade sums

One spare factorial shift pays for a finite sum of at most `d²` grades
without changing the radius. The majorant identity
`M_{R,d}(n) = R(n+d)² M_{R,d-1}(n)` supplies the factor.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

namespace Euler.Gevrey

/-- One factorial shift absorbs a sum of `m ≤ d²` terms with constant `C ≤
R`: `C m M_{R,d-1}(n) ≤ M_{R,d}(n)`. -/
theorem finite_cost_absorbed (C R : ℝ) (hC : 0 ≤ C) (hCR : C ≤ R)
    (m d n : ℕ) (hd : 0 < d) (hm : m ≤ d ^ 2) :
    (C*(m : ℝ))*majorant R (d-1) n ≤ majorant R d n := by
  have hR : 0 ≤ R := hC.trans hCR
  have hdn : d^2 ≤ (n+d)^2 := Nat.pow_le_pow_left (by omega : d ≤ n+d) 2
  have hmn : (m : ℝ) ≤ ((n+d : ℕ) : ℝ)^2 := by exact_mod_cast hm.trans hdn
  have hcost : C*(m : ℝ) ≤ R*((n+d : ℕ) : ℝ)^2 :=
    (mul_le_mul_of_nonneg_left hmn hC).trans (mul_le_mul_of_nonneg_right hCR (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_right hcost (majorant_nonneg R hR (d-1) n)
  have he := majorant_succ R (d-1) n
  rw [show d-1+1=d by omega, show n+(d-1)+1=n+d by omega] at he
  exact h.trans_eq he.symm

end Euler.Gevrey

namespace Euler.PacketCylinderField.Field

open Set Finset Euler.Gevrey Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- A finite sum of at most `d²` fields, each with word amplitude `C ≤ R`
and shift below `d`, has amplitude one at shift `d`. -/
theorem wordBound_finset_absorb {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) (q : ℕ) (R C : ℝ) (d : ℕ) (shift : ι → ℕ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R) (hd : 0 < d)
    (hcount : s.card ≤ d ^ 2) (hshift : ∀ i ∈ s, shift i < d)
    (hG : ∀ i ∈ s, (G i).WordBound q R C (shift i)) :
    (Field.finsetSum s f G).WordBound q R 1 d := by
  have hs := wordBound_finsetSum s f G (fun _ ↦ C)
    (fun i hi ↦ (hG i hi).mono_shift hR hC (by have := hshift i hi; omega : shift i ≤ d-1))
  intro n
  have hn := hs n
  simp only [sum_const, nsmul_eq_mul] at hn
  rw [mul_comm (s.card : ℝ) C] at hn
  have hc := finite_cost_absorbed C R hC hCR s.card d n hd hcount
  simpa only [one_mul] using hn.trans hc

end Euler.PacketCylinderField.Field

namespace Euler.PacketShiftArithmetic

/-- The squared mean and high forcing shifts are at least `100 (p+2)²`, so each absorbs a
family of `100 (p+2)²` grade terms. -/
theorem padded_grade_count (p : ℕ) (hp : 2 ≤ p) :
    100*(p+2)^2 ≤ (meanForceShift p)^2 ∧ 100*(p+2)^2 ≤ (highForceShift p)^2 := by
  obtain ⟨hm, hh⟩ := force_shift_dominates_grade p hp
  have hpoly : 100*(p+2)^2 ≤ (25*p)^2 := by nlinarith
  exact ⟨hpoly.trans (Nat.pow_le_pow_left hm 2), hpoly.trans (Nat.pow_le_pow_left hh 2)⟩

end Euler.PacketShiftArithmetic
