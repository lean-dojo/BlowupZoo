/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTable
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedParity

/-!
# Tables of odd sines in `β` with the parities of the odd velocity residual

`oddPTable c k` has the components `∑_{m ≤ K} ∑_{l < L} c k m l · sin ((2m+1)β) · Θ_{k,l}(θ)` with
the angular modes `Θ_{0,l} = cos ((2l+1)θ)`, `Θ_{1,l} = sin ((2l+1)θ)` and
`Θ_{2,l} = sin ((2l+2)θ)` (`eval_oddPTable`). Read at any larger degrees it has the parities of
the velocity residual tables of the odd fields: odd about `β = 0`, even about `β = π/2`, and in `θ`
the parities `velocityParityθ₀`, `velocityParityθπ` (`oddVelocityParity_oddPTable`). The field
`compactifiedFrameField s` of such tables is square integrable
(`memLp_two_oddTableField`). The residual engine subtracts these tables from the velocity residual
rows, so the split rule of the residual pairing holds for the residual less the field.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset MeasureTheory
open NavierStokes.Nonuniqueness.FiniteRank PDE.CoordinateSystems.Spherical

/-- The angular frequency of the mode `l` of the component `k` of an odd field: `2l + 2` for the
swirl, `2l + 1` otherwise. -/
def oddThetaFreq (k : Fin 3) (l : ℕ) : ℕ := if k = 2 then 2 * l + 2 else 2 * l + 1

/-- Every angular mode below `L` fits the table degree `2*L`, including the highest even swirl
frequency `2*l+2`. -/
theorem oddThetaFreq_lt (k : Fin 3) {L l : ℕ} (hl : l < L) : oddThetaFreq k l < 2 * L + 1 := by
  unfold oddThetaFreq
  split_ifs <;> omega

/-- The angular mode `Θ_{k,l}(θ)` of an odd field. -/
def oddThetaMode (k : Fin 3) (l : ℕ) (θ : ℝ) : ℝ := trigMode (thetaKind k) (oddThetaFreq k l * θ)

/-- Each component angular mode is continuous, as a sine or cosine of its fixed integer frequency.
-/
theorem continuous_oddThetaMode (k : Fin 3) (l : ℕ) : Continuous (oddThetaMode k l) :=
  (continuous_trigMode _).comp (continuous_const.mul continuous_id)

/-- Reflection through the angular axis gives the component parity sign: radial cosine modes are
even, while polar and swirl sine modes are odd. -/
theorem oddThetaMode_neg (k : Fin 3) (l : ℕ) (x : ℝ) :
    oddThetaMode k l (-x) = cond (velocityParityθ₀ k) 1 (-1) * oddThetaMode k l x := by
  unfold oddThetaMode
  rw [trigMode_mul_neg]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp [thetaKind, velocityParityθ₀]

/-- Reflection through the equator gives the prescribed odd-field component parity, determined by
the odd radial/polar frequencies and even swirl frequencies. -/
theorem oddThetaMode_pi_sub (k : Fin 3) (l : ℕ) (x : ℝ) :
    oddThetaMode k l (Real.pi - x) = cond (velocityParityθπ k) 1 (-1) * oddThetaMode k l x := by
  unfold oddThetaMode
  rw [trigMode_mul_pi_sub]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp [thetaKind, oddThetaFreq, velocityParityθπ, pow_add, pow_mul]
  · simp [thetaKind, oddThetaFreq, velocityParityθπ, show 1 + (2 * l + 1) = 2 * (l + 1) by ring,
      pow_mul]
  · simp [thetaKind, oddThetaFreq, velocityParityθπ, pow_add, pow_mul]

/-- Every odd radial sine mode is odd under reflection about zero, independently of its frequency
index. -/
theorem sin_odd_mul_neg (m : ℕ) (x : ℝ) :
    Real.sin ((2 * (m : ℝ) + 1) * (2 * 0 - x)) = -Real.sin ((2 * (m : ℝ) + 1) * x) := by
  rw [show (2 * (m : ℝ) + 1) * (2 * 0 - x) = -((2 * m + 1) * x) by ring, Real.sin_neg]

/-- Every odd radial sine mode is even under reflection about `π/2`, providing the far-end radial
parity of the subtracted table. -/
theorem sin_odd_mul_pi_sub (m : ℕ) (x : ℝ) :
    Real.sin ((2 * (m : ℝ) + 1) * (2 * (Real.pi / 2) - x)) = Real.sin ((2 * (m : ℝ) + 1) * x) := by
  have h := trigMode_mul_pi_sub 1 (2 * m + 1) x
  simp only [trigMode_one, Fin.val_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at h
  rw [show 2 * (Real.pi / 2) - x = Real.pi - x by ring, h,
    show 1 + (2 * m + 1) = 2 * (m + 1) by ring, pow_mul]
  simp

variable {K L : ℕ}

/-- The table with the coefficients `c k m l` on `sin ((2m+1)β) Θ_{k,l}(θ)`. -/
def oddPTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3) :
    TrigPoly2 (2 * K + 1) (2 * L) ℝ :=
  ∑ m : Fin (K + 1), ∑ l : Fin L, monomial 1 (thetaKind k) ⟨2 * m + 1, by omega⟩
    ⟨oddThetaFreq k l, oddThetaFreq_lt k l.isLt⟩ (c k m l)

/-- The odd subtracted table evaluates to its finite coefficient expansion in odd radial sine modes
and the component-specific angular modes, including all radial indices through `K`. -/
theorem eval_oddPTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (k : Fin 3) (β θ : ℝ) :
    (oddPTable c k).eval β θ =
      ∑ m : Fin (K + 1), ∑ l : Fin L,
        c k m l * Real.sin ((2 * (m : ℝ) + 1) * β) * oddThetaMode k l θ := by
  simp only [oddPTable, eval_sum, eval_monomial, trigMode_one, oddThetaMode,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring_nf

/-- Tables with the parities of the velocity residual tables of the odd fields. -/
structure OddVelocityParity {Dβ Dθ : ℕ} (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) : Prop where
  /-- Every component is odd under reflection of `β` about zero. -/
  β₀ : ∀ k, (p k).ParityAtβ 0 false
  /-- Every component is even under reflection of `β` about `π/2`. -/
  βπ : ∀ k, (p k).ParityAtβ (Real.pi / 2) true
  /-- At `θ = 0`, component zero has even reflection parity and components one and two have odd
  parity. -/
  θ₀ : ∀ k, (p k).ParityAtθ 0 (velocityParityθ₀ k)
  /-- At `θ = π/2`, component one has even reflection parity and components zero and two have odd
  parity. -/
  θπ : ∀ k, (p k).ParityAtθ (Real.pi / 2) (velocityParityθπ k)

/-- Read at larger degrees, the table has the parities of the odd velocity residual. -/
theorem oddVelocityParity_oddPTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) {Dβ Dθ : ℕ}
    (h₁ : 2 * K + 1 ≤ Dβ) (h₂ : 2 * L ≤ Dθ) :
    OddVelocityParity fun k ↦ ((oddPTable c k).resize : TrigPoly2 Dβ Dθ ℝ) := by
  have hθ : ∀ (k : Fin 3) (a : ℝ) (e : Bool),
      (∀ (l : ℕ) x, oddThetaMode k l (2 * a - x) = cond e 1 (-1) * oddThetaMode k l x) →
      ((oddPTable c k).resize : TrigPoly2 Dβ Dθ ℝ).ParityAtθ a e := by
    intro k a e h β x
    rw [eval_resize h₁ h₂, eval_resize h₁ h₂, eval_oddPTable, eval_oddPTable, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [h]
    ring
  refine ⟨fun k θ x ↦ ?_, fun k θ x ↦ ?_, fun k ↦ hθ k 0 _ fun l x ↦ ?_,
    fun k ↦ hθ k _ _ fun l x ↦ ?_⟩
  · rw [eval_resize h₁ h₂, eval_resize h₁ h₂, eval_oddPTable, eval_oddPTable]
    simp only [Bool.cond_false, neg_one_mul, ← Finset.sum_neg_distrib, sin_odd_mul_neg]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · rw [eval_resize h₁ h₂, eval_resize h₁ h₂, eval_oddPTable, eval_oddPTable]
    simp only [Bool.cond_true, one_mul, sin_odd_mul_pi_sub]
  · rw [show 2 * (0 : ℝ) - x = -x by ring, oddThetaMode_neg]
  · rw [show 2 * (Real.pi / 2) - x = Real.pi - x by ring, oddThetaMode_pi_sub]

namespace OddVelocityParity

variable {Dβ Dθ : ℕ} {p q : Fin 3 → TrigPoly2 Dβ Dθ ℝ}

/-- The polar and swirl tables vanish on the axis. -/
theorem axis (hp : OddVelocityParity p) (k : Fin 3) (hk : k ≠ 0) (β : ℝ) :
    (p k).eval β 0 = 0 ∧ (p k).eval β Real.pi = 0 := by
  have hf : velocityParityθ₀ k = false := by
    fin_cases k
    · exact absurd rfl hk
    · rfl
    · rfl
  have h0 : (p k).eval β 0 = 0 := by
    have h := hp.θ₀ k β 0
    rw [hf] at h
    simp only [mul_zero, sub_zero, Bool.cond_false, neg_one_mul] at h
    linarith
  refine ⟨h0, ?_⟩
  have h := hp.θπ k β 0
  rw [show 2 * (Real.pi / 2) - 0 = Real.pi by ring, h0, mul_zero] at h
  exact h

/-- The summed squares are symmetric about the equator. -/
theorem sum_sq_pi_sub (hp : OddVelocityParity p) (β θ : ℝ) :
    ∑ k, (p k).eval β (Real.pi - θ) ^ 2 = ∑ k, (p k).eval β θ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Real.pi - θ = 2 * (Real.pi / 2) - θ by ring, hp.θπ k β θ]
  cases velocityParityθπ k <;> simp

end OddVelocityParity

/-- The field with the weighted frame tables `p` at the scale `s`: frame components
`cos² β / sin β · p_k (β, θ)` at the radius `s tan β`. -/
abbrev oddTableField {Dβ Dθ : ℕ} (s : ℝ) (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) : ℝ^3 → ℝ^3 :=
  compactifiedFrameField s fun k β θ ↦ (p k).eval β θ

/-- At positive compactification scale, a finite table with odd residual velocity parity defines a
square-integrable frame field; angular axis vanishing and equatorial symmetry supply the
required coordinate regularity. -/
theorem memLp_two_oddTableField {Dβ Dθ : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hp : OddVelocityParity p) :
    MemLp (oddTableField s p) 2 volume :=
  memLp_two_compactifiedFrameField (T := fun k β θ ↦ (p k).eval β θ) hs
    (fun k ↦ (p k).continuous_eval) (fun k hk β ↦ hp.axis k hk β) hp.sum_sq_pi_sub

end NavierStokes.Nonuniqueness.Determinant
