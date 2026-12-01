/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowData
public import CAS.Numerics.TrigTableWords

/-!
# Radial mode values at the `β` nodes from a stored table

A literal `lit` of `2 (4N + 1)` signed 64-bit slots stores `trigTable N 62` when its slots
`2k`, `2k + 1` are the entry `k` (`StoredTrig`). At the node `β_j = jπ/(2N)` the cosine and sine
of frequency `f` are the slots of index `f j mod 4N` (`nodeValue`), within `1` of `2^62 cos (f β_j)`
and `2^62 sin (f β_j)` (`nodeValue_cos_sound`, `nodeValue_sin_sound`). The integer mode values
of the transforms of `NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms` follow:

* `modeValC`: `2^62 cos ((2m+1)β_j)`, within `1`;
* `modeValW`: `2^63` times the weighted transform `sin β (cos β ∂_β - sin β)`, from three
  cosines (`cosModeWeighted_eq`), within `2m + 2`;
* `modeValT`: `2^62 tan β cos ((2m+1)β_j)` by the sine recursion of `cosModeTan`, within
  `2m + 1`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics FiniteRank

variable (N lit : ℕ)

/-- The stored literal holds `trigTable N 62`. -/
def StoredTrig : Prop :=
  ∀ k : Fin (4 * N + 1), (signedSlot 64 (2 * k) lit, signedSlot 64 (2 * k + 1) lit) =
    trigTable N 62 k

/-- The stored cosine (`i = 0`) or sine (`i = 1`) of frequency `f` at the node `j`. -/
def nodeValue (i f j : ℕ) : ℤ := signedSlot 64 (2 * (f * j % (4 * N)) + i) lit

/-- The odd cosine modes at the node `j`. -/
def modeValC (j m : ℕ) : ℤ := nodeValue N lit 0 (2 * m + 1) j

/-- Twice the weighted transform at the node `j`, from three odd cosines. -/
def modeValW (j m : ℕ) : ℤ :=
  -(m : ℤ) * nodeValue N lit 0 (if m = 0 then 1 else 2 * m - 1) j -
    nodeValue N lit 0 (2 * m + 1) j + ((m : ℤ) + 1) * nodeValue N lit 0 (2 * m + 3) j

/-- The tangent transform at the node `j` by the sine recursion. -/
def modeValT (j : ℕ) : ℕ → ℤ
  | 0 => nodeValue N lit 1 1 j
  | m + 1 => -modeValT j m - nodeValue N lit 1 (2 * m + 1) j + nodeValue N lit 1 (2 * m + 3) j

variable {N lit}

/-- For a positive mesh size and a valid stored table, reducing the frequency-node product modulo
`4*N` gives simultaneous cosine and sine approximations at precision 62 with unit numerator
error. -/
theorem nodeValue_sound (hN : 0 < N) (h : StoredTrig N lit) (f j : ℕ) :
    TrigApprox 62 (nodeValue N lit 0 f j, nodeValue N lit 1 f j)
      (f * (j * Real.pi / (2 * N))) := by
  have hk : f * j % (4 * N) < 4 * N + 1 := by
    have := Nat.mod_lt (f * j) (show 0 < 4 * N by omega); omega
  have := h ⟨f * j % (4 * N), hk⟩
  simp only [nodeValue, add_zero]
  rw [this, trigTable, trigPi_mod]
  exact trigPi_sound_mul N 62 hN f j

/-- The stored cosine digit approximates `2^62*cos(f*β_j)` within one unit for every natural
frequency and node index, using periodic table lookup. -/
theorem nodeValue_cos_sound (hN : 0 < N) (h : StoredTrig N lit) (f j : ℕ) :
    |(nodeValue N lit 0 f j : ℝ) - 2 ^ 62 * Real.cos (f * (j * Real.pi / (2 * N)))| ≤ 1 :=
  (nodeValue_sound hN h f j).1

/-- The stored sine digit approximates `2^62*sin(f*β_j)` within one unit for every natural frequency
and node index. -/
theorem nodeValue_sin_sound (hN : 0 < N) (h : StoredTrig N lit) (f j : ℕ) :
    |(nodeValue N lit 1 f j : ℝ) - 2 ^ 62 * Real.sin (f * (j * Real.pi / (2 * N)))| ≤ 1 :=
  (nodeValue_sound hN h f j).2

/-- The stored odd cosine mode has unit numerator error at precision 62, uniformly in its radial
index and node. -/
theorem modeValC_sound (hN : 0 < N) (h : StoredTrig N lit) (j m : ℕ) :
    |(modeValC N lit j m : ℝ) - 2 ^ 62 * cosMode m (j * Real.pi / (2 * N))| ≤ 1 := by
  have := nodeValue_cos_sound hN h (2 * m + 1) j
  simp only [modeValC, cosMode]
  push_cast at this
  exact this

/-- The three-cosine integer combination approximates the weighted radial transform at precision 63
within `2*m+2` numerator units, including mode zero. -/
theorem modeValW_sound (hN : 0 < N) (h : StoredTrig N lit) (j m : ℕ) :
    |(modeValW N lit j m : ℝ) - 2 ^ 63 * cosModeWeighted m (j * Real.pi / (2 * N))| ≤
      2 * (m : ℝ) + 2 := by
  set β := j * Real.pi / (2 * N)
  have h1 := nodeValue_cos_sound hN h (if m = 0 then 1 else 2 * m - 1) j
  have h2 := nodeValue_cos_sound hN h (2 * m + 1) j
  have h3 := nodeValue_cos_sound hN h (2 * m + 3) j
  have hc : Real.cos (((if m = 0 then 1 else 2 * m - 1 : ℕ) : ℝ) * β) =
      Real.cos ((2 * (m : ℝ) - 1) * β) := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, Nat.cast_one, one_mul, CharP.cast_eq_zero, mul_zero, zero_sub,
        neg_mul, Real.cos_neg]
    · rw [ite_eq_right hm, Nat.cast_sub (show 1 ≤ 2 * m by omega)]
      push_cast
      ring_nf
  rw [hc] at h1
  push_cast at h2 h3
  set A := (nodeValue N lit 0 (if m = 0 then 1 else 2 * m - 1) j : ℝ) -
    2 ^ 62 * Real.cos ((2 * (m : ℝ) - 1) * β)
  set B := (nodeValue N lit 0 (2 * m + 1) j : ℝ) - 2 ^ 62 * Real.cos ((2 * (m : ℝ) + 1) * β)
  set C := (nodeValue N lit 0 (2 * m + 3) j : ℝ) - 2 ^ 62 * Real.cos ((2 * (m : ℝ) + 3) * β)
  have key : (modeValW N lit j m : ℝ) - 2 ^ 63 * cosModeWeighted m β =
      -(m : ℝ) * A - B + ((m : ℝ) + 1) * C := by
    rw [cosModeWeighted_eq, modeValW]
    simp only [A, B, C]
    push_cast
    ring
  rw [key]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp h3
  rw [abs_le]
  constructor <;> nlinarith

/-- The sine recursion approximates the tangent-weighted cosine transform at precision 62 within
`2*m+1` numerator units, without dividing by the endpoint cosine. -/
theorem modeValT_sound (hN : 0 < N) (h : StoredTrig N lit) (j m : ℕ) :
    |(modeValT N lit j m : ℝ) - 2 ^ 62 * cosModeTan m (j * Real.pi / (2 * N))| ≤
      2 * (m : ℝ) + 1 := by
  set β := j * Real.pi / (2 * N)
  induction m with
  | zero =>
    have := nodeValue_sin_sound hN h 1 j
    simp only [modeValT, cosModeTan, Nat.cast_one, one_mul] at this ⊢
    simpa using this
  | succ n ih =>
    have h1 := nodeValue_sin_sound hN h (2 * n + 1) j
    have h3 := nodeValue_sin_sound hN h (2 * n + 3) j
    push_cast at h1 h3
    have key : (modeValT N lit j (n + 1) : ℝ) - 2 ^ 62 * cosModeTan (n + 1) β =
        -((modeValT N lit j n : ℝ) - 2 ^ 62 * cosModeTan n β) -
          ((nodeValue N lit 1 (2 * n + 1) j : ℝ) - 2 ^ 62 * Real.sin ((2 * (n : ℝ) + 1) * β)) +
          ((nodeValue N lit 1 (2 * n + 3) j : ℝ) -
            2 ^ 62 * Real.sin ((2 * (n : ℝ) + 3) * β)) := by
      simp only [modeValT, cosModeTan]
      push_cast
      ring
    rw [key]
    obtain ⟨a1, a2⟩ := abs_le.mp ih
    obtain ⟨b1, b2⟩ := abs_le.mp h1
    obtain ⟨c1, c2⟩ := abs_le.mp h3
    rw [abs_le]
    push_cast
    constructor <;> linarith

end NavierStokes.Nonuniqueness.Determinant
