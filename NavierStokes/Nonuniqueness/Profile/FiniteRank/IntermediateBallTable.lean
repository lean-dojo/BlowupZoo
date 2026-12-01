/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRows
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel
public import NavierStokes.Nonuniqueness.Ball.QGram.TableFieldError

/-!
# The intermediate fields at the nodes of the ball rule as table rows

For the table kernel of the ball rule (`Ball.tableNodeOut`), the frame component `i` of the
intermediate field `a` over the normalization `(4π)^(-1/2)` of the eigenfunctions is, at
`r = 32 u / v` and `0 < θ < π`, the angular series `evenTableExact u v a i θ` of the exact
coefficients (`evenTableExact_eq_inner`). Its table rows `evenTableCoef u v a i τ` are a cosine
part (`τ = false`) for the radial component and a sine part for the polar and swirl components,
the rows `evenBallPRow` on the window `300` and the grid `2^-48`; the other parts vanish, the
intermediate tables having the angular modes `cos 2lθ`, `sin 2lθ` and `sin (2l+1)θ`. Every row is
a sum of elementary rows of its coefficients (`evenBallPRowOf_eq_sum`), so that:

* the packed rows `evenTableRows u v a` are those of the kernel (`evenTableRows_get`);
* the trigonometric sums of the rows are within `150 / 2^47` of the exact series at every `θ`
  (`abs_tableTrig_evenTableCoef_sub_le`);
* the rows are symmetric or antisymmetric about the slot `300` (`evenTableCoef_reflect`), fit in
  signed slots of `128` bits (`zFits_evenTableCoef`) and vanish from the slot `601`
  (`evenTableCoef_eq_zero_of_le`);
* the exact series is at most the row sum `evenTableAbs` on the grid `2^-47`
  (`abs_evenTableExact_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics PDE.CoordinateSystems.Spherical Finset
open NavierStokes.Nonuniqueness.Ball (TableRows tableTrig trigSum trigFun trigArg)
open PDE.Analysis (trigMode)
open scoped RealInnerProductSpace

variable {u v : ℕ}

/-! ### Elementary rows -/

/-- The two-sided elementary row of the frequency `f` on the window `300`: `1` at the slot
`300 + f` and `±1` at `300 - f` for `f > 0` (`+` for a cosine row, `c = true`), and `2` at the
slot `300` for `f = 0` in a cosine row. -/
def elemRow (c : Bool) (f q : ℕ) : ℤ :=
  if f = 0 then (if c = true ∧ q = 300 then 2 else 0)
  else (if q = 300 + f then 1 else 0) + (if q + f = 300 then (if c = true then 1 else -1) else 0)

/-- The weight `∑_q elemRow c f q 2^(128 q)` of an elementary row in a packed row (the powers
of two formed in `ℕ`, so that the kernel evaluates them by its fast arithmetic). -/
def elemPack (c : Bool) (f : ℕ) : ℤ :=
  if f = 0 then (if c = true then Int.ofNat (2 * 2 ^ (128 * (300 + f))) else 0)
  else Int.ofNat (2 ^ (128 * (300 + f))) +
    (if c = true then 1 else -1) * Int.ofNat (2 ^ (128 * (300 - f)))

/-- An elementary Laurent row vanishes unless the slot represents its prescribed absolute frequency
about center 300. -/
theorem elemRow_eq_zero {c : Bool} {f q : ℕ} (h : f ≠ (q - 300) + (300 - q)) :
    elemRow c f q = 0 := by
  unfold elemRow
  split_ifs <;> first | rfl | omega

/-- The pointwise form of an elementary row against a function of the slot. -/
theorem elemRow_mul (c : Bool) {f : ℕ} (hf : f ≤ 299) {R : Type*} [Ring R] (g : ℕ → R) (q : ℕ) :
    (elemRow c f q : R) * g q =
      if f = 0 then (if q = 300 then (if c = true then 2 else 0) * g q else 0)
      else (if q = 300 + f then g q else 0) +
        (if q = 300 - f then (if c = true then 1 else -1) * g q else 0) := by
  unfold elemRow
  by_cases hf0 : f = 0
  · subst hf0
    by_cases hq : q = 300 <;> cases c <;> simp [hq]
  · rw [ite_eq_right hf0, ite_eq_right hf0]
    by_cases h1 : q = 300 + f
    · have h2 : ¬(q + f = 300) := by omega
      have h3 : ¬(q = 300 - f) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h3]
      simp
    · by_cases h2 : q + f = 300
      · have h3 : q = 300 - f := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h3]
        cases c <;> simp
      · have h3 : ¬(q = 300 - f) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]
        simp

/-- A sum of an elementary row against a function of the slot. -/
theorem sum_elemRow_mul (c : Bool) {f : ℕ} (hf : f ≤ 299) {R : Type*} [CommRing R]
    (g : ℕ → R) :
    ∑ q ∈ range 601, (elemRow c f q : R) * g q =
      if f = 0 then (if c = true then 2 else 0) * g 300
      else g (300 + f) + (if c = true then 1 else -1) * g (300 - f) := by
  rw [sum_congr rfl fun q _ ↦ elemRow_mul c hf g q]
  by_cases hf0 : f = 0
  · simp only [hf0, ↓reduceIte]
    rw [sum_ite_eq', ite_eq_left (show 300 ∈ range 601 by simp)]
  · simp only [hf0, ↓reduceIte]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (show 300 + f ∈ range 601 by simp; omega),
      ite_eq_left (show 300 - f ∈ range 601 by simp; omega)]

/-- An elementary Laurent row evaluates to twice its trigonometric mode, except that the
zero-frequency sine row vanishes. -/
theorem sum_elemRow_trig (c : Bool) {f : ℕ} (hf : f ≤ 299) (θ : ℝ) :
    ∑ q ∈ range 601, (elemRow c f q : ℝ) * trigFun (!c) (trigArg 300 q θ) =
      if f = 0 ∧ c = false then 0 else 2 * trigFun (!c) ((f : ℝ) * θ) := by
  rw [sum_elemRow_mul c hf]
  have a1 : trigArg 300 (300 + f) θ = (f : ℝ) * θ := by unfold trigArg; push_cast; ring
  have a2 : trigArg 300 (300 - f) θ = -((f : ℝ) * θ) := by
    unfold trigArg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have a0 : trigArg 300 300 θ = 0 := by unfold trigArg; push_cast; ring
  by_cases hf0 : f = 0
  · subst hf0
    cases c <;> simp [a0, trigFun]
  · rw [ite_eq_right hf0, a1, a2,
      ite_eq_right (show ¬(f = 0 ∧ c = false) from fun h ↦ hf0 h.1)]
    cases c <;> simp [trigFun, Real.sin_neg, Real.cos_neg] <;> ring

/-- The base-`2^128` polynomial of an elementary 601-slot row equals its packed expression. -/
theorem sum_elemRow_pack (c : Bool) {f : ℕ} (hf : f ≤ 299) :
    ∑ q ∈ range 601, elemRow c f q * 2 ^ (128 * q) = elemPack c f := by
  have h := sum_elemRow_mul c hf (R := ℤ) (fun q ↦ (2 : ℤ) ^ (128 * q))
  simp only [Int.cast_id] at h
  rw [h]
  unfold elemPack
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hf0 : f = 0
  · rw [ite_eq_left hf0, ite_eq_left hf0, hf0, Nat.add_zero]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
  · rw [ite_eq_right hf0, ite_eq_right hf0]

/-- **An elementary row is symmetric (cosine) or antisymmetric (sine) about the slot `300`.** -/
theorem elemRow_reflect (c : Bool) {f : ℕ} (hf : f ≤ 299) {q : ℕ} (hq : q < 601) :
    elemRow c f (600 - q) = if c = true then elemRow c f q else -elemRow c f q := by
  unfold elemRow
  by_cases hf0 : f = 0
  · subst hf0
    by_cases hq3 : q = 300
    · subst hq3; cases c <;> simp
    · have h6 : ¬(600 - q = 300) := by omega
      cases c <;> simp [hq3, h6]
  · simp only [hf0, ↓reduceIte]
    have e1 : (600 - q = 300 + f) ↔ (q + f = 300) := by omega
    have e2 : (600 - q + f = 300) ↔ (q = 300 + f) := by omega
    simp only [e1, e2]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

/-- The elementary row of the mode `l` of the component `i`. -/
def ballElem (i : Fin 3) (l q : ℕ) : ℤ := elemRow (decide ((i : ℕ) = 0)) (evenBallFreq i l) q

/-- For a fixed frame component, the intermediate angular frequency map is injective. -/
theorem evenBallFreq_inj {i : Fin 3} {l l' : ℕ} (h : evenBallFreq i l = evenBallFreq i l') :
    l = l' := by
  unfold evenBallFreq at h
  cases hb : Nat.beq (i : ℕ) 2 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h <;> omega

/-- A zero intermediate angular frequency can occur only at angular index zero in a nonswirl
component. -/
theorem evenBallFreq_eq_zero {i : Fin 3} {l : ℕ} (h : evenBallFreq i l = 0) :
    l = 0 ∧ (i : ℕ) ≠ 2 := by
  unfold evenBallFreq at h
  cases hb : Nat.beq (i : ℕ) 2 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · exact ⟨by omega, fun h2 ↦ by rw [h2] at hb; exact absurd hb (by decide)⟩
  · omega

/-- For a frame index, the Boolean nonzero test is the negation of the natural zero test. -/
theorem decide_ne_zero_eq (i : Fin 3) : decide (i ≠ 0) = !decide ((i : ℕ) = 0) := by
  fin_cases i <;> rfl

/-- **The rows as sums of elementary rows.** -/
theorem evenBallPRowOf_eq_sum (half : List ℤ) (a : ℕ) (i : Fin 3) {q : ℕ} (hq : q ≤ 600) :
    evenBallPRowOf half a i q = ∑ l ∈ range 150, half.getD (150 * a + l) 0 * ballElem i l q := by
  by_cases h : ∃ l < 150, evenBallFreq i l = (q - 300) + (300 - q)
  · obtain ⟨l, hl, hfl⟩ := h
    rw [sum_eq_single l (fun l' _ hne ↦ by
        rw [ballElem, elemRow_eq_zero (fun h' ↦ hne (evenBallFreq_inj (h'.trans hfl.symm))),
          mul_zero])
      (fun h' ↦ absurd (mem_range.mpr hl) h')]
    unfold ballElem
    by_cases hf0 : evenBallFreq i l = 0
    · obtain ⟨rfl, -⟩ := evenBallFreq_eq_zero hf0
      have hq3 : q = 300 := by omega
      subst hq3
      rw [evenBallPRowOf_center, hf0]
      unfold elemRow
      by_cases hi : (i : ℕ) = 0 <;> simp [hi, mul_comm]
    · have hfle := evenBallFreq_le (k := i) hl
      unfold elemRow
      rw [ite_eq_right hf0]
      rcases (show q = 300 + evenBallFreq i l ∨ q + evenBallFreq i l = 300 by omega) with
        hq' | hq'
      · have h2 : ¬(q + evenBallFreq i l = 300) := by omega
        rw [ite_eq_left hq', ite_eq_right h2, hq', evenBallPRowOf_add hl (by omega)]
        ring
      · have h1 : ¬(q = 300 + evenBallFreq i l) := by omega
        rw [ite_eq_right h1, ite_eq_left hq', show q = 300 - evenBallFreq i l by omega,
          evenBallPRowOf_sub hl (by omega)]
        by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  · push Not at h
    rw [evenBallPRowOf_eq_zero half a i (fun l hl ↦ h l hl)]
    exact (sum_eq_zero fun l hl ↦ by
      rw [ballElem, elemRow_eq_zero (h l (mem_range.mp hl)), mul_zero]).symm

/-- The intermediate angular mode is the cosine mode for the radial component and the sine mode for
the other components, at `evenBallFreq`. -/
theorem thetaMode_eq_trigFun (i : Fin 3) (l : ℕ) (θ : ℝ) :
    thetaMode i l θ = trigFun (decide (i ≠ 0)) ((evenBallFreq i l : ℝ) * θ) := by
  rw [evenBallFreq_eq]
  unfold thetaMode trigMode thetaKind trigFun
  fin_cases i <;> simp

/-- The trigonometric sum of an elementary row in the part of its component. -/
theorem sum_ballElem_trig (i : Fin 3) {l : ℕ} (hl : l < 150) (θ : ℝ) :
    ∑ q ∈ range 601, (ballElem i l q : ℝ) * trigFun (decide (i ≠ 0)) (trigArg 300 q θ) =
      2 * thetaMode i l θ := by
  have hfle := evenBallFreq_le (k := i) hl
  unfold ballElem
  rw [thetaMode_eq_trigFun, decide_ne_zero_eq, sum_elemRow_trig _ hfle]
  by_cases hc : evenBallFreq i l = 0 ∧ decide ((i : ℕ) = 0) = false
  · have hi : (i : ℕ) ≠ 0 := by
      intro h
      have := hc.2
      simp [h] at this
    rw [ite_eq_left hc, hc.1, show decide ((i : ℕ) = 0) = false from hc.2]
    simp [trigFun]
  · rw [ite_eq_right hc]

/-! ### The table rows -/

/-- The part `τ` of the table row of the component `i` of the field `a` at `r = 32 u / v`: the
row `evenBallPRow` for the part of the component (cosine for `i = 0`, sine otherwise), `0` for
the other part. -/
def evenTableCoef (u v a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  if τ = decide (i ≠ 0) then evenBallPRow a i u v q else 0

/-- The positive part of the coefficient of the entry `idx` on the grid `2^-47`. -/
def ballPPos (i : Fin 3) (u v idx : ℕ) : ℕ :=
  Nat.sub (slot 264 idx (ballPRows i u v)) (ballWeight u v)

/-- The negative part of the coefficient of the entry `idx` on the grid `2^-47`. -/
def ballPNeg (i : Fin 3) (u v idx : ℕ) : ℕ :=
  Nat.sub (ballWeight u v) (slot 264 idx (ballPRows i u v))

/-- Each signed radial-node coefficient is the difference of its nonnegative positive and negative
programs. -/
theorem ballPCoef_eq_pos_sub_neg (i : Fin 3) (u v idx : ℕ) :
    ballPCoef i u v idx = (ballPPos i u v idx : ℤ) - ballPNeg i u v idx := by
  unfold ballPCoef ballPPos ballPNeg
  simp only [Nat.sub_eq]
  omega

/-- The packed elementary row of the frequency `f` times `p - n`, split into the parts with the
coefficient `p` and with `n` (all in `ℕ`): this is the part with `p`. -/
def elemPackPN (c : Bool) (f p n : ℕ) : ℕ :=
  if f = 0 then (if c = true then 2 * p * 2 ^ (128 * (300 + f)) else 0)
  else p * 2 ^ (128 * (300 + f)) + (if c = true then p else n) * 2 ^ (128 * (300 - f))

/-- Subtracting the two swapped positive/negative elementary packs gives the signed coefficient
times the elementary packed row. -/
theorem elemPackPN_sub (c : Bool) (f p n : ℕ) :
    ((elemPackPN c f p n : ℕ) : ℤ) - elemPackPN c f n p = ((p : ℤ) - n) * elemPack c f := by
  unfold elemPackPN elemPack
  simp only [Int.ofNat_eq_natCast]
  generalize (2 : ℕ) ^ (128 * (300 + f)) = A
  generalize (2 : ℕ) ^ (128 * (300 - f)) = B
  split_ifs <;> push_cast <;> ring

/-- The packed row of the component `i` of the field `a`: the sum of the elementary rows of its
coefficients, formed as the difference of two sums in `ℕ`. -/
def evenTablePack (u v a : ℕ) (i : Fin 3) : ℤ :=
  Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((i : ℕ) = 0)) (evenBallFreq i l)
      (ballPPos i u v (150 * a + l)) (ballPNeg i u v (150 * a + l))) -
    Int.ofNat (natSum 150 fun l ↦ elemPackPN (decide ((i : ℕ) = 0)) (evenBallFreq i l)
      (ballPNeg i u v (150 * a + l)) (ballPPos i u v (150 * a + l)))

/-- The packed node table is the sum of its 150 signed node coefficients times their elementary
angular packs. -/
theorem evenTablePack_eq (u v a : ℕ) (i : Fin 3) :
    evenTablePack u v a i = ∑ l ∈ range 150,
      ballPCoef i u v (150 * a + l) * elemPack (decide ((i : ℕ) = 0)) (evenBallFreq i l) := by
  unfold evenTablePack
  rw [natSum_eq_sum, natSum_eq_sum, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_sum,
    Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [elemPackPN_sub, ballPCoef_eq_pos_sub_neg]

/-- **The table rows of the intermediate field `a` at the node `r = 32 u / v`.** -/
def evenTableRows (u v a : ℕ) : TableRows :=
  if a < 19 then ⟨evenTablePack u v a 0, 0, 0, evenTablePack u v a 1, 0, evenTablePack u v a 2⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- The exact angular series of the component `i` of the field `a` at `r = 32 u / v`. -/
def evenTableExact (u v a : ℕ) (i : Fin 3) (θ : ℝ) : ℝ :=
  ∑ l ∈ range 150, ballPCoefExact i u v (150 * a + l) * thetaMode i l θ

/-- The bound of the exact series from the coefficients: `∑_l (|c_l| + 1)` on the grid
`2^-47`. -/
def evenTableAbs (u v a : ℕ) (i : Fin 3) : ℕ :=
  natSum 150 fun l ↦ ballPPos i u v (150 * a + l) + ballPNeg i u v (150 * a + l) + 1

/-- For each of the 19 fields and 601 active slots, the node row is the sum of coefficient-weighted
elementary angular rows. -/
theorem evenBallPRow_eq_sum {a : ℕ} (ha : a < 19) (i : Fin 3) {q : ℕ} (hq : q ≤ 600) :
    evenBallPRow a i u v q = ∑ l ∈ range 150, ballPCoef i u v (150 * a + l) * ballElem i l q := by
  rw [evenBallPRow, evenBallPRowOf_eq_sum _ a i hq]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [evenBallCoefs_getD i.isLt (by have := mem_range.mp hl; omega)]

/-- Node rows for field indices from 19 onward vanish. -/
theorem evenBallPRow_of_ge {a : ℕ} (ha : 19 ≤ a) (i : Fin 3) (q : ℕ) :
    evenBallPRow a i u v q = 0 := by
  have hz : ∀ l, (evenBallCoefs i u v).getD (150 * a + l) 0 = 0 := fun l ↦
    List.getD_eq_default _ _ (by simp [evenBallCoefs]; omega)
  have hz0 : (evenBallCoefs i u v).getD (150 * a) 0 = 0 := by simpa using hz 0
  unfold evenBallPRow evenBallPRowOf
  dsimp only
  split_ifs <;> simp only [hz, hz0, mul_zero, neg_zero]

/-- Every table coefficient beyond the 601-slot angular window vanishes. -/
theorem evenTableCoef_eq_zero_of_le (u v a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ} (hq : 601 ≤ q) :
    evenTableCoef u v a i τ q = 0 := by
  unfold evenTableCoef
  split_ifs
  · unfold evenBallPRow evenBallPRowOf
    dsimp only
    rw [ite_eq_left (Or.inl (by omega))]
  · rfl

/-- **The packed rows are those of the kernel.** -/
theorem evenTableRows_get (a : ℕ) (i : Fin 3) (τ : Bool) :
    (evenTableRows u v a).get i τ = zPack 128 601 (evenTableCoef u v a i τ) := by
  by_cases ha : a < 19
  swap
  · have e : evenTableCoef u v a i τ = fun _ ↦ 0 := funext fun q ↦ by
      unfold evenTableCoef
      split_ifs
      · exact evenBallPRow_of_ge (by omega) i q
      · rfl
    rw [e]
    unfold evenTableRows
    rw [ite_eq_right ha]
    fin_cases i <;> cases τ <;> simp [TableRows.get, zPack]
  have hpack : ∀ k : Fin 3, evenTablePack u v a k = zPack 128 601 (evenBallPRow a k u v) := by
    intro k
    rw [evenTablePack_eq]
    unfold zPack
    symm
    calc ∑ q ∈ range 601, evenBallPRow a k u v q * 2 ^ (128 * q)
        = ∑ q ∈ range 601, ∑ l ∈ range 150,
            ballPCoef k u v (150 * a + l) * ballElem k l q * 2 ^ (128 * q) :=
          sum_congr rfl fun q hq ↦ by
            rw [evenBallPRow_eq_sum ha k (by have := mem_range.mp hq; omega), sum_mul]
      _ = ∑ l ∈ range 150, ∑ q ∈ range 601,
            ballPCoef k u v (150 * a + l) * ballElem k l q * 2 ^ (128 * q) := sum_comm
      _ = _ := sum_congr rfl fun l hl ↦ by
          rw [← sum_elemRow_pack _ (evenBallFreq_le (k := k) (mem_range.mp hl)), mul_sum]
          refine sum_congr rfl fun q _ ↦ ?_
          unfold ballElem
          ring
  have key : ∀ k : Fin 3, ∀ τ : Bool, (evenTableRows u v a).get k τ =
      if τ = decide (k ≠ 0) then evenTablePack u v a k else 0 := by
    intro k τ
    fin_cases k <;> cases τ <;> simp [TableRows.get, evenTableRows, ha]
  rw [key]
  by_cases hτ : τ = decide (i ≠ 0)
  · have e : evenTableCoef u v a i τ = evenBallPRow a i u v :=
      funext fun q ↦ by unfold evenTableCoef; rw [ite_eq_left hτ]
    rw [ite_eq_left hτ, e, hpack]
  · have e : evenTableCoef u v a i τ = fun _ ↦ 0 :=
      funext fun q ↦ by unfold evenTableCoef; rw [ite_eq_right hτ]
    rw [ite_eq_right hτ, e]
    simp only [zPack, zero_mul, sum_const_zero]

/-- **The rows are symmetric or antisymmetric about the slot `300`.** -/
theorem evenTableCoef_reflect {a : ℕ} (ha : a < 19) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    evenTableCoef u v a i τ (600 - q) =
      if τ then -evenTableCoef u v a i τ q else evenTableCoef u v a i τ q := by
  have hel : ∀ l < 150, ballElem i l (600 - q) =
      if (i : ℕ) = 0 then ballElem i l q else -ballElem i l q := by
    intro l hl
    unfold ballElem
    rw [elemRow_reflect _ (evenBallFreq_le (k := i) hl) hq]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  unfold evenTableCoef
  by_cases hτ : τ = decide (i ≠ 0)
  · rw [ite_eq_left hτ, ite_eq_left hτ, evenBallPRow_eq_sum ha i (by omega),
      evenBallPRow_eq_sum ha i (by omega)]
    rw [sum_congr rfl fun l hl ↦ by rw [hel l (mem_range.mp hl)]]
    subst hτ
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = 0 := Fin.ext hi
      simp [hi']
    · have hi' : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
      simp [hi, hi', sum_neg_distrib]
  · rw [ite_eq_right hτ, ite_eq_right hτ]
    simp

/-- The 2850 radial-node coefficients have magnitude at most `2^102` under the stated rational-node
aspect-ratio bound. -/
theorem abs_ballPCoef_lt (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) (k : Fin 3)
    {i : ℕ} (hi : i < 2850) : |ballPCoef k u v i| ≤ 2 ^ 102 := by
  have hu : 0 < u := by omega
  have hW := ballWeight_lt hv huv
  have hs : slot 264 i (ballPRows k u v) < 2 ^ 102 := by
    rw [slot_ballPRows hv huv k hi, Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 := slot_lt 135 i (ballFirstStage k u v)
    have h2 : (slot 135 i (ballFirstStage k u v) + (2 ^ 162 - 2 ^ 134)) * ballWeight u v ≤
        (2 ^ 135 + 2 ^ 162) * 2 ^ 100 := Nat.mul_le_mul (by omega) hW.le
    calc _ ≤ (2 ^ 135 + 2 ^ 162) * 2 ^ 100 + 2 ^ 161 := by omega
      _ < 2 ^ 102 * 2 ^ 162 := by norm_num
  have hs' : ((slot 264 i (ballPRows k u v) : ℕ) : ℤ) < 2 ^ 102 := by exact_mod_cast hs
  have hW' : ((ballWeight u v : ℕ) : ℤ) < 2 ^ 100 := by exact_mod_cast hW
  have h0 : (0 : ℤ) ≤ ((slot 264 i (ballPRows k u v) : ℕ) : ℤ) := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ ((ballWeight u v : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold ballPCoef
  rw [abs_le]
  constructor <;> linarith

/-- A uniform bound `B` on a field’s 150 coefficients bounds each assembled Laurent slot by `2B`. -/
theorem abs_evenBallPRowOf_le {half : List ℤ} {a k : ℕ} {B : ℤ}
    (hB : ∀ l < 150, |half.getD (150 * a + l) 0| ≤ B) (q : ℕ) :
    |evenBallPRowOf half a k q| ≤ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  unfold evenBallPRowOf
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [abs_zero]; linarith
  · have h := hB 0 (by norm_num)
    rw [add_zero] at h
    rw [abs_mul, abs_two]
    linarith
  · rw [abs_zero]; linarith
  · have hL := (not_or.mp (not_or.mp h1).2).1
    have h := hB _ (Nat.lt_of_not_le hL)
    linarith
  · have hL := (not_or.mp (not_or.mp h1).2).1
    have h := hB _ (Nat.lt_of_not_le hL)
    rw [abs_neg]
    linarith

/-- **The rows fit in signed slots of `128` bits.** -/
theorem zFits_evenTableCoef (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) (a : ℕ)
    (i : Fin 3) (τ : Bool) : ZFits 128 601 (evenTableCoef u v a i τ) := by
  have hu : 0 < u := by omega
  intro q _
  have hb : |evenTableCoef u v a i τ q| ≤ 2 * 2 ^ 102 := by
    unfold evenTableCoef
    split_ifs
    · by_cases ha : a < 19
      · refine abs_evenBallPRowOf_le (fun l hl ↦ ?_) q
        rw [evenBallCoefs_getD i.isLt (by omega)]
        exact abs_ballPCoef_lt hv huv i (by omega)
      · rw [evenBallPRow_of_ge (by omega)]
        norm_num
    · simp
  rw [abs_le] at hb
  norm_num
  constructor <;> linarith

/-! ### The trigonometric sums of the rows -/

/-- The 601-slot Laurent evaluation at scale `2^48` equals the 150-mode node-table expansion at
scale `2^47`. -/
theorem sum_evenBallPRow_trig {a : ℕ} (ha : a < 19) (i : Fin 3) (θ : ℝ) :
    ∑ q ∈ range 601, (evenBallPRow a i u v q : ℝ) / 2 ^ 48 *
        trigFun (decide (i ≠ 0)) (trigArg 300 q θ) =
      ∑ l ∈ range 150, (ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * thetaMode i l θ := by
  rw [sum_congr rfl fun q hq ↦ by
    rw [evenBallPRow_eq_sum ha i (by have := mem_range.mp hq; omega)]]
  push_cast
  simp only [sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l hl ↦ ?_
  have h := sum_ballElem_trig i (mem_range.mp hl) θ
  calc ∑ q ∈ range 601, (ballPCoef i u v (150 * a + l) : ℝ) * (ballElem i l q : ℝ) / 2 ^ 48 *
        trigFun (decide (i ≠ 0)) (trigArg 300 q θ)
      = (ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 48 * ∑ q ∈ range 601, (ballElem i l q : ℝ) *
          trigFun (decide (i ≠ 0)) (trigArg 300 q θ) := by
        rw [mul_sum]; refine sum_congr rfl fun q _ ↦ ?_; ring
    _ = _ := by rw [h]; ring

/-- The node table evaluates to its 150 angular modes with signed radial-node coefficients at scale
`2^47`. -/
theorem tableTrig_evenTableCoef {a : ℕ} (ha : a < 19) (i : Fin 3) (θ : ℝ) :
    tableTrig (evenTableCoef u v a) i θ =
      ∑ l ∈ range 150, (ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * thetaMode i l θ := by
  rw [← sum_evenBallPRow_trig ha i θ]
  unfold tableTrig trigSum evenTableCoef
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

/-- **The trigonometric sums of the table rows against the exact series.** -/
theorem abs_tableTrig_evenTableCoef_sub_le (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u)
    {a : ℕ} (ha : a < 19) (i : Fin 3) (θ : ℝ) :
    |tableTrig (evenTableCoef u v a) i θ - evenTableExact u v a i θ| ≤ 150 / 2 ^ 47 := by
  have hu : 0 < u := by omega
  rw [tableTrig_evenTableCoef ha, evenTableExact, ← sum_sub_distrib]
  have hb : ∀ l ∈ range 150, |(ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * thetaMode i l θ -
      ballPCoefExact i u v (150 * a + l) * thetaMode i l θ| ≤ 1 / 2 ^ 47 := by
    intro l hl
    have h := abs_ballPCoef_sub_le hv huv i (i := 150 * a + l)
      (by have := mem_range.mp hl; omega)
    have hm : |thetaMode i l θ| ≤ 1 := by
      unfold thetaMode trigMode
      split_ifs
      · exact Real.abs_cos_le_one _
      · exact Real.abs_sin_le_one _
    have h1 : |(ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 - ballPCoefExact i u v (150 * a + l)|
        ≤ 1 / 2 ^ 47 := by
      rw [show (ballPCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 - ballPCoefExact i u v (150 * a + l)
        = ((ballPCoef i u v (150 * a + l) : ℝ) - 2 ^ 47 * ballPCoefExact i u v (150 * a + l)) /
          2 ^ 47 by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 47)]
      exact div_le_div_of_nonneg_right h (by positivity)
    rw [← sub_mul, abs_mul]
    calc _ ≤ (1 : ℝ) / 2 ^ 47 * 1 := mul_le_mul h1 hm (abs_nonneg _) (by positivity)
      _ = 1 / 2 ^ 47 := mul_one _
  calc _ ≤ ∑ l ∈ range 150, (1 : ℝ) / 2 ^ 47 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    _ = 150 / 2 ^ 47 := by rw [sum_const, card_range]; norm_num

/-! ### The exact series -/

/-- Each exact node-table component is continuous in the angular variable. -/
theorem continuous_evenTableExact (u v a : ℕ) (i : Fin 3) : Continuous (evenTableExact u v a i) :=
  continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_thetaMode i l)

/-- **The exact series is the normalized frame component of the intermediate field.** -/
theorem evenTableExact_eq_inner (hu : 0 < u) (hv : 0 < v) (a : Fin 19) (i : Fin 3) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    evenTableExact u v a i θ = (Ball.eigenvectorNormalization)⁻¹ *
      ⟪frame θ 0 i, intermediateField a (point (32 * u / v) θ 0)⟫ := by
  rw [inner_frame_intermediateField_ballNode hu hv a i hθ, evenTableExact,
    inv_mul_cancel_left₀ Ball.eigenvectorNormalization_pos.ne']

/-- **The exact series is at most the row sum.** -/
theorem abs_evenTableExact_le (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) {a : ℕ}
    (ha : a < 19) (i : Fin 3) (θ : ℝ) :
    |evenTableExact u v a i θ| ≤ (evenTableAbs u v a i : ℝ) / 2 ^ 47 := by
  have hu : 0 < u := by omega
  unfold evenTableExact evenTableAbs
  rw [natSum_eq_sum]
  push_cast
  rw [sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ ?_)
  have h := abs_ballPCoef_sub_le hv huv i (i := 150 * a + l)
    (by have := mem_range.mp hl; omega)
  have hm : |thetaMode i l θ| ≤ 1 := by
    unfold thetaMode trigMode
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  have hpn : |(ballPCoef i u v (150 * a + l) : ℝ)| ≤
      (ballPPos i u v (150 * a + l) : ℝ) + ballPNeg i u v (150 * a + l) := by
    rw [ballPCoef_eq_pos_sub_neg]
    push_cast
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (ballPPos i u v (150 * a + l)) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (ballPNeg i u v (150 * a + l)) : (0 : ℝ) ≤ _)]
  have hc : |ballPCoefExact i u v (150 * a + l)| ≤
      ((ballPPos i u v (150 * a + l) : ℝ) + ballPNeg i u v (150 * a + l) + 1) / 2 ^ 47 := by
    rw [le_div_iff₀ (by positivity)]
    have := abs_sub_abs_le_abs_sub (2 ^ 47 * ballPCoefExact i u v (150 * a + l))
      (ballPCoef i u v (150 * a + l) : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 47), abs_sub_comm] at this
    linarith
  rw [abs_mul]
  calc _ ≤ ((ballPPos i u v (150 * a + l) : ℝ) + ballPNeg i u v (150 * a + l) + 1) / 2 ^ 47 * 1 :=
        mul_le_mul hc hm (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_one]

/-- The reflection hypothesis of the table kernel, with the defect `0`. -/
theorem abs_evenTableCoef_sub_reflect_le {a : ℕ} (ha : a < 19) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    |(evenTableCoef u v a i τ q : ℝ) - (if τ then -(evenTableCoef u v a i τ (600 - q) : ℝ)
      else (evenTableCoef u v a i τ (600 - q) : ℝ))| ≤ 0 := by
  rw [evenTableCoef_reflect ha i τ hq]
  cases τ <;> simp

end NavierStokes.Nonuniqueness.FiniteRank
