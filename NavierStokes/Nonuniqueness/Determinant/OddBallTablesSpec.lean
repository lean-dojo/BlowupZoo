/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallTables
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualStages
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFrozen
public import NavierStokes.Nonuniqueness.Ball.QGram.TableChain

/-!
# The odd tables at the ball nodes as table rows: the facts for the table kernel

At the node `r = 32 u / v` (`0 < u`, `0 < v`, `v ≤ 2^15 u`) the frame component `i` of the
frozen table `P_a` of the odd field `a`, over the normalization `σ = (4π)^(-1/2)`, is for
`0 < θ < π` the angular series `oddBallT u v a i θ = -∑_l c_{ail} Θ_{i,l}(θ)` of the exact
coefficients (`oddBallT_eq_inner`). Its table rows are the slot functions `oddBallTc u v a i τ`:
a cosine part for the radial component and sine parts for the polar and swirl components, sums of
elementary rows of the rounded coefficients (`oddBallCoef`); the other parts vanish. So that:

* the packed rows `oddBallTables u v a` are those of the kernel (`oddBallTables_get`);
* the trigonometric sums of the rows are within `76 / 2^47` of the exact series at every `θ`
  (`abs_tableTrig_oddBallTc_sub_le`);
* the rows are exactly symmetric or antisymmetric about the slot `300`
  (`abs_oddBallTc_sub_reflect_le`, defect `0`), fit in signed slots of `128` bits
  (`zFits_oddBallTc`) and vanish from the slot `601` (`oddBallTc_eq_zero_of_le`);
* the exact series is at most `24` (`abs_oddBallT_le`), from the checked sums of the weighted
  absolute stored coefficients (`oddPStageSumOk`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Shifted (resStageS resSrcCoeff sum_abs_resSrcCoeff_wt)
open Shifted.Zero (residualStages)
open CAS.Numerics PDE.CoordinateSystems.Spherical Finset
open NavierStokes.Nonuniqueness.Ball (TableRows tableTrig trigSum trigFun trigArg)
open scoped RealInnerProductSpace

/-! ### Elementary rows -/

/-- The two-sided elementary row of the frequency `f > 0` on the window `300`: `1` at the slot
`300 + f` and `±1` at `300 - f` (`+` for a cosine row, `c = true`). -/
def oddElemRow (c : Bool) (f q : ℕ) : ℤ :=
  (if q = 300 + f then 1 else 0) + (if q + f = 300 then (if c then 1 else -1) else 0)

/-- For a nonzero frequency at most 300, multiplying an elementary row picks its two distinct slots
at `300±f`, with equal cosine signs or opposite sine signs, over any ring. -/
theorem oddElemRow_mul (c : Bool) {f : ℕ} (hf0 : 0 < f) (hf : f ≤ 300) {R : Type*} [Ring R]
    (g : ℕ → R) (q : ℕ) :
    (oddElemRow c f q : R) * g q = (if q = 300 + f then g q else 0) +
      (if q = 300 - f then (if c then 1 else -1) * g q else 0) := by
  unfold oddElemRow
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
theorem sum_oddElemRow_mul (c : Bool) {f : ℕ} (hf0 : 0 < f) (hf : f ≤ 300) {R : Type*}
    [CommRing R] (g : ℕ → R) :
    ∑ q ∈ range 601, (oddElemRow c f q : R) * g q =
      g (300 + f) + (if c then 1 else -1) * g (300 - f) := by
  rw [sum_congr rfl fun q _ ↦ oddElemRow_mul c hf0 hf g q, sum_add_distrib, sum_ite_eq',
    sum_ite_eq', ite_eq_left (show 300 + f ∈ range 601 by simp; omega),
    ite_eq_left (show 300 - f ∈ range 601 by simp; omega)]

/-- The symmetric or antisymmetric elementary row synthesizes twice its positive-frequency cosine or
sine, explaining the factor between coefficient scale `2^-47` and row scale `2^-48`. -/
theorem sum_oddElemRow_trig (c : Bool) {f : ℕ} (hf0 : 0 < f) (hf : f ≤ 300) (θ : ℝ) :
    ∑ q ∈ range 601, (oddElemRow c f q : ℝ) * trigFun (!c) (trigArg 300 q θ) =
      2 * trigFun (!c) ((f : ℝ) * θ) := by
  rw [sum_oddElemRow_mul c hf0 hf]
  have a1 : trigArg 300 (300 + f) θ = (f : ℝ) * θ := by unfold trigArg; push_cast; ring
  have a2 : trigArg 300 (300 - f) θ = -((f : ℝ) * θ) := by
    unfold trigArg; rw [Nat.cast_sub hf]; push_cast; ring
  rw [a1, a2]
  cases c <;> simp [trigFun, Real.sin_neg, Real.cos_neg] <;> ring

/-- The packed polynomial of an elementary row consists exactly of its two base-`2^128` monomials,
with the component-dependent reflection sign. -/
theorem sum_oddElemRow_pack (c : Bool) {f : ℕ} (hf0 : 0 < f) (hf : f ≤ 300) :
    ∑ q ∈ range 601, oddElemRow c f q * (2 : ℤ) ^ (128 * q) =
      (2 : ℤ) ^ (128 * (300 + f)) + (if c then 1 else -1) * (2 : ℤ) ^ (128 * (300 - f)) :=
  sum_oddElemRow_mul c hf0 hf (R := ℤ) fun q ↦ (2 : ℤ) ^ (128 * q)

/-- Reflection about slot 300 preserves a cosine elementary row and negates a sine elementary row,
with no approximation defect. -/
theorem oddElemRow_reflect (c : Bool) {f : ℕ} (hf0 : 0 < f) {q : ℕ} (hq : q < 601) :
    oddElemRow c f (600 - q) = if c then oddElemRow c f q else -oddElemRow c f q := by
  unfold oddElemRow
  have e1 : (600 - q = 300 + f) ↔ (q + f = 300) := by omega
  have e2 : (600 - q + f = 300) ↔ (q = 300 + f) := by omega
  simp only [e1, e2]
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

/-- An elementary row of frequency at most 300 vanishes from index 601 onward, giving its exact
angular support. -/
theorem oddElemRow_eq_zero_of_le (c : Bool) {f : ℕ} (hf : f ≤ 300) {q : ℕ} (hq : 601 ≤ q) :
    oddElemRow c f q = 0 := by
  unfold oddElemRow
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- At positive frequency the two elementary-row locations are distinct, so every coefficient has
magnitude at most one. -/
theorem abs_oddElemRow_le (c : Bool) {f : ℕ} (hf0 : 0 < f) (q : ℕ) : |oddElemRow c f q| ≤ 1 := by
  unfold oddElemRow
  by_cases h1 : q = 300 + f
  · rw [ite_eq_left h1, ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h1, zero_add]
    split_ifs <;> simp

/-! ### The slot functions and the exact series -/

/-- The slot functions of the table rows of the field `a`: the elementary rows of the
coefficients `-c_{ail}` in the part of the component (cosine for the radial component, sine
otherwise), `0` in the other part and for `a ≥ 25`. -/
def oddBallTc (u v a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  if a < 25 ∧ τ = decide (i ≠ 0) then
    -∑ l ∈ range 150, oddBallCoef i u v (150 * a + l) *
      oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q
  else 0

/-- The frame component `i` of the frozen table of the field `a` at `r = 32 u / v` over the
normalization: the angular series of the exact coefficients. -/
def oddBallT (u v a : ℕ) (i : Fin 3) (θ : ℝ) : ℝ :=
  -∑ l ∈ range 150, oddBallExact i u v (150 * a + l) * oddThetaMode i l θ

/-- The exact frozen-table component at a fixed ball node is continuous in angle, as a finite linear
combination of its angular modes. -/
theorem continuous_oddBallT (u v a : ℕ) (i : Fin 3) : Continuous (oddBallT u v a i) :=
  (continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_oddThetaMode i l)).neg

/-- The analytic odd-field angular mode agrees with the ball kernel convention: radial cosine, polar
and swirl sine, at the matching component frequency. -/
theorem oddThetaMode_eq_trigFun (i : Fin 3) (l : ℕ) (θ : ℝ) :
    oddThetaMode i l θ = trigFun (decide (i ≠ 0)) ((oddBallFreq i l : ℝ) * θ) := by
  unfold oddThetaMode PDE.Analysis.trigMode FiniteRank.thetaKind oddThetaFreq oddBallFreq trigFun
  fin_cases i <;> simp

/-- For the three components, negating the radial-component flag gives exactly the sine-component
flag used by the table kernel. -/
theorem not_decide_eq_zero (i : Fin 3) : (!decide ((i : ℕ) = 0)) = decide (i ≠ 0) := by
  fin_cases i <;> rfl

/-! ### The packed rows -/

private theorem natSub_sub_natSub (x y : ℕ) :
    ((Nat.sub x y : ℕ) : ℤ) - ((Nat.sub y x : ℕ) : ℤ) = x - y := by
  simp only [Nat.sub_eq]
  omega

/-- Subtracting the positive/negative natural encodings gives the negated signed coefficient times
its two-slot elementary angular polynomial. -/
theorem oddBallPN_sub (c : Bool) (f p n : ℕ) :
    ((oddBallPN c f n p : ℕ) : ℤ) - oddBallPN c f p n =
      -((p : ℤ) - n) * ((2 : ℤ) ^ (128 * (300 + f)) +
        (if c then 1 else -1) * (2 : ℤ) ^ (128 * (300 - f))) := by
  unfold oddBallPN
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 : ℤ) ^ (128 * (300 + f)) = A
  generalize (2 : ℤ) ^ (128 * (300 - f)) = B
  cases c <;> simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The packed row of a field is the sum of the packed elementary rows of its coefficients. -/
theorem oddBallRowPack_eq (P k a : ℕ) (c : Bool) :
    oddBallRowPack P k a c = ∑ l ∈ range 150, -((slot 256 (150 * a + l) P : ℤ) - 2 ^ 90) *
      ((2 : ℤ) ^ (128 * (300 + oddBallFreq k l)) +
        (if c then 1 else -1) * (2 : ℤ) ^ (128 * (300 - oddBallFreq k l))) := by
  unfold oddBallRowPack
  dsimp only
  rw [show ∀ x y : ℤ, Int.sub x y = x - y from fun _ _ ↦ rfl, Int.ofNat_eq_natCast,
    Int.ofNat_eq_natCast, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [slot_slotWindow (mem_range.mp hl), oddBallPN_sub, natSub_sub_natSub, Nat.add_comm l]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

section Node

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ 2 ^ 15 * u)
include hu hv hvu

/-- At a positive ball node satisfying the ratio guard, every decoded table coefficient lies between
`-2^90` and `2^116`, uniformly across its 3750 entries. -/
theorem oddBallCoef_mem {k i : ℕ} (hi : i < 3750) :
    -2 ^ 90 ≤ oddBallCoef k u v i ∧ oddBallCoef k u v i < 2 ^ 116 := by
  have h := slot_oddBallPacked hu hv hvu k hi
  have hWA := oddBallWA_le hu hv
  have hWB := oddBallWB_lt hu hv hvu
  have hOff : oddBallOffset u v ≤ 2 ^ 230 + 2 ^ 139 := Nat.sub_le _ _
  have h1 := slot_lt 128 i (oddBallStage k u v true)
  have h2 := slot_lt 128 i (oddBallStage k u v false)
  have hlt : slot 256 i (oddBallPacked k u v) < 2 ^ 116 := by
    rw [h, Nat.div_lt_iff_lt_mul (by positivity)]
    calc _ ≤ 2 ^ 128 * 2 ^ 80 + 2 ^ 128 * 2 ^ 95 + (2 ^ 230 + 2 ^ 139) :=
          add_le_add (add_le_add (Nat.mul_le_mul h1.le hWA) (Nat.mul_le_mul h2.le hWB.le)) hOff
      _ < 2 ^ 116 * 2 ^ 140 := by norm_num
  unfold oddBallCoef
  constructor
  · have : (0 : ℤ) ≤ slot 256 i (oddBallPacked k u v) := Nat.cast_nonneg _
    linarith
  · have : (slot 256 i (oddBallPacked k u v) : ℤ) < 2 ^ 116 := by exact_mod_cast hlt
    linarith

/-- **The rows fit in signed slots of `128` bits.** -/
theorem zFits_oddBallTc (a : ℕ) (i : Fin 3) (τ : Bool) : ZFits 128 601 (oddBallTc u v a i τ) := by
  intro q _
  have hb : |oddBallTc u v a i τ q| ≤ 150 * 2 ^ 116 := by
    unfold oddBallTc
    split_ifs with h
    · rw [abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ range 150, |oddBallCoef i u v (150 * a + l) *
            oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q|
          ≤ ∑ _l ∈ range 150, (2 ^ 116 : ℤ) := sum_le_sum fun l hl ↦ by
            have hm := oddBallCoef_mem hu hv hvu (k := i) (i := 150 * a + l)
              (by have := mem_range.mp hl; omega)
            rw [abs_mul]
            calc _ ≤ 2 ^ 116 * 1 := mul_le_mul (abs_le.mpr ⟨by linarith, hm.2.le⟩)
                  (abs_oddElemRow_le _ (oddBallFreq_pos _ _) q) (abs_nonneg _) (by positivity)
              _ = 2 ^ 116 := mul_one _
        _ = 150 * 2 ^ 116 := by rw [sum_const, card_range]; norm_num
    · simp
  rw [abs_le] at hb
  norm_num
  constructor <;> linarith

end Node

/-- Every odd table-row coefficient vanishes from slot 601 onward, for both angular kinds and all
field selectors. -/
theorem oddBallTc_eq_zero_of_le (u v a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ} (hq : 601 ≤ q) :
    oddBallTc u v a i τ q = 0 := by
  unfold oddBallTc
  split_ifs
  · rw [sum_eq_zero fun l hl ↦ by
      rw [oddElemRow_eq_zero_of_le _ (oddBallFreq_le (mem_range.mp hl)) hq, mul_zero], neg_zero]
  · rfl

/-- The odd ball-table constructor uses exactly the three component coefficient packs produced at
the same rational node. -/
theorem oddBallTables_apply (u v a : ℕ) : oddBallTables u v a =
    oddBallTablesOf (oddBallPacked 0 u v) (oddBallPacked 1 u v) (oddBallPacked 2 u v) a := rfl

/-- **The packed rows are those of the kernel.** -/
theorem oddBallTables_get (u v a : ℕ) (i : Fin 3) (τ : Bool) :
    (oddBallTables u v a).get i τ = zPack 128 601 (oddBallTc u v a i τ) := by
  by_cases ha : a < 25
  swap
  · have e : oddBallTc u v a i τ = fun _ ↦ 0 := funext fun q ↦ by
      unfold oddBallTc
      rw [ite_eq_right (fun h ↦ ha h.1)]
    rw [e, oddBallTables_apply, oddBallTablesOf, ite_eq_right ha]
    simp only [zPack, zero_mul, sum_const_zero]
    fin_cases i <;> cases τ <;> rfl
  have hpack : ∀ k : Fin 3, oddBallRowPack (oddBallPacked k u v) k a (decide ((k : ℕ) = 0)) =
      zPack 128 601 fun q ↦ -∑ l ∈ range 150, oddBallCoef k u v (150 * a + l) *
        oddElemRow (decide ((k : ℕ) = 0)) (oddBallFreq k l) q := by
    intro k
    rw [oddBallRowPack_eq]
    unfold zPack
    symm
    calc ∑ q ∈ range 601, (-∑ l ∈ range 150, oddBallCoef k u v (150 * a + l) *
          oddElemRow (decide ((k : ℕ) = 0)) (oddBallFreq k l) q) * 2 ^ (128 * q)
        = ∑ l ∈ range 150, ∑ q ∈ range 601, -oddBallCoef k u v (150 * a + l) *
            (oddElemRow (decide ((k : ℕ) = 0)) (oddBallFreq k l) q * 2 ^ (128 * q)) := by
          rw [sum_comm]
          refine sum_congr rfl fun q _ ↦ ?_
          rw [neg_mul, sum_mul, ← sum_neg_distrib]
          refine sum_congr rfl fun l _ ↦ ?_
          ring
      _ = _ := sum_congr rfl fun l hl ↦ by
          rw [← mul_sum, sum_oddElemRow_pack _ (oddBallFreq_pos _ _)
            (oddBallFreq_le (mem_range.mp hl))]
          rfl
  have key : ∀ k : Fin 3, ∀ τ : Bool, (oddBallTables u v a).get k τ =
      if τ = decide (k ≠ 0) then
        oddBallRowPack (oddBallPacked k u v) k a (decide ((k : ℕ) = 0)) else 0 := by
    intro k τ
    rw [oddBallTables_apply, oddBallTablesOf, ite_eq_left ha]
    fin_cases k <;> cases τ <;> simp [TableRows.get]
  rw [key]
  by_cases hτ : τ = decide (i ≠ 0)
  · have e : oddBallTc u v a i τ = fun q ↦ -∑ l ∈ range 150, oddBallCoef i u v (150 * a + l) *
        oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q :=
      funext fun q ↦ by unfold oddBallTc; rw [ite_eq_left ⟨ha, hτ⟩]
    rw [ite_eq_left hτ, e, hpack]
  · have e : oddBallTc u v a i τ = fun _ ↦ 0 :=
      funext fun q ↦ by unfold oddBallTc; rw [ite_eq_right (fun h ↦ hτ h.2)]
    rw [ite_eq_right hτ, e]
    simp only [zPack, zero_mul, sum_const_zero]

/-- **The rows are symmetric or antisymmetric about the slot `300`**: the reflection hypothesis of
the table kernel with the defect `0`. -/
theorem abs_oddBallTc_sub_reflect_le (u v a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ} (hq : q < 601) :
    |(oddBallTc u v a i τ q : ℝ) - (if τ then -(oddBallTc u v a i τ (600 - q) : ℝ)
      else (oddBallTc u v a i τ (600 - q) : ℝ))| ≤ 0 := by
  have hel : ∀ l < 150, oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) (600 - q) =
      if (i : ℕ) = 0 then oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q
      else -oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q := by
    intro l _
    rw [oddElemRow_reflect _ (oddBallFreq_pos _ _) hq]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  have e : oddBallTc u v a i τ (600 - q) =
      if τ then -oddBallTc u v a i τ q else oddBallTc u v a i τ q := by
    unfold oddBallTc
    by_cases h : a < 25 ∧ τ = decide (i ≠ 0)
    · rw [ite_eq_left h, ite_eq_left h, sum_congr rfl fun l hl ↦ by rw [hel l (mem_range.mp hl)]]
      obtain ⟨-, rfl⟩ := h
      by_cases hi : (i : ℕ) = 0
      · have hi' : i = 0 := Fin.ext hi
        simp [hi']
      · have hi' : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
        simp [hi, hi', sum_neg_distrib]
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  rw [e]
  cases τ <;> simp

/-! ### The trigonometric sums of the rows -/

/-- For a stored field, the kernel row synthesis is the negative sum of the rounded component
coefficients at scale `2^-47` against their analytic angular modes. -/
theorem tableTrig_oddBallTc {a : ℕ} (ha : a < 25) (u v : ℕ) (i : Fin 3) (θ : ℝ) :
    tableTrig (oddBallTc u v a) i θ =
      -∑ l ∈ range 150, (oddBallCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * oddThetaMode i l θ := by
  set τ₀ := decide (i ≠ 0) with hτ₀
  have hact : trigSum 300 (fun q ↦ (oddBallTc u v a i τ₀ q : ℝ) / 2 ^ 48) τ₀ θ =
      -∑ l ∈ range 150, (oddBallCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * oddThetaMode i l θ := by
    unfold trigSum
    rw [show 2 * 300 + 1 = 601 from rfl]
    have hterm : ∀ q, (oddBallTc u v a i τ₀ q : ℝ) / 2 ^ 48 * trigFun τ₀ (trigArg 300 q θ) =
        ∑ l ∈ range 150, -(oddBallCoef i u v (150 * a + l) : ℝ) / 2 ^ 48 *
          ((oddElemRow (decide ((i : ℕ) = 0)) (oddBallFreq i l) q : ℝ) *
            trigFun τ₀ (trigArg 300 q θ)) := by
      intro q
      unfold oddBallTc
      rw [ite_eq_left ⟨ha, rfl⟩]
      push_cast
      rw [neg_div, sum_div, neg_mul, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun l _ ↦ by ring
    rw [sum_congr rfl fun q _ ↦ hterm q, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [← mul_sum, hτ₀, ← not_decide_eq_zero,
      sum_oddElemRow_trig _ (oddBallFreq_pos _ _) (oddBallFreq_le (mem_range.mp hl)),
      not_decide_eq_zero, ← oddThetaMode_eq_trigFun]
    ring
  have hzero : trigSum 300 (fun q ↦ (oddBallTc u v a i (!τ₀) q : ℝ) / 2 ^ 48) (!τ₀) θ = 0 := by
    unfold trigSum
    refine sum_eq_zero fun q _ ↦ ?_
    have h0 : oddBallTc u v a i (!τ₀) q = 0 := by
      unfold oddBallTc
      refine ite_eq_right (fun h ↦ ?_)
      have h2 := h.2
      rw [← hτ₀] at h2
      cases hd : τ₀ <;> simp [hd] at h2
    change (oddBallTc u v a i (!τ₀) q : ℝ) / 2 ^ 48 * trigFun (!τ₀) (trigArg 300 q θ) = 0
    rw [h0]
    simp
  unfold tableTrig
  cases hd : τ₀
  · rw [hd] at hact hzero
    simp only [Bool.not_false] at hzero
    rw [hact, hzero, add_zero]
  · rw [hd] at hact hzero
    simp only [Bool.not_true] at hzero
    rw [hact, hzero, zero_add]

/-! ### The sizes of the stored coefficients -/

/-- The sums over the angular index of the weighted absolute stored coefficients
`∑_m (2m+1) |C_{akml}| 2^37` of the components of `P` are at most `24 · 2^37` for every field. -/
def oddPStageSumOk : Bool :=
  (List.range 25).all fun a ↦ (List.range 3).all fun k ↦
    Nat.ble (natSum 150 fun l ↦ resStageS residualStages (4 + k) 1 a l) (24 * 2 ^ 37)

/-- All 25 fields and three table components pass the bound `24*2^37` on the summed
first-frequency-weighted absolute columns. -/
theorem oddPStageSumOk_eq : oddPStageSumOk = true := by decide +kernel

/-- For each stored field and table component, the 150 weighted absolute-column sums total at most
`24*2^37`, as extracted from the checked budget. -/
theorem sum_resStageS_le {a k : ℕ} (ha : a < 25) (hk : k < 3) :
    ∑ l ∈ range 150, (resStageS residualStages (4 + k) 1 a l : ℝ) ≤ 24 * 2 ^ 37 := by
  have h := oddPStageSumOk_eq
  unfold oddPStageSumOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_range.mpr hk)
  rw [Nat.ble_eq, natSum_eq_sum] at h3
  exact_mod_cast h3

/-- For each stored field, table component and angular column, the weighted absolute sum of its 301
signed source integers is exactly the stored stage-sum numerator. -/
theorem sum_abs_oddPSlot_wt {a k l : ℕ} (ha : a < 25) (hk : k < 3) (hl : l < 150) :
    ∑ m ∈ range 301, |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| * (2 * m + 1) =
      resStageS residualStages (4 + k) 1 a l := by
  have h := sum_abs_resSrcCoeff_wt residualStages ha (show 4 + k < 7 by omega) hl
    (show 1 < 3 by norm_num)
  have hn : residualKernel.nrows (4 + k) = 301 := by interval_cases k <;> rfl
  have hc : ∀ m, resSrcCoeff residualStages.toResidualData a (4 + k) l m =
      (oddPSlot residualKernel k m (150 * a + l) : ℝ) / 2 ^ 37 := by
    intro m
    unfold resSrcCoeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rfl
  rw [hn] at h
  simp only [hc, resStageWt_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)] at h
  have h' := congrArg (· * (2 : ℝ) ^ 37) h
  simp only [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 37 ≠ 0), sum_mul] at h'
  rw [← h']
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast
  field_simp

private theorem abs_sin_nat_mul_le' (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * x = n * x + x by push_cast; ring, Real.sin_add]
    calc _ ≤ |Real.sin (n * x)| * |Real.cos x| + |Real.cos (n * x)| * |Real.sin x| := by
          simpa only [abs_mul] using abs_add_le (Real.sin (n * x) * Real.cos x)
            (Real.cos (n * x) * Real.sin x)
      _ ≤ n * |Real.sin x| * 1 + 1 * |Real.sin x| :=
          add_le_add (mul_le_mul ih (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (mul_le_mul (Real.abs_cos_le_one _) le_rfl (abs_nonneg _) (by norm_num))
      _ = _ := by push_cast; ring

/-- The exact coefficients are at most the weighted absolute stored coefficients. -/
theorem abs_oddBallExact_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k i : ℕ) :
    |oddBallExact k u v i| ≤
      ∑ m ∈ range 301, |(oddPSlot residualKernel k m i : ℝ)| * (2 * m + 1) / 2 ^ 37 := by
  unfold oddBallExact
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  have hs := sin_ballBeta_pos hu hv
  have hc : Real.cos (ballBeta u v) ^ 2 ≤ 1 := by
    have := Real.cos_sq_le_one (ballBeta u v); linarith
  have hsin : |Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v)| ≤
      (2 * m + 1) * Real.sin (ballBeta u v) := by
    have := abs_sin_nat_mul_le' (2 * m + 1) (ballBeta u v)
    rw [abs_of_pos hs] at this
    push_cast at this
    exact this
  have h1 : |Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
      Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v)| ≤ 2 * m + 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hs.le), div_mul_eq_mul_div,
      div_le_iff₀ hs]
    calc _ ≤ 1 * ((2 * m + 1) * Real.sin (ballBeta u v)) :=
          mul_le_mul hc hsin (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)]
  calc |(oddPSlot residualKernel k m i : ℝ)| / 2 ^ 37 *
        |Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
          Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v)|
      ≤ |(oddPSlot residualKernel k m i : ℝ)| / 2 ^ 37 * (2 * m + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **The exact series is at most `24`.** -/
theorem abs_oddBallT_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {a : ℕ} (ha : a < 25) (i : Fin 3)
    (θ : ℝ) : |oddBallT u v a i θ| ≤ 24 := by
  unfold oddBallT
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm : ∀ l, |oddThetaMode i l θ| ≤ 1 := fun l ↦ by
    unfold oddThetaMode; exact PDE.Analysis.abs_trigMode_le_one _ _
  calc ∑ l ∈ range 150, |oddBallExact i u v (150 * a + l) * oddThetaMode i l θ|
      ≤ ∑ l ∈ range 150, (resStageS residualStages (4 + i) 1 a l : ℝ) / 2 ^ 37 := by
        refine sum_le_sum fun l hl ↦ ?_
        rw [abs_mul, ← sum_abs_oddPSlot_wt ha i.isLt (mem_range.mp hl), sum_div]
        calc _ ≤ (∑ m ∈ range 301,
              |(oddPSlot residualKernel i m (150 * a + l) : ℝ)| * (2 * m + 1) / 2 ^ 37) * 1 :=
              mul_le_mul (abs_oddBallExact_le hu hv _ _) (hm l) (abs_nonneg _)
                (sum_nonneg fun _ _ ↦ by positivity)
          _ = _ := mul_one _
    _ = (∑ l ∈ range 150, (resStageS residualStages (4 + i) 1 a l : ℝ)) / 2 ^ 37 := by rw [sum_div]
    _ ≤ 24 * 2 ^ 37 / 2 ^ 37 := by
        gcongr
        exact sum_resStageS_le ha i.isLt
    _ = 24 := by norm_num

/-- **The trigonometric sums of the table rows against the exact series.** -/
theorem abs_tableTrig_oddBallTc_sub_le {u v : ℕ} (hv : 0 < v)
    (hvu : v ≤ 2 ^ 15 * u) {a : ℕ} (ha : a < 25) (i : Fin 3) (θ : ℝ) :
    |tableTrig (oddBallTc u v a) i θ - oddBallT u v a i θ| ≤ 76 / 2 ^ 47 := by
  have hu : 0 < u := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hK : 1 + 11 * (v : ℝ) / (16 * u) ≤ 22529 := by
    have hv'' : (v : ℝ) ≤ 2 ^ 15 * u := by exact_mod_cast hvu
    have : 11 * (v : ℝ) / (16 * u) ≤ 22528 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hm : ∀ l, |oddThetaMode i l θ| ≤ 1 := fun l ↦ by
    unfold oddThetaMode; exact PDE.Analysis.abs_trigMode_le_one _ _
  have hE : ∀ l < 150,
      ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel i m (150 * a + l) : ℝ)| ≤
      2 * (resStageS residualStages (4 + i) 1 a l : ℝ) := fun l hl ↦ by
    rw [← sum_abs_oddPSlot_wt ha i.isLt hl, mul_sum]
    exact sum_le_sum fun m _ ↦ by
      nlinarith [abs_nonneg (oddPSlot residualKernel i m (150 * a + l) : ℝ)]
  rw [tableTrig_oddBallTc ha, oddBallT, neg_sub_neg, ← sum_sub_distrib]
  have hb : ∀ l ∈ range 150, |oddBallExact i u v (150 * a + l) * oddThetaMode i l θ -
      (oddBallCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 * oddThetaMode i l θ| ≤
      (1 / 2 + 1 / 2 ^ 12 + 22529 / 2 ^ 60 *
        (2 * (resStageS residualStages (4 + i) 1 a l : ℝ))) / 2 ^ 47 := by
    intro l hl
    have h := abs_oddBallCoef_sub_le hv hvu i.isLt (i := 150 * a + l)
      (by have := mem_range.mp hl; omega)
    have hE0 :
        0 ≤ ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel i m (150 * a + l) : ℝ)| :=
      sum_nonneg fun _ _ ↦ by positivity
    have h2 : |(oddBallCoef i u v (150 * a + l) : ℝ) - 2 ^ 47 * oddBallExact i u v (150 * a + l)|
        ≤ 1 / 2 + 1 / 2 ^ 12 +
          22529 / 2 ^ 60 * (2 * (resStageS residualStages (4 + i) 1 a l : ℝ)) := by
      refine h.trans (add_le_add le_rfl ?_)
      calc (1 + 11 * (v : ℝ) / (16 * u)) / 2 ^ 60 *
            ∑ m ∈ range 301, 4 * (m : ℝ) * |(oddPSlot residualKernel i m (150 * a + l) : ℝ)|
          ≤ 22529 / 2 ^ 60 * (2 * (resStageS residualStages (4 + i) 1 a l : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hK (by positivity))
              (hE l (mem_range.mp hl)) hE0 (by positivity)
        _ = _ := rfl
    rw [← sub_mul, abs_mul]
    have e : oddBallExact i u v (150 * a + l) - (oddBallCoef i u v (150 * a + l) : ℝ) / 2 ^ 47 =
        -(((oddBallCoef i u v (150 * a + l) : ℝ) - 2 ^ 47 * oddBallExact i u v (150 * a + l)) /
          2 ^ 47) := by field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 47)]
    calc _ ≤ (1 / 2 + 1 / 2 ^ 12 +
            22529 / 2 ^ 60 * (2 * (resStageS residualStages (4 + i) 1 a l : ℝ))) / 2 ^ 47 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right h2 (by positivity)) (hm l) (abs_nonneg _)
            (by positivity)
      _ = _ := mul_one _
  have hS := sum_resStageS_le ha i.isLt
  calc _ ≤ ∑ l ∈ range 150,
        (1 / 2 + 1 / 2 ^ 12 +
          22529 / 2 ^ 60 * (2 * (resStageS residualStages (4 + i) 1 a l : ℝ))) / 2 ^ 47 :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    _ = (150 * (1 / 2 + 1 / 2 ^ 12) + 22529 / 2 ^ 60 * 2 *
          ∑ l ∈ range 150, (resStageS residualStages (4 + i) 1 a l : ℝ)) / 2 ^ 47 := by
        rw [← sum_div, sum_add_distrib, sum_const, card_range, ← mul_sum, ← mul_sum]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        ring
    _ ≤ (150 * (1 / 2 + 1 / 2 ^ 12) + 22529 / 2 ^ 60 * 2 * (24 * 2 ^ 37)) / 2 ^ 47 := by
        gcongr
    _ ≤ 76 / 2 ^ 47 := by
        gcongr
        norm_num

/-! ### The exact series is the frozen table -/

/-- **The exact series is the normalized frame component of the frozen table.** For
`0 < θ < π`, `oddBallT u v a i θ = σ⁻¹ ⟪frame θ 0 i, P_a (point (32 u / v) θ 0)⟫` with the frozen
table `P_a = oddTableField 22 (frozenP a)` and `σ = (4π)^(-1/2)`. -/
theorem oddBallT_eq_inner {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (a : ℕ) (i : Fin 3) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    oddBallT u v a i θ = (Ball.eigenvectorNormalization)⁻¹ *
      ⟪frame θ 0 i, oddTableField 22 (frozenP a) (point (32 * u / v) θ 0)⟫ := by
  have hσ : Ball.eigenvectorNormalization ≠ 0 := Ball.eigenvectorNormalization_pos.ne'
  rw [← tan_ballBeta (u := u) hv]
  change _ = _ * ⟪frame θ 0 i, compactifiedFrameField 22 (fun k β θ ↦ (frozenP a k).eval β θ)
    (point (22 * Real.tan (ballBeta u v)) θ 0)⟫
  rw [compactifiedFrameField_point (by norm_num) (ballBeta_mem hu hv) hθ 0,
    inner_frame_frameVector]
  simp only [frozenP, PDE.Analysis.TrigPoly2.eval_smul, Algebra.algebraMap_self, RingHom.id_apply]
  rw [storedP, PDE.Analysis.TrigPoly2.eval_resize (by norm_num) (by norm_num), eval_oddPTable]
  unfold oddBallT oddBallExact storedPCoeff
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [← Fin.sum_univ_eq_sum_range (fun m ↦
    (oddPSlot residualKernel (i : ℕ) m (150 * a + _) : ℝ) / 2 ^ 37 *
    (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
      Real.sin ((2 * (m : ℝ) + 1) * ballBeta u v))) 301]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  field_simp

/-! ### The node -/

end NavierStokes.Nonuniqueness.Determinant
