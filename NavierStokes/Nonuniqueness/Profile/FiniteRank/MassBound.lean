/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassNodeValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMomentColumns
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The mass of a combination of decaying fields from the row Gram matrices

For a family of nineteen decaying fields of scale `22` with data rows (`FieldRows`) on the rule
`N = 303` in `β` (index `2a` of the words of the rule `606`) and `P = 612` in `θ`, the node values
of the weighted velocity tables are `tₐ` times the velocity tables (`massNodeT`, `massNodeW`),
approximated by the rounded first stages and the rounded angular parts (`massNodeV`) within the
uniform bound `massNodeError`. The node Gram form is at most `π / (606 · 2^65 · 2^265)` times the
form of the integer matrix `∑ₐ massRowWeight a · massRowGram a` of the row checks, given stored
columns of `massHatPlus` (`sum_nodeGram_le_massRowGram`), so the mass of every combination is
bounded by that integer form (`integral_norm_sq_sum_smul_le_massRowGram`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis

/-- The factor `tₐ` of the weighted tables at the node `a π / 606`. -/
def massNodeT (a : ℕ) : ℝ :=
  if a = 0 then 0 else if a = 303 then -1 else Real.tan (a * Real.pi / (2 * 303))

/-- The velocity table `k` of field `j` at the node, its `β`-derivative at `β = π/2`. -/
def massNodeW (F : Fin 19 → DecayingCoefficients 300 150) (j : Fin 19) (k : Fin 3)
    (a : Fin 304) (b : Fin 613) : ℝ :=
  if (a : ℕ) = 303 then
    ((F j).velocityTrig k).dβ.eval ((a : ℕ) * Real.pi / (2 * 303)) ((b : ℕ) * Real.pi / (2 * 612))
  else
    ((F j).velocityTrig k).eval ((a : ℕ) * Real.pi / (2 * 303)) ((b : ℕ) * Real.pi / (2 * 612))

/-- The node value from the rounded first stage and the rounded angular parts. -/
def massNodeV (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (j : Fin 19) (k : Fin 3) (a : Fin 304)
    (b : Fin 613) : ℝ :=
  (∑ l : Fin 150, (massRounded (massRowStage lit a rad pol sw j k) l : ℝ) *
    massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ 36

/-- The weight of the `β` row `a`: `π / 606 · massRowWeight / 2^65`, zero at `a = 0`. -/
def massOmega (lit : ℕ) (a : Fin 304) : ℝ :=
  if (a : ℕ) = 0 then 0 else Real.pi / 606 * (massRowWeight lit a : ℝ) / 2 ^ 65

/-- The weighted velocity tables at the nodes. -/
theorem weightedVelocityTrig_eq_massNode (F : Fin 19 → DecayingCoefficients 300 150)
    (j : Fin 19) (k : Fin 3) (a : Fin (303 + 1)) (b : Fin (612 + 1)) :
    ((F j).weightedVelocityTrig k).eval (a * Real.pi / (2 * (303 : ℕ)))
      (b * Real.pi / (2 * (612 : ℕ))) = massNodeT a * massNodeW F j k a b := by
  have hπ := Real.pi_pos
  have ha := a.isLt
  push_cast
  by_cases h0 : (a : ℕ) = 0
  · have : ((a : ℕ) : ℝ) = 0 := by exact_mod_cast h0
    rw [this, zero_mul, zero_div, (F j).eval_weightedVelocityTrig (by simp)]
    simp [massNodeT, h0]
  by_cases h3 : (a : ℕ) = 303
  · have : ((a : ℕ) : ℝ) * Real.pi / (2 * 303) = Real.pi / 2 := by
      rw [show ((a : ℕ) : ℝ) = 303 by exact_mod_cast h3]; ring
    rw [this, (F j).eval_weightedVelocityTrig_pi_div_two]
    have e : (303 : ℝ) * Real.pi / (2 * 303) = Real.pi / 2 := by ring
    simp only [massNodeT, massNodeW, h3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.cast_ofNat, e]
    ring
  · have hβ0 : 0 < ((a : ℕ) : ℝ) * Real.pi / (2 * 303) := by
      have : (0 : ℝ) < (a : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      positivity
    have hβ1 : ((a : ℕ) : ℝ) * Real.pi / (2 * 303) < Real.pi / 2 := by
      have : ((a : ℕ) : ℝ) < 303 := by exact_mod_cast (show (a : ℕ) < 303 by omega)
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    have hc : Real.cos (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩).ne'
    rw [(F j).eval_weightedVelocityTrig hc]
    simp only [massNodeT, massNodeW, h0, h3, ↓reduceIte, Real.tan_eq_sin_div_cos]

/-- The uniform error of the node values of the velocity table `k`. -/
def massNodeError (C : ℝ) (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  C * (1 / 2 ^ 62 * T (2 * k) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
    150 * (T (2 * k) + 1) / 2 ^ (36 + 1)

/-- The node values from the rounded first stages are within `massNodeError` of the velocity
tables. -/
theorem abs_massNodeW_sub_massNodeV_le {F : Fin 19 → DecayingCoefficients 300 150} {d : ℕ}
    {rad pol sw : ℕ → ℕ → ℕ} (hF : ∀ j : Fin 19, FieldRows (F j) 36 127 d (rad j) (pol j) (sw j))
    (hcb : ∀ n < 303, slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n)
    {T : ℕ → ℝ} (hT : ∀ κ < 7, ∀ (l : Fin 150) (θ : ℝ), |angularPart 150 κ (trigModes θ) l| ≤ T κ)
    (hT0 : ∀ κ, 0 ≤ T κ) {lit : ℕ} (hlit : WordsSound 606 lit)
    (h₁ : 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ 127) {C : ℝ}
    (hC : ∀ (j : Fin 19) arr βk, fieldCoeffSum (F j) arr βk ≤ C) (j : Fin 19) (k : Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |massNodeW F j k a b - massNodeV lit rad pol sw j k a b| ≤ massNodeError C T k := by
  set θ := ((b : ℕ) : ℝ) * Real.pi / (2 * 612)
  have hβ : ((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * ((606 : ℕ) : ℝ)) =
      ((a : ℕ) : ℝ) * Real.pi / (2 * 303) := by
    push_cast; ring
  have hv : ∀ v : Fin 6, factorArray v = k → factorBeta v = Nat.beq a 303 →
      transportedValues (F j) (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) θ ⟨v, by omega⟩ =
        massNodeW F j k a b →
      |massNodeW F j k a b - massNodeV lit rad pol sw j k a b| ≤ massNodeError C T k := by
    intro v hk hb hW
    have h := abs_transportedValue_sub_massValue_le (hF j) hcb hT (N := 606) (by norm_num) hlit
      (2 * a) h₁ v θ
    rw [hβ, hW, hk, hb] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (hC _ _ _) ?_) le_rfl)
    have := hT0 (2 * (k : ℕ))
    positivity
  -- The values are read off for arbitrary degrees: for the fields of degree 300, reading them by
  -- unfolding makes the kernel expand the trigonometric sums, which does not end when the bodies
  -- of Mathlib's definitions are visible.
  have tv : ∀ {m l : ℕ} (B : DecayingCoefficients m l) (x y : ℝ) (k : Fin 3),
      transportedValues B x y ⟨(k : ℕ) + 3, by omega⟩ = (B.velocityTrig k).dβ.eval x y ∧
        transportedValues B x y ⟨k, by omega⟩ = (B.velocityTrig k).eval x y := by
    intro m l B x y k
    fin_cases k <;> exact ⟨rfl, rfl⟩
  by_cases h3 : (a : ℕ) = 303
  · have hb : Nat.beq a 303 = true := by rw [h3]; rfl
    refine hv ⟨k + 3, by omega⟩ ?_ ?_ ?_
    · fin_cases k <;> simp [factorArray]
    · rw [hb]; fin_cases k <;> simp only [factorBeta] <;> decide
    · simp only [massNodeW, h3, ↓reduceIte]
      exact (tv (F j) _ _ k).1
  · have hb : Nat.beq a 303 = false := Bool.eq_false_iff.mpr fun h ↦ h3 (Nat.eq_of_beq_eq_true h)
    refine hv ⟨k, by omega⟩ ?_ ?_ ?_
    · fin_cases k <;> simp [factorArray]
    · rw [hb]; fin_cases k <;> simp only [factorBeta] <;> decide
    · simp only [massNodeW, h3, ↓reduceIte]
      exact (tv (F j) _ _ k).2

/-- The weight of the row `β = π/2`. -/
theorem massRowWeight_303 (lit : ℕ) : massRowWeight lit 303 = 2 ^ 64 := by
  unfold massRowWeight
  rw [show Nat.beq 303 303 = true from Nat.beq_refl 303]
  exact Bool.cond_true

/-- The row weights bound the trapezoid weights times `tₐ²`. -/
theorem quarterTrapezoidWeight_mul_massNodeT_sq_le {lit : ℕ} (hlit : WordsSound 606 lit)
    (a : Fin (303 + 1)) :
    quarterTrapezoidWeight 303 a * massNodeT a ^ 2 ≤ massOmega lit a := by
  have hπ := Real.pi_pos
  unfold quarterTrapezoidWeight massNodeT massOmega
  by_cases h0 : (a : ℕ) = 0
  · simp [h0]
  by_cases h3 : (a : ℕ) = 303
  · have hw := massRowWeight_303 lit
    have hf : trapezoidFactor 303 303 = 1 / 2 := by simp [trapezoidFactor]
    simp only [↓reduceIte, h3, hw, hf]
    push_cast
    apply le_of_eq
    ring
  · have hw : massRowWeight lit a = 2 * massTanWeight lit (2 * a) := by
      have hb : Nat.beq (a : ℕ) 303 = false :=
        Bool.eq_false_iff.mpr fun h ↦ h3 (Nat.eq_of_beq_eq_true h)
      unfold massRowWeight
      rw [hb, Bool.cond_false, Nat.mul_eq]
    have hf : trapezoidFactor 303 a = 1 := by simp [trapezoidFactor, h0, h3]
    have ha := a.isLt
    have ht := tan_sq_le_massTanWeight hlit (a' := 2 * a) (by omega) (by omega)
    rw [show ((2 * (a : ℕ) : ℕ) : ℝ) * Real.pi / (2 * 606) = ((a : ℕ) : ℝ) * Real.pi / (2 * 303)
      by push_cast; ring] at ht
    simp only [h0, h3, ↓reduceIte, hw, hf]
    have : Real.pi / (2 * 303) * Real.tan (((a : ℕ) : ℝ) * Real.pi / (2 * 303)) ^ 2 ≤
        Real.pi / (2 * 303) * ((massTanWeight lit (2 * a) : ℝ) / 2 ^ 64) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    push_cast
    refine (le_of_eq (by ring)).trans (this.trans (le_of_eq ?_))
    ring

/-- The entries of the integer Gram matrices with the diagonal raised fit in `216` bits. -/
theorem natAbs_massHatPlus_le (h : massConvBoundCheck = true) {c l l' : ℕ} (hc : c < 3)
    (hl : l < 150) (hl' : l' < 150) : (massHatPlus c l l').natAbs ≤ 2 ^ 216 := by
  have h1 := natAbs_massHat_le h hc hl hl'
  have h2 := Nat.mul_le_mul (massRowSumTotalOf_le h hc) (massRowSumOf_lt h hc hl)
  unfold massHatPlus
  split_ifs
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_natCast]
    calc _ ≤ 151 * 151 * (2 ^ 68 * 2 ^ 68 * 2 ^ 65) +
          150 * (151 * 2 ^ 68) * (151 * 2 ^ 68) := Nat.add_le_add h1 h2
      _ ≤ 2 ^ 216 := by norm_num
  · rw [add_zero]
    exact h1.trans (by norm_num)

/-- Two double sums over a family and its index. -/
theorem sum_sum_mul_mul_sum_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℕ → ℝ)
    (M : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i, ∑ j, c i * c j * (∑ l ∈ range n, x i l * ∑ l' ∈ range n, x j l' * M l l') =
      ∑ l ∈ range n, ∑ l' ∈ range n, (∑ i, c i * x i l) * (∑ j, c j * x j l') * M l l' := by
  set F : ι → ι → ℕ → ℕ → ℝ := fun i j l l' ↦ c i * x i l * (c j * x j l') * M l l'
  have hf : ∀ i j, c i * c j * (∑ l ∈ range n, x i l * ∑ l' ∈ range n, x j l' * M l l') =
      ∑ l ∈ range n, ∑ l' ∈ range n, F i j l l' := by
    intro i j
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ by simp only [F]; ring
  have hg : ∀ l l', (∑ i, c i * x i l) * (∑ j, c j * x j l') * M l l' =
      ∑ i, ∑ j, F i j l l' := by
    intro l l'
    rw [Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [hf, hg]
  calc ∑ i, ∑ j, ∑ l ∈ range n, ∑ l' ∈ range n, F i j l l'
      = ∑ i, ∑ l ∈ range n, ∑ j, ∑ l' ∈ range n, F i j l l' :=
        sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ i, ∑ j, ∑ l' ∈ range n, F i j l l' := Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ i, ∑ l' ∈ range n, ∑ j, F i j l l' :=
        sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ l' ∈ range n, ∑ i, ∑ j, F i j l l' :=
        sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- One component: the sine-rule form of a combination of the node values is at most the form of
the integer Gram entries over `2^265`. -/
theorem sum_quarterSinWeight_mul_sq_le_massEntry (hconv : massConvBoundCheck = true)
    {Mcol : ℕ → ℕ} {k : ℕ} (hk : k < 3) (hcol : ∀ l' < 150, Mcol l' = massHatColumn k l')
    (H : Fin 19 → ℕ) (c : Fin 19 → ℝ) :
    ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
      (massRounded (H j) l : ℝ) * massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ 36)) ^ 2 ≤
    (∑ i, ∑ j, c i * c j * (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ)) /
      2 ^ 265 := by
  set θ : Fin 613 → ℝ := fun b ↦ (b : ℕ) * Real.pi / (2 * 612)
  set w : Fin 613 → ℝ := fun b ↦ quarterSinWeight 612 b
  set x : Fin 19 → ℕ → ℝ := fun j l ↦ (massRounded (H j) l : ℝ)
  set v : ℕ → ℝ := fun l ↦ ∑ j, c j * x j l
  set T : ℕ → ℕ → Fin 613 → ℝ := fun l l' b ↦ massTheta k l (θ b) * massTheta k l' (θ b)
  have hv : ∀ b : Fin 613, ∑ j, c j * ((∑ l : Fin 150, x j l * massTheta k l (θ b)) / 2 ^ 36) =
      (∑ l ∈ range 150, v l * massTheta k l (θ b)) / 2 ^ 36 := by
    intro b
    have e1 : ∀ j, c j * ((∑ l : Fin 150, x j l * massTheta k l (θ b)) / 2 ^ 36) =
        (∑ l ∈ range 150, c j * x j l * massTheta k l (θ b)) / 2 ^ 36 := by
      intro j
      rw [mul_div_assoc', Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun l ↦ c j * (x j l * massTheta k l (θ b))) 150]
      refine congrArg (· / (2 : ℝ) ^ 36) (sum_congr rfl fun l _ ↦ by ring)
    rw [sum_congr rfl fun j _ ↦ e1 j, ← Finset.sum_div, Finset.sum_comm]
    refine congrArg (· / (2 : ℝ) ^ 36) (sum_congr rfl fun l _ ↦ ?_)
    simp only [v, Finset.sum_mul]
  have hb : ∀ b : Fin 613, w b * ((∑ l ∈ range 150, v l * massTheta k l (θ b)) / 2 ^ 36) ^ 2 =
      (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (2 ^ 193 * (w b * T l l' b))) /
        2 ^ 265 := by
    intro b
    rw [div_pow, sq, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div,
      Finset.sum_div]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine sum_congr rfl fun l' _ ↦ ?_
    simp only [T]
    field_simp
  have hentry : ∀ i j : Fin 19, (massEntry (massSpread (H i)) (massCombined (H j) Mcol) : ℝ) =
      ∑ l ∈ range 150, x i l * ∑ l' ∈ range 150, x j l' * (massHatPlus k l l' : ℝ) := by
    intro i j
    have hMlt : ∀ l' < 150, Mcol l' < 2 ^ (massWidth * 150) := fun l' hl' ↦ by
      rw [hcol l' hl']; exact (massHatColumn_spec hconv hk hl').1
    have hM : ∀ l < 150, ∀ l' < 150, signedSlot massWidth (149 - l) (Mcol l') =
        massHatPlus k l l' := fun l hl l' hl' ↦ by
      rw [hcol l' hl']; exact (massHatColumn_spec hconv hk hl').2 l hl
    rw [massEntry_eq hMlt hM fun l hl l' hl' ↦ natAbs_massHatPlus_le hconv hk hl hl']
    push_cast
    rfl
  calc ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
        (massRounded (H j) l : ℝ) * massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ 36)) ^ 2
      = ∑ b : Fin 613, (∑ l ∈ range 150, ∑ l' ∈ range 150,
          v l * v l' * (2 ^ 193 * (w b * T l l' b))) / 2 ^ 265 :=
        sum_congr rfl fun b _ ↦ by rw [← hb b, ← hv b]
    _ = (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (2 ^ 193 *
          ∑ b : Fin 613, w b * T l l' b)) / 2 ^ 265 := by
        rw [← Finset.sum_div]
        refine congrArg (· / (2 : ℝ) ^ 265) ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.mul_sum univ (fun b ↦ w b * T l l' b) (2 ^ 193),
          Finset.mul_sum univ _ (v l * v l')]
    _ ≤ (∑ l ∈ range 150, ∑ l' ∈ range 150, v l * v l' * (massHatPlus k l l' : ℝ)) / 2 ^ 265 :=
        div_le_div_of_nonneg_right (sum_sum_massTheta_le_massHatPlus hk v) (by positivity)
    _ = _ := by
        rw [← sum_sum_mul_mul_sum_sum c x (fun l l' ↦ (massHatPlus k l l' : ℝ)) 150]
        simp only [hentry]

/-- Every quadrature weight of the 304-node mass rule is nonnegative. -/
theorem massOmega_nonneg (lit : ℕ) (a : Fin 304) : 0 ≤ massOmega lit a := by
  unfold massOmega
  have := Real.pi_pos
  split_ifs <;> positivity

set_option exponentiation.threshold 300 in
/-- The node Gram form is at most the row-weighted form of the integer Gram matrices of the rows,
given the stored columns of `massHatPlus`. -/
theorem sum_nodeGram_le_massRowGram (hconv : massConvBoundCheck = true) {lit : ℕ}
    {rad pol sw : ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') (c : Fin 19 → ℝ) :
    ∑ i, ∑ j, c i * c j * nodeGram (massOmega lit) (fun b : Fin 613 ↦ quarterSinWeight 612 b)
        (massNodeV lit rad pol sw) i j ≤
      ∑ a : Fin 304, massOmega lit a / 2 ^ 265 *
        ∑ i, ∑ j, c i * c j * (massRowGram lit a rad pol sw Mcol i j : ℝ) := by
  rw [sum_sum_mul_mul_nodeGram]
  refine sum_le_sum fun a _ ↦ ?_
  set E : ℕ → Fin 19 → Fin 19 → ℝ := fun k i j ↦
    (massEntry (massSpread (massRowStage lit a rad pol sw i k))
      (massCombined (massRowStage lit a rad pol sw j k) (Mcol k)) : ℝ)
  have hk : ∀ k : Fin 3, ∑ b : Fin 613, quarterSinWeight 612 b *
      (∑ j, c j * massNodeV lit rad pol sw j k a b) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * E k i j) / 2 ^ 265 := fun k ↦
    sum_quarterSinWeight_mul_sq_le_massEntry hconv k.isLt (hcol k k.isLt)
      (fun j ↦ massRowStage lit a rad pol sw j k) c
  have hrow : ∀ i j : Fin 19, (massRowGram lit a rad pol sw Mcol i j : ℝ) =
      E 0 i j + E 1 i j + E 2 i j := by
    intro i j
    simp only [massRowGram, E]
    push_cast
    rfl
  have hω := massOmega_nonneg lit a
  calc ∑ b : Fin 613, massOmega lit a * quarterSinWeight 612 b *
        ∑ k, (∑ j, c j * massNodeV lit rad pol sw j k a b) ^ 2
      = massOmega lit a * ∑ k : Fin 3, ∑ b : Fin 613, quarterSinWeight 612 b *
          (∑ j, c j * massNodeV lit rad pol sw j k a b) ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ ≤ massOmega lit a * ∑ k : Fin 3, (∑ i, ∑ j, c i * c j * E k i j) / 2 ^ 265 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hk k) hω
    _ = _ := by
        simp only [Fin.sum_univ_three, hrow, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [mul_comm, div_mul_eq_mul_div, mul_comm]
        simp only [← add_div, ← Finset.sum_add_distrib, mul_add]
        ring

set_option exponentiation.threshold 300 in
/-- **The mass of a combination from the row Gram matrices.** -/
theorem integral_norm_sq_sum_smul_le_massRowGram {F : Fin 19 → DecayingCoefficients 300 150}
    (hF : ∀ j, (F j).scale = 22) {d : ℕ} {rad pol sw : ℕ → ℕ → ℕ}
    (hrows : ∀ j : Fin 19, FieldRows (F j) 36 127 d (rad j) (pol j) (sw j))
    (hcb : ∀ n < 303, slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n)
    {T : ℕ → ℝ} (hT : ∀ κ < 7, ∀ (l : Fin 150) (θ : ℝ), |angularPart 150 κ (trigModes θ) l| ≤ T κ)
    (hT0 : ∀ κ, 0 ≤ T κ) {lit : ℕ} (hlit : WordsSound 606 lit)
    (h₁ : 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ 127) {C : ℝ}
    (hC : ∀ (j : Fin 19) arr βk, fieldCoeffSum (F j) arr βk ≤ C)
    (hconv : massConvBoundCheck = true) {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') {η : ℝ} (hη : 0 < η)
    (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 * ((1 + η) * ∑ a : Fin 304, massOmega lit a / 2 ^ 265 *
          ∑ i, ∑ j, c i * c j * (massRowGram lit a rad pol sw Mcol i j : ℝ) +
        (1 + 1 / η) * ((∑ a : Fin 304, massOmega lit a) *
          (19 * ∑ k : Fin 3, massNodeError C T k ^ 2)) * ∑ j, c j ^ 2) := by
  refine (integral_norm_sq_sum_smul_le_of_nodes F (s := 22) (by norm_num) hF (N := 303)
    (P := 612) (by norm_num) (by norm_num) (by norm_num) (fun a ↦ massNodeT a) (massNodeW F)
    (massNodeV lit rad pol sw) (weightedVelocityTrig_eq_massNode F)
    (fun _ k ↦ massNodeError C T k) (abs_massNodeW_sub_massNodeV_le hrows hcb hT hT0 hlit h₁ hC)
    (massOmega lit) (fun b ↦ quarterSinWeight 612 b)
    (quarterTrapezoidWeight_mul_massNodeT_sq_le hlit) (fun _ ↦ le_rfl) hη c).trans ?_
  rw [sum_quarterSinWeight (by norm_num), mul_one]
  have hsum : ∑ j : Fin 19, ∑ k : Fin 3, massNodeError C T k ^ 2 =
      19 * ∑ k : Fin 3, massNodeError C T k ^ 2 := by
    simp
  rw [hsum]
  gcongr
  exact sum_nodeGram_le_massRowGram hconv hcol c

/-! ### The row checks -/

/-- The partial sum of the rows `a₀ ≤ a < a₀ + cnt`. -/
theorem massPartial_eq_sum (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt i j : ℕ) :
    massPartial lit rad pol sw Mcol a₀ cnt i j = ∑ n ∈ range cnt,
      (massRowWeight lit (a₀ + n) : ℤ) * massRowGram lit (a₀ + n) rad pol sw Mcol i j := by
  induction cnt with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- A passing row check bounds the distance of each partial sum from the stored value. -/
theorem abs_massPartial_sub_le {lit : ℕ} {rad pol sw : ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ}
    {a₀ cnt r : ℕ} {S : ℕ → ℤ} (h : massPartialCheck lit rad pol sw Mcol a₀ cnt r S = true)
    {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    |massPartial lit rad pol sw Mcol a₀ cnt i j - 2 ^ r * S (19 * i + j)| ≤ 2 ^ r := by
  unfold massPartialCheck massPartialCheckOf at h
  exact of_decide_eq_true (natAll_spec (natAll_spec h hi) hj)

/-- A sum over `4 m` indices in blocks of four. -/
theorem sum_range_four_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ a ∈ range (4 * m), g a = ∑ t ∈ range m, ∑ n ∈ range 4, g (4 * t + n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih, show 4 * (m + 1) = 4 * m + 4 by ring,
      Finset.sum_range_add]

set_option exponentiation.threshold 400 in
/-- The row-weighted forms over the nodes `a ≥ 1`. -/
theorem sum_massOmega_div_mul_eq (lit : ℕ) (Q : ℕ → ℝ) :
    ∑ a : Fin 304, massOmega lit a / 2 ^ 265 * Q a =
      Real.pi / (606 * 2 ^ 330) * ∑ a ∈ range 303, (massRowWeight lit (a + 1) : ℝ) * Q (a + 1) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun a ↦ Real.pi / (606 * 2 ^ 330) *
      ((massRowWeight lit (a + 1) : ℝ) * Q (a + 1))) 303]
  have h0 : massOmega lit 0 = 0 := by simp [massOmega]
  rw [h0, zero_div, zero_mul, zero_add]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [massOmega, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
  ring

/-- The rows `1 ≤ a ≤ 303` in the ranges `1 + 4 t ≤ a < 1 + 4 t + massRangeCount t`. -/
def massRangeCount (t : ℕ) : ℕ := cond (Nat.blt t 75) 4 3

/-- Split rows 1 through 303 into 75 blocks of four followed by the final block of three, as used by
the mass checks. -/
theorem sum_range_303_eq_ranges {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ a ∈ range 303, f (a + 1) =
      ∑ t ∈ range 76, ∑ n ∈ range (massRangeCount t), f (1 + 4 * t + n) := by
  rw [show 303 = 4 * 75 + 3 by norm_num, Finset.sum_range_add,
    sum_range_four_mul (fun a ↦ f (a + 1)) 75,
    Finset.sum_range_succ (fun t ↦ ∑ n ∈ range (massRangeCount t), f (1 + 4 * t + n)) 75]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht ↦ ?_) ?_
  · have ht' : Nat.blt t 75 = true := Nat.blt_eq.mpr (Finset.mem_range.mp ht)
    rw [massRangeCount, ht', Bool.cond_true]
    exact sum_congr rfl fun n _ ↦ by rw [show 4 * t + n + 1 = 1 + 4 * t + n by ring]
  · have h75 : massRangeCount 75 = 3 := rfl
    rw [h75]
    exact sum_congr rfl fun n _ ↦ by rw [show 4 * 75 + n + 1 = 1 + 4 * 75 + n by ring]

/-- The forms of the integer row Gram matrices are nonnegative. -/
theorem massRowGram_form_nonneg (hconv : massConvBoundCheck = true) {lit : ℕ}
    {rad pol sw : ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') (a : ℕ) (c : Fin 19 → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (massRowGram lit a rad pol sw Mcol i j : ℝ) := by
  set E : ℕ → Fin 19 → Fin 19 → ℝ := fun k i j ↦
    (massEntry (massSpread (massRowStage lit a rad pol sw i k))
      (massCombined (massRowStage lit a rad pol sw j k) (Mcol k)) : ℝ)
  have hk : ∀ k < 3, 0 ≤ ∑ i, ∑ j, c i * c j * E k i j := fun k hk ↦ by
    have h := sum_quarterSinWeight_mul_sq_le_massEntry hconv hk (hcol k hk)
      (fun j ↦ massRowStage lit a rad pol sw j k) c
    have h0 : 0 ≤ ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
        (massRounded (massRowStage lit a rad pol sw j k) l : ℝ) *
          massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ 36)) ^ 2 :=
      sum_nonneg fun b _ ↦ mul_nonneg (quarterSinWeight_pos (by norm_num) _).le (sq_nonneg _)
    have := h0.trans h
    have h2 : (0 : ℝ) < 2 ^ 265 := by positivity
    simpa [E] using (div_nonneg_iff.mp this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.mpr h2)
  have hrow : ∀ i j : Fin 19, (massRowGram lit a rad pol sw Mcol i j : ℝ) =
      E 0 i j + E 1 i j + E 2 i j := by
    intro i j
    simp only [massRowGram, E]
    push_cast
    rfl
  have : ∑ i, ∑ j, c i * c j * (massRowGram lit a rad pol sw Mcol i j : ℝ) =
      ∑ i, ∑ j, c i * c j * E 0 i j + ∑ i, ∑ j, c i * c j * E 1 i j +
        ∑ i, ∑ j, c i * c j * E 2 i j := by
    simp only [hrow, mul_add, Finset.sum_add_distrib]
  rw [this]
  have := hk 0 (by norm_num)
  have := hk 1 (by norm_num)
  have := hk 2 (by norm_num)
  linarith

/-- Passing checks of the nineteen chunks, one by one, identify the stored columns. -/
theorem slot_eq_massHatColumn_of_chunkChecks {C : List ℕ} {c : ℕ}
    (h : ∀ q < 19, massHatColumnsCheck c (8 * q) (min 8 (150 - 8 * q)) (C.getD q 0) = true)
    {l' : ℕ} (hl' : l' < 150) :
    slot (massWidth * 150) (l' % 8) (C.getD (l' / 8) 0) = massHatColumn c l' := by
  have h' := natAll_spec (h (l' / 8) (by omega)) (j := l' % 8) (by omega)
  rw [Nat.eq_of_beq_eq_true h', show 8 * (l' / 8) + l' % 8 = l' by omega]

end NavierStokes.Nonuniqueness.FiniteRank
