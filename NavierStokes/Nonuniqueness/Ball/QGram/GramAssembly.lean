/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.NodeChain
public import NavierStokes.Nonuniqueness.Ball.QGram.GramRemainder
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAmplitude
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Assembling the Gram enclosures from the node outputs

The pieces shared by the two sectors:

* the sums of the weighted pair rows of the nodes read slot by slot (`signedSlot_of_eq_zPack`,
  `panelSum_eq_zPack`): slot `j` of the total is `∑ₚ ∑ᵢ cₚᵢ Pairⱼ(pᵢ)`;
* the radial integrand at a node in the form of the node bound (`gramRadialFunction_node_eq`),
  with `4 ψ_scale² = 8 π²` (`psiScale_sq`);
* the rational centre `gramCenter R P` of `(R + (π / 2) P) / (4 π 2 ^ 168)` on the grid
  `2 ^ (-60)` (`abs_gramValue_sub_center_le`), from a 20-digit enclosure of `π`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball

/-! ### Reading the totals -/

/-- A biased signed packing with fitting coefficients decodes exactly at each valid slot. The
natural container equality suffices; no separate bound on that container is required. -/
theorem signedSlot_of_eq_zPack {W n : ℕ} (hW : 0 < W) {F : ℕ → ℤ} (hF : ZFits W n F) {L : ℕ}
    (hL : (L : ℤ) = zPack W n F + zBias W n) {j : ℕ} (hj : j < n) : signedSlot W j L = F j := by
  rw [zPack_add_zBias hW hF] at hL
  have hL' : L = packSlots W n fun q ↦ (F q + 2 ^ (W - 1)).toNat := by exact_mod_cast hL
  have hlt := toNat_slots_lt hW hF
  unfold signedSlot
  rw [hL', slot_packed_eq hlt, ite_eq_left hj, Int.toNat_of_nonneg (by linarith [(hF j hj).1])]
  have : slotBias W = 2 ^ (W - 1) := by
    have := slotBias_succ (W - 1)
    rwa [Nat.sub_add_cancel hW] at this
  rw [this]
  push_cast
  ring

/-- A signed digit of positive width has magnitude at most its half-range, uniformly in the
container and slot index. -/
theorem abs_signedSlot_le (w k x : ℕ) (hw : 1 ≤ w) : |(signedSlot w k x : ℤ)| ≤ 2 ^ (w - 1) := by
  have hb : slotBias w = 2 ^ (w - 1) := by
    have := slotBias_succ (w - 1)
    rwa [Nat.sub_add_cancel hw] at this
  have hlt := slot_lt w k x
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  unfold signedSlot
  rw [hb, abs_le]
  constructor
  · have : (0 : ℤ) ≤ slot w k x := by positivity
    push_cast; linarith
  · have : (slot w k x : ℤ) < 2 * 2 ^ (w - 1) := by exact_mod_cast h2 ▸ hlt
    push_cast; linarith

/-- For at most 1,024 pair digits, a weighted panel sum of widened node outputs is the 256-bit
signed packing of their individual weighted 128-bit decoded digits. This is a polynomial
identity before any carry bound on the sum. -/
theorem panelSum_eq_zPack {n : ℕ} (hn : n ≤ 1024) (c : ℕ → ℕ) (out : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ range K, (c i : ℤ) * pairsWide n (out i) =
      zPack 256 n fun j ↦ ∑ i ∈ range K, (c i : ℤ) * signedSlot 128 j (out i) := by
  simp only [pairsWide_eq hn, zPack_smul]
  unfold zPack
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]

/-- Finite sums commute with signed polynomial packing when every row has the same width and length,
without requiring coefficient fit. -/
theorem sum_zPack {n : ℕ} (W : ℕ) (F : ℕ → ℕ → ℤ) (K : ℕ) :
    ∑ p ∈ range K, zPack W n (F p) = zPack W n fun j ↦ ∑ p ∈ range K, F p j := by
  unfold zPack
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ (sum_mul _ _ _).symm

/-! ### The integrand at a node -/

/-- For `p < 40` and `i < 32`, the physical quadrature node on `[0, 32]` is `32` times its
normalized radius `gramNodeU p i / gramNodeV 40 i`. -/
theorem panelNode_eq (p : ℕ) (hp : p < 40) (i : Fin 32) :
    radialRule.panelNode 0 32 40 p i = 32 * (gramNodeU p i : ℝ) / gramNodeV 40 i := by
  obtain ⟨hnode, hv, -⟩ := gramNode_spec (P := 40) hp i
  have hv' : (0 : ℝ) < gramNodeV 40 i := by exact_mod_cast hv
  rw [mul_div_assoc, hnode]
  ring

/-- The square of the field normalization scale is `2*π^2`, converting the doubled-entry node
pairing factor into the physical Gram normalization. -/
theorem psiScale_sq : psiScale ^ 2 = 2 * π ^ 2 := by
  have hπ := pi_pos
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(2 / π) ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  unfold psiScale
  rw [div_pow, one_pow, mul_pow, eigenvectorNormalization_sq, hsq]
  field_simp
  norm_num

/-- At radius `32*u/v`, the physical radial Gram integrand is its squared-radius factor times the
angular pairing at compensation argument `u*π/(2*v)`. This algebraic identity also covers a zero
denominator under real division conventions. -/
theorem gramRadialFunction_node_eq {u v : ℕ} (c d : ℝ → ℝ → Fin 3 → ℝ) :
    gramRadialFunction publishedCompensation c d (32 * u / v) =
      (32 * u / v) ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, publishedCompensation.normalizedEntry (compensationSlot i j)
            (u * π / (2 * v)) θ * c (32 * u / v) θ j) *
          (∑ k, publishedCompensation.normalizedEntry (compensationSlot i k)
            (u * π / (2 * v)) θ * d (32 * u / v) θ k)) * sin θ := by
  have ht : π * (32 * u / v) / 64 = u * π / (2 * v) := by ring
  unfold gramRadialFunction gramMatrix
  simp only [symmetricMatrixFromSix_apply, ht]

/-! ### The centre on the grid `2 ^ (-60)` -/

/-- `⌊2 ^ 200 / (4 π⁺)⌋` for the upper bound `π⁺ = 3.14159265358979323847` of `π`. -/
def gramPiK : ℤ := 127876066493120592838904844694576216679853638416898506866297

/-- The centre of `(R + (π / 2) P) / (4 π 2 ^ 168)` on the grid `2 ^ (-60)`. -/
def gramCenter (R P : ℤ) : ℤ := (R * gramPiK + P * 2 ^ 197 + 2 ^ 307) / 2 ^ 308

/-- The stored reciprocal-π multiplier is a lower bound for `2^200/(4*π)`, as certified by the upper
decimal enclosure of π. -/
theorem gramPiK_le : (gramPiK : ℝ) ≤ 2 ^ 200 / (4 * π) := by
  have h := pi_lt_d20
  rw [le_div_iff₀ (by positivity)]
  have : (gramPiK : ℝ) * (4 * 3.14159265358979323847) ≤ 2 ^ 200 := by
    unfold gramPiK; norm_num
  nlinarith [show (0 : ℝ) ≤ gramPiK by unfold gramPiK; norm_num]

/-- Adding `2^129` to the stored reciprocal-π multiplier bounds `2^200/(4*π)` from above, using the
lower decimal enclosure of π. -/
theorem le_gramPiK_add : 2 ^ 200 / (4 * π) ≤ (gramPiK : ℝ) + 2 ^ 129 := by
  have h := pi_gt_d20
  have hπ := pi_pos
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 200 ≤ ((gramPiK : ℝ) + 2 ^ 129) * (4 * 3.14159265358979323846) := by
    unfold gramPiK; norm_num
  nlinarith [show (0 : ℝ) ≤ gramPiK + 2 ^ 129 by unfold gramPiK; norm_num]

set_option exponentiation.threshold 512 in
/-- **The centre.** For `|R| ≤ 2 ^ 180`, `gramCenter R P / 2 ^ 60` is within `2 ^ (-58)` of
`(R + (π / 2) P) / (4 π 2 ^ 168)`. -/
theorem abs_gramValue_sub_center_le {R P : ℤ} (hR : |R| ≤ 2 ^ 180) :
    |((R : ℝ) + π / 2 * P) / (4 * π * 2 ^ 168) - (gramCenter R P : ℝ) / 2 ^ 60| ≤
      1 / 2 ^ 58 := by
  have hπ := pi_pos
  set X : ℤ := R * gramPiK + P * 2 ^ 197 with hX
  set C := gramCenter R P with hC
  have hdiv := Int.mul_ediv_add_emod (X + 2 ^ 307) (2 ^ 308)
  have hmod0 := Int.emod_nonneg (X + 2 ^ 307) (by norm_num : (2 : ℤ) ^ 308 ≠ 0)
  have hmod1 := Int.emod_lt_of_pos (X + 2 ^ 307) (by norm_num : (0 : ℤ) < 2 ^ 308)
  have hCdef : C = (X + 2 ^ 307) / 2 ^ 308 := rfl
  rw [← hCdef] at hdiv
  have hCX : |(C : ℝ) * 2 ^ 308 - X| ≤ 2 ^ 307 := by
    have h1 : (2 : ℤ) ^ 308 * C + (X + 2 ^ 307) % 2 ^ 308 = X + 2 ^ 307 := hdiv
    have h2 : |C * 2 ^ 308 - X| ≤ 2 ^ 307 := by
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast h2
  have hRR : |(R : ℝ)| ≤ 2 ^ 180 := by exact_mod_cast hR
  have hK1 := gramPiK_le
  have hK2 := le_gramPiK_add
  have hdK : |2 ^ 200 / (4 * π) - (gramPiK : ℝ)| ≤ 2 ^ 129 := by
    rw [abs_le]; constructor <;> linarith
  have key : ((R : ℝ) + π / 2 * P) / (4 * π * 2 ^ 168) - (C : ℝ) / 2 ^ 60 =
      ((R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK) + (X - (C : ℝ) * 2 ^ 308)) / 2 ^ 368 := by
    have hπ0 : π ≠ 0 := hπ.ne'
    rw [hX]
    push_cast
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 368), div_le_div_iff₀
    (by positivity) (by positivity)]
  have hprod : |(R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK)| ≤ 2 ^ 180 * 2 ^ 129 := by
    rw [abs_mul]; exact mul_le_mul hRR hdK (abs_nonneg _) (by positivity)
  have hsum := abs_add_le ((R : ℝ) * (2 ^ 200 / (4 * π) - gramPiK)) (X - (C : ℝ) * 2 ^ 308)
  rw [abs_sub_comm] at hCX
  have h3 := hsum.trans (add_le_add hprod hCX)
  calc _ ≤ ((2 : ℝ) ^ 180 * 2 ^ 129 + 2 ^ 307) * 2 ^ 58 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 1 * 2 ^ 368 := by norm_num

/-! ### The node weights -/

/-- Every fixed Gram-rule weight in the 40 by 32 node grid is at most `2^75`. -/
theorem gramNodeWeight_le : ∀ p < 40, ∀ i < 32, gramNodeWeight p i ≤ 2 ^ 75 := by
  decide +kernel

/-- The sum of all 1,280 fixed Gram-rule weights is at most `10923 * 2^64`, bounding how node errors
accumulate in the radial quadrature. -/
theorem sum_gramNodeWeight_le :
    ∑ p ∈ range 40, ∑ i ∈ range 32, gramNodeWeight p i ≤ 10923 * 2 ^ 64 := by
  decide +kernel

/-- Every weighted sum of one signed 128-bit component over the fixed Gram grid fits within
`2^213`, independently of the node outputs and the chosen component. -/
theorem abs_gramPairSum_le (out : ℕ → ℕ → ℕ) (j : ℕ) :
    |∑ p ∈ range 40, ∑ i ∈ range 32,
      (gramNodeWeight p i : ℤ) * signedSlot 128 j (out p i)| ≤ 2 ^ 213 := by
  calc |∑ p ∈ range 40, ∑ i ∈ range 32,
        (gramNodeWeight p i : ℤ) * signedSlot 128 j (out p i)|
      ≤ ∑ p ∈ range 40, ∑ i ∈ range 32, (2 : ℤ) ^ 75 * 2 ^ 127 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (by
            rw [Nat.abs_cast]
            exact_mod_cast gramNodeWeight_le p (mem_range.mp hp) i (mem_range.mp hi))
          (abs_signedSlot_le 128 j _ (by norm_num)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ 213 := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- A biased total of the widened Gram panels decodes componentwise to the weighted node sum.
The universal `2^213` bound supplies coefficient fit in the 256-bit total, for either sector. -/
theorem gramTotal_slot {n : ℕ} (hn : n ≤ 1024) {out : ℕ → ℕ → ℕ} {total : ℕ}
    (h : (total : ℤ) =
      (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i)) +
        zBias 256 n) {j : ℕ} (hj : j < n) :
    signedSlot 256 j total =
      ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j (out p i) := by
  have hp : ∀ p ∈ range 40,
      (∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i)) =
        zPack 256 n fun j ↦ ∑ i ∈ range 32,
          (gramNodeWeight p i : ℤ) * signedSlot 128 j (out p i) :=
    fun p _ ↦ panelSum_eq_zPack hn _ _ 32
  rw [sum_congr rfl hp, sum_zPack] at h
  exact signedSlot_of_eq_zPack (by norm_num)
    (zFits_of_abs_le (g := 213) (by norm_num) fun k _ ↦ abs_gramPairSum_le out k) h hj

/-- An approximation on the upper triangle of a symmetric Gram matrix extends to every entry.
Rounding its integer pair sums to symmetric grid centres adds at most `2^(-58)` to the error. -/
theorem abs_symmetric_gram_sub_center_le {n : ℕ} {A : Fin n → Fin n → ℝ}
    {C : Fin n → Fin n → ℤ} {S : ℕ → ℤ} {err bound : ℝ}
    (hA : ∀ i j, A i j = A j i) (hC_sym : ∀ i j, C i j = C j i)
    (hC : ∀ a b : Fin n, a ≤ b →
      C a b = gramCenter (S (2 * pairIdx n a b)) (S (2 * pairIdx n a b + 1)))
    (hS : ∀ k < n * (n + 1), |S k| ≤ 2 ^ 180)
    (happrox : ∀ a b : Fin n, a ≤ b →
      |A a b - ((S (2 * pairIdx n a b) : ℝ) + π / 2 * S (2 * pairIdx n a b + 1)) /
        (4 * π * 2 ^ 168)| ≤ err)
    (herr : err ≤ bound) (i j : Fin n) :
    |A i j - (C i j : ℝ) / 2 ^ 60| ≤ bound + 1 / 2 ^ 58 := by
  have key (a b : Fin n) (hab : a ≤ b) :
      |A a b - (C a b : ℝ) / 2 ^ 60| ≤ bound + 1 / 2 ^ 58 := by
    have hlt : 2 * pairIdx n a b < n * (n + 1) := by
      have := pairIdx_lt (n := n) hab b.isLt
      omega
    have hcenter := abs_gramValue_sub_center_le
      (R := S (2 * pairIdx n a b)) (P := S (2 * pairIdx n a b + 1)) (hS _ hlt)
    rw [hC a b hab]
    calc _ ≤ _ := abs_sub_le _ (((S (2 * pairIdx n a b) : ℝ) +
          π / 2 * S (2 * pairIdx n a b + 1)) / (4 * π * 2 ^ 168)) _
      _ ≤ err + 1 / 2 ^ 58 := add_le_add (happrox a b hab) hcenter
      _ ≤ _ := add_le_add herr le_rfl
  rcases le_total i j with hij | hji
  · exact key i j hij
  · rw [hA i j, hC_sym i j]
    exact key j i hji

end NavierStokes.Nonuniqueness.Ball
