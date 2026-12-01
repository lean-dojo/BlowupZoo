/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualCompactPairing
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualMomentChecks
public import Mathlib.Data.List.GetD

/-!
# The pairings of the residual kernel decoded

A pairing value of the kernel is `gramN` of a rounded row (slots `c + ξ`) with the applied row of
another (slots `c' + η` applied by the stored moment kernel): it is the compact pairing
`compactPair q ξ η` plus the offset `2^166` (`cast_gramN_applied`), whenever the coefficients are
below `2^56`. Under the guards of a field, the coefficients of its rounded residual rows (`nodeXi`)
and reduced pressure rows (`nodeY`, widened `nodeYw`) are below `2^56` in absolute value, so the
velocity, pressure and mixed pairings of two fields are signed combinations of compact pairings
plus `2^166` (`cast_velPair`, `cast_pressPair`, `cast_mixPair`). A passing node check gives the
guards of every field, and the slots of its stored value are the velocity and pressure pairings of
the pairs `a ≤ b` and the mixed pairings of all pairs `a, b` (`nodeCheck_decode`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows

/-- The widths of the second half of the residual program. -/
theorem residualRows_rParamSpec : residualRows.RParamSpec := ⟨rfl, rfl, rfl⟩

/-- The rounding parameters of the field series of the residual program. -/
theorem residualRows_fParamSpec : residualRows.FParamSpec := ⟨rfl, rfl, rfl⟩

/-- The rounding parameters of the profile combinations of the residual program. -/
theorem residualRows_gParamSpec : residualRows.GParamSpec := ⟨rfl, rfl, rfl⟩

/-- The parameters of the reduced pressure rows of the residual program. -/
theorem residualRows_prParamSpec : residualRows.PRParamSpec := ⟨rfl, rfl, rfl⟩

/-- The widths of the pairings of the residual program. -/
theorem residualRows_wParamSpec : residualRows.WParamSpec := ⟨rfl⟩

/-- **A kernel pairing of a row with an applied row** is the compact pairing plus `2^166`. -/
theorem cast_gramN_applied {q c c' : ℕ} (hq' : 2 * q - 1 ≤ 1203)
    (hc : c ≤ 2 ^ 55) (hc' : c' ≤ 2 ^ 55)
    (hsum : ∑ s ∈ range (2 * q - 1), momentEntry q s < 2 ^ 40)
    {X Y : ℕ} {ξ η : ℕ → ℤ} (hX : X < 2 ^ (168 * q)) (hY : Y < 2 ^ (168 * q))
    (hξs : ∀ t < q, (slot 168 t X : ℤ) = ξ t + c) (hηs : ∀ t < q, (slot 168 t Y : ℤ) = η t + c')
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) (hηb : ∀ t < q, |η t| < 2 ^ 56) :
    (residualRows.gramN q c (2 ^ 97) X (laurentApply 168 q (2 ^ 40) (momentRow 168 q)
        (momentCst 168 q (2 ^ 40) (momentRow 168 q) c' (2 ^ 97)) Y) : ℤ) =
      compactPair q ξ η + 2 ^ 166 := by
  have hq10 : q ≤ 1024 := by omega
  obtain ⟨hU, hUs⟩ := slot_laurentApply_moment (W := 168) (q := q) (c := c') (Y := Y) (y := η)
    rfl hq' hc' hsum hY hηs hηb
  set u : ℕ → ℤ := fun v ↦ 2 ^ 40 * η v -
    ∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ) * η w with hu
  have hub : ∀ v < q, |u v| ≤ 2 ^ 97 := by
    intro v hv
    have h1 : |(2 : ℤ) ^ 40 * η v| ≤ 2 ^ 96 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := hηb v hv
      nlinarith
    have hwin : (∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ)) < 2 ^ 40 := by
      have := (window_sum_le q (momentEntry q) hv).trans_lt hsum
      exact_mod_cast this
    have h2 : |∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ) * η w| ≤ 2 ^ 96 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ w ∈ range q, |(momentEntry q (v + (q - 1) - w) : ℤ) * η w|
          ≤ ∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ) * 2 ^ 56 := by
            refine sum_le_sum fun w hw ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hηb w (mem_range.mp hw)).le (by positivity)
        _ = (∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ)) * 2 ^ 56 := by
            rw [sum_mul]
        _ ≤ 2 ^ 40 * 2 ^ 56 := by nlinarith
        _ = 2 ^ 96 := by norm_num
    calc |u v| ≤ |(2 : ℤ) ^ 40 * η v| +
        |∑ w ∈ range q, (momentEntry q (v + (q - 1) - w) : ℤ) * η w| := abs_sub _ _
      _ ≤ 2 ^ 97 := by linarith
  have hUs' : ∀ v < q, (slot 168 v (laurentApply 168 q (2 ^ 40) (momentRow 168 q)
      (momentCst 168 q (2 ^ 40) (momentRow 168 q) c' (2 ^ 97)) Y) : ℤ) = 2 ^ 97 + u v := by
    intro v hv
    rw [hUs v hv]
    simp only [hu]
    ring
  have hA : ∀ t < q, slot 168 t X ≤ 2 ^ 57 := by
    intro t ht
    have h1 := hξs t ht
    have h2 := abs_lt.mp (hξb t ht)
    have : (slot 168 t X : ℤ) ≤ 2 ^ 57 := by
      have : (c : ℤ) ≤ 2 ^ 55 := by exact_mod_cast hc
      linarith
    exact_mod_cast this
  have hB : ∀ v < q, slot 168 v (laurentApply 168 q (2 ^ 40) (momentRow 168 q)
      (momentCst 168 q (2 ^ 40) (momentRow 168 q) c' (2 ^ 97)) Y) ≤ 2 ^ 98 := by
    intro v hv
    have h1 := hUs' v hv
    have h2 := abs_le.mp (hub v hv)
    have : (slot 168 v (laurentApply 168 q (2 ^ 40) (momentRow 168 q)
        (momentCst 168 q (2 ^ 40) (momentRow 168 q) c' (2 ^ 97)) Y) : ℤ) ≤ 2 ^ 98 := by
      linarith
    exact_mod_cast this
  have hW : q * 2 ^ 57 * 2 ^ 98 < 2 ^ residualRows.Wp := by
    change q * 2 ^ 57 * 2 ^ 98 < 2 ^ 168
    calc q * 2 ^ 57 * 2 ^ 98 ≤ 1024 * 2 ^ 57 * 2 ^ 98 := by gcongr
      _ < 2 ^ 168 := by norm_num
  have hWA : q * 2 ^ 57 * 1 < 2 ^ residualRows.Wp := by
    change q * 2 ^ 57 * 1 < 2 ^ 168
    calc q * 2 ^ 57 * 1 ≤ 1024 * 2 ^ 57 * 1 := by gcongr
      _ < 2 ^ 168 := by norm_num
  have hWB : q * 2 ^ 98 * 1 < 2 ^ residualRows.Wp := by
    change q * 2 ^ 98 * 1 < 2 ^ 168
    calc q * 2 ^ 98 * 1 ≤ 1024 * 2 ^ 98 * 1 := by gcongr
      _ < 2 ^ 168 := by norm_num
  have hs : |∑ t ∈ range q, ξ t * u (q - 1 - t)| ≤ 2 ^ (residualRows.Wo - 2) := by
    change _ ≤ (2 : ℤ) ^ (168 - 2)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ range q, |ξ t * u (q - 1 - t)| ≤ ∑ _t ∈ range q, (2 : ℤ) ^ 56 * 2 ^ 97 := by
          refine sum_le_sum fun t ht ↦ ?_
          have ht' := mem_range.mp ht
          rw [abs_mul]
          exact mul_le_mul (hξb t ht').le (hub _ (by omega)) (abs_nonneg _) (by positivity)
      _ = q * (2 ^ 56 * 2 ^ 97) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 1024 * (2 ^ 56 * 2 ^ 97) := by gcongr; exact_mod_cast hq10
      _ ≤ 2 ^ (168 - 2) := by norm_num
  have hX' : X < 2 ^ (residualRows.Wp * q) := hX
  have hU' : laurentApply 168 q (2 ^ 40) (momentRow 168 q)
      (momentCst 168 q (2 ^ 40) (momentRow 168 q) c' (2 ^ 97)) Y < 2 ^ (residualRows.Wp * q) := hU
  have h := cast_gramN residualRows (q := q) (c := c) (d := 2 ^ 97)
    (ξ := ξ) (u := u)
    hX' hU' (fun t ht ↦ by change (slot 168 t X : ℤ) = _; rw [hξs t ht]; ring)
    (fun v hv ↦ hUs' v hv) hA hB hW hWA hWB hs
  rw [h]
  unfold compactPair
  change ∑ t ∈ range q, ξ t * u (q - 1 - t) + 2 ^ (168 - 2) = _
  rfl

/-! ### The velocity pairings at a node -/

section Node

variable (st pst : ℕ → ℕ) (j : ℕ)

/-- The coefficient `t` of the rounded residual row `k` of the field `a`, on the grid `2^-48`. -/
def nodeXi (a k t : ℕ) : ℤ := (slot 168 t (residualRows.resXi st pst a j k) : ℤ) - 2 ^ 54

/-- Each odd residual compact row has positive length at most 602, with the shorter swirl row
selected by its angular parity. -/
theorem rLen_le (k : ℕ) : rLen k ≤ 602 ∧ 0 < rLen k := by
  rcases rLen_cases k with h | h <;> rw [h.2] <;> omega

/-- The natural list sum over `List.range n` is the corresponding finite-set range sum, including
the empty range. -/
theorem list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; rfl

/-- For either odd residual row length, the whole stored moment kernel sums to strictly less than
`2^40`, the bound needed for its carry-free application. -/
theorem moment_sum_lt (k : ℕ) :
    ∑ s ∈ range (2 * rLen k - 1), momentEntry (rLen k) s < 2 ^ 40 := by
  obtain ⟨h1, h2, -⟩ := momentEntry_sums
  rw [list_sum_map_range] at h1 h2
  rcases rLen_cases k with h | h <;> rw [h.2]
  · exact h2
  · exact h1

/-- Under the field guards, each residual row fits its 168-bit compact window and decodes with bias
`2^54` to coefficients of magnitude below `2^56`. -/
theorem xi_facts {a k : ℕ} (hg : residualRows.fieldGuards st pst a j = true) (hk : k < 3) :
    residualRows.resXi st pst a j k < 2 ^ (168 * rLen k) ∧
      ∀ t < rLen k,
        (slot 168 t (residualRows.resXi st pst a j k) : ℤ) = nodeXi st pst j a k t + 2 ^ 54 ∧
          |nodeXi st pst j a k t| < 2 ^ 56 := by
  unfold ResidualRows.fieldGuards at hg
  rw [Bool.and_eq_true] at hg
  have hk' := List.all_eq_true.mp hg.2 k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at hk'
  have hsb := hk'.2
  unfold ResidualRows.slotsBelow at hsb
  have hsb' : Nat.land (residualRows.resXi st pst a j k) (guardMask 168 56 (rLen k)) = 0 :=
    beq_iff_eq.mp hsb
  have hlt : ∀ t < rLen k, slot 168 t (residualRows.resXi st pst a j k) < 2 ^ 56 :=
    fun t ht ↦ allSlots_lt_of_guardMask hsb' ht
  refine ⟨?_, fun t ht ↦ ⟨by unfold nodeXi; ring, ?_⟩⟩
  · unfold ResidualRows.resXi ResidualRows.resXiOf
    exact Nat.mod_lt _ (by positivity)
  · unfold nodeXi
    have h1 := hlt t ht
    have h0 : (0 : ℤ) ≤ slot 168 t (residualRows.resXi st pst a j k) := by positivity
    have h1' : (slot 168 t (residualRows.resXi st pst a j k) : ℤ) < 2 ^ 56 := by exact_mod_cast h1
    rw [abs_lt]
    constructor <;> linarith

/-- For at most 1024 coefficients of magnitude below `2^56` and a moment-kernel sum below `2^40`,
the reversed compact pairing has magnitude at most `2^163`. -/
theorem abs_compactPair_le {q : ℕ} (hq10 : q ≤ 1024)
    (hsum : ∑ s ∈ range (2 * q - 1), momentEntry q s < 2 ^ 40) {ξ η : ℕ → ℤ}
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) (hηb : ∀ t < q, |η t| < 2 ^ 56) :
    |compactPair q ξ η| ≤ 2 ^ 163 := by
  unfold compactPair
  have hub : ∀ t < q, |(2 : ℤ) ^ 40 * η (q - 1 - t) -
      ∑ u ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - u) : ℤ) * η u| ≤ 2 ^ 97 := by
    intro t ht
    have hv : q - 1 - t < q := by omega
    have h1 : |(2 : ℤ) ^ 40 * η (q - 1 - t)| ≤ 2 ^ 96 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := hηb _ hv
      nlinarith
    have hwin : (∑ w ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - w) : ℤ)) < 2 ^ 40 := by
      have := (window_sum_le q (momentEntry q) hv).trans_lt hsum
      exact_mod_cast this
    have h2 : |∑ w ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - w) : ℤ) * η w| ≤
        2 ^ 96 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ w ∈ range q, |(momentEntry q ((q - 1 - t) + (q - 1) - w) : ℤ) * η w|
          ≤ ∑ w ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - w) : ℤ) * 2 ^ 56 := by
            refine sum_le_sum fun w hw ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hηb w (mem_range.mp hw)).le (by positivity)
        _ = (∑ w ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - w) : ℤ)) * 2 ^ 56 := by
            rw [sum_mul]
        _ ≤ 2 ^ 40 * 2 ^ 56 := by nlinarith
        _ = 2 ^ 96 := by norm_num
    exact (abs_sub _ _).trans (by linarith)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range q, |ξ t * ((2 : ℤ) ^ 40 * η (q - 1 - t) -
        ∑ u ∈ range q, (momentEntry q ((q - 1 - t) + (q - 1) - u) : ℤ) * η u)|
      ≤ ∑ _t ∈ range q, (2 : ℤ) ^ 56 * 2 ^ 97 := by
        refine sum_le_sum fun t ht ↦ ?_
        have ht' := mem_range.mp ht
        rw [abs_mul]
        exact mul_le_mul (hξb t ht').le (hub t ht') (abs_nonneg _) (by positivity)
    _ = q * (2 ^ 56 * 2 ^ 97) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 1024 * (2 ^ 56 * 2 ^ 97) := by gcongr; exact_mod_cast hq10
    _ = 2 ^ 163 := by norm_num

/-- The applied odd residual row is the exact 168-bit Laurent moment application at scale `2^40`,
with input bias `2^54` and applied bias `2^97`, using the component-specific row length. -/
theorem resU_eq (b k : ℕ) : residualRows.resU st pst b j k =
    laurentApply 168 (rLen k) (2 ^ 40) (momentRow 168 (rLen k))
      (momentCst 168 (rLen k) (2 ^ 40) (momentRow 168 (rLen k)) (2 ^ 54) (2 ^ 97))
      (residualRows.resXi st pst b j k) := by
  have eWp : residualRows.Wp = 168 := rfl
  have ec0 : residualRows.c0 = 2 ^ 40 := rfl
  have eE : residualRows.nuE = momentRow 168 601 := momentRowE_eq
  have eR : residualRows.nuR = momentRow 168 602 := momentRowR_eq
  have cE : residualRows.cstE = momentCst 168 601 (2 ^ 40) (momentRow 168 601) (2 ^ 54) (2 ^ 97) :=
    by rw [← momentRowE_eq]; simp only [residualRows]
  have cR : residualRows.cstR = momentCst 168 602 (2 ^ 40) (momentRow 168 602) (2 ^ 54) (2 ^ 97) :=
    by rw [← momentRowR_eq]; simp only [residualRows]
  unfold ResidualRows.resU ResidualRows.resUOf
  rw [eWp, ec0, eE, eR, cE, cR]
  rcases rLen_cases k with h | h
  · rw [h.2, show Nat.beq k 2 = true from by rw [h.1]; rfl, Bool.cond_true]
  · have hb2 : Nat.beq k 2 = false := by
      cases hk2 : Nat.beq k 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hk2) h.1
    rw [h.2, hb2, Bool.cond_false]

/-- **The velocity pairing at a node**: the cosine component minus the sine ones, each a
compact pairing of the decoded rows, plus `2^166`. -/
theorem cast_velPair {a b : ℕ} (hga : residualRows.fieldGuards st pst a j = true)
    (hgb : residualRows.fieldGuards st pst b j = true) :
    (residualRows.velPair st pst j a b : ℤ) =
      compactPair (rLen 0) (nodeXi st pst j a 0) (nodeXi st pst j b 0) -
        compactPair (rLen 1) (nodeXi st pst j a 1) (nodeXi st pst j b 1) -
        compactPair (rLen 2) (nodeXi st pst j a 2) (nodeXi st pst j b 2) + 2 ^ 166 := by
  have hG : ∀ k < 3, (residualRows.gramN (rLen k) residualRows.cr residualRows.dR
      (residualRows.resXi st pst a j k) (residualRows.resU st pst b j k) : ℤ) =
      compactPair (rLen k) (nodeXi st pst j a k) (nodeXi st pst j b k) +
        2 ^ (residualRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := xi_facts st pst j hga hk
    obtain ⟨hXb, hsb⟩ := xi_facts st pst j hgb hk
    obtain ⟨hl, -⟩ := rLen_le k
    rw [resU_eq, show residualRows.cr = 2 ^ 54 from rfl, show residualRows.dR = 2 ^ 97 from rfl]
    exact cast_gramN_applied (by omega) (by norm_num) (by norm_num) (moment_sum_lt k) hXa hXb
      (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsb t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsb t ht).2)
  have hb : ∀ k < 3, |compactPair (rLen k) (nodeXi st pst j a k) (nodeXi st pst j b k)| ≤
      2 ^ 163 := by
    intro k hk
    obtain ⟨-, hsa⟩ := xi_facts st pst j hga hk
    obtain ⟨-, hsb⟩ := xi_facts st pst j hgb hk
    exact abs_compactPair_le (by have := (rLen_le k).1; omega) (moment_sum_lt k)
      (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsb t ht).2)
  have h := cast_velPairOf residualRows residualRows_wParamSpec
    (xi := fun k ↦ residualRows.resXi st pst a j k) (u := fun k ↦ residualRows.resU st pst b j k)
    (G := fun k ↦ compactPair (rLen k) (nodeXi st pst j a k) (nodeXi st pst j b k)) hG hb
  unfold ResidualRows.velPair
  rw [h]
  rfl

/-! ### The pressure and mixed pairings at a node -/

/-- The coefficient `t` of the reduced pressure row `k` of the field `a`, on the grid `2^-48`. -/
def nodeY (a k t : ℕ) : ℤ := (slot 168 t (residualRows.pressY st a j k) : ℤ) - 2 ^ 55

/-- The reduced pressure row `k` of the field `a` in the residual layout: `nodeY` in the slots
`151` to `450`, zero elsewhere. -/
def nodeYw (a k t : ℕ) : ℤ := if 151 ≤ t ∧ t < 451 then nodeY st j a k (t - 151) else 0

omit pst in
/-- A centered integer of magnitude at most `2^106`, rounded by adding `2^51` and dividing by
`2^52`, has magnitude strictly below `2^56`. -/
theorem abs_ediv_two_pow_le {x : ℤ} (hx : |x| ≤ 2 ^ 106) : |(x + 2 ^ 51) / 2 ^ 52| < 2 ^ 56 := by
  have h := abs_le.mp hx
  have h1 := Int.ediv_mul_le (x + 2 ^ 51) (by norm_num : (2 : ℤ) ^ 52 ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self (x + 2 ^ 51) (by norm_num : (0 : ℤ) < 2 ^ 52)
  rw [abs_lt]
  constructor <;> nlinarith

/-- For `k < 2`, under the guards of a field, the spread series `14 + k` (the input of the reduced
pressure row `k`) is below `2^(Wp * 301)` and each of its `301` slots is within `2^106` of the
bias: the hypotheses of `slot_pressYOf`. -/
theorem pressSeries_facts {a k : ℕ} (hg : residualRows.fieldGuards st pst a j = true)
    (hk : k < 2) :
    residualRows.fieldSAt st a j (14 + k) < 2 ^ (residualRows.Wp * 301) ∧
      ∀ l < 301, |(slot residualRows.Wp l (residualRows.fieldSAt st a j (14 + k)) : ℤ) -
        slotBias residualRows.K.W| ≤ 2 ^ 106 := by
  unfold ResidualRows.fieldGuards at hg
  rw [Bool.and_eq_true] at hg
  have hp := List.all_eq_true.mp hg.1 (14 + k) (List.mem_range.mpr (by omega))
  have hbits : seriesBits (14 + k) = 107 := by interval_cases k <;> rfl
  have hlen : fLen (14 + k) = 300 := by interval_cases k <;> rfl
  rw [hbits, hlen] at hp
  set x := residualRows.K.fieldSeriesOf st a j (14 + k)
  have hW : residualRows.K.W = 160 := rfl
  have hx : x < 2 ^ (residualRows.K.W * 301) := lt_of_signedGuardCheck hp
  have hfs : residualRows.fieldSAt st a j (14 + k) < 2 ^ (residualRows.Wp * 301) := by
    rw [fieldSAt_eq residualRows st a j (by omega)]
    exact spreadS_lt residualRows residualRows_rParamSpec (by norm_num) hx
  have hslot : ∀ l < 301, |(slot residualRows.Wp l (residualRows.fieldSAt st a j (14 + k)) : ℤ) -
      slotBias residualRows.K.W| ≤ 2 ^ 106 := by
    intro l hl
    rw [fieldSAt_eq residualRows st a j (by omega),
      slot_spreadS residualRows residualRows_rParamSpec (by norm_num) hx hl]
    have h := natAbs_signedSlot_le_of_signedGuardCheck (by rw [hW]; norm_num) hp hl
    rw [show slotBias 107 = 2 ^ 106 by rw [slotBias_succ 106]] at h
    have h' : |signedSlot residualRows.K.W l x| ≤ 2 ^ 106 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact h'
  exact ⟨hfs, hslot⟩

/-- Under the field guards, each reduced-pressure component occupies 300 product slots and decodes
with bias `2^55` to coefficients of magnitude below `2^56`. -/
theorem y_facts {a k : ℕ} (hg : residualRows.fieldGuards st pst a j = true) (hk : k < 2) :
    residualRows.pressY st a j k < 2 ^ (168 * 300) ∧
      ∀ t < 300, (slot 168 t (residualRows.pressY st a j k) : ℤ) = nodeY st j a k t + 2 ^ 55 ∧
        |nodeY st j a k t| < 2 ^ 56 := by
  obtain ⟨hfs, hslot⟩ := pressSeries_facts st pst j hg hk
  obtain ⟨hlt, hs⟩ := slot_pressYOf residualRows residualRows_rParamSpec
    residualRows_prParamSpec hfs hslot
  refine ⟨by rw [show (168 : ℕ) = residualRows.Wp from rfl]; exact hlt,
    fun t ht ↦ ⟨by unfold nodeY; ring, ?_⟩⟩
  have e : nodeY st j a k t = residualRows.yVal (residualRows.fieldSAt st a j (14 + k)) t := by
    unfold nodeY
    change (slot 168 t (residualRows.pressYOf (residualRows.fieldSAt st a j (14 + k))) : ℤ) -
      2 ^ 55 = _
    rw [show (168 : ℕ) = residualRows.Wp from rfl, hs t ht]
    change _ + (2 : ℤ) ^ 55 - 2 ^ 55 = _
    ring
  rw [e]
  unfold ResidualRows.yVal
  exact abs_ediv_two_pow_le (by
    have := hslot (t + 1) (by omega)
    rwa [show (2 : ℤ) ^ 106 = 2 ^ 106 from rfl] at this)

/-- Widening a guarded pressure row to 602 slots preserves its 300 coefficients at indices 151
through 450 and puts zero coefficients elsewhere, with bias `2^55` throughout. -/
theorem yw_facts {a k : ℕ} (hg : residualRows.fieldGuards st pst a j = true) (hk : k < 2) :
    residualRows.pressYw st a j k < 2 ^ (168 * 602) ∧
      ∀ t < 602, (slot 168 t (residualRows.pressYw st a j k) : ℤ) = nodeYw st j a k t + 2 ^ 55 ∧
        |nodeYw st j a k t| < 2 ^ 56 := by
  obtain ⟨hlt, hs⟩ := y_facts st pst j hg hk
  rw [show (168 : ℕ) = residualRows.Wp from rfl] at hlt
  refine ⟨by
      rw [show (168 : ℕ) = residualRows.Wp from rfl]
      exact pressYwOf_lt residualRows residualRows_rParamSpec residualRows_prParamSpec hlt,
    fun t ht ↦ ?_⟩
  have e := slot_pressYwOf residualRows residualRows_rParamSpec residualRows_prParamSpec hlt ht
  change slot 168 t (residualRows.pressYwOf (residualRows.pressY st a j k)) = _ at e
  unfold nodeYw
  change (slot 168 t (residualRows.pressYwOf (residualRows.pressY st a j k)) : ℤ) = _ ∧ _
  rw [e]
  by_cases h : 151 ≤ t ∧ t < 451
  · rw [ite_eq_left h, ite_eq_left h]
    exact hs (t - 151) (by omega)
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨by change ((2 ^ 55 : ℕ) : ℤ) = 0 + 2 ^ 55; norm_num, by norm_num⟩

/-- **The pressure pairing at a node**: the two components, each a compact pairing of the
decoded rows, plus `2^166`. -/
theorem cast_pressPair {a b : ℕ} (hga : residualRows.fieldGuards st pst a j = true)
    (hgb : residualRows.fieldGuards st pst b j = true) :
    (residualRows.pressPair st j a b : ℤ) =
      compactPair 300 (nodeY st j a 0) (nodeY st j b 0) -
        compactPair 300 (nodeY st j a 1) (nodeY st j b 1) + 2 ^ 166 := by
  have hsum : ∑ s ∈ range (2 * 300 - 1), momentEntry 300 s < 2 ^ 40 := by
    have h := momentEntry_sums.2.2
    rw [list_sum_map_range] at h
    exact h
  have eP : residualRows.nuP = momentRow 168 300 := momentRowP_eq
  have cP : residualRows.cstP = momentCst 168 300 (2 ^ 40) (momentRow 168 300) (2 ^ 55) (2 ^ 97) :=
    by rw [← momentRowP_eq]; simp only [residualRows]
  have hG : ∀ k < 2, (residualRows.gramN 300 residualRows.cp residualRows.dP
      (residualRows.pressY st a j k) (residualRows.pressV st b j k) : ℤ) =
      compactPair 300 (nodeY st j a k) (nodeY st j b k) + 2 ^ (residualRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := y_facts st pst j hga hk
    obtain ⟨hXb, hsb⟩ := y_facts st pst j hgb hk
    unfold ResidualRows.pressV
    rw [eP, cP, show residualRows.cp = 2 ^ 55 from rfl, show residualRows.dP = 2 ^ 97 from rfl,
      show residualRows.Wp = 168 from rfl, show residualRows.c0 = 2 ^ 40 from rfl]
    exact cast_gramN_applied (by norm_num) (by norm_num) (by norm_num) hsum hXa hXb
      (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsb t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsb t ht).2)
  have hb : ∀ k < 2, |compactPair 300 (nodeY st j a k) (nodeY st j b k)| ≤ 2 ^ 163 := by
    intro k hk
    obtain ⟨-, hsa⟩ := y_facts st pst j hga hk
    obtain ⟨-, hsb⟩ := y_facts st pst j hgb hk
    exact abs_compactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsb t ht).2)
  have h := cast_pressPairOf residualRows residualRows_wParamSpec
    (y := fun k ↦ residualRows.pressY st a j k) (v := fun k ↦ residualRows.pressV st b j k)
    (G := fun k ↦ compactPair 300 (nodeY st j a k) (nodeY st j b k)) hG hb
  unfold ResidualRows.pressPair
  rw [h]
  rfl

/-- **The mixed pairing at a node**: the two components of the residual rows of `a` against the
widened pressure rows of `b`, each a compact pairing, plus `2^166`. -/
theorem cast_mixPair {a b : ℕ} (hga : residualRows.fieldGuards st pst a j = true)
    (hgb : residualRows.fieldGuards st pst b j = true) :
    (residualRows.mixPair st pst j a b : ℤ) =
      compactPair 602 (nodeXi st pst j a 0) (nodeYw st j b 0) -
        compactPair 602 (nodeXi st pst j a 1) (nodeYw st j b 1) + 2 ^ 166 := by
  have hsum : ∑ s ∈ range (2 * 602 - 1), momentEntry 602 s < 2 ^ 40 := by
    have h := momentEntry_sums.1
    rw [list_sum_map_range] at h
    exact h
  have eR : residualRows.nuR = momentRow 168 602 := momentRowR_eq
  have cM : residualRows.cstM = momentCst 168 602 (2 ^ 40) (momentRow 168 602) (2 ^ 55) (2 ^ 97) :=
    by rw [← momentRowR_eq]; simp only [residualRows]
  have hr : ∀ k < 2, rLen k = 602 := fun k hk ↦ by interval_cases k <;> rfl
  have hG : ∀ k < 2, (residualRows.gramN 602 residualRows.cr residualRows.dM
      (residualRows.resXi st pst a j k) (residualRows.pressVw st b j k) : ℤ) =
      compactPair 602 (nodeXi st pst j a k) (nodeYw st j b k) + 2 ^ (residualRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := xi_facts st pst j hga (by omega : k < 3)
    obtain ⟨hXb, hsb⟩ := yw_facts st pst j hgb hk
    rw [hr k hk] at hXa hsa
    unfold ResidualRows.pressVw
    rw [eR, cM, show residualRows.cr = 2 ^ 54 from rfl, show residualRows.dM = 2 ^ 97 from rfl,
      show residualRows.Wp = 168 from rfl, show residualRows.c0 = 2 ^ 40 from rfl]
    exact cast_gramN_applied (by norm_num) (by norm_num) (by norm_num) hsum hXa hXb
      (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsb t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsb t ht).2)
  have hb : ∀ k < 2, |compactPair 602 (nodeXi st pst j a k) (nodeYw st j b k)| ≤ 2 ^ 163 := by
    intro k hk
    obtain ⟨-, hsa⟩ := xi_facts st pst j hga (by omega : k < 3)
    obtain ⟨-, hsb⟩ := yw_facts st pst j hgb hk
    rw [hr k hk] at hsa
    exact abs_compactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsb t ht).2)
  have h := cast_mixPairOf residualRows residualRows_wParamSpec
    (xi := fun k ↦ residualRows.resXi st pst a j k) (vw := fun k ↦ residualRows.pressVw st b j k)
    (G := fun k ↦ compactPair 602 (nodeXi st pst j a k) (nodeYw st j b k)) hG hb
  unfold ResidualRows.mixPair
  rw [h]
  rfl

/-! ### The stored values of a node -/

omit pst j in
/-- Listing pairs by increasing second index and then all first indices up to it gives `n*(n+1)/2`
entries, the upper-triangular pairing layout. -/
theorem length_flatMap_tri (g : ℕ → ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap fun b ↦ (List.range (b + 1)).map fun a ↦ g a b).length =
      n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
      List.length_range]
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]

omit pst j in
/-- A pair `a ≤ b < n` lies at offset `b*(b+1)/2+a` in the triangular list, so the stored
symmetric-pair index decodes to the original value. -/
theorem getD_flatMap_tri (g : ℕ → ℕ → ℕ) {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    ((List.range n).flatMap fun b ↦ (List.range (b + 1)).map fun a ↦ g a b).getD
      (b * (b + 1) / 2 + a) 0 = g a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
    · rw [List.getD_append _ _ _ _ (by
        rw [length_flatMap_tri]
        have : b * (b + 1) / 2 + a < (b + 1) * (b + 1 + 1) / 2 := by
          rw [show (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) by ring,
            Nat.add_mul_div_left _ _ (by norm_num)]
          omega
        exact this.trans_le (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))))]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_tri]; omega), length_flatMap_tri,
        Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp

omit pst j in
/-- Listing `F` first indices for each of `n` second indices gives `n*F` entries, the rectangular
mixed-pair layout. -/
theorem length_flatMap_sq (g : ℕ → ℕ → ℕ) (F n : ℕ) :
    ((List.range n).flatMap fun b ↦ (List.range F).map fun a ↦ g a b).length = n * F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
      List.length_range]
    ring

omit pst j in
/-- A valid rectangular pair is at offset `b*F+a` in the flattened list, recovering the
corresponding ordered mixed pairing. -/
theorem getD_flatMap_sq (g : ℕ → ℕ → ℕ) {F n a b : ℕ} (ha : a < F) (hb : b < n) :
    ((List.range n).flatMap fun b ↦ (List.range F).map fun a ↦ g a b).getD (b * F + a) 0 =
      g a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
    · rw [List.getD_append _ _ _ _ (by
        rw [length_flatMap_sq]
        calc b * F + a < (b + 1) * F := by rw [add_mul, one_mul]; omega
          _ ≤ n * F := Nat.mul_le_mul_right _ (by omega))]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_sq]; omega), length_flatMap_sq,
        Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp

omit pst j in
/-- The positions of the pairings in `nodeValsOf`. -/
theorem getD_nodeValsOf (F : ℕ) (vel press mix : ℕ → ℕ → ℕ) {a b : ℕ} (hb : b < F) :
    (a ≤ b → (nodeValsOf F vel press mix).getD (b * (b + 1) / 2 + a) 0 = vel a b) ∧
      (a ≤ b → (nodeValsOf F vel press mix).getD (F * (F + 1) / 2 + b * (b + 1) / 2 + a) 0 =
        press a b) ∧
      (a < F → (nodeValsOf F vel press mix).getD (F * (F + 1) + (b * F + a)) 0 = mix a b) := by
  unfold nodeValsOf
  have h1 := length_flatMap_tri vel F
  have h2 := length_flatMap_tri press F
  have hab : ∀ a ≤ b, b * (b + 1) / 2 + a < F * (F + 1) / 2 := by
    intro a ha
    have : b * (b + 1) / 2 + a < (b + 1) * (b + 1 + 1) / 2 := by
      rw [show (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
      omega
    exact this.trans_le (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, h1]; have := hab a ha; omega),
      List.getD_append _ _ _ _ (by rw [h1]; exact hab a ha)]
    exact getD_flatMap_tri vel ha hb
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, h1, h2]; have := hab a ha; omega),
      List.getD_append_right _ _ _ _ (by rw [h1]; omega), h1,
      show F * (F + 1) / 2 + b * (b + 1) / 2 + a - F * (F + 1) / 2 = b * (b + 1) / 2 + a by omega]
    exact getD_flatMap_tri press ha hb
  · have hF : F * (F + 1) / 2 + F * (F + 1) / 2 = F * (F + 1) := by
      have := Nat.even_mul_succ_self F
      obtain ⟨r, hr⟩ := this
      rw [hr]; omega
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, h1, h2, hF]; omega),
      List.length_append, h1, h2, hF, Nat.add_sub_cancel_left]
    exact getD_flatMap_sq mix ha hb

/-- The number of stored odd fields. -/
theorem residualRows_F : residualRows.K.F = 25 := rfl

omit pst in
/-- Three contributions bounded by `2^163` fit in a single unsigned 168-bit slot after the signed
combination `x-y-z` and bias `2^166`. -/
theorem abs_three_le {x y z : ℤ} (hx : |x| ≤ 2 ^ 163) (hy : |y| ≤ 2 ^ 163) (hz : |z| ≤ 2 ^ 163) :
    0 ≤ x - y - z + 2 ^ 166 ∧ x - y - z + 2 ^ 166 < 2 ^ 168 := by
  have := abs_le.mp hx; have := abs_le.mp hy; have := abs_le.mp hz
  constructor <;> linarith

variable {st pst j} in
/-- **A passing node check decodes**: the guards of every field hold, and the slot of the
pairing of `a`, `b` in the stored value is its velocity, pressure or mixed pairing. -/
theorem nodeCheck_decode {lit : ℕ} (h : residualRows.nodeCheck st pst j lit = true) :
    (∀ a < 25, residualRows.fieldGuards st pst a j = true) ∧
      ∀ a b, a < 25 → b < 25 →
        (a ≤ b → slot 168 (b * (b + 1) / 2 + a) lit = residualRows.velPair st pst j a b) ∧
        (a ≤ b → slot 168 (325 + b * (b + 1) / 2 + a) lit = residualRows.pressPair st j a b) ∧
        slot 168 (650 + (b * 25 + a)) lit = residualRows.mixPair st pst j a b := by
  unfold ResidualRows.nodeCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, -⟩, hf⟩, hp⟩ := h
  have hg : ∀ a < 25, residualRows.fieldGuards st pst a j = true := fun a ha ↦
    List.all_eq_true.mp hf a (List.mem_range.mpr (by rw [residualRows_F]; exact ha))
  have hvel : ∀ a b, a < 25 → b < 25 → residualRows.velPair st pst j a b < 2 ^ 168 := by
    intro a b ha hb
    have e := cast_velPair st pst j (hg a ha) (hg b hb)
    have hb' : ∀ k < 3, |compactPair (rLen k) (nodeXi st pst j a k) (nodeXi st pst j b k)| ≤
        2 ^ 163 := by
      intro k hk
      obtain ⟨-, hsa⟩ := xi_facts st pst j (hg a ha) hk
      obtain ⟨-, hsb⟩ := xi_facts st pst j (hg b hb) hk
      exact abs_compactPair_le (by have := (rLen_le k).1; omega) (moment_sum_lt k)
        (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsb t ht).2)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num)) (hb' 2 (by norm_num))).2
    rw [← e] at this
    exact_mod_cast this
  have hpress : ∀ a b, a < 25 → b < 25 → residualRows.pressPair st j a b < 2 ^ 168 := by
    intro a b ha hb
    have e := cast_pressPair st pst j (hg a ha) (hg b hb)
    have hb' : ∀ k < 2, |compactPair 300 (nodeY st j a k) (nodeY st j b k)| ≤ 2 ^ 163 := by
      intro k hk
      obtain ⟨-, hsa⟩ := y_facts st pst j (hg a ha) hk
      obtain ⟨-, hsb⟩ := y_facts st pst j (hg b hb) hk
      have hsum : ∑ s ∈ range (2 * 300 - 1), momentEntry 300 s < 2 ^ 40 := by
        have h := momentEntry_sums.2.2
        rw [list_sum_map_range] at h
        exact h
      exact abs_compactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2)
        (fun t ht ↦ (hsb t ht).2)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num))
      (z := 0) (by norm_num)).2
    rw [sub_zero, ← e] at this
    exact_mod_cast this
  have hmix : ∀ a b, a < 25 → b < 25 → residualRows.mixPair st pst j a b < 2 ^ 168 := by
    intro a b ha hb
    have e := cast_mixPair st pst j (hg a ha) (hg b hb)
    have hb' : ∀ k < 2, |compactPair 602 (nodeXi st pst j a k) (nodeYw st j b k)| ≤ 2 ^ 163 := by
      intro k hk
      obtain ⟨-, hsa⟩ := xi_facts st pst j (hg a ha) (by omega : k < 3)
      obtain ⟨-, hsb⟩ := yw_facts st pst j (hg b hb) hk
      rw [show rLen k = 602 by interval_cases k <;> rfl] at hsa
      have hsum : ∑ s ∈ range (2 * 602 - 1), momentEntry 602 s < 2 ^ 40 := by
        have h := momentEntry_sums.1
        rw [list_sum_map_range] at h
        exact h
      exact abs_compactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2)
        (fun t ht ↦ (hsb t ht).2)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num))
      (z := 0) (by norm_num)).2
    rw [sub_zero, ← e] at this
    exact_mod_cast this
  have hall : ∀ x ∈ residualRows.nodeVals st pst j, x < 2 ^ 168 := by
    intro x hx
    unfold ResidualRows.nodeVals nodeValsOf at hx
    rw [residualRows_F] at hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rcases hx with (⟨b, hb, a, ha, rfl⟩ | ⟨b, hb, a, ha, rfl⟩) | ⟨b, hb, a, ha, rfl⟩
    · exact hvel a b (by omega) hb
    · exact hpress a b (by omega) hb
    · exact hmix a b ha hb
  have hlit : lit = packNats 168 (residualRows.nodeVals st pst j) := by
    rw [← hp]; rfl
  refine ⟨hg, fun a b ha hb ↦ ?_⟩
  obtain ⟨g1, g2, g3⟩ := getD_nodeValsOf 25 (residualRows.velPair st pst j)
    (residualRows.pressPair st j) (residualRows.mixPair st pst j) (a := a) hb
  rw [hlit, slot_packNats hall, slot_packNats hall, slot_packNats hall]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_, ?_⟩
  · exact g1 hab
  · exact g2 hab
  · exact g3 ha

end Node

end NavierStokes.Nonuniqueness.Determinant
