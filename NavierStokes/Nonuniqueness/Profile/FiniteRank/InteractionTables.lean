/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.PolarStencil
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable606
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable612
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.SinWeightBounds

/-!
# The tables of an interaction certificate from finite checks

The checks of the stored tables of an interaction certificate: the words of the residual rules
(`wordsSound_trigTableLiteral606` and `…612`), the data rows of a field with its polar overwrite as
the three-term stencil of the radial rows (`fieldRows_of_check`), the angular rows
(`angularRowsSound_of_checks`) and the weighted coefficient sums of the arrays
(`fieldCoeffSum_le_of_check`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612
  trigTableWords606_sound trigTableWords612_sound pairedWordEntry_trigTableWords606
  pairedWordEntry_trigTableWords612 centralBinomLiteral)

variable {M L : ℕ}

/-! ### Words -/

/-- The stored 606-panel trigonometric word table satisfies its real sine and cosine error
bounds. -/
theorem wordsSound_trigTableLiteral606 : WordsSound 606 trigTableLiteral606 := by
  intro k hk
  have := trigTableWords606_sound ⟨k, Nat.lt_succ_of_le hk⟩
  rw [pairedWordEntry_trigTableWords606] at this
  exact this

/-- The stored 612-panel trigonometric word table satisfies its real sine and cosine error
bounds. -/
theorem wordsSound_trigTableLiteral612 : WordsSound 612 trigTableLiteral612 := by
  intro k hk
  have := trigTableWords612_sound ⟨k, Nat.lt_succ_of_le hk⟩
  rw [pairedWordEntry_trigTableWords612] at this
  exact this

/-! ### Weights -/

/-! ### Data rows -/

/-- The radial numerator of mode `k` in the angular column `l`, zero outside the modes. -/
def radialNumer (M w₁ : ℕ) (rad : ℕ → ℕ) (k l : ℕ) : ℤ :=
  if k < M then signedSlot w₁ l (rad k) else 0

/-- The check of the data rows of a field: sizes, slot bounds, and the polar rows as the stencil
`-(6 c_m + (2m+1) c_{m-1} - (2m+3) c_{m+1})` of the radial rows. -/
def fieldRowsCheck (M L w₁ d : ℕ) (rad pol sw : ℕ → ℕ) : Bool :=
  natAll M (fun m ↦ Nat.blt (rad m) (2 ^ (w₁ * L)) && Nat.blt (sw m) (2 ^ (w₁ * L)) &&
      natAll L fun l ↦ Nat.ble (slotAbs w₁ l (rad m)) d && Nat.ble (slotAbs w₁ l (sw m)) d) &&
    natAll (M + 1) fun m ↦ Nat.blt (pol m) (2 ^ (w₁ * L)) && natAll L fun l ↦
      Nat.ble (slotAbs w₁ l (pol m)) d &&
        decide (signedSlot w₁ l (pol m) = -(6 * radialNumer M w₁ rad m l +
          (if 1 ≤ m then (2 * (m : ℤ) + 1) * radialNumer M w₁ rad (m - 1) l else 0) -
          (2 * (m : ℤ) + 3) * radialNumer M w₁ rad (m + 1) l))

private theorem natAbs_le_of_slotAbs_le {w l x d : ℕ} (h : slotAbs w l x ≤ d) :
    (signedSlot w l x).natAbs ≤ d := by
  have := cast_slotAbs w l x
  rw [Int.abs_eq_natAbs] at this
  omega

/-- Exact decoded radial and swirl coefficients together with the row check determine sound field
rows, including the overwritten polar stencil. -/
theorem fieldRows_of_check {F : DecayingCoefficients M L} {D w₁ d : ℕ} {rad pol sw : ℕ → ℕ}
    (hrad : ∀ m l, F.radial m l = (signedSlot w₁ l (rad m) : ℝ) / 2 ^ D)
    (hsw : ∀ m l, F.swirl m l = (signedSlot w₁ l (sw m) : ℝ) / 2 ^ D)
    (h : fieldRowsCheck M L w₁ d rad pol sw = true) : FieldRows F D w₁ d rad pol sw := by
  simp only [fieldRowsCheck, Bool.and_eq_true] at h
  have h1 : ∀ m < M, rad m < 2 ^ (w₁ * L) ∧ sw m < 2 ^ (w₁ * L) ∧ ∀ l < L,
      slotAbs w₁ l (rad m) ≤ d ∧ slotAbs w₁ l (sw m) ≤ d := by
    intro m hm
    have := natAll_spec h.1 hm
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    refine ⟨this.1.1, this.1.2, fun l hl ↦ ?_⟩
    have := natAll_spec this.2 hl
    simpa only [Bool.and_eq_true, Nat.ble_eq] using this
  have h2 : ∀ m < M + 1, pol m < 2 ^ (w₁ * L) ∧ ∀ l < L, slotAbs w₁ l (pol m) ≤ d ∧
      signedSlot w₁ l (pol m) = -(6 * radialNumer M w₁ rad m l +
        (if 1 ≤ m then (2 * (m : ℤ) + 1) * radialNumer M w₁ rad (m - 1) l else 0) -
        (2 * (m : ℤ) + 3) * radialNumer M w₁ rad (m + 1) l) := by
    intro m hm
    have := natAll_spec h.2 hm
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    refine ⟨this.1, fun l hl ↦ ?_⟩
    have := natAll_spec this.2 hl
    simpa only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] using this
  have hext : ∀ (l : Fin L) (k : ℕ), SpectralProfile.CompactifiedTrig.radialExtend
      (fun k ↦ F.radial k l) k = (radialNumer M w₁ rad k l : ℝ) / 2 ^ D := by
    intro l k
    unfold SpectralProfile.CompactifiedTrig.radialExtend radialNumer
    by_cases hk : k < M
    · simp [hk, hrad]
    · simp [hk]
  refine ⟨fun m l ↦ ?_, fun m l ↦ ?_, fun m l ↦ ?_, fun m hm ↦ (h1 m hm).1,
    fun m hm ↦ (h2 m hm).1, fun m hm ↦ (h1 m hm).2.1,
    fun m hm l hl ↦ natAbs_le_of_slotAbs_le ((h1 m hm).2.2 l hl).1,
    fun m hm l hl ↦ natAbs_le_of_slotAbs_le ((h2 m hm).2 l hl).1,
    fun m hm l hl ↦ natAbs_le_of_slotAbs_le ((h1 m hm).2.2 l hl).2⟩
  · rw [hrad]; simp [angularScale]
  · have hs : angularScale 2 (l : ℕ) = 4 * ((2 * l + 2) * (2 * l + 3)) := rfl
    rw [DecayingCoefficients.overwrittenPolar_eq_stencil, hext, hext, hext,
      ((h2 m m.isLt).2 l l.isLt).2, hs]
    simp only [SpectralProfile.evenAngularEigenvalue]
    split_ifs
    · push_cast; field_simp
    · push_cast; field_simp; ring
  · rw [hsw]; simp [angularScale]

/-! ### Angular rows -/

/-- Passing every angular row check and the node-word checks gives coefficient budgets and the sum
of word, rounding and truncation errors for all seven angular kinds. -/
theorem angularRowsSound_of_checks {L P lit w R α q w₂ t : ℕ} {Tn : ℕ → ℕ}
    {Θ G : ℕ → ℕ → ℕ}
    (h : ∀ κ < 7, ∀ l < L, angularRowCheck L P w R α (Tn κ) q w₂ t κ l (Θ κ l) G = true)
    (hG : NodeRowsSound P lit w (2 * L + 1) G)
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n)
    (hL : 2 * L + 1 < 303) (hP : 0 < P) (hlit : WordsSound P lit)
    (hw : 2 * (L + 1) * α * 2 ^ 63 < 2 ^ w) :
    AngularRowsSound L P q w₂ t (fun κ ↦ (Tn κ : ℝ))
      (fun κ ↦ (Tn κ : ℝ) / 2 ^ 62 + 2 * ((4 * (2 * L) * (2 * L + 1) : ℕ) : ℝ) / 2 ^ q +
        2 * (L + 1) * (2 ^ angularShift R κ - 1) / 2 ^ angularDenExp L κ) Θ := by
  refine ⟨fun κ hκ l hl ↦ (angularRow_bounds (h κ hκ l hl)).1,
    fun κ hκ l hl b hb ↦ (angularRow_bounds (h κ hκ l hl)).2 b hb,
    fun κ hκ l θ ↦ abs_angularPart_le (h κ hκ l l.isLt) hcb hL θ,
    fun κ hκ l b hb ↦ ?_⟩
  refine (abs_angularPart_sub_angularRow_le (h κ hκ l l.isLt) hG hcb hL hP hlit hw hb).trans ?_
  gcongr
  have hl := l.isLt
  unfold angularScale
  cases (Nat.beq κ 2 || Nat.beq κ 3)
  · simp only [Bool.cond_false]
    have : 1 ≤ 4 * (2 * L) * (2 * L + 1) := by
      have : 1 ≤ L := by omega
      nlinarith
    exact_mod_cast this
  · simp only [Bool.cond_true]
    have : 4 * ((2 * (l : ℕ) + 2) * (2 * l + 3)) ≤ 4 * (2 * L) * (2 * L + 1) := by
      have h1 : 2 * (l : ℕ) + 2 ≤ 2 * L := by omega
      have h2 : 2 * (l : ℕ) + 3 ≤ 2 * L + 1 := by omega
      calc 4 * ((2 * (l : ℕ) + 2) * (2 * l + 3)) ≤ 4 * ((2 * L) * (2 * L + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 4 * (2 * L) * (2 * L + 1) := by ring
    exact_mod_cast this

/-- The signed words of a rule in the layout of `WordsSound`. -/
def signedWordArray (P lit : ℕ) : Array ℤ :=
  Array.ofFn (n := 2 * (4 * P + 1)) fun i ↦ signedSlot 64 i lit

/-- The coefficients and frequencies of the modes of an angular part. -/
def angularCoeffList (L kind l : ℕ) : List (ℤ × ℕ) :=
  (List.range (angularCount L kind)).map fun k ↦
    (pairValue (angularCoeffPair L kind l k), angularFreq kind k)

/-- The angular row rounded from the exact combinations `E_b = ∑_k c_k s_k(b)` of the words:
`⌊E_b 2^q / S⌋` in slots of width `w₂`. -/
@[noinline] def angularRowOf (words : Array ℤ) (cs : List (ℤ × ℕ)) (P q w₂ ι S : ℕ) : ℕ :=
  packSlots w₂ (P + 1) fun b ↦ encodeSlot w₂
    ((cs.foldl (fun acc cf ↦ acc + cf.1 * words.getD (2 * (cf.2 * b % (4 * P)) + ι) 0) 0) *
      2 ^ q / (S : ℤ))

/-- The angular rows `c, …, c + cnt - 1` of a kind, in slots of width `w₂ (P + 1)`. -/
@[noinline] def angularChunkOf (words : Array ℤ) (L P q w₂ kind c cnt : ℕ) : ℕ :=
  packSlots (w₂ * (P + 1)) cnt fun i ↦
    angularRowOf words (angularCoeffList L kind (c + i)) P q w₂ (angularIota kind)
      (angularScale kind (c + i) * 2 ^ (angularDenExp L kind + 62))

/-- The stored angular rows `c, …, c + cnt - 1` of kind `kind`, rounded from the words `lit` of
the rule in `θ`. The check of `angularRowCheck` accepts every row that fits its slots. -/
def angularChunkBuild (L P lit q w₂ kind c cnt : ℕ) : ℕ :=
  angularChunkOf (signedWordArray P lit) L P q w₂ kind c cnt

/-! ### Coefficient sums -/

/-- The weighted absolute numerator sum `∑_m (2m+2) ∑_l |c_{ml}|` of `n` rows. -/
def rowsWeightedSum (n L w₁ : ℕ) (rows : ℕ → ℕ) : ℕ :=
  natSum n fun m ↦ Nat.mul (2 * m + 2) (natSum L fun l ↦ slotAbs w₁ l (rows m))

/-- The check that the weighted sums of the three arrays are at most `C`. -/
def coeffSumCheck (M L w₁ C : ℕ) (rad pol sw : ℕ → ℕ) : Bool :=
  Nat.ble (rowsWeightedSum M L w₁ rad) C && Nat.ble (rowsWeightedSum (M + 1) L w₁ pol) C &&
    Nat.ble (rowsWeightedSum M L w₁ sw) C

private theorem sum_abs_mul_weight_le {n L w₁ D : ℕ} (c : Fin n → Fin L → ℝ) (rows : ℕ → ℕ)
    (lam : ℕ → ℝ) (hlam : ∀ l, 1 ≤ lam l)
    (hc : ∀ m l, c m l = (signedSlot w₁ l (rows m) : ℝ) / (lam l * 2 ^ D)) (βk : Bool) :
    ∑ l : Fin L, ∑ m : Fin n, |c m l| * betaWeight βk m ≤
      (rowsWeightedSum n L w₁ rows : ℝ) / 2 ^ D := by
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  rw [rowsWeightedSum, natSum_eq_sum, ← Fin.sum_univ_eq_sum_range, sum_comm]
  push_cast
  rw [sum_div]
  refine sum_le_sum fun m _ ↦ ?_
  rw [natSum_eq_sum, ← Fin.sum_univ_eq_sum_range, Nat.mul_eq]
  push_cast
  rw [mul_sum, sum_div]
  refine sum_le_sum fun l _ ↦ ?_
  have hw : betaWeight βk m ≤ 2 * (m : ℝ) + 2 := by
    cases βk
    · simp only [betaWeight, Bool.cond_false]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · simp [betaWeight]
  have habs : |c m l| ≤ (slotAbs w₁ l (rows m) : ℝ) / 2 ^ D := by
    have hpos : (0 : ℝ) < lam l * 2 ^ D := by have := hlam l; positivity
    rw [hc, abs_div, abs_of_pos hpos]
    have h1 : ((slotAbs w₁ l (rows m) : ℕ) : ℝ) = |(signedSlot w₁ l (rows m) : ℝ)| := by
      have := cast_slotAbs w₁ l (rows m)
      rw [← Int.cast_abs, ← this]
      rfl
    rw [h1]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hD
    have := hlam l
    nlinarith [hD]
  calc |c m l| * betaWeight βk m ≤ (slotAbs w₁ l (rows m) : ℝ) / 2 ^ D * (2 * (m : ℝ) + 2) :=
        mul_le_mul habs hw (by
          cases βk
          · simp only [betaWeight, Bool.cond_false, zero_le_one]
          · simp only [betaWeight, Bool.cond_true]; positivity) (by positivity)
    _ = (2 * (m : ℝ) + 2) * (slotAbs w₁ l (rows m) : ℝ) / 2 ^ D := by ring

/-- A passing coefficient-sum check bounds every weighted field coefficient sum by `C / 2^D`. -/
theorem fieldCoeffSum_le_of_check {F : DecayingCoefficients M L} {D w₁ d C : ℕ}
    {rad pol sw : ℕ → ℕ} (hF : FieldRows F D w₁ d rad pol sw)
    (h : coeffSumCheck M L w₁ C rad pol sw = true) (arr : ℕ) (βk : Bool) :
    fieldCoeffSum F arr βk ≤ (C : ℝ) / 2 ^ D := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at h
  have hscale : ∀ κ l, (1 : ℝ) ≤ angularScale κ l := fun κ l ↦ by
    unfold angularScale
    cases (Nat.beq κ 2 || Nat.beq κ 3)
    · simp
    · simp only [Bool.cond_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hC : ∀ x : ℕ, x ≤ C → (x : ℝ) / 2 ^ D ≤ (C : ℝ) / 2 ^ D := fun x hx ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hx) hD.le
  unfold fieldCoeffSum
  cases hb0 : Nat.beq arr 0
  · cases hb1 : Nat.beq arr 1
    · exact (sum_abs_mul_weight_le F.swirl sw (fun l ↦ (angularScale 4 l : ℝ)) (hscale 4)
        hF.sw_eq βk).trans (hC _ h.2)
    · exact (sum_abs_mul_weight_le F.overwrittenPolar pol (fun l ↦ (angularScale 2 l : ℝ))
        (hscale 2) hF.pol_eq βk).trans (hC _ h.1.2)
  · exact (sum_abs_mul_weight_le F.radial rad (fun l ↦ (angularScale 0 l : ℝ)) (hscale 0)
      hF.rad_eq βk).trans (hC _ h.1.1)

/-! ### Row bounds -/

/-- The trapezoid-weighted sum of the row bounds from a natural-number bound. -/
theorem sum_quarterTrapezoidWeight_mul_le {N : ℕ} (hN : 0 < N) {bound : ℕ → ℕ} {BT : ℕ}
    (h : natSum (N + 1) (fun a ↦ trapezoidDouble N a * bound a) ≤ BT) :
    ∑ a : Fin (N + 1), quarterTrapezoidWeight N a * (bound a : ℝ) ≤
      3141593 * (BT : ℝ) / (4000000 * N) := by
  have hBT : (∑ a : Fin (N + 1), (trapezoidDouble N a : ℝ) * bound a) ≤ BT := by
    have : ((natSum (N + 1) (fun a ↦ trapezoidDouble N a * bound a) : ℕ) : ℝ) ≤ BT := by
      exact_mod_cast h
    rw [natSum_eq_sum, ← Fin.sum_univ_eq_sum_range] at this
    push_cast at this
    exact this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ a : Fin (N + 1), quarterTrapezoidWeight N a * (bound a : ℝ) ≤
        ∑ a : Fin (N + 1), 3141593 * (trapezoidDouble N a : ℝ) / (4000000 * N) * bound a :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (quarterTrapezoidWeight_le N a hN)
          (Nat.cast_nonneg _)
    _ = 3141593 * (∑ a : Fin (N + 1), (trapezoidDouble N a : ℝ) * bound a) /
          (4000000 * N) := by
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun a _ ↦ ?_
        ring
    _ ≤ 3141593 * (BT : ℝ) / (4000000 * N) := by gcongr

end NavierStokes.Nonuniqueness.FiniteRank
