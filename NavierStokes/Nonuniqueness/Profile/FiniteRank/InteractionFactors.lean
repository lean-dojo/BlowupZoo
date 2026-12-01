/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.AngularRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionPolynomial

/-!
# The ten transported values of a decaying field at the nodes of one `β` row

At the node `β_a = a π / (2N)` the ten transported values of a decaying field (its velocity
tables, their `β`- and `θ`-derivatives and the swirl over `sin θ`) are evaluated at all nodes
`θ_b` at once by two packed stages (`interactionFactorRow`): the data rows of the radial, polar
and swirl coefficients with the biased `β` words of `sin((2m+2)β)` or `(2m+2) cos((2m+2)β)`
(`betaSinCoef`, `betaDSinCoef`), then the stored angular rows of `AngularRows`. Every slot is
within an explicit bound of the exact transported value (`abs_transportedValue_sub_factorRow_le`):
the weighted coefficient sums times `T / 2^62` for the `β` words and the angular row errors.
The data rows enter through `FieldRows`, the angular rows through `AngularRowsSound`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open SpectralProfile.CompactifiedTrig

variable {M L : ℕ}

/-! ### The `β` coefficients -/

/-- The biased word of `sin((2m+2) β_a)`, offset `2^63`. -/
def betaSinCoef (N lit a m : ℕ) : ℕ := slot 64 (2 * ((2 * m + 2) * a % (4 * N)) + 1) lit

/-- The biased coefficient `(2m+2) cos((2m+2) β_a)`, offset `(2M+2) 2^63`, for `m ≤ M`. -/
def betaDSinCoef (N M lit a m : ℕ) : ℕ :=
  Nat.add (Nat.mul (2 * m + 2) (slot 64 (2 * ((2 * m + 2) * a % (4 * N))) lit))
    (Nat.mul (2 * M - 2 * m) (2 ^ 63))

/-- Subtracting the β sine coefficient bias gives `2^62` times the sine factor evaluated in word
modes. -/
theorem betaSinCoef_sub (N lit a m : ℕ) :
    ((betaSinCoef N lit a m : ℤ) - ((2 ^ 63 : ℕ) : ℤ) : ℝ) =
      2 ^ 62 * sinPart (wordModes N lit a) m := by
  simp only [sinPart, wordModes, Fin.isValue, Fin.val_one]
  rw [mul_div_cancel₀ _ (by positivity), signedSlot, slotBias_succ 63, betaSinCoef]
  push_cast
  ring

/-- Subtracting the weighted β coefficient bias gives `2^62` times the differentiated sine factor in
word modes. -/
theorem betaDSinCoef_sub {N M lit a m : ℕ} (hm : m ≤ M) :
    ((betaDSinCoef N M lit a m : ℤ) - (((2 * M + 2) * 2 ^ 63 : ℕ) : ℤ) : ℝ) =
      2 ^ 62 * dsinPart (wordModes N lit a) m := by
  simp only [dsinPart, wordModes, Fin.isValue, Fin.val_zero, add_zero]
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity), signedSlot, slotBias_succ 63,
    betaDSinCoef, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
  have h : 2 * m ≤ 2 * M := by omega
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  ring

/-- The bias-subtracted sine coefficient is bounded by the common weighted β-stage offset. -/
theorem natAbs_betaSinCoef_sub_le (N lit a m : ℕ) :
    ((betaSinCoef N lit a m : ℤ) - ((2 ^ 63 : ℕ) : ℤ)).natAbs ≤ (2 * M + 2) * 2 ^ 63 := by
  have h := slot_lt 64 (2 * ((2 * m + 2) * a % (4 * N)) + 1) lit
  simp only [betaSinCoef]
  omega

/-- The bias-subtracted differentiated sine coefficient is bounded by the weighted β-stage
offset. -/
theorem natAbs_betaDSinCoef_sub_le {N M lit a m : ℕ} (hm : m ≤ M) :
    ((betaDSinCoef N M lit a m : ℤ) - (((2 * M + 2) * 2 ^ 63 : ℕ) : ℤ)).natAbs ≤
      (2 * M + 2) * 2 ^ 63 := by
  have h := slot_lt 64 (2 * ((2 * m + 2) * a % (4 * N))) lit
  simp only [betaDSinCoef, Nat.add_eq, Nat.mul_eq]
  have h2 : 2 * m ≤ 2 * M := by omega
  zify [h2]
  have hs : ((slot 64 (2 * ((2 * m + 2) * a % (4 * N))) lit : ℕ) : ℤ) < 2 ^ 64 := by
    exact_mod_cast h
  have hs0 : (0 : ℤ) ≤ (slot 64 (2 * ((2 * m + 2) * a % (4 * N))) lit : ℕ) := by positivity
  have hm' : (m : ℤ) ≤ M := by exact_mod_cast hm
  rw [abs_le]
  constructor <;> nlinarith

/-- The `β` part: `sin((2m+2)β)` (`false`) or `(2m+2) cos((2m+2)β)` (`true`). -/
def betaPart (βk : Bool) (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ := cond βk (dsinPart A m) (sinPart A m)

/-- The bound of the `β` part: `1` or `2m+2`. -/
def betaWeight (βk : Bool) (m : ℕ) : ℝ := cond βk (2 * (m : ℝ) + 2) 1

/-- The offset of the biased `β` coefficients. -/
def betaOffset (βk : Bool) (M : ℕ) : ℕ := cond βk ((2 * M + 2) * 2 ^ 63) (2 ^ 63)

/-- The biased `β` coefficients. -/
def betaCoef (βk : Bool) (N M lit a m : ℕ) : ℕ :=
  cond βk (betaDSinCoef N M lit a m) (betaSinCoef N lit a m)

/-! ### One factor from two packed stages -/

/-- A factor table `∑_l (∑_m c_{ml} β_m) τ_l` with data rows `c = D / (λ_l 2^D)` and stored
angular rows is within the weighted coefficient sum times `T / 2^62 + (1 + 2^-62) e_t` of the
slot of the two-stage row, scaled by `2^(D + 62 + q)`. -/
theorem abs_eval_sub_factorRow_le {Mβ Mθ n₁ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ) (hn₁ : n₁ ≤ M + 1)
    (βk : Bool) (κ : ℕ) (coef : Fin n₁ → Fin L → ℝ) {w₁ D : ℕ} (rows : ℕ → ℕ)
    (hcoef : ∀ m l, coef m l = (signedSlot w₁ l (rows m) : ℝ) / (angularScale κ l * 2 ^ D))
    (hTb : ∀ A Θ', Tb.approxEval A Θ' =
      ∑ l : Fin L, (∑ m : Fin n₁, coef m l * betaPart βk A m) * angularPart L κ Θ' l)
    {N lit a P b q w₂ d t : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (Θ : ℕ → ℕ)
    (hrows : ∀ m < n₁, rows m < 2 ^ (w₁ * L))
    (hrowsb : ∀ m < n₁, ∀ l < L, (signedSlot w₁ l (rows m)).natAbs ≤ d)
    (hΘ : ∀ l < L, Θ l < 2 ^ (w₂ * (P + 1)))
    (hΘb : ∀ l < L, ∀ n < P + 1, (signedSlot w₂ n (Θ l)).natAbs ≤ t) {θ T et : ℝ}
    (hT : ∀ l : Fin L, |angularPart L κ (trigModes θ) l| ≤ T)
    (het : ∀ l : Fin L, |angularPart L κ (trigModes θ) l -
      (angularScale κ l : ℝ) * (signedSlot w₂ b (Θ l) : ℝ) / 2 ^ q| ≤ et)
    (h₁ : 2 * n₁ * ((2 * M + 2) * 2 ^ 63) * d < 2 ^ w₁)
    (h₂ : 2 * L * (n₁ * ((2 * M + 2) * 2 ^ 63) * d) * t < 2 ^ w₂) (hb : b < P + 1) :
    |Tb.eval ((a : ℝ) * Real.pi / (2 * N)) θ -
        (signedSlot w₂ b (twoStageRow w₁ L n₁ (betaOffset βk M) (betaCoef βk N M lit a) rows
          w₂ (P + 1) Θ) : ℝ) / 2 ^ (D + 62 + q)| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |coef m l| * betaWeight βk m) *
        (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) := by
  have hscale : ∀ l : ℕ, (1 : ℝ) ≤ angularScale κ l := fun l ↦ by
    unfold angularScale
    cases (Nat.beq κ 2 || Nat.beq κ 3)
    · simp
    · simp only [Bool.cond_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine abs_factor_sub_twoStageRow_le Tb coef (betaPart βk) (angularPart L κ) hTb
    (wordModes N lit a) _ θ (fun m ↦ betaWeight βk m) ?_ ?_ hT (fun l ↦ (angularScale κ l : ℝ))
    (betaCoef βk N M lit a) rows Θ (fun m l ↦ hcoef m l)
    (fun l ↦ by have := hscale l; positivity) ?_ het hrows hΘ ?_ hrowsb hΘb h₁ h₂ hb
  · intro m
    cases βk
    · exact abs_sinPart_trigModes_le _ _
    · exact abs_dsinPart_trigModes_le _ _
  · intro m
    cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_sub_le hN hlit a m
    · simpa [betaPart, betaWeight] using abs_dsinPart_sub_le hN hlit a m
  · intro m hm
    cases βk
    · simpa [betaPart, betaCoef, betaOffset] using betaSinCoef_sub N lit a m
    · simpa [betaPart, betaCoef, betaOffset] using betaDSinCoef_sub (N := N) (lit := lit)
        (a := a) (by omega : m ≤ M)
  · intro m hm
    cases βk
    · simpa [betaCoef, betaOffset] using natAbs_betaSinCoef_sub_le (M := M) N lit a m
    · simpa [betaCoef, betaOffset] using natAbs_betaDSinCoef_sub_le (N := N) (lit := lit)
        (a := a) (by omega : m ≤ M)

/-! ### The ten factors of a field -/

/-- The data array (`0` radial, `1` polar, `2` swirl), the `β` kind and the angular kind of the
transported value `v`. -/
def factorArray (v : ℕ) : ℕ := cond (Nat.beq v 9) 2 (v % 3)

/-- The `β` kind of the transported value `v`: the `β`-derivatives `3, 4, 5`. -/
def factorBeta (v : ℕ) : Bool := Nat.beq (v / 3) 1

/-- The angular kind of the transported value `v`. -/
def factorAngular (v : ℕ) : ℕ :=
  cond (Nat.beq v 9) 6 (cond (Nat.blt v 6) (2 * (v % 3)) (2 * (v % 3) + 1))

/-- The packed values at the nodes `θ_b`, `b ≤ P`, of the transported value `v` of a field with
data rows `rad`, `pol`, `sw` at the `β` node `a`, from the angular rows `Θ κ l`. -/
def interactionFactorRow (N M L lit a w₁ w₂ P : ℕ) (rad pol sw : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ)
    (v : ℕ) : ℕ :=
  twoStageRow w₁ L (cond (Nat.beq (factorArray v) 1) (M + 1) M)
    (betaOffset (factorBeta v) M) (betaCoef (factorBeta v) N M lit a)
    (cond (Nat.beq (factorArray v) 0) rad (cond (Nat.beq (factorArray v) 1) pol sw))
    w₂ (P + 1) (Θ (factorAngular v))

/-- The data rows of a decaying field: radial, polar (after the overwrite) and swirl numerators
in `L` slots of width `w₁` over `λ_l 2^D`, bounded by `d`. -/
structure FieldRows (F : DecayingCoefficients M L) (D w₁ d : ℕ) (rad pol sw : ℕ → ℕ) :
    Prop where
  /-- Every radial coefficient is its signed w₁-bit row numerator divided by 2^D. -/
  rad_eq : ∀ m l, F.radial m l = (signedSlot w₁ l (rad m) : ℝ) / (angularScale 0 l * 2 ^ D)
  /-- Every overwritten polar coefficient is its signed w₁-bit row numerator divided by
  4*(2*l+2)*(2*l+3)*2^D. -/
  pol_eq : ∀ m l, F.overwrittenPolar m l =
    (signedSlot w₁ l (pol m) : ℝ) / (angularScale 2 l * 2 ^ D)
  /-- Every swirl coefficient is its signed w₁-bit row numerator divided by 2^D. -/
  sw_eq : ∀ m l, F.swirl m l = (signedSlot w₁ l (sw m) : ℝ) / (angularScale 4 l * 2 ^ D)
  /-- For m < M, the radial word rad m fits within L slots of width w₁. -/
  rad_lt : ∀ m < M, rad m < 2 ^ (w₁ * L)
  /-- For m < M + 1, the overwritten-polar word pol m fits within L slots of width w₁. -/
  pol_lt : ∀ m < M + 1, pol m < 2 ^ (w₁ * L)
  /-- For m < M, the swirl word sw m fits within L slots of width w₁. -/
  sw_lt : ∀ m < M, sw m < 2 ^ (w₁ * L)
  /-- For m < M and l < L, each signed radial numerator has magnitude at most d. -/
  rad_le : ∀ m < M, ∀ l < L, (signedSlot w₁ l (rad m)).natAbs ≤ d
  /-- For m < M + 1 and l < L, each signed overwritten-polar numerator has magnitude at most d. -/
  pol_le : ∀ m < M + 1, ∀ l < L, (signedSlot w₁ l (pol m)).natAbs ≤ d
  /-- For m < M and l < L, each signed swirl numerator has magnitude at most d. -/
  sw_le : ∀ m < M, ∀ l < L, (signedSlot w₁ l (sw m)).natAbs ≤ d

/-- Stored angular rows of the seven kinds, slots of width `w₂` bounded by `t`, the angular
parts bounded by `T κ` and the rows within `e κ` at the nodes `θ_b = b π / (2P)`. -/
structure AngularRowsSound (L P q w₂ t : ℕ) (T e : ℕ → ℝ) (Θ : ℕ → ℕ → ℕ) : Prop where
  /-- For each of the seven angular kinds and l < L, Θ κ l fits in P + 1 slots of width w₂. -/
  lt : ∀ κ < 7, ∀ l < L, Θ κ l < 2 ^ (w₂ * (P + 1))
  /-- For each kind κ < 7 and column l < L, every signed slot at b ≤ P has magnitude at most t. -/
  slot_le : ∀ κ < 7, ∀ l < L, ∀ b < P + 1, (signedSlot w₂ b (Θ κ l)).natAbs ≤ t
  /-- Each exact angular part of kind κ < 7 and column l : Fin L is bounded by T κ at every real
  angle. -/
  part_le : ∀ κ < 7, ∀ (l : Fin L) (θ : ℝ), |angularPart L κ (trigModes θ) l| ≤ T κ
  /-- At θ_b = bπ/(2P), b ≤ P, angularScale κ l times the decoded Θ slot divided by 2^q
  approximates the exact angular part within e κ. The scale is 4*(2*l+2)*(2*l+3) for kinds 2
  and 3, and 1 otherwise. -/
  row_le : ∀ κ < 7, ∀ (l : Fin L), ∀ b ≤ P,
    |angularPart L κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) l -
      (angularScale κ l : ℝ) * (signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q| ≤ e κ

/-- The weighted coefficient sums of a field: the data array `arr` (`0` radial, `1` polar,
`2` swirl) with the weights of the `β` kind `βk`. -/
def fieldCoeffSum (F : DecayingCoefficients M L) (arr : ℕ) (βk : Bool) : ℝ :=
  cond (Nat.beq arr 0) (∑ l : Fin L, ∑ m : Fin M, |F.radial m l| * betaWeight βk m)
    (cond (Nat.beq arr 1) (∑ l : Fin L, ∑ m : Fin (M + 1), |F.overwrittenPolar m l| *
      betaWeight βk m) (∑ l : Fin L, ∑ m : Fin M, |F.swirl m l| * betaWeight βk m))

/-- The error of the transported value `v`. -/
def factorError (F : DecayingCoefficients M L) (T e : ℕ → ℝ) (v : ℕ) : ℝ :=
  fieldCoeffSum F (factorArray v) (factorBeta v) *
    (1 / 2 ^ 62 * T (factorAngular v) + (1 + 1 / 2 ^ 62) * e (factorAngular v))

/-- Every slot of the factor row of the transported value `v` is within `factorError` of the
exact value at the node `(a π / (2N), b π / (2P))`, scaled by `2^(D + 62 + q)`. -/
theorem abs_transportedValue_sub_factorRow_le {F : DecayingCoefficients M L} {D w₁ d : ℕ}
    {rad pol sw : ℕ → ℕ} (hF : FieldRows F D w₁ d rad pol sw) {P q w₂ t : ℕ} {T e : ℕ → ℝ}
    {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a : ℕ) (h₁ : 2 * (M + 1) * ((2 * M + 2) * 2 ^ 63) * d < 2 ^ w₁)
    (h₂ : 2 * L * ((M + 1) * ((2 * M + 2) * 2 ^ 63) * d) * t < 2 ^ w₂) (v : Fin 10) {b : ℕ}
    (hb : b ≤ P) :
    |transportedValues F ((a : ℝ) * Real.pi / (2 * N)) ((b : ℝ) * Real.pi / (2 * P)) v -
        (signedSlot w₂ b (interactionFactorRow N M L lit a w₁ w₂ P rad pol sw Θ v) : ℝ) /
          2 ^ (D + 62 + q)| ≤ factorError F T e v := by
  have key : ∀ {Mβ Mθ n₁ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ) (_ : n₁ ≤ M + 1) (βk : Bool) (κ : ℕ)
      (_ : κ < 7) (coef : Fin n₁ → Fin L → ℝ) (rows : ℕ → ℕ)
      (_ : ∀ m l, coef m l = (signedSlot w₁ l (rows m) : ℝ) / (angularScale κ l * 2 ^ D))
      (_ : ∀ A Θ', Tb.approxEval A Θ' =
        ∑ l : Fin L, (∑ m : Fin n₁, coef m l * betaPart βk A m) * angularPart L κ Θ' l)
      (_ : ∀ m < n₁, rows m < 2 ^ (w₁ * L))
      (_ : ∀ m < n₁, ∀ l < L, (signedSlot w₁ l (rows m)).natAbs ≤ d),
      |Tb.eval ((a : ℝ) * Real.pi / (2 * N)) ((b : ℝ) * Real.pi / (2 * P)) -
        (signedSlot w₂ b (twoStageRow w₁ L n₁ (betaOffset βk M) (betaCoef βk N M lit a) rows
          w₂ (P + 1) (Θ κ)) : ℝ) / 2 ^ (D + 62 + q)| ≤
        (∑ l : Fin L, ∑ m : Fin n₁, |coef m l| * betaWeight βk m) *
          (1 / 2 ^ 62 * T κ + (1 + 1 / 2 ^ 62) * e κ) := by
    intro Mβ Mθ n₁ Tb hn₁ βk κ hκ coef rows hcoef hTb hrows hrowsb
    have hρ : n₁ * ((2 * M + 2) * 2 ^ 63) * d ≤ (M + 1) * ((2 * M + 2) * 2 ^ 63) * d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn₁)
    refine abs_eval_sub_factorRow_le Tb hn₁ βk κ coef rows hcoef hTb hN hlit (Θ κ) hrows hrowsb
      (hΘ.lt κ hκ) (hΘ.slot_le κ hκ) (fun l ↦ hΘ.part_le κ hκ l _)
      (fun l ↦ hΘ.row_le κ hκ l b hb) ?_ ?_ (by omega)
    · calc 2 * n₁ * ((2 * M + 2) * 2 ^ 63) * d = 2 * (n₁ * ((2 * M + 2) * 2 ^ 63) * d) := by
            ring
        _ ≤ 2 * ((M + 1) * ((2 * M + 2) * 2 ^ 63) * d) := Nat.mul_le_mul_left _ hρ
        _ = 2 * (M + 1) * ((2 * M + 2) * 2 ^ 63) * d := by ring
        _ < 2 ^ w₁ := h₁
    · calc 2 * L * (n₁ * ((2 * M + 2) * 2 ^ 63) * d) * t ≤
            2 * L * ((M + 1) * ((2 * M + 2) * 2 ^ 63) * d) * t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hρ)
        _ < 2 ^ w₂ := h₂
  fin_cases v
  · exact key (F.radialTrig) (by omega) false 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_radialTrig]; rfl) hF.rad_lt hF.rad_le
  · exact key (F.polarTrig) (by omega) false 2 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_polarTrig]; rfl) hF.pol_lt hF.pol_le
  · exact key (F.swirlTrig) (by omega) false 4 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_swirlTrig]; rfl) hF.sw_lt hF.sw_le
  · exact key (F.radialTrig.dβ) (by omega) true 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_radialTrig]; rfl) hF.rad_lt hF.rad_le
  · exact key (F.polarTrig.dβ) (by omega) true 2 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_polarTrig]; rfl) hF.pol_lt hF.pol_le
  · exact key (F.swirlTrig.dβ) (by omega) true 4 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_swirlTrig]; rfl) hF.sw_lt hF.sw_le
  · exact key (F.radialTrig.dθ) (by omega) false 1 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dθ_radialTrig]; rfl) hF.rad_lt hF.rad_le
  · exact key (F.polarTrig.dθ) (by omega) false 3 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dθ_polarTrig]; rfl) hF.pol_lt hF.pol_le
  · exact key (F.swirlTrig.dθ) (by omega) false 5 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dθ_swirlTrig]; rfl) hF.sw_lt hF.sw_le
  · exact key (divSinθ F.swirlTrig) (by omega) false 6 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_divSinθ_swirlTrig]; rfl) hF.sw_lt hF.sw_le

end NavierStokes.Nonuniqueness.FiniteRank
