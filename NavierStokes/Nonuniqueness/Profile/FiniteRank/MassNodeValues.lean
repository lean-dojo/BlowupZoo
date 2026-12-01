/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMoments
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionPolynomial

/-!
# Factor values from the rounded first stage

A separable factor table `∑ₗ (∑ₘ cₘₗ αₘ) τₗ` at the node `βₐ` has the first-stage slots
`hₗ = ∑ₘ (Rₘ - α) Dₘₗ = 2^(D+62) λₗ ∑ₘ cₘₗ α'ₘ` with the word `β` parts `α'`, and
`massRounded H l` is `hₗ / 2^62` rounded. With any functions `φₗ` close to `τₗ / λₗ`, the value
`∑ₗ massRounded H l φₗ / 2^D` is within
`(∑ |c| w)(2^-62 T + (1 + 2^-62) e) + L Φ / 2^(D+1)` of the table, `Φ` a bound of the `φₗ`
(`abs_factor_sub_massRounded_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- **A factor value from the rounded first stage.** -/
theorem abs_factor_sub_massRounded_le {Mβ Mθ n₁ L : ℕ} (F : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin L → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (hF : ∀ A Θ, F.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (A' : Fin 2 → ℕ → ℝ) (β θ : ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp (trigModes β) m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    {T et Φ : ℝ} (hT : ∀ l, |θp (trigModes θ) l| ≤ T)
    {D α ρ d : ℕ} (lam : Fin L → ℝ) (R Drow : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot 127 l (Drow m) : ℝ) / (lam l * 2 ^ D))
    (hlam : ∀ l, lam l ≠ 0)
    (hR : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * βp A' m)
    (φ : Fin L → ℝ) (het : ∀ l, |θp (trigModes θ) l - lam l * φ l| ≤ et)
    (hφ : ∀ l, |φ l| ≤ Φ)
    (hD : ∀ m < n₁, Drow m < 2 ^ (127 * L))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ)
    (hDb : ∀ m < n₁, ∀ l < L, (signedSlot 127 l (Drow m)).natAbs ≤ d)
    (h₁ : 2 * n₁ * ρ * d < 2 ^ 127) :
    |F.eval β θ - (∑ l : Fin L, (massRounded (packedRowCombination 127 L n₁ α R Drow) l : ℝ) *
      φ l) / 2 ^ D| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) +
        L * Φ / 2 ^ (D + 1) := by
  set H := packedRowCombination 127 L n₁ α R Drow
  set α' : Fin n₁ → ℝ := fun m ↦ βp A' m
  set sv : Fin L → ℝ := fun l ↦ ∑ m : Fin n₁, c m l * α' m
  -- the first-stage slots
  have hh : ∀ l : Fin L, ((signedSlot 127 l H : ℤ) : ℝ) = 2 ^ (D + 62) * lam l * sv l := by
    intro l
    rw [signedSlot_firstStage hD hRb hDb h₁ l.isLt]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ((R m : ℝ) - α) * (signedSlot 127 l (Drow m) : ℝ)),
      mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hRm := hR m m.isLt
    push_cast at hRm
    rw [hRm, hc m l]
    have := hlam l
    simp only [α']
    field_simp
    ring
  -- the rounding
  have hr : ∀ l : Fin L, |(massRounded H l : ℝ) / 2 ^ D - lam l * sv l| ≤ 1 / 2 / 2 ^ D := by
    intro l
    have h := (massRoundSlot_spec (slot 127 l H) (slot_lt _ _ _)).2
    have e : ((slot 127 l H : ℤ) - slotBias 127 : ℝ) = 2 ^ (D + 62) * lam l * sv l := by
      rw [← hh l, signedSlot]; push_cast; ring
    rw [e] at h
    have e2 : (massRounded H l : ℝ) / 2 ^ D - lam l * sv l =
        (((massRoundSlot (slot 127 l H) : ℤ) - slotBias 67 : ℝ) -
          2 ^ (D + 62) * lam l * sv l / 2 ^ 62) / 2 ^ D := by
      simp only [massRounded]
      push_cast
      field_simp
      ring
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D)]
    exact div_le_div_of_nonneg_right h (by positivity)
  -- the split
  have hsplit : F.eval β θ - (∑ l : Fin L, (massRounded H l : ℝ) * φ l) / 2 ^ D =
      (∑ l : Fin L, (∑ m : Fin n₁, c m l * βp (trigModes β) m) * θp (trigModes θ) l -
        ∑ l : Fin L, sv l * (lam l * φ l)) +
      ∑ l : Fin L, (lam l * sv l - (massRounded H l : ℝ) / 2 ^ D) * φ l := by
    rw [F.eval_eq_approxEval, hF, sum_div]
    simp only [sub_mul, sum_sub_distrib]
    have : ∀ l : Fin L, (massRounded H l : ℝ) * φ l / 2 ^ D =
        (massRounded H l : ℝ) / 2 ^ D * φ l := fun l ↦ by ring
    simp only [this]
    have h2 : ∀ l : Fin L, sv l * (lam l * φ l) = lam l * sv l * φ l := fun l ↦ by ring
    simp only [h2]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_sepSum_sub_le univ univ c (fun m : Fin n₁ ↦ βp (trigModes β) m) α'
      (fun m : Fin n₁ ↦ w m) (θp (trigModes θ)) (fun l ↦ lam l * φ l)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62) (fun m _ ↦ hβ2 m)
      (fun m _ ↦ hβ1 m) (fun l _ ↦ hT l) (fun l _ ↦ het l)
  · calc |∑ l : Fin L, (lam l * sv l - (massRounded H l : ℝ) / 2 ^ D) * φ l| ≤
          ∑ l : Fin L, |(lam l * sv l - (massRounded H l : ℝ) / 2 ^ D) * φ l| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin L, 1 / 2 / 2 ^ D * Φ := by
          refine sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hr l) (hφ l) (abs_nonneg _) (by positivity)
      _ = L * Φ / 2 ^ (D + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
          ring

/-- The row scales of the velocity kinds are at most `361200`. -/
theorem angularScale_le {c l : ℕ} (hl : l < 150) : (angularScale (2 * c) l : ℝ) ≤ 361200 := by
  unfold angularScale
  cases (Nat.beq (2 * c) 2 || Nat.beq (2 * c) 3)
  · simp
  · simp only [Bool.cond_true]
    have : 4 * ((2 * l + 2) * (2 * l + 3)) ≤ 361200 := by
      have h1 : 2 * l + 2 ≤ 300 := by omega
      have h2 : 2 * l + 3 ≤ 301 := by omega
      calc 4 * ((2 * l + 2) * (2 * l + 3)) ≤ 4 * (300 * 301) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 361200 := by norm_num
    exact_mod_cast this

/-- Every angular normalization scale is at least one after casting to ℝ. -/
theorem one_le_angularScale (κ l : ℕ) : (1 : ℝ) ≤ angularScale κ l := by
  exact_mod_cast angularScale_pos κ l

set_option exponentiation.threshold 20000 in
/-- **The velocity factors of a decaying field from the rounded first stage.** The values `0, 1,
2` are the velocity tables, `3, 4, 5` their `β`-derivatives. -/
theorem abs_transportedValue_sub_massValue_le {F : DecayingCoefficients 300 150} {D d : ℕ}
    {rad pol sw : ℕ → ℕ} (hF : FieldRows F D 127 d rad pol sw)
    (hcb : ∀ n < 303, slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n)
    {T : ℕ → ℝ} (hT : ∀ κ < 7, ∀ (l : Fin 150) (θ : ℝ), |angularPart 150 κ (trigModes θ) l| ≤ T κ)
    {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    (h₁ : 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d < 2 ^ 127) (v : Fin 6) (θ : ℝ) :
    |transportedValues F ((a : ℝ) * Real.pi / (2 * N)) θ ⟨v, by omega⟩ -
      (∑ l : Fin 150, (massRounded (massStageOne N lit a (factorBeta v) (factorArray v) rad pol sw)
        l : ℝ) * massTheta (factorArray v) l θ) / 2 ^ D| ≤
      fieldCoeffSum F (factorArray v) (factorBeta v) *
        (1 / 2 ^ 62 * T (2 * factorArray v) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
        150 * (T (2 * factorArray v) + 1) / 2 ^ (D + 1) := by
  have key : ∀ {Mβ Mθ n₁ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ) (_ : n₁ ≤ 301) (βk : Bool) (c : ℕ)
      (_ : c < 3) (coef : Fin n₁ → Fin 150 → ℝ) (rows : ℕ → ℕ)
      (_ : ∀ m l, coef m l = (signedSlot 127 l (rows m) : ℝ) / (angularScale (2 * c) l * 2 ^ D))
      (_ : ∀ A Θ', Tb.approxEval A Θ' = ∑ l : Fin 150,
        (∑ m : Fin n₁, coef m l * betaPart βk A m) * angularPart 150 (2 * c) Θ' l)
      (_ : ∀ m < n₁, rows m < 2 ^ (127 * 150))
      (_ : ∀ m < n₁, ∀ l < 150, (signedSlot 127 l (rows m)).natAbs ≤ d)
      (S : ℕ) (_ : packedRowCombination 127 150 n₁ (betaOffset βk 300) (betaCoef βk N 300 lit a)
        rows = S) (W : ℝ) (_ : (∑ l : Fin 150, ∑ m : Fin n₁, |coef m l| * betaWeight βk m) = W),
      |Tb.eval ((a : ℝ) * Real.pi / (2 * N)) θ -
        (∑ l : Fin 150, (massRounded S l : ℝ) * massTheta c l θ) / 2 ^ D| ≤
        W * (1 / 2 ^ 62 * T (2 * c) + (1 + 1 / 2 ^ 62) * (361200 * 151 / 2 ^ 65)) +
          150 * (T (2 * c) + 1) / 2 ^ (D + 1) := by
    intro Mβ Mθ n₁ Tb hn₁ βk c hc coef rows hcoef hTb hrows hrowsb S hS W hW
    subst hS hW
    have hT0 : 0 ≤ T (2 * c) := (abs_nonneg _).trans (hT (2 * c) (by omega) 0 0)
    have hρ : n₁ * ((2 * 300 + 2) * 2 ^ 63) * d ≤ (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn₁)
    refine abs_factor_sub_massRounded_le Tb coef (betaPart βk) (angularPart 150 (2 * c)) hTb
      (wordModes N lit a) _ θ (betaWeight βk) ?_ ?_ (fun l ↦ hT (2 * c) (by omega) l θ)
      (D := D) (α := betaOffset βk 300) (ρ := (2 * 300 + 2) * 2 ^ 63) (d := d)
      (fun l ↦ (angularScale (2 * c) l : ℝ)) (betaCoef βk N 300 lit a) rows hcoef
      (fun l ↦ (lt_of_lt_of_le zero_lt_one (one_le_angularScale _ _)).ne') ?_
      (fun l ↦ massTheta c l θ) (fun l ↦ ?_) (fun l ↦ ?_) hrows ?_ hrowsb ?_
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
          (a := a) (by omega : m ≤ 300)
    · have h := abs_angularPart_div_sub_massTheta_le hcb hc l θ
      have hsc := one_le_angularScale (2 * c) l
      have hsc' := angularScale_le (c := c) l.isLt
      have e : angularPart 150 (2 * c) (trigModes θ) l - (angularScale (2 * c) l : ℝ) *
          massTheta c l θ = (angularScale (2 * c) l : ℝ) * (angularPart 150 (2 * c)
            (trigModes θ) l / angularScale (2 * c) l - massTheta c l θ) := by
        field_simp
      rw [e, abs_mul, abs_of_pos (by linarith)]
      calc (angularScale (2 * c) l : ℝ) * |angularPart 150 (2 * c) (trigModes θ) l /
            angularScale (2 * c) l - massTheta c l θ| ≤ 361200 * (151 / 2 ^ 65) :=
            mul_le_mul hsc' h (abs_nonneg _) (by norm_num)
        _ = 361200 * 151 / 2 ^ 65 := by ring
    · have h := abs_angularPart_div_sub_massTheta_le hcb hc l θ
      have hsc := one_le_angularScale (2 * c) l
      have hA := hT (2 * c) (by omega) l θ
      have h1 : |angularPart 150 (2 * c) (trigModes θ) l / angularScale (2 * c) l| ≤
          T (2 * c) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (angularScale (2 * c) l : ℝ))]
        exact (div_le_self (abs_nonneg _) hsc).trans hA
      have h2 := abs_sub_abs_le_abs_sub (angularPart 150 (2 * c) (trigModes θ) l /
        angularScale (2 * c) l) (massTheta c l θ)
      rw [abs_sub_comm] at h
      have h3 : |massTheta c l θ| ≤ T (2 * c) + 151 / 2 ^ 65 := by
        have := abs_sub_abs_le_abs_sub (massTheta c l θ)
          (angularPart 150 (2 * c) (trigModes θ) l / angularScale (2 * c) l)
        linarith
      linarith [show (151 : ℝ) / 2 ^ 65 ≤ 1 by norm_num]
    · intro m hm
      cases βk
      · simpa [betaCoef, betaOffset] using natAbs_betaSinCoef_sub_le (M := 300) N lit a m
      · simpa [betaCoef, betaOffset] using natAbs_betaDSinCoef_sub_le (N := N) (lit := lit)
          (a := a) (by omega : m ≤ 300)
    · calc 2 * n₁ * ((2 * 300 + 2) * 2 ^ 63) * d = 2 * (n₁ * ((2 * 300 + 2) * 2 ^ 63) * d) := by
            ring
        _ ≤ 2 * ((300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d) := Nat.mul_le_mul_left _ hρ
        _ = 2 * (300 + 1) * ((2 * 300 + 2) * 2 ^ 63) * d := by ring
        _ < 2 ^ 127 := h₁
  -- The six values are read off for arbitrary degrees: for the fields of degree 300, reading them
  -- by unfolding makes the kernel expand the trigonometric sums, which does not end when the
  -- bodies of Mathlib's definitions are visible.
  have tv : ∀ {m l : ℕ} (B : DecayingCoefficients m l) (x y : ℝ),
      transportedValues B x y ⟨0, by omega⟩ = B.radialTrig.eval x y ∧
      transportedValues B x y ⟨1, by omega⟩ = B.polarTrig.eval x y ∧
      transportedValues B x y ⟨2, by omega⟩ = B.swirlTrig.eval x y ∧
      transportedValues B x y ⟨3, by omega⟩ = B.radialTrig.dβ.eval x y ∧
      transportedValues B x y ⟨4, by omega⟩ = B.polarTrig.dβ.eval x y ∧
      transportedValues B x y ⟨5, by omega⟩ = B.swirlTrig.dβ.eval x y :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tv F ((a : ℝ) * Real.pi / (2 * N)) θ
  fin_cases v
  · rw [t0]
    exact key (F.radialTrig) (by omega) false 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_radialTrig]; rfl) hF.rad_lt hF.rad_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 0) 0 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t1]
    exact key (F.polarTrig) (by omega) false 1 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_polarTrig]; rfl) hF.pol_lt hF.pol_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 1) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 1) 1 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t2]
    exact key (F.swirlTrig) (by omega) false 2 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_swirlTrig]; rfl) hF.sw_lt hF.sw_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 2) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 2) 1 = false from rfl, Bool.cond_false]
        rfl)
  · rw [t3]
    exact key (F.radialTrig.dβ) (by omega) true 0 (by norm_num) F.radial rad hF.rad_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_radialTrig]; rfl) hF.rad_lt hF.rad_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 3) 0 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t4]
    exact key (F.polarTrig.dβ) (by omega) true 1 (by norm_num) F.overwrittenPolar pol hF.pol_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_polarTrig]; rfl) hF.pol_lt hF.pol_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 4) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 4) 1 = true from rfl, Bool.cond_true]
        rfl)
  · rw [t5]
    exact key (F.swirlTrig.dβ) (by omega) true 2 (by norm_num) F.swirl sw hF.sw_eq
      (fun A Θ' ↦ by rw [DecayingCoefficients.approxEval_dβ_swirlTrig]; rfl) hF.sw_lt hF.sw_le
      _ (by rw [massStageOne]; rfl) _ (by
        rw [fieldCoeffSum, show Nat.beq (factorArray 5) 0 = false from rfl, Bool.cond_false,
          show Nat.beq (factorArray 5) 1 = false from rfl, Bool.cond_false]
        rfl)

end NavierStokes.Nonuniqueness.FiniteRank
