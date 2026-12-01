/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowProgram
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables

/-!
# The interaction energy from the row checks of the program

The node variables are the words of `sin β`, `cos β`, the exact `cos θ` and the cosine series of
the parts (`rowNodeVars`). The bridge bounds their errors by the factor errors, the guards
bound their values (`laurentX`), and the row checks bound the `θ` sums of every `β` row. With
the trapezoid sum of the row bounds this is `sum_integral_interaction_le_of_vars`
(`sum_integral_interaction_le_of_rowChecks`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis
open NavierStokes.SpectralProfile

/-- The word of `sin β` at the node `a`, offset removed. -/
def sinW (N lit a : ℕ) : ℤ := (sinWord N lit a : ℤ) - 2 ^ 63

/-- The word of `cos β` at the node `a`, offset removed. -/
def cosW (N lit a : ℕ) : ℤ := (cosWord N lit a : ℤ) - 2 ^ 63

/-- A value within `e` of a number of absolute value at most one has absolute value at most
`1 + e`. -/
private theorem abs_le_one_add_of_abs_sub_le {x y e : ℝ} (hx : |x| ≤ 1) (h : |x - y| ≤ e) :
    |y| ≤ 1 + e := by
  calc |y| = |x - (x - y)| := by rw [sub_sub_cancel]
    _ ≤ |x| + |x - y| := abs_sub _ _
    _ ≤ 1 + e := add_le_add hx h

/-- The decoded sine word at a node has absolute value at most `1 + 2 ^ (-62)`. -/
theorem abs_sinW_le {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a : ℕ) :
    |(sinW N lit a : ℝ) / 2 ^ 62| ≤ 1 + 1 / 2 ^ 62 := by
  unfold sinW
  exact abs_le_one_add_of_abs_sub_le (Real.abs_sin_le_one _) (abs_sin_sub_sinWord hN h a)

/-- The decoded cosine word at a node has absolute value at most `1 + 2 ^ (-62)`. -/
theorem abs_cosW_le {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a : ℕ) :
    |(cosW N lit a : ℝ) / 2 ^ 62| ≤ 1 + 1 / 2 ^ 62 := by
  unfold cosW
  exact abs_le_one_add_of_abs_sub_le (Real.abs_cos_le_one _) (abs_cos_sub_cosWord hN h a)

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

variable (K) in
/-- The bounds of the seventeen node variables: the words, `cos θ`, and the cosine series of the
parts within their guards. -/
def laurentX (g : ℕ → ℕ) (p v : ℕ) : ℝ :=
  if v < 2 then 1 + 1 / 2 ^ 62 else if v < 3 then 1 else
  if v < 7 then ((2 * K.T + 1) * guardBound g (transportIndex (v - 3)) : ℕ) / 2 ^ p else
  if v < 17 then ((2 * K.T + 1) * guardBound g (v - 7) : ℕ) / 2 ^ p else 0

variable (K) in
/-- The sum of the moment errors of the terms. -/
def termErrSum (g : ℕ → ℕ) (R : ℕ) : ℝ :=
  (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * K.termErr (guardBound g) R τ).sum

/-- A guarded partial Laurent row is bounded at every angle by its coefficient cap
times the `2T+1` supported coefficients, divided by the fixed-point scale. -/
theorem abs_partSeries_le {a : ℕ} {B par : ℕ → ℕ} (hrow : RowParts K a B par) (p : ℕ) {v : ℕ}
    (hv : v < 10) {j : ℕ} (hj : j < K.F) (θ : ℝ) :
    |K.partSeries p a j v θ| ≤ ((2 * K.T + 1) * B v : ℕ) / 2 ^ p := by
  have hq : K.q = 2 * K.T + 1 := rfl
  unfold partSeries
  refine (abs_laurentCos_le _ _ _).trans ?_
  calc _ ≤ ∑ _i ∈ range (2 * K.T + 1), ((B v : ℕ) : ℝ) / 2 ^ p := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [mem_range] at hi
        unfold cosPartReal
        rw [ite_eq_left (by omega), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)]
        gcongr
        rw [← Int.cast_abs]
        exact_mod_cast hrow.bound v hv j hj i (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The guarded Gram-term error with stored sine and cosine values of magnitude at
most two is bounded by `64 * termErrSum`, including the outer cosine-square factor. -/
theorem rowErr_le {g : ℕ → ℕ} (hok : gramTerms.all (K.termOk (guardBound g) partParity) = true)
    {sb cb : ℤ} (hsb : |(sb : ℝ) / 2 ^ 62| ≤ 2) (hcb : |(cb : ℝ) / 2 ^ 62| ≤ 2) (R : ℕ) :
    ((cb : ℝ) / 2 ^ 62) ^ 2 * (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| *
      |(sb : ℝ) / 2 ^ 62| ^ τ.e0 * |(cb : ℝ) / 2 ^ 62| ^ τ.e1 *
        K.termErr (guardBound g) R τ).sum ≤ 64 * K.termErrSum g R := by
  have hsq : ((cb : ℝ) / 2 ^ 62) ^ 2 ≤ 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((cb : ℝ) / 2 ^ 62)]
  have hE : ∀ τ ∈ gramTerms, 0 ≤ K.termErr (guardBound g) R τ := fun τ _ ↦ by
    unfold termErr; positivity
  have hterm : (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 *
      |(cb : ℝ) / 2 ^ 62| ^ τ.e1 * K.termErr (guardBound g) R τ).sum ≤
      (gramTerms.map fun τ ↦ 16 * (|(τ.coef : ℝ)| * K.termErr (guardBound g) R τ)).sum := by
    refine List.sum_le_sum fun τ hτ ↦ ?_
    have h := List.all_eq_true.mp hok τ hτ
    simp only [termOk, decide_eq_true_eq] at h
    have he : τ.e0 + τ.e1 ≤ 4 := h.2.2.2.2.1
    have hp : |(sb : ℝ) / 2 ^ 62| ^ τ.e0 * |(cb : ℝ) / 2 ^ 62| ^ τ.e1 ≤ 16 := by
      calc _ ≤ (2 : ℝ) ^ τ.e0 * 2 ^ τ.e1 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsb _)
              (pow_le_pow_left₀ (abs_nonneg _) hcb _) (by positivity) (by positivity)
        _ = 2 ^ (τ.e0 + τ.e1) := (pow_add _ _ _).symm
        _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) he
        _ = 16 := by norm_num
    have h0 := hE τ hτ
    calc |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 * |(cb : ℝ) / 2 ^ 62| ^ τ.e1 *
          K.termErr (guardBound g) R τ =
        (|(sb : ℝ) / 2 ^ 62| ^ τ.e0 * |(cb : ℝ) / 2 ^ 62| ^ τ.e1) *
          (|(τ.coef : ℝ)| * K.termErr (guardBound g) R τ) := by ring
      _ ≤ 16 * (|(τ.coef : ℝ)| * K.termErr (guardBound g) R τ) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (abs_nonneg _) h0)
  have hS : 0 ≤ K.termErrSum g R := by
    unfold termErrSum
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (abs_nonneg _) (hE τ hτ)
  have h16 : (gramTerms.map fun τ ↦ 16 * (|(τ.coef : ℝ)| * K.termErr (guardBound g) R τ)).sum =
      16 * K.termErrSum g R := by
    unfold termErrSum
    rw [List.sum_map_mul_left]
  have hnn : 0 ≤ (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 *
      |(cb : ℝ) / 2 ^ 62| ^ τ.e1 * K.termErr (guardBound g) R τ).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (by positivity) (hE τ hτ)
  calc _ ≤ 4 * (16 * K.termErrSum g R) :=
        mul_le_mul hsq (hterm.trans h16.le) hnn (by norm_num)
    _ = 64 * K.termErrSum g R := by ring

private theorem abs_sin_mul_le {θ x X : ℝ} (h : |x| ≤ X) : |Real.sin θ * x| ≤ X := by
  rw [abs_mul]
  calc |Real.sin θ| * |x| ≤ 1 * |x| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _)
    _ ≤ X := by rw [one_mul]; exact h

/-- The node variables are bounded by `laurentX`. -/
theorem abs_rowNodeVars_le {a : ℕ} {g : ℕ → ℕ} {par : ℕ → ℕ}
    (hrow : RowParts K a (guardBound g) par) (p : ℕ) {t0 t1 : ℝ} (h0 : |t0| ≤ 1 + 1 / 2 ^ 62)
    (h1 : |t1| ≤ 1 + 1 / 2 ^ 62) (θ : ℝ) {i j : ℕ} (hi : i < K.F) (hj : j < K.F) (v : ℕ) :
    |rowNodeVars t0 t1 θ (fun j v ↦ K.partSeries p a j v θ) i j v| ≤ K.laurentX g p v := by
  have hL : ∀ k < 10, ∀ j' < K.F, |K.partSeries p a j' k θ| ≤
      ((2 * K.T + 1) * guardBound g k : ℕ) / 2 ^ p :=
    fun k hk j' hj' ↦ abs_partSeries_le hrow p hk hj' θ
  have h29 : guardBound g 2 = guardBound g 9 := by unfold guardBound; simp
  unfold rowNodeVars interactionVars laurentX
  by_cases hv : v < 17
  · interval_cases v
    · simpa using h0
    · simpa using h1
    · simpa using Real.abs_cos_le_one θ
    · simpa [transportIndex] using hL 0 (by norm_num) i hi
    · simpa [transportIndex] using abs_sin_mul_le (θ := θ) (hL 1 (by norm_num) i hi)
    · simpa [transportIndex, h29] using abs_sin_mul_le (θ := θ) (hL 9 (by norm_num) i hi)
    · simpa [transportIndex] using hL 9 (by norm_num) i hi
    · simpa [partVec] using hL 0 (by norm_num) j hj
    · simpa [partVec] using abs_sin_mul_le (θ := θ) (hL 1 (by norm_num) j hj)
    · simpa [partVec, h29] using abs_sin_mul_le (θ := θ) (hL 9 (by norm_num) j hj)
    · simpa [partVec] using hL 3 (by norm_num) j hj
    · simpa [partVec] using abs_sin_mul_le (θ := θ) (hL 4 (by norm_num) j hj)
    · simpa [partVec] using abs_sin_mul_le (θ := θ) (hL 5 (by norm_num) j hj)
    · simpa [partVec] using abs_sin_mul_le (θ := θ) (hL 6 (by norm_num) j hj)
    · simpa [partVec] using hL 7 (by norm_num) j hj
    · simpa [partVec] using hL 8 (by norm_num) j hj
    · simpa [partVec] using hL 9 (by norm_num) j hj
  · simp [hv, show ¬ v < 2 by omega, show ¬ v < 3 by omega, show ¬ v < 7 by omega]

/-- The node variables are within `interactionE` of the exact ones. -/
theorem abs_interactionVars_sub_rowNodeVars_le {Fi Fj : DecayingCoefficients K.M K.L}
    {β θ t0 t1 : ℝ} (h0 : |Real.sin β - t0| ≤ 1 / 2 ^ 62) (h1 : |Real.cos β - t1| ≤ 1 / 2 ^ 62)
    {L : ℕ → ℕ → ℝ} {i j : ℕ} {ef : ℕ → ℝ}
    (hi : ∀ k : Fin 10, |transportedValues Fi β θ k - partVec (Real.sin θ) (L i) k| ≤ ef k)
    (hj : ∀ k : Fin 10, |transportedValues Fj β θ k - partVec (Real.sin θ) (L j) k| ≤ ef k)
    (v : ℕ) :
    |interactionVars ![Real.sin β, Real.cos β, Real.cos θ] (transportValues Fi β θ)
        (transportedValues Fj β θ) v - rowNodeVars t0 t1 θ L i j v| ≤ interactionE ef v := by
  unfold rowNodeVars interactionVars interactionE
  by_cases hv : v < 17
  · interval_cases v
    · simpa using h0
    · simpa using h1
    · simp
    · simpa [transportValues, transportedValues, partVec, transportIndex] using hi 0
    · simpa [transportValues, transportedValues, partVec, transportIndex] using hi 1
    · simpa [transportValues, transportedValues, partVec, transportIndex] using hi 2
    · simpa [transportValues, transportedValues, partVec, transportIndex] using hi 9
    · simpa [transportedValues, partVec] using hj 0
    · simpa [transportedValues, partVec] using hj 1
    · simpa [transportedValues, partVec] using hj 2
    · simpa [transportedValues, partVec] using hj 3
    · simpa [transportedValues, partVec] using hj 4
    · simpa [transportedValues, partVec] using hj 5
    · simpa [transportedValues, partVec] using hj 6
    · simpa [transportedValues, partVec] using hj 7
    · simpa [transportedValues, partVec] using hj 8
    · simpa [transportedValues, partVec] using hj 9
  · simp [hv, show ¬ v < 3 by omega, show ¬ v < 7 by omega]

/-- The transported values of a field against the cosine series of its parts at a checked row. -/
theorem abs_transportedValues_sub_partVec_le (hK : K.Valid Dmax Lmax) (hTL : K.T = 2 * K.L)
    (hN0 : 0 < K.N) (hlit : WordsSound K.N K.lit) {F : DecayingCoefficients K.M K.L} {j D : ℕ}
    (hF : K.FieldData F j D) (hj : j < K.F) {qΛ p : ℕ} (hlam : K.LamRows qΛ)
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) {a gS : ℕ} (hgS : gS < K.w₁)
    (hstage : ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a A βk) = true)
    {Tang : ℕ → ℝ} (hTa : ∀ κ < 7, ∀ (l : Fin K.L) (θ : ℝ),
      |angularPart K.L κ (trigModes θ) l| ≤ Tang κ) (k : Fin 10) (θ : ℝ) :
    |transportedValues F ((a : ℝ) * Real.pi / (2 * K.N)) θ k -
      partVec (Real.sin θ) (fun v ↦ K.partSeries p a j v θ) k| ≤
      partError K F Tang D qΛ p Lmax (slotBias gS) k := by
  have hSm : ∀ g < 6, ∀ l < K.L,
      |(K.stageOneVal a (groupArray g) (groupBeta g) (K.L * j + l) : ℝ)| ≤ (slotBias gS : ℕ) := by
    intro g _ l hl
    have hk : K.L * j + l < K.F * K.L := by
      calc K.L * j + l < K.L * j + K.L := by omega
        _ = K.L * (j + 1) := by ring
        _ ≤ K.L * K.F := Nat.mul_le_mul_left _ hj
        _ = K.F * K.L := by ring
    have h := natAbs_signedSlot_le_of_signedGuardCheck hgS
      (hstage (groupArray g) (groupArray_lt g) (groupBeta g)) hk
    rw [signedSlot_stageOne hK a (groupArray_lt g) (groupBeta g) hk] at h
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h
  have hb := abs_transportedValue_sub_cosPart_le hK hTL hN0 hlit hF hlam hp a hSm hTa k θ
  have hq : K.q = 2 * K.T + 1 := rfl
  have hc : ∀ v, K.partSeries p a j v θ =
      laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ := by
    intro v
    unfold partSeries
    refine laurentCos_congr (fun i hi ↦ ?_) θ
    unfold cosPartReal
    rw [ite_eq_left (by omega)]
  have h29 : (fun i ↦ (K.cosPartVal a 2 j i : ℝ) / 2 ^ p) =
      fun i ↦ (K.cosPartVal a 9 j i : ℝ) / 2 ^ p := rfl
  refine le_trans (le_of_eq ?_) hb
  congr 2
  fin_cases k <;> simp [partVec, sinFactor, hc, h29]

set_option exponentiation.threshold 1024 in
/-- **The interaction energy from the row checks of the program.** -/
theorem sum_integral_interaction_le_of_rowChecks (hK : K.Valid Dmax Lmax) (hG' : K.ValidG)
    {Nmax : ℕ} (hP : K.ValidP Nmax) {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hTP : K.Tp ≤ P) (hLP : 4 * K.L + 1 ≤ P)
    (hT1 : 1 ≤ K.T) (hTL : K.T = 2 * K.L) (hc : K.c ≤ slotBias K.W)
    (hN : 4 * K.M + 7 < 2 * K.N) (hlit : WordsSound K.N K.lit) {qΛ : ℕ}
    (hlam : K.LamRows qΛ) {g : ℕ → ℕ} (hgW : ∀ v < 10, g v < K.W)
    (hok : gramTerms.all (K.termOk (guardBound g) partParity) = true) {gS : ℕ}
    (hgS : gS < K.w₁) (F : Fin K.F → DecayingCoefficients K.M K.L) {s : ℝ} (hs : 0 < s)
    (hF : ∀ j, (F j).scale = s) {D p : ℕ} (hdata : ∀ j : Fin K.F, K.FieldData (F j) j D)
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) {Tang : ℕ → ℝ}
    (hTa : ∀ κ < 7, ∀ (l : Fin K.L) (θ : ℝ), |angularPart K.L κ (trigModes θ) l| ≤ Tang κ)
    {ef : ℕ → ℝ} (hef : ∀ (j : Fin K.F) (v : Fin 10),
      partError K (F j) Tang D qΛ p Lmax (slotBias gS) v ≤ ef v) {bound : ℕ → ℕ}
    (hrows : ∀ a ≤ K.N,
      K.rowCheck g gS (sinW K.N K.lit a) (cosW K.N K.lit a) a (bound a) = true)
    {BT : ℕ} (hBT : natSum (K.N + 1) (fun a ↦ trapezoidDouble K.N a * bound a) ≤ BT) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ k, 1 / s * pairPolyErr (interactionPoly k) (K.laurentX g p)
      (interactionE ef) ≤ δ) :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 ≤
      s ^ 3 * (4 * Real.pi * (√((3141593 * (BT : ℝ) / (4000000 * K.N) /
        2 ^ (376 + (r₀ + 4 * p)) + Real.pi / 2 * (64 * K.termErrSum g (r₀ + 4 * p))) / s ^ 2) +
        δ * √(3 * K.F ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hN0 : 0 < K.N := by omega
  have hTe : K.T % 2 = 0 := by omega
  have hP0 : 0 < P := by omega
  set θn : ℕ → ℝ := fun b ↦ (b : ℝ) * Real.pi / (2 * P) with hθn
  set y' : Fin K.F → Fin K.F → Fin (K.N + 1) → Fin (P + 1) → ℕ → ℝ := fun i j a b ↦
    rowNodeVars ((sinW K.N K.lit a : ℝ) / 2 ^ 62) ((cosW K.N K.lit a : ℝ) / 2 ^ 62) (θn b)
      (fun j v ↦ K.partSeries p a j v (θn b)) i j with hy'
  have hchk : ∀ a : Fin (K.N + 1), K.rowCheck g gS (sinW K.N K.lit a) (cosW K.N K.lit a) a
      (bound a) = true := fun a ↦ hrows a (Nat.lt_succ_iff.mp a.isLt)
  have hrowP : ∀ a : Fin (K.N + 1), RowParts K a (guardBound g) partParity := fun a ↦
    rowParts_of_guards hK hlam hTe hgW (rowCheck_spec (hchk a)).2.1
  set Q := (3141593 * (BT : ℝ) / (4000000 * K.N) / 2 ^ (376 + (r₀ + 4 * p)) +
    Real.pi / 2 * (64 * K.termErrSum g (r₀ + 4 * p))) / s ^ 2 with hQdef
  refine sum_integral_interaction_le_of_vars F hs hF hN hLP y' (K.laurentX g p)
    (interactionE ef) (fun i j a b v ↦ ?_) (fun i j a b v ↦ ?_) hδ0 hδ ?_
  · exact abs_rowNodeVars_le (hrowP a) p (abs_sinW_le hN0 hlit a) (abs_cosW_le hN0 hlit a)
      (θn b) i.isLt j.isLt v
  · refine abs_interactionVars_sub_rowNodeVars_le ?_ ?_ (fun k ↦ ?_) (fun k ↦ ?_) v
    · exact abs_sin_sub_sinWord hN0 hlit a
    · exact abs_cos_sub_cosWord hN0 hlit a
    · exact (abs_transportedValues_sub_partVec_le hK hTL hN0 hlit (hdata i) i.isLt hlam hp hgS
        (rowCheck_spec (hchk a)).1 hTa k (θn b)).trans (hef i k)
    · exact (abs_transportedValues_sub_partVec_le hK hTL hN0 hlit (hdata j) j.isLt hlam hp hgS
        (rowCheck_spec (hchk a)).1 hTa k (θn b)).trans (hef j k)
  · -- the rows
    have hfin : ∀ G : ℕ → ℕ → ℝ, ∑ i : Fin K.F, ∑ j : Fin K.F, G i j =
        ∑ i ∈ range K.F, ∑ j ∈ range K.F, G i j := by
      intro G
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin K.F, G i j)]
      exact sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ G i j) _
    set E := 64 * K.termErrSum g (r₀ + 4 * p) with hE
    set X := 376 + (r₀ + 4 * p) with hX
    have hrow : ∀ a : Fin (K.N + 1), ∑ b : Fin (P + 1), quarterSinWeight P b *
        ∑ i : Fin K.F, ∑ j : Fin K.F, ∑ k, (pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2 ≤
        (bound a : ℝ) / 2 ^ X + E := by
      intro a
      have h := rowSum_le_of_rowCheck hK hG' hP hmom hW hc0 hP0 hTP hT1 hTe hc hlam hgW hok
        (hchk a) p
      have he := rowErr_le hok ((abs_sinW_le hN0 hlit a).trans (by norm_num))
        ((abs_cosW_le hN0 hlit a).trans (by norm_num)) (r₀ + 4 * p)
      refine le_trans (le_of_eq ?_) (h.trans (add_le_add le_rfl he))
      refine sum_congr rfl fun b _ ↦ ?_
      congr 1
      exact hfin (fun i j ↦ ∑ k, (pairPolyValue (interactionPoly k) (rowNodeVars
        ((sinW K.N K.lit a : ℝ) / 2 ^ 62) ((cosW K.N K.lit a : ℝ) / 2 ^ 62) (θn b)
        (fun j v ↦ K.partSeries p a j v (θn b)) i j)) ^ 2)
    have hre : ∀ f : Fin K.F → Fin K.F → Fin (K.N + 1) → Fin (P + 1) → ℝ,
        ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
      intro f
      calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b :=
            sum_congr rfl fun i _ ↦ sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := sum_comm
        _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
            sum_congr rfl fun a _ ↦ sum_congr rfl fun i _ ↦ sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := sum_congr rfl fun a _ ↦ sum_comm
    have hsq : ∀ i j a b, ∑ k, (1 / s * pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2 =
        (1 / s) ^ 2 * ∑ k, (pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2 := by
      intro i j a b
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    have hwT : ∀ a : Fin (K.N + 1), 0 ≤ quarterTrapezoidWeight K.N a :=
      fun a ↦ (quarterTrapezoidWeight_pos hN0 a).le
    have hs2 : (0 : ℝ) ≤ (1 / s) ^ 2 := by positivity
    rw [hre]
    calc ∑ a : Fin (K.N + 1), ∑ b : Fin (P + 1), ∑ i : Fin K.F, ∑ j : Fin K.F,
          quarterTrapezoidWeight K.N a * quarterSinWeight P b *
            ∑ k, (1 / s * pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2 =
        ∑ a : Fin (K.N + 1), quarterTrapezoidWeight K.N a * ((1 / s) ^ 2 *
          ∑ b : Fin (P + 1), quarterSinWeight P b * ∑ i : Fin K.F, ∑ j : Fin K.F,
            ∑ k, (pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2) := by
          refine sum_congr rfl fun a _ ↦ ?_
          simp only [hsq, Finset.mul_sum]
          exact sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
            sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ a : Fin (K.N + 1), quarterTrapezoidWeight K.N a * ((1 / s) ^ 2 *
          ((bound a : ℝ) / 2 ^ X + E)) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hrow a) hs2) (hwT a)
      _ = (1 / s) ^ 2 * ((∑ a : Fin (K.N + 1), quarterTrapezoidWeight K.N a * (bound a : ℝ)) /
          2 ^ X + E * ∑ a : Fin (K.N + 1), quarterTrapezoidWeight K.N a) := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib]
          congr 1 <;> exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ (1 / s) ^ 2 * (3141593 * (BT : ℝ) / (4000000 * K.N) / 2 ^ X + E * (Real.pi / 2)) := by
          rw [sum_quarterTrapezoidWeight hN0]
          have h1 := sum_quarterTrapezoidWeight_mul_le hN0 hBT
          have h2 := div_le_div_of_nonneg_right h1 (pow_pos (two_pos : (0 : ℝ) < 2) X).le
          exact mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) hs2
      _ = Q := by
          rw [hQdef]
          field_simp

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
