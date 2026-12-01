/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.GramPairing
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.NodeIdentity

/-!
# The interaction sum of one `β` row

At the node `β_a` the transported values are approximated by `sin θ` (values `1, 2, 4, 5, 6`) or
`1` times the cosine series of the parts (`partSeries`), the swirl `2` by the part `9`. The
weighted `θ` sum of the squared interaction components over all pairs of fields is `cos² β` times
the 78 terms `c sin^e₀ β cos^e₁ β ∑ₙ wₙ cos^e₂ θₙ G_{S₀S₁}(θₙ) G_{T₀T₁}(θₙ)`
(`sum_rowNodes_eq`), and the program's row value `rowValue`, the sum of the terms with the
program's pairings, is within the moment errors of it (`abs_rowValue_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

/-! ### Sums over the terms -/

/-- Interchange a finite sum with the sum of values mapped over a list. -/
theorem sum_list_map_sum {α ι : Type*} (l : List α) (s : Finset ι) (f : α → ι → ℝ) :
    ∑ i ∈ s, (l.map fun τ ↦ f τ i).sum = (l.map fun τ ↦ ∑ i ∈ s, f τ i).sum := by
  induction l with
  | nil => simp
  | cons τ l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- Pointwise error bounds on list entries add to an absolute error bound on their sums. -/
theorem abs_list_sum_sub_le {α : Type*} (l : List α) (f g E : α → ℝ)
    (h : ∀ τ ∈ l, |f τ - g τ| ≤ E τ) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map E).sum := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h τ List.mem_cons_self
    have h2 := ih fun σ hσ ↦ h σ (List.mem_cons_of_mem _ hσ)
    calc |f τ + (l.map f).sum - (g τ + (l.map g).sum)| =
          |(f τ - g τ) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ |f τ - g τ| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2

/-- Summed over two families, the node value in parts has the Gram sums of the parts. -/
theorem sum_sum_gramTermSum {ι : Type*} (s : Finset ι) (t0 t1 t2 : ℝ) (a b : ι → ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, gramTermSum t0 t1 t2 (a i) (b j) =
      (gramTerms.map fun τ ↦ τ.coef * t0 ^ τ.e0 * t1 ^ τ.e1 * t2 ^ τ.e2 *
        ((∑ i ∈ s, a i τ.S0 * a i τ.S1) * ∑ j ∈ s, b j τ.T0 * b j τ.T1)).sum := by
  unfold gramTermSum
  simp only [sum_list_map_sum]
  congr 1
  refine List.map_congr_left fun τ _ ↦ ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold GramTerm.value
  ring

/-- The node values of the interaction from cosine values `L j v` of the parts. -/
def rowNodeVars (t0 t1 θ : ℝ) (L : ℕ → ℕ → ℝ) (i j : ℕ) : ℕ → ℝ :=
  interactionVars ![t0, t1, Real.cos θ]
    ![L i 0, Real.sin θ * L i 1, Real.sin θ * L i 9, L i 9] (partVec (Real.sin θ) (L j))

/-- The squared interaction components summed over the pairs of fields at one node. -/
theorem sum_sum_sq_rowNodeVars {ι : Type*} (s : Finset ι) (t0 t1 θ : ℝ)
    (L : ι → ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k, (pairPolyValue (interactionPoly k)
        (interactionVars ![t0, t1, Real.cos θ]
          ![L i 0, Real.sin θ * L i 1, Real.sin θ * L i 9, L i 9]
          (partVec (Real.sin θ) (L j)))) ^ 2 =
      t1 ^ 2 * (gramTerms.map fun τ ↦ τ.coef * t0 ^ τ.e0 * t1 ^ τ.e1 * Real.cos θ ^ τ.e2 *
        ((∑ i ∈ s, L i τ.S0 * L i τ.S1) * ∑ j ∈ s, L j τ.T0 * L j τ.T1)).sum := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  simp only [pairPolyValue_interactionPoly]
  have h := fun i j ↦ sum_sq_interactionCoeff_eq t0 t1 (Real.cos θ) (Real.sin θ) hs (L i) (L j)
  simp only [h]
  rw [← sum_sum_gramTermSum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

variable (K) in
/-- The cosine series of the part `v` of the field `j` at the node `a`. -/
def partSeries (p a j v : ℕ) (θ : ℝ) : ℝ := laurentCos K.T (K.cosPartReal p a v j) θ

variable (K) in
/-- The node sum of `cos^e θ` times two Gram series. -/
def termPairing (p a v₁ v₂ v₃ v₄ e P : ℕ) : ℝ :=
  ∑ n : Fin (P + 1), quarterSinWeight P n * (Real.cos (n * Real.pi / (2 * P)) ^ e *
    (K.gramReal p a v₁ v₂ (n * Real.pi / (2 * P)) * K.gramReal p a v₃ v₄ (n * Real.pi / (2 * P))))

/-- **The `θ` sum of one `β` row** in Gram pairings. -/
theorem sum_rowNodes_eq (p a P : ℕ) (t0 t1 : ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ i ∈ range K.F, ∑ j ∈ range K.F, ∑ k,
      (pairPolyValue (interactionPoly k) (rowNodeVars t0 t1 (n * Real.pi / (2 * P))
        (fun j v ↦ K.partSeries p a j v (n * Real.pi / (2 * P))) i j)) ^ 2 =
      t1 ^ 2 * (gramTerms.map fun τ ↦ τ.coef * t0 ^ τ.e0 * t1 ^ τ.e1 *
        K.termPairing p a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 P).sum := by
  have hn : ∀ n : Fin (P + 1), ∑ i ∈ range K.F, ∑ j ∈ range K.F, ∑ k,
      (pairPolyValue (interactionPoly k) (rowNodeVars t0 t1 (n * Real.pi / (2 * P))
        (fun j v ↦ K.partSeries p a j v (n * Real.pi / (2 * P))) i j)) ^ 2 =
      t1 ^ 2 * (gramTerms.map fun τ ↦ τ.coef * t0 ^ τ.e0 * t1 ^ τ.e1 *
        Real.cos (n * Real.pi / (2 * P)) ^ τ.e2 *
        (K.gramReal p a τ.S0 τ.S1 (n * Real.pi / (2 * P)) *
          K.gramReal p a τ.T0 τ.T1 (n * Real.pi / (2 * P)))).sum :=
    fun n ↦ sum_sum_sq_rowNodeVars (range K.F) t0 t1 _
      (fun j v ↦ K.partSeries p a j v (n * Real.pi / (2 * P)))
  rw [sum_congr rfl fun n _ ↦ by rw [hn n]]
  simp only [mul_left_comm (quarterSinWeight P _) (t1 ^ 2), ← mul_sum]
  congr 1
  simp only [← List.sum_map_mul_left, sum_list_map_sum]
  congr 1
  refine List.map_congr_left fun τ _ ↦ ?_
  unfold termPairing
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### The row value of the program -/

variable (K) in
/-- One term of the row value: `c sb^e₀ cb^e₁ 2^{62(4 - e₀ - e₁) + 4 - e₂}` times the pairing. -/
def termValue (sb cb : ℤ) (a : ℕ) (coef : ℤ) (e0 e1 e2 S0 S1 T0 T1 : ℕ) : ℤ :=
  coef * sb ^ e0 * cb ^ e1 * ((2 ^ (62 * (4 - e0 - e1) + (4 - e2)) : ℕ) : ℤ) *
    K.pairing a S0 S1 T0 T1 e2

variable (K) in
/-- The row value: the sum of the terms with the program's pairings. -/
def rowValue (sb cb : ℤ) (a : ℕ) : ℤ :=
  (gramTerms.map fun τ ↦ K.termValue sb cb a τ.coef τ.e0 τ.e1 τ.e2 τ.S0 τ.S1 τ.T0 τ.T1).sum

/-- The cosine parts of the node `a`: bounded by `B v`, symmetric, of the parities `par v`. -/
structure RowParts (K : LaurentKernel) (a : ℕ) (B par : ℕ → ℕ) : Prop where
  /-- All q = 2*T + 1 stored coefficients of each of the ten parts and each field j < F have
  magnitude at most B v. -/
  bound : ∀ v < 10, ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v j i| ≤ B v
  /-- For each part and field, the coefficients mirror around index T: entries i and 2*T-i agree
  for i < q. -/
  symm : ∀ v < 10, ∀ j < K.F, ∀ i < K.q,
    K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i
  /-- A nonzero stored coefficient of part v < 10 has index remainder par v modulo 2, for each
  field j < F. -/
  parity : ∀ v < 10, ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v j i ≠ 0 → i % 2 = par v

variable (K) in
/-- The conditions of one term: parts below `10`, exponents at most `4`, the Gram rows within the
offsets, the windows and the parities of the pairing. -/
def termOk (B par : ℕ → ℕ) (τ : GramTerm) : Bool :=
  decide (τ.S0 < 10 ∧ τ.S1 < 10 ∧ τ.T0 < 10 ∧ τ.T1 < 10 ∧ τ.e0 + τ.e1 ≤ 4 ∧ τ.e2 ≤ 4 ∧
    B τ.S0 ≤ K.c ∧ B τ.S1 ≤ K.c ∧ B τ.T0 ≤ K.c ∧ B τ.T1 ≤ K.c ∧ 2 * K.T + τ.e2 ≤ K.Tp ∧
    K.F * K.q * B τ.S0 * B τ.S1 ≤ K.cG ∧ 2 ^ τ.e2 * (K.F * K.q * B τ.T0 * B τ.T1) ≤ K.cG ∧
    ((par τ.S0 + par τ.S1) % 2 + (K.Tp - 2 * K.T)) % 2 =
      ((par τ.T0 + par τ.T1) % 2 + (K.Tp - 2 * K.T - τ.e2)) % 2)

variable (K) in
/-- The moment error of one term. -/
def termErr (B : ℕ → ℕ) (R : ℕ) (τ : GramTerm) : ℝ :=
  ((K.qp * (K.F * K.q * B τ.S0 * B τ.S1) : ℕ) : ℝ) *
    ((K.qp * (K.F * K.q * B τ.T0 * B τ.T1) : ℕ) : ℝ) / 2 ^ R

private theorem cast_list_sum_div (l : List GramTerm) (f : GramTerm → ℤ) (c : ℝ) :
    (((l.map f).sum : ℤ) : ℝ) / c = (l.map fun τ ↦ ((f τ : ℤ) : ℝ) / c).sum := by
  induction l with
  | nil => simp
  | cons τ l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]

/-- After division by `2^(252 + R)`, an integer interaction term equals its real coefficient,
sine/cosine word powers and normalized pairing. -/
theorem cast_termValue (sb cb : ℤ) (a : ℕ) (τ : GramTerm) (R : ℕ) (he : τ.e0 + τ.e1 ≤ 4)
    (he2 : τ.e2 ≤ 4) :
    ((K.termValue sb cb a τ.coef τ.e0 τ.e1 τ.e2 τ.S0 τ.S1 τ.T0 τ.T1 : ℤ) : ℝ) / 2 ^ (252 + R) =
      τ.coef * ((sb : ℝ) / 2 ^ 62) ^ τ.e0 * ((cb : ℝ) / 2 ^ 62) ^ τ.e1 *
        ((K.pairing a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 : ℝ) / 2 ^ (R + τ.e2)) := by
  have hp : (2 : ℝ) ^ (252 + R) = 2 ^ (62 * (4 - τ.e0 - τ.e1) + (4 - τ.e2)) *
      (2 ^ 62) ^ τ.e0 * (2 ^ 62) ^ τ.e1 * 2 ^ (R + τ.e2) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  unfold termValue
  rw [hp, div_pow, div_pow]
  push_cast
  field_simp

/-- **The row value against the Gram pairings.** -/
theorem abs_rowValue_sub_le (hK : K.Valid Dmax Lmax) (hG' : K.ValidG) {Nmax : ℕ}
    (hP : K.ValidP Nmax) {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hP0 : 0 < P) (hTP : K.Tp ≤ P) (hT1 : 1 ≤ K.T)
    (hc : K.c ≤ slotBias K.W) {a p : ℕ} {B par : ℕ → ℕ} (hrow : RowParts K a B par)
    (hok : gramTerms.all (K.termOk B par) = true) (sb cb : ℤ) :
    |(K.rowValue sb cb a : ℝ) / 2 ^ (252 + (r₀ + 4 * p)) -
      (gramTerms.map fun τ ↦ τ.coef * ((sb : ℝ) / 2 ^ 62) ^ τ.e0 * ((cb : ℝ) / 2 ^ 62) ^ τ.e1 *
        K.termPairing p a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 P).sum| ≤
      (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 *
        |(cb : ℝ) / 2 ^ 62| ^ τ.e1 * K.termErr B (r₀ + 4 * p) τ).sum := by
  unfold rowValue
  rw [cast_list_sum_div]
  refine abs_list_sum_sub_le _ _ _ _ fun τ hτ ↦ ?_
  have h := List.all_eq_true.mp hok τ hτ
  simp only [termOk, decide_eq_true_eq] at h
  obtain ⟨hS0, hS1, hT0, hT1', he, he2, hc1, hc2, hc3, hc4, hTe, hf1, hf2, hpar⟩ := h
  rw [cast_termValue sb cb a τ (r₀ + 4 * p) he he2]
  have hmem : ∀ v ∈ [τ.S0, τ.S1, τ.T0, τ.T1], v < 10 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hpair := abs_pairing_sub_le hK hG' hP hmom hW hc0 hP0 hTP hT1 hc a p hTe (B := B)
    (fun v hv ↦ hrow.bound v (hmem v hv))
    (fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption)
    hf1 hf2 (fun v hv ↦ hrow.symm v (hmem v hv)) (fun v hv ↦ hrow.parity v (hmem v hv)) hpar
  rw [show (τ.coef : ℝ) * ((sb : ℝ) / 2 ^ 62) ^ τ.e0 * ((cb : ℝ) / 2 ^ 62) ^ τ.e1 *
      ((K.pairing a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 : ℝ) / 2 ^ (r₀ + 4 * p + τ.e2)) -
      τ.coef * ((sb : ℝ) / 2 ^ 62) ^ τ.e0 * ((cb : ℝ) / 2 ^ 62) ^ τ.e1 *
        K.termPairing p a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 P =
      τ.coef * ((sb : ℝ) / 2 ^ 62) ^ τ.e0 * ((cb : ℝ) / 2 ^ 62) ^ τ.e1 *
        ((K.pairing a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 : ℝ) / 2 ^ (r₀ + 4 * p + τ.e2) -
          K.termPairing p a τ.S0 τ.S1 τ.T0 τ.T1 τ.e2 P) by ring,
    abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul_of_nonneg_left hpair (by positivity)

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
