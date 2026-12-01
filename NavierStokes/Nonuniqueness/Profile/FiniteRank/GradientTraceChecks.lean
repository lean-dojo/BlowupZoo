/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientRowChecks

/-!
# The summed squared gradient tables of several fields at the nodes of one `β` row

`gradientTraceNodesCheck` bounds, at the nodes of a `β` row, the sum over `k < nf` of the squared
entries of the node matrices of `nf` fields (`gradientFrobeniusSum`), read from their gradient
factor rows. For fields with certified data rows, common coefficient sums and common angular
rows, a passing check bounds the sum of the squared gradient tables `∑ₖ ∑_{p,r} G^{(k)}_{pr}²` at
every tested node (`sum_sq_gradientTrig_le_of_gradientTraceNodesCheck`); the perturbation from
the node matrices is at most `√(9 nf)` times the entry error (`sum_sq_le_of_abs_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

variable {M L : ℕ}

/-! ### The squared node matrices -/

/-- `(x - y)²` with natural operations. -/
def natDistSq (x y : ℕ) : ℕ :=
  Nat.mul (Nat.add (Nat.sub x y) (Nat.sub y x)) (Nat.add (Nat.sub x y) (Nat.sub y x))

/-- The squared natural distance casts to the square of the real difference. -/
theorem cast_natDistSq (x y : ℕ) : ((natDistSq x y : ℕ) : ℝ) = ((x : ℝ) - y) ^ 2 := by
  have h : ((Nat.add (Nat.sub x y) (Nat.sub y x) : ℕ) : ℝ) = |(x : ℝ) - y| := by
    rcases le_total x y with h | h
    · rw [Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.add_eq, zero_add,
        Nat.cast_sub h, abs_of_nonpos (by linarith [(Nat.cast_le (α := ℝ)).mpr h])]
      ring
    · rw [Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.add_eq, add_zero,
        Nat.cast_sub h, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).mpr h])]
  rw [natDistSq, Nat.mul_eq, Nat.cast_mul, h, ← sq, sq_abs]

/-- The sum of the squared entries of the node matrix. -/
def gradientFrobeniusSum (Y : ℕ → ℕ) (C : ℕ) : ℕ :=
  natSum 3 fun i ↦ natSum 3 fun k ↦ natDistSq (gradientNodeEntry Y C i k) (2 ^ 114)

/-- The natural Frobenius-sum program equals the sum of the nine squared decoded gradient node
entries. -/
theorem cast_gradientFrobeniusSum (Y : ℕ → ℕ) (C : ℕ) :
    (gradientFrobeniusSum Y C : ℝ) = ∑ i : Fin 3, ∑ k : Fin 3,
      (gradientNodeMatrix Y C i k : ℝ) ^ 2 := by
  rw [gradientFrobeniusSum, natSum_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [natSum_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cast_natDistSq]
  simp [gradientNodeMatrix]

/-- The test at one node: the sum of the squared node matrices of `n` fields is at most `σ²`. -/
def gradientTraceNodeCheck (Ys : ℕ → ℕ → ℕ) (C n σ : ℕ) : Bool :=
  Nat.ble (natSum n fun k ↦ gradientFrobeniusSum (Ys k) C) (σ * σ)

/-- The tests at the nodes `θ = s i π / (2P)`, `i < n`, for the factor rows `R k v` of `nf`
fields. -/
def gradientTraceNodesCheck (w₂ sh c litθ : ℕ) (R : ℕ → ℕ → ℕ) (nf s n σ : ℕ) : Bool :=
  natAll n fun i ↦ gradientTraceNodeCheck (fun k v ↦ gradientSlotValue w₂ sh c (s * i) (R k v))
    (slot 64 (2 * (s * i)) litθ) nf σ

/-- A perturbation of a vector by at most `Δ` in each entry adds at most `√#s Δ` to the norm. -/
theorem sum_sq_le_of_abs_sub_le {ι : Type*} (s : Finset ι) (a h : ι → ℝ) {Δ σ : ℝ}
    (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ) (hd : ∀ x ∈ s, |a x - h x| ≤ Δ) (hh : ∑ x ∈ s, h x ^ 2 ≤ σ ^ 2) :
    ∑ x ∈ s, a x ^ 2 ≤ (σ + √(s.card : ℝ) * Δ) ^ 2 := by
  set S := ∑ x ∈ s, h x ^ 2
  set T := ∑ x ∈ s, (a x - h x) ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : 0 ≤ T := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT' : T ≤ s.card * Δ ^ 2 := by
    calc T ≤ ∑ _x ∈ s, Δ ^ 2 := sum_le_sum fun x hx ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd x hx) 2
      _ = s.card * Δ ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hcs : ∑ x ∈ s, h x * (a x - h x) ≤ √S * √T := by
    exact Real.sum_mul_le_sqrt_mul_sqrt s h fun x ↦ a x - h x
  have hsq : ∑ x ∈ s, a x ^ 2 = S + 2 * ∑ x ∈ s, h x * (a x - h x) + T := by
    simp only [S, T, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  have hSσ : √S ≤ σ := by rw [Real.sqrt_le_left hσ]; exact hh
  have hTΔ : √T ≤ √(s.card : ℝ) * Δ := by
    rw [← Real.sqrt_sq hΔ, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hT'
  have e1 : S = √S ^ 2 := (Real.sq_sqrt hS).symm
  have e2 : T = √T ^ 2 := (Real.sq_sqrt hT).symm
  rw [hsq]
  calc S + 2 * ∑ x ∈ s, h x * (a x - h x) + T ≤ √S ^ 2 + 2 * (√S * √T) + √T ^ 2 := by
        rw [← e1, ← e2]; linarith
    _ = (√S + √T) ^ 2 := by ring
    _ ≤ (σ + √(s.card : ℝ) * Δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add hSσ hTΔ) 2

/-- **The test at one node.** If the node values of the fields `Ψ k`, `k < n`, are within `η` of
their factor values in `2^60` units, `|F 8| ≤ V` and the summed squared node matrices are at most
`σ²`, the summed squared gradient tables are at most
`((σ + √(9n) (3η + 1 + V/4)) / (2^60 · 8 s))²`. -/
theorem sum_sq_gradientTrig_le_of_frobeniusSum (Ψ : ℕ → DecayingCoefficients M L) {s : ℝ}
    (hs : ∀ k, (Ψ k).scale = s) (hs0 : 0 < s) {β θ : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Set.Icc 0 Real.pi) {n : ℕ} {Ys : ℕ → ℕ → ℕ} {C σ : ℕ} {η V : ℝ} (hη : 0 ≤ η)
    (hV : 0 ≤ V) (hY : ∀ k < n, ∀ v, Ys k v < 2 ^ 113) (hC : C < 2 ^ 64)
    (hYV : ∀ k < n, ∀ v < 10, |2 ^ 60 * gradientFactorValue (Ψ k) (trigModes β) (trigModes θ) v -
      gradientNodeValue (Ys k) v| ≤ η)
    (hcos : |((C : ℝ) - 2 ^ 63) / 2 ^ 62 - Real.cos θ| ≤ 1 / 2 ^ 62)
    (hV8 : ∀ k < n, |gradientFactorValue (Ψ k) (trigModes β) (trigModes θ) 8| ≤ V)
    (hsum : natSum n (fun k ↦ gradientFrobeniusSum (Ys k) C) ≤ σ * σ) :
    ∑ k ∈ range n, ∑ p : Fin 3, ∑ q : Fin 3, ((Ψ k).gradientTrig p q).eval β θ ^ 2 ≤
      ((σ + √(9 * n : ℝ) * (3 * η + 1 + V / 4)) / (2 ^ 60 * (8 * s))) ^ 2 := by
  have hΔ : 0 ≤ 3 * η + 1 + V / 4 := by positivity
  set S := range n ×ˢ ((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3)))
  set a : ℕ × Fin 3 × Fin 3 → ℝ := fun x ↦
    2 ^ 60 * (8 * s * ((Ψ x.1).gradientTrig x.2.1 x.2.2).eval β θ)
  set h : ℕ × Fin 3 × Fin 3 → ℝ := fun x ↦ (gradientNodeMatrix (Ys x.1) C x.2.1 x.2.2 : ℝ)
  have hd : ∀ x ∈ S, |a x - h x| ≤ 3 * η + 1 + V / 4 := by
    intro x hx
    have hk : x.1 < n := mem_range.mp (mem_product.mp hx).1
    have hsk : (Ψ x.1).scale = s := hs x.1
    have hs' : 0 < (Ψ x.1).scale := hsk ▸ hs0
    obtain ⟨g00, g01, g02, g10, g11, g12, g20, g21⟩ :=
      (Ψ x.1).eight_mul_scale_mul_eval_gradientTrig hs'.ne' β θ
    have g22 := (Ψ x.1).eight_mul_scale_mul_eval_gradientTrig_two_two hs' hβ hθ
    rw [hsk] at g00 g01 g02 g10 g11 g12 g20 g21 g22
    exact abs_gradientNodeMatrix_sub_le (G := fun i l ↦ ((Ψ x.1).gradientTrig i l).eval β θ)
      hη hV g00 g01 g02 g10 g11 g12 g20 g21 g22 (hY x.1 hk) hC (hYV x.1 hk) hcos
      (Real.abs_cos_le_one θ) (hV8 x.1 hk) x.2.1 x.2.2
  have hh : ∑ x ∈ S, h x ^ 2 ≤ (σ : ℝ) ^ 2 := by
    have e : ∑ x ∈ S, h x ^ 2 = ((natSum n (fun k ↦ gradientFrobeniusSum (Ys k) C) : ℕ) : ℝ) := by
      rw [natSum_eq_sum, Nat.cast_sum, sum_product]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [cast_gradientFrobeniusSum, sum_product]
    rw [e, sq]
    exact_mod_cast hsum
  have hcard : (S.card : ℝ) = 9 * n := by
    simp only [S, card_product, card_range, card_univ, Fintype.card_fin]
    push_cast; ring
  have hmain := sum_sq_le_of_abs_sub_le S a h hΔ (Nat.cast_nonneg σ) hd hh
  rw [hcard] at hmain
  have hscale : (0 : ℝ) < 2 ^ 60 * (8 * s) := by positivity
  have e : ∑ k ∈ range n, ∑ p : Fin 3, ∑ q : Fin 3, ((Ψ k).gradientTrig p q).eval β θ ^ 2 =
      (∑ x ∈ S, a x ^ 2) / (2 ^ 60 * (8 * s)) ^ 2 := by
    rw [eq_div_iff (by positivity), sum_product, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [a]
    ring
  rw [e, div_pow, div_le_div_iff_of_pos_right (by positivity)]
  exact hmain

/-- **The trace tests of one `β` row.** For fields `Ψ k`, `k < nf`, of a common scale, with
certified data rows, common coefficient sums `C₀ / 2^D` and common angular rows, a passing check
bounds the sum of the squared gradient tables of the fields at every tested node of the row. -/
theorem sum_sq_gradientTrig_le_of_gradientTraceNodesCheck (Ψ : ℕ → DecayingCoefficients M L)
    {sc : ℝ} (hsc : 0 < sc) (hΨ : ∀ k, (Ψ k).scale = sc) {nf D w₁ d q w₂ t : ℕ}
    (hfit₁ : 2 * (∑ m ∈ range (M + 1), gradientRho m) * d < 2 ^ w₁)
    (hfit₂ : 2 * L * ((∑ m ∈ range (M + 1), gradientRho m) * d) * t < 2 ^ w₂)
    {rad pol sw : ℕ → ℕ → ℕ} (hB : ∀ k < nf, FieldRows (Ψ k) D w₁ d (rad k) (pol k) (sw k))
    {C₀ : ℕ} (hC₀ : ∀ k < nf, coeffSumCheck M L w₁ C₀ (rad k) (pol k) (sw k) = true)
    {P : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ} (hΘ : AngularRowsSound L P q w₂ t T e Θ) {Tm em : ℝ}
    (hTm : 0 ≤ Tm) (hem : 0 ≤ em) (hT : ∀ κ < 7, T κ ≤ Tm) (he : ∀ κ < 7, e κ ≤ em)
    {N lit litθ : ℕ} (hN : 0 < N) (hP : 0 < P) (hlit : WordsSound N lit)
    (hlitθ : WordsSound P litθ) {sh c : ℕ} (hsh : sh = D + q + 2)
    (hc : c + 2 ^ (112 + sh) = slotBias w₂) (hXb : 8 * (2 ^ 62 + 1) * C₀ * t < 2 ^ (112 + sh))
    {a s n σ : ℕ} (ha : a ≤ N)
    (h : gradientTraceNodesCheck w₂ sh c litθ
      (fun k ↦ gradientFactorRow N M L lit a w₁ w₂ P (rad k) (pol k) (sw k) Θ) nf s n σ = true)
    {i : ℕ} (hi : i < n) (hsi : s * i ≤ P) :
    ∑ k ∈ range nf, ∑ p : Fin 3, ∑ r : Fin 3,
      ((Ψ k).gradientTrig p r).eval ((a : ℕ) * Real.pi / (2 * N))
        (((s * i : ℕ) : ℝ) * Real.pi / (2 * P)) ^ 2 ≤
      ((σ + √(9 * nf : ℝ) * (3 * (2 ^ 60 * gradientFactorError D C₀ Tm em + 1) + 1 +
        8 * ((C₀ : ℝ) / 2 ^ D) * Tm / 4)) / (2 ^ 60 * (8 * sc))) ^ 2 := by
  have hsum := natAll_spec h hi
  simp only [gradientTraceNodeCheck, Nat.ble_eq] at hsum
  set β := (a : ℕ) * Real.pi / (2 * N)
  set θ := ((s * i : ℕ) : ℝ) * Real.pi / (2 * P)
  set R := fun k ↦ gradientFactorRow N M L lit a w₁ w₂ P (rad k) (pol k) (sw k) Θ
  set Ys := fun k v ↦ gradientSlotValue w₂ sh c (s * i) (R k v)
  have hXv : ∀ k < nf, ∀ v, (signedSlot w₂ (s * i) (R k v)).natAbs < 2 ^ (112 + sh) :=
    fun k hk v ↦ lt_of_le_of_lt (natAbs_signedSlot_gradientFactorRow_le (Ψ k) hfit₁ hfit₂
      (hB k hk) (hC₀ k hk) hΘ hN hlit a v hsi) hXb
  have hYV : ∀ k < nf, ∀ v < 10, |2 ^ 60 * gradientFactorValue (Ψ k) (trigModes β)
      (trigModes θ) v - gradientNodeValue (Ys k) v| ≤
        2 ^ 60 * gradientFactorError D C₀ Tm em + 1 := by
    intro k hk v hv
    have e1 : (gradientNodeValue (Ys k) v : ℝ) =
        (gradientSlotValue w₂ sh c (s * i) (R k v) : ℝ) - 2 ^ 112 := by
      simp only [Ys, gradientNodeValue]
      push_cast; ring
    rw [e1]
    exact abs_gradientNodeValue_sub_le hsh hc (hXv k hk v) rfl
      (abs_gradientFactorValue_sub_le_error (Ψ k) hfit₁ hfit₂ (hB k hk) (hC₀ k hk) hΘ hTm hem
        hT he hN hlit a hsi hv)
  have hV8 : ∀ k < nf, |gradientFactorValue (Ψ k) (trigModes β) (trigModes θ) 8| ≤
      8 * ((C₀ : ℝ) / 2 ^ D) * Tm := fun k hk ↦
    abs_gradientFactorValue_eight_le (Ψ k) (hB k hk) (hC₀ k hk) hΘ hTm hT β θ
  have hY : ∀ k < nf, ∀ v, Ys k v < 2 ^ 113 := fun k hk v ↦
    (gradientSlotValue_spec hc (hXv k hk v)).1
  exact sum_sq_gradientTrig_le_of_frobeniusSum Ψ hΨ hsc (mem_Icc_beta_node hN ha)
    (mem_Icc_theta_node hP hsi) (by positivity [gradientFactorError_nonneg D C₀ hTm hem])
    (by positivity) hY (slot_lt 64 _ _) hYV (abs_cos_sub_le_of_wordsSound hlitθ hsi) hV8 hsum

end NavierStokes.Nonuniqueness.FiniteRank
