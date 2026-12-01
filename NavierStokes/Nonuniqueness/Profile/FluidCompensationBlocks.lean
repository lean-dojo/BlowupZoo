/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimum
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCells
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationEntries

/-!
# The fluid compensation inequality on the blocks of the cover

At every vertex of the cover the node checks give the quadratic form of `Q + S` up to the
threshold and the value errors (`fluidInner_vertex_quadForm`, `fluidOuter_vertex_quadForm`);
bilinear interpolation between the vertices and the cell remainders give it on every block, and
the budgets give `-199 / 1000` on the whole quarter plane (`fluidInner_quadForm_ge`,
`fluidOuter_quadForm_ge`). The certificates enter as hypotheses: the facts of the tables, the
budgets of the blocks and the node checks.
-/

public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset Nonuniqueness
  PDE.Analysis.Approximation

/-! ### Vertex tests -/

/-- An in-range signed 128-bit slot of a 33-slot fluid chunk is the corresponding translated slot of
the full row. -/
theorem signedSlot_fluidChunk {k : ℕ} (o : ℕ) (hk : k < 33) (x : ℕ) :
    signedSlot 128 k (fluidChunk o x) = signedSlot 128 (k + o) x := by
  unfold fluidChunk signedSlot
  rw [slot_window hk]

/-- Sylvester's test of a vertex gives the quadratic form of `22 Q + S + T I`. -/
theorem fluidInnerVertexTest_quadForm {T q₀ q₁ q₂ q₃ q₄ q₅ g₀ g₁ g₂ g₃ g₄ g₅ k : ℕ}
    (h : fluidInnerVertexTest T q₀ q₁ q₂ q₃ q₄ q₅ g₀ g₁ g₂ g₃ g₄ g₅ k = true) (v : Fin 3 → ℝ) :
    0 ≤ ∑ s, symmetricSixWeight v s *
        (22 * (signedSlot 116 k (![q₀, q₁, q₂, q₃, q₄, q₅] s) : ℝ) +
          (signedSlot 128 k (![g₀, g₁, g₂, g₃, g₄, g₅] s) : ℝ)) + (T : ℝ) * ∑ a, v a ^ 2 := by
  unfold fluidInnerVertexTest at h
  have hpsd := quadForm_nonneg_of_sylvester3SlotCheck h v
  have hb116 : ((slotBias 116 : ℕ) : ℝ) = 2 ^ 115 := by rw [slotBias_succ 115]; push_cast; ring
  have hb128 : ((slotBias 128 : ℕ) : ℝ) = 2 ^ 127 := by rw [slotBias_succ 127]; push_cast; ring
  have hoff : ∀ x y : ℕ, ((Nat.add (Nat.mul 22 (slot 116 k x)) (slot 128 k y) : ℕ) : ℝ) -
      ((Nat.add (Nat.mul 22 (2 ^ 115)) (2 ^ 127) : ℕ) : ℝ) =
        22 * (signedSlot 116 k x : ℝ) + signedSlot 128 k y := by
    intro x y
    simp only [signedSlot, Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [hb116, hb128]
    ring
  have hdiag : ∀ x y : ℕ,
      ((Nat.add (Nat.add (Nat.mul 22 (slot 116 k x)) (slot 128 k y)) T : ℕ) : ℝ) -
        ((Nat.add (Nat.mul 22 (2 ^ 115)) (2 ^ 127) : ℕ) : ℝ) =
        22 * (signedSlot 116 k x : ℝ) + signedSlot 128 k y + T := by
    intro x y
    simp only [signedSlot, Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [hb116, hb128]
    ring
  rw [hdiag q₀ g₀, hdiag q₃ g₃, hdiag q₅ g₅, hoff q₁ g₁, hoff q₂ g₂, hoff q₄ g₄] at hpsd
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const] at hpsd ⊢
  linarith

/-- Sylvester's test of an outer vertex gives the quadratic form of `S + T I`. -/
theorem fluidOuterVertexTest_quadForm {T g₀ g₁ g₂ g₃ g₄ g₅ k : ℕ}
    (h : fluidOuterVertexTest T g₀ g₁ g₂ g₃ g₄ g₅ k = true) (v : Fin 3 → ℝ) :
    0 ≤ ∑ s, symmetricSixWeight v s * (signedSlot 128 k (![g₀, g₁, g₂, g₃, g₄, g₅] s) : ℝ) +
      (T : ℝ) * ∑ a, v a ^ 2 := by
  unfold fluidOuterVertexTest at h
  have hpsd := quadForm_nonneg_of_sylvester3SlotCheck h v
  have hb128 : ((slotBias 128 : ℕ) : ℝ) = 2 ^ 127 := by rw [slotBias_succ 127]; push_cast; ring
  have hoff : ∀ y : ℕ, ((slot 128 k y : ℕ) : ℝ) - ((2 ^ 127 : ℕ) : ℝ) =
      (signedSlot 128 k y : ℝ) := by
    intro y
    simp only [signedSlot]
    push_cast
    linarith
  have hdiag : ∀ y : ℕ, ((Nat.add (slot 128 k y) T : ℕ) : ℝ) - ((2 ^ 127 : ℕ) : ℝ) =
      (signedSlot 128 k y : ℝ) + T := by
    intro y
    simp only [signedSlot, Nat.add_eq]
    push_cast
    linarith
  rw [hdiag g₀, hdiag g₃, hdiag g₅, hoff g₁, hoff g₂, hoff g₄] at hpsd
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const] at hpsd ⊢
  linarith

/-! ### The node checks -/

/-- The checks of an inner node: its guard and the bands that contain it. -/
theorem fluidInnerNodeCheck_spec {i : ℕ} (h : fluidInnerNodeCheck i = true) :
    fluidNodeGuard 1408 i = true ∧
    (∀ p, ((i < 2048 ∧ i / 32 = p) ∨ (i % 32 = 0 ∧ 0 < i ∧ i / 32 - 1 = p)) →
      fluidInnerBandCheck p i (compensationMinimumValues 0 (i + 2))
        (compensationMinimumValues 1 (i + 2)) (compensationMinimumValues 2 (i + 2))
        (compensationMinimumValues 3 (i + 2)) (compensationMinimumValues 4 (i + 2))
        (compensationMinimumValues 5 (i + 2)) (fluidNodeG 1408 i 0) (fluidNodeG 1408 i 1)
        (fluidNodeG 1408 i 2) (fluidNodeG 1408 i 3) (fluidNodeG 1408 i 4)
        (fluidNodeG 1408 i 5) = true) := by
  unfold fluidInnerNodeCheck at h
  simp only [fluidNodeWith_eq, Bool.and_eq_true, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨hg, h1, h2⟩ := h
  refine ⟨hg, fun p hp ↦ ?_⟩
  rcases hp with ⟨hi, rfl⟩ | ⟨hi0, hpos, rfl⟩
  · rwa [show Nat.blt i 2048 = true from Nat.blt_eq.mpr hi, Bool.cond_true] at h1
  · rwa [show (Nat.beq (Nat.mod i 32) 0 && Nat.blt 0 i) = true by
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact ⟨hi0, hpos⟩,
      Bool.cond_true] at h2

/-- The checks of an outer node: its guard and the bands that contain it. -/
theorem fluidOuterNodeCheck_spec {k : ℕ} (h : fluidOuterNodeCheck k = true) :
    fluidNodeGuard k 1024 = true ∧
    (∀ p, ((k < 704 ∧ k / 32 = p) ∨ (k % 32 = 0 ∧ 0 < k ∧ k / 32 - 1 = p)) →
      fluidOuterBandCheck p k (fluidNodeG k 1024 0) (fluidNodeG k 1024 1) (fluidNodeG k 1024 2)
        (fluidNodeG k 1024 3) (fluidNodeG k 1024 4) (fluidNodeG k 1024 5) = true) := by
  unfold fluidOuterNodeCheck at h
  simp only [fluidNodeWith_eq, Bool.and_eq_true, Nat.sub_eq] at h
  obtain ⟨hg, h1, h2⟩ := h
  refine ⟨hg, fun p hp ↦ ?_⟩
  rcases hp with ⟨hk, rfl⟩ | ⟨hk0, hpos, rfl⟩
  · rwa [show Nat.blt k 704 = true from Nat.blt_eq.mpr hk, Bool.cond_true] at h1
  · rwa [show (Nat.beq (Nat.mod k 32) 0 && Nat.blt 0 k) = true by
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact ⟨hk0, hpos⟩,
      Bool.cond_true] at h2

/-! ### Values at the vertices -/

/-- Entry errors bounded by `ε` change the quadratic form of the six entries by at most
`3 ε |v| ^ 2`. -/
theorem abs_sum_symmetricSixWeight_le {E : Fin 6 → ℝ} {ε : ℝ} (hE : ∀ s, |E s| ≤ ε)
    (v : Fin 3 → ℝ) : |∑ s, symmetricSixWeight v s * E s| ≤ 3 * ε * ∑ a, v a ^ 2 := by
  have h := CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le (ε := ε)
    (R := symmetricMatrixFromSix E) (fun a b ↦ by fin_cases a <;> fin_cases b <;> exact hE _) v
  rwa [quadForm_symmetricMatrixFromSix_eq_sum, Fintype.card_fin, Nat.cast_ofNat] at h

/-- The vertex bound of `Q + S` from the test of `22 Q + S + T I` at the stored values. -/
theorem vertex_quadForm_of_values {τ T : ℝ} (hT : T = 22 * τ * 2 ^ 72) (v : Fin 3 → ℝ)
    (Y Z Qv Sv : Fin 6 → ℝ)
    (h0 : 0 ≤ ∑ s, symmetricSixWeight v s * (22 * Y s + Z s) + T * ∑ a, v a ^ 2)
    (hY : ∀ s, |Y s / 2 ^ 96 - Qv s| ≤ 35 / 2 ^ 28)
    (hZ : ∀ s, |Z s / 2 ^ 96 - 22 * Sv s| ≤ 22 * (16 / 2 ^ 28)) :
    -(τ / 2 ^ 24 + 3 * (51 / 2 ^ 28)) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * (Qv s + Sv s) := by
  set E : Fin 6 → ℝ := fun s ↦ (22 * Y s + Z s) / (22 * 2 ^ 96) - (Qv s + Sv s)
  have hE : ∀ s, |E s| ≤ 51 / 2 ^ 28 := by
    intro s
    have h1 := hY s
    have h2 := hZ s
    rw [abs_le] at h1 h2 ⊢
    simp only [E]
    constructor
    · have : (22 * Y s + Z s) / (22 * 2 ^ 96) - (Qv s + Sv s) =
          (Y s / 2 ^ 96 - Qv s) + (Z s / 2 ^ 96 - 22 * Sv s) / 22 := by field_simp; ring
      rw [this]; linarith
    · have : (22 * Y s + Z s) / (22 * 2 ^ 96) - (Qv s + Sv s) =
          (Y s / 2 ^ 96 - Qv s) + (Z s / 2 ^ 96 - 22 * Sv s) / 22 := by field_simp; ring
      rw [this]; linarith
  have hb := abs_sum_symmetricSixWeight_le hE v
  have hsplit : ∑ s, symmetricSixWeight v s * (22 * Y s + Z s) =
      22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * (Qv s + Sv s) +
        ∑ s, symmetricSixWeight v s * E s) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    field_simp
    ring
  rw [hsplit, hT] at h0
  have hv : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  rw [abs_le] at hb
  have h22 : (0 : ℝ) < 22 * 2 ^ 96 := by positivity
  have key : 0 ≤ ∑ s, symmetricSixWeight v s * (Qv s + Sv s) +
      ∑ s, symmetricSixWeight v s * E s + τ / 2 ^ 24 * ∑ a, v a ^ 2 := by
    have e : 22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * (Qv s + Sv s) +
        ∑ s, symmetricSixWeight v s * E s + τ / 2 ^ 24 * ∑ a, v a ^ 2) =
        22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * (Qv s + Sv s) +
          ∑ s, symmetricSixWeight v s * E s) + 22 * τ * 2 ^ 72 * ∑ a, v a ^ 2 := by ring
    exact (mul_nonneg_iff_of_pos_left h22).mp (by rw [e]; linarith)
  nlinarith

/-- The vertex bound of `S` outside from the test of `S + T I` at the stored values. -/
theorem outer_vertex_quadForm_of_values {τ T : ℝ} (hT : T = 22 * τ * 2 ^ 72) (v : Fin 3 → ℝ)
    (Z Sv : Fin 6 → ℝ) (h0 : 0 ≤ ∑ s, symmetricSixWeight v s * Z s + T * ∑ a, v a ^ 2)
    (hZ : ∀ s, |Z s / 2 ^ 96 - 22 * Sv s| ≤ 22 * (16 / 2 ^ 28)) :
    -(τ / 2 ^ 24 + 3 * (16 / 2 ^ 28)) * ∑ a, v a ^ 2 ≤ ∑ s, symmetricSixWeight v s * Sv s := by
  set E : Fin 6 → ℝ := fun s ↦ Z s / (22 * 2 ^ 96) - Sv s
  have hE : ∀ s, |E s| ≤ 16 / 2 ^ 28 := by
    intro s
    have h2 := hZ s
    rw [abs_le] at h2 ⊢
    simp only [E]
    have : Z s / (22 * 2 ^ 96) - Sv s = (Z s / 2 ^ 96 - 22 * Sv s) / 22 := by field_simp
    rw [this]
    constructor <;> linarith
  have hb := abs_sum_symmetricSixWeight_le hE v
  have hsplit : ∑ s, symmetricSixWeight v s * Z s =
      22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * Sv s + ∑ s, symmetricSixWeight v s * E s) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    field_simp
    ring
  rw [hsplit, hT] at h0
  have hv : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  rw [abs_le] at hb
  have h22 : (0 : ℝ) < 22 * 2 ^ 96 := by positivity
  have key : 0 ≤ ∑ s, symmetricSixWeight v s * Sv s + ∑ s, symmetricSixWeight v s * E s +
      τ / 2 ^ 24 * ∑ a, v a ^ 2 := by
    have e : 22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * Sv s +
        ∑ s, symmetricSixWeight v s * E s + τ / 2 ^ 24 * ∑ a, v a ^ 2) =
        22 * 2 ^ 96 * (∑ s, symmetricSixWeight v s * Sv s + ∑ s, symmetricSixWeight v s * E s) +
          22 * τ * 2 ^ 72 * ∑ a, v a ^ 2 := by ring
    exact (mul_nonneg_iff_of_pos_left h22).mp (by rw [e]; linarith)
  nlinarith

/-! ### The vertices of the inner cover -/

/-- Every inner node has positive denominator `1408² + i²` and the exact rational sine and cosine of
twice `arctan(i/1408)`. -/
theorem fluidInner_node_angles (i : ℕ) :
    0 < 1408 ^ 2 + i ^ 2 ∧
      Real.cos (2 * Real.arctan ((i : ℝ) / ((1408 : ℕ) : ℝ))) =
        (((1408 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) / (((1408 : ℕ) : ℝ) ^ 2 + (i : ℝ) ^ 2) ∧
      Real.sin (2 * Real.arctan ((i : ℝ) / ((1408 : ℕ) : ℝ))) =
        2 * ((1408 : ℕ) : ℝ) * i / (((1408 : ℕ) : ℝ) ^ 2 + (i : ℝ) ^ 2) :=
  ⟨by positivity, cos_two_mul_arctan_div (by norm_num), sin_two_mul_arctan_div (by norm_num)⟩

/-- **Inner vertex bound.** At every vertex of the cover of inner block `(p, q)` the quadratic
form of `Q + S` is at least `-(τ 2 ^ (-24) + 3 · 51 / 2 ^ 28) |v| ^ 2`. -/
theorem fluidInner_vertex_quadForm (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 1024, fluidInnerNodeCheck (2 * m) = true) {p q i l : ℕ} (hq : q < 64)
    (hband : (i < 2048 ∧ i / 32 = p) ∨ (i % 32 = 0 ∧ 0 < i ∧ i / 32 - 1 = p))
    (ha : fluidInnerField p q 0 ≤ 5) (hc : fluidInnerField p q 1 ≤ 5)
    (hgrid : (i - 32 * p) % 2 ^ (5 - fluidInnerField p q 0) = 0) (hi2 : i % 2 = 0)
    (hi : i ≤ 2048) (hl : l ≤ 2 ^ fluidInnerField p q 1) (v : Fin 3 → ℝ) :
    -((fluidInnerField p q 2 : ℝ) / 2 ^ 24 + 3 * (51 / 2 ^ 28)) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s *
        (publishedCompensation.normalizedEntry s ((i : ℝ) * (Real.pi / 4096))
            (((32 * q + l * 2 ^ (5 - fluidInnerField p q 1) : ℕ) : ℝ) * (Real.pi / 4096)) +
          fluidSymGrad s (Real.arctan ((i : ℝ) / 1408))
            (((32 * q + l * 2 ^ (5 - fluidInnerField p q 1) : ℕ) : ℝ) * (Real.pi / 4096))) := by
  have hcheck : fluidInnerNodeCheck i = true := by
    have := hnodes (i / 2) (by omega)
    rwa [show 2 * (i / 2) = i by omega] at this
  obtain ⟨hguard, hbandc⟩ := fluidInnerNodeCheck_spec hcheck
  have hblock := natAll_spec (hbandc p hband) hq
  unfold fluidInnerBlockCheck at hblock
  have hst := compensationMinimum_stride ha
  have hsθ := compensationMinimum_stride hc
  rw [show Nat.beq (Nat.mod (Nat.sub i (Nat.mul 32 p)) (Nat.shiftRight 32 (fluidInnerField p q 0)))
      0 = true by
    rw [Nat.beq_eq, Nat.sub_eq, Nat.mul_eq,
      show Nat.shiftRight 32 (fluidInnerField p q 0) = 32 >>> fluidInnerField p q 0 from rfl, hst]
    exact hgrid, Bool.cond_true] at hblock
  generalize fluidInnerField p q 0 = a at *
  generalize fluidInnerField p q 1 = c at *
  generalize fluidInnerField p q 2 = τ at *
  dsimp only at hblock
  have hls : l * 2 ^ (5 - c) ≤ 32 := by
    calc l * 2 ^ (5 - c) ≤ 2 ^ c * 2 ^ (5 - c) := Nat.mul_le_mul_right _ hl
      _ = 32 := by rw [← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  have hv := natAll_spec hblock (j := l) (by
    rw [Nat.add_eq, show Nat.shiftLeft 1 c = 1 <<< c from rfl, Nat.one_shiftLeft]; omega)
  rw [show Nat.mul l (Nat.shiftRight 32 c) = l * 2 ^ (5 - c) by
    rw [Nat.mul_eq, show Nat.shiftRight 32 c = 32 >>> c from rfl, hsθ]] at hv
  have hq6 := fluidInnerVertexTest_quadForm hv v
  have hκ' : l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1 < 2051 := by
    simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hk33 : l * 2 ^ (5 - c) < 33 := by omega
  -- The vectors are read through a lemma for an arbitrary function: `fin_cases` on the vectors
  -- themselves makes the kernel evaluate the certificate data, which does not end when the bodies
  -- of Mathlib's definitions are visible.
  have h6 : ∀ f : Fin 6 → ℕ, (![f 0, f 1, f 2, f 3, f 4, f 5] : Fin 6 → ℕ) = f := fun f ↦ by
    funext t; fin_cases t <;> rfl
  have h6n : ∀ f : ℕ → ℕ, (![f 0, f 1, f 2, f 3, f 4, f 5] : Fin 6 → ℕ) = fun s : Fin 6 ↦ f s :=
    fun f ↦ by funext t; fin_cases t <;> rfl
  have hrwQ : ∀ s : Fin 6, (signedSlot 116 (l * 2 ^ (5 - c))
      ((![compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 0 (i + 2)),
        compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 1 (i + 2)),
        compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 2 (i + 2)),
        compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 3 (i + 2)),
        compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 4 (i + 2)),
        compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1) (compensationMinimumValues 5 (i + 2))] :
          Fin 6 → ℕ) s) : ℝ) =
      (signedSlot 116 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1)
        (compensationMinimumValues s (i + 2)) : ℝ) := by
    intro s
    rw [h6 fun s ↦ compensationMinimumChunk (Nat.add (Nat.mul 32 q) 1)
      (compensationMinimumValues s (i + 2))]
    exact congrArg Int.cast (signedSlot_compensationMinimumChunk _ hk33 _)
  have hrwG : ∀ s : Fin 6, (signedSlot 128 (l * 2 ^ (5 - c))
      ((![fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 0),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 1),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 2),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 3),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 4),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i 5)] : Fin 6 → ℕ) s) : ℝ) =
      (signedSlot 128 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i s) : ℝ) := by
    intro s
    rw [h6n fun n ↦ fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG 1408 i n)]
    exact congrArg Int.cast (signedSlot_fluidChunk _ hk33 _)
  simp only [hrwQ, hrwG] at hq6
  have hθ : fluidAngularNode (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1) =
      (((32 * q + l * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)) := by
    simp only [fluidAngularNode, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  have hnode1 : compensationMinimumRadialNode (i + 2) = (i : ℝ) * (Real.pi / 4096) := by
    rw [compensationMinimumRadialNode_eq]; push_cast; ring
  have hnode2 : compensationMinimumAngularNode (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1) =
      (((32 * q + l * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)) := by
    rw [compensationMinimumAngularNode_eq, ← hθ, fluidAngularNode]
    ring
  obtain ⟨hD, hcos, hsin⟩ := fluidInner_node_angles i
  refine vertex_quadForm_of_values (T := ((Nat.mul 22 (Nat.shiftLeft τ 72) : ℕ) : ℝ))
    (by rw [Nat.mul_eq, show Nat.shiftLeft τ 72 = τ <<< 72 from rfl, Nat.shiftLeft_eq]; push_cast
        ring) v
    (fun s ↦ (signedSlot 116 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1)
      (compensationMinimumValues s (i + 2)) : ℝ))
    (fun s ↦ (signedSlot 128 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1)
      (fluidNodeG 1408 i s) : ℝ)) _ _ hq6 (fun s ↦ ?_) (fun s ↦ ?_)
  · have := compensationMinimumValues_approx s (i + 2) hκ'
    rwa [hnode1, hnode2] at this
  · have := fluidNodeG_approx F hD hcos hsin hguard hκ' s
    rw [hθ] at this
    simpa only [Nat.cast_ofNat] using this

/-! ### The vertices of the outer cover -/

/-- Every outer node has positive denominator `k² + 1024²` and the exact rational double-angle
values for the complementary arctangent. -/
theorem fluidOuter_node_angles (k : ℕ) :
    0 < k ^ 2 + 1024 ^ 2 ∧
      Real.cos (2 * (Real.pi / 2 - Real.arctan ((k : ℝ) / ((1024 : ℕ) : ℝ)))) =
        ((k : ℝ) ^ 2 - ((1024 : ℕ) : ℝ) ^ 2) / ((k : ℝ) ^ 2 + ((1024 : ℕ) : ℝ) ^ 2) ∧
      Real.sin (2 * (Real.pi / 2 - Real.arctan ((k : ℝ) / ((1024 : ℕ) : ℝ)))) =
        2 * (k : ℝ) * ((1024 : ℕ) : ℝ) / ((k : ℝ) ^ 2 + ((1024 : ℕ) : ℝ) ^ 2) :=
  ⟨by positivity, cos_two_mul_pi_div_two_sub_arctan_div (by norm_num),
    sin_two_mul_pi_div_two_sub_arctan_div (by norm_num)⟩

/-- **Outer vertex bound.** At every vertex of the cover of outer block `(p, q)` the quadratic
form of `S` is at least `-(τ 2 ^ (-24) + 3 · 16 / 2 ^ 28) |v| ^ 2`. -/
theorem fluidOuter_vertex_quadForm (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 176, fluidOuterNodeCheck (4 * m) = true) {p q k l : ℕ} (hq : q < 64)
    (hband : (k < 704 ∧ k / 32 = p) ∨ (k % 32 = 0 ∧ 0 < k ∧ k / 32 - 1 = p))
    (ha : fluidOuterField p q 0 ≤ 5) (hc : fluidOuterField p q 1 ≤ 5)
    (hgrid : (k - 32 * p) % 2 ^ (5 - fluidOuterField p q 0) = 0) (hk4 : k % 4 = 0)
    (hk : k ≤ 704) (hl : l ≤ 2 ^ fluidOuterField p q 1) (v : Fin 3 → ℝ) :
    -((fluidOuterField p q 2 : ℝ) / 2 ^ 24 + 3 * (16 / 2 ^ 28)) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * fluidSymGrad s (Real.pi / 2 - Real.arctan ((k : ℝ) / 1024))
        (((32 * q + l * 2 ^ (5 - fluidOuterField p q 1) : ℕ) : ℝ) * (Real.pi / 4096)) := by
  have hcheck : fluidOuterNodeCheck k = true := by
    have := hnodes (k / 4) (by omega)
    rwa [show 4 * (k / 4) = k by omega] at this
  obtain ⟨hguard, hbandc⟩ := fluidOuterNodeCheck_spec hcheck
  have hblock := natAll_spec (hbandc p hband) hq
  unfold fluidOuterBlockCheck at hblock
  have hst := compensationMinimum_stride ha
  have hsθ := compensationMinimum_stride hc
  rw [show Nat.beq (Nat.mod (Nat.sub k (Nat.mul 32 p)) (Nat.shiftRight 32 (fluidOuterField p q 0)))
      0 = true by
    rw [Nat.beq_eq, Nat.sub_eq, Nat.mul_eq,
      show Nat.shiftRight 32 (fluidOuterField p q 0) = 32 >>> fluidOuterField p q 0 from rfl, hst]
    exact hgrid, Bool.cond_true] at hblock
  generalize fluidOuterField p q 0 = a at *
  generalize fluidOuterField p q 1 = c at *
  generalize fluidOuterField p q 2 = τ at *
  dsimp only at hblock
  have hls : l * 2 ^ (5 - c) ≤ 32 := by
    calc l * 2 ^ (5 - c) ≤ 2 ^ c * 2 ^ (5 - c) := Nat.mul_le_mul_right _ hl
      _ = 32 := by rw [← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  have hv := natAll_spec hblock (j := l) (by
    rw [Nat.add_eq, show Nat.shiftLeft 1 c = 1 <<< c from rfl, Nat.one_shiftLeft]; omega)
  rw [show Nat.mul l (Nat.shiftRight 32 c) = l * 2 ^ (5 - c) by
    rw [Nat.mul_eq, show Nat.shiftRight 32 c = 32 >>> c from rfl, hsθ]] at hv
  have hq6 := fluidOuterVertexTest_quadForm hv v
  have hκ' : l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1 < 2051 := by
    simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hk33 : l * 2 ^ (5 - c) < 33 := by omega
  -- The vector is read through a lemma for an arbitrary function: `fin_cases` on the vector
  -- itself makes the kernel evaluate the certificate data, which does not end when the bodies
  -- of Mathlib's definitions are visible.
  have h6n : ∀ f : ℕ → ℕ, (![f 0, f 1, f 2, f 3, f 4, f 5] : Fin 6 → ℕ) = fun s : Fin 6 ↦ f s :=
    fun f ↦ by funext t; fin_cases t <;> rfl
  have hrwG : ∀ s : Fin 6, (signedSlot 128 (l * 2 ^ (5 - c))
      ((![fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 0),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 1),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 2),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 3),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 4),
        fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 5)] : Fin 6 → ℕ) s) : ℝ) =
      (signedSlot 128 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 s) : ℝ) := by
    intro s
    rw [h6n fun n ↦ fluidChunk (Nat.add (Nat.mul 32 q) 1) (fluidNodeG k 1024 n)]
    exact congrArg Int.cast (signedSlot_fluidChunk _ hk33 _)
  simp only [hrwG] at hq6
  have hθ : fluidAngularNode (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1) =
      (((32 * q + l * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)) := by
    simp only [fluidAngularNode, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  obtain ⟨hD, hcos, hsin⟩ := fluidOuter_node_angles k
  refine outer_vertex_quadForm_of_values (T := ((Nat.mul 22 (Nat.shiftLeft τ 72) : ℕ) : ℝ))
    (by rw [Nat.mul_eq, show Nat.shiftLeft τ 72 = τ <<< 72 from rfl, Nat.shiftLeft_eq]; push_cast
        ring) v
    (fun s ↦ (signedSlot 128 (l * 2 ^ (5 - c) + Nat.add (Nat.mul 32 q) 1)
      (fluidNodeG k 1024 s) : ℝ)) _ hq6 (fun s ↦ ?_)
  have := fluidNodeG_approx F hD hcos hsin hguard hκ' s
  rw [hθ] at this
  simpa only [Nat.cast_ofNat] using this

/-! ### Budgets -/

/-- A passing budget test leaves a nonnegative margin below `199/1000` that dominates the Frobenius
norm of the six scaled entry errors. -/
theorem fluidBudgetHolds_spec {τ ε E₀ E₁ E₂ E₃ E₄ E₅ : ℕ}
    (h : fluidBudgetHolds τ ε E₀ E₁ E₂ E₃ E₄ E₅ = true) :
    ∃ F : ℝ, 0 ≤ F ∧ (τ : ℝ) / 2 ^ 24 + 3 * ((ε : ℝ) / 2 ^ 73) + F = 199 / 1000 ∧
      ((E₀ : ℝ) / 2 ^ 73) ^ 2 + ((E₃ : ℝ) / 2 ^ 73) ^ 2 + ((E₅ : ℝ) / 2 ^ 73) ^ 2 +
        2 * (((E₁ : ℝ) / 2 ^ 73) ^ 2 + ((E₂ : ℝ) / 2 ^ 73) ^ 2 + ((E₄ : ℝ) / 2 ^ 73) ^ 2) ≤
          F ^ 2 := by
  unfold fluidBudgetHolds at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨hR, hsq⟩ := h
  have hτ : Nat.shiftLeft τ 49 = τ * 2 ^ 49 := Nat.shiftLeft_eq τ 49
  rw [hτ] at hR hsq
  have hle : 1000 * (τ * 2 ^ 49 + 3 * ε) ≤ 199 * 2 ^ 73 := by omega
  set R := 199 * 2 ^ 73 - 1000 * (τ * 2 ^ 49 + 3 * ε) with hR_def
  have hRr : (R : ℝ) = 199 * 2 ^ 73 - 1000 * ((τ : ℝ) * 2 ^ 49 + 3 * ε) := by
    rw [hR_def, Nat.cast_sub hle]
    push_cast
    ring
  refine ⟨(R : ℝ) / (1000 * 2 ^ 73), by positivity, ?_, ?_⟩
  · rw [hRr]
    field_simp
    ring
  · have hsq' : ((1000000 * (E₀ * E₀ + E₃ * E₃ + (E₅ * E₅ + 2 * (E₁ * E₁ + E₂ * E₂ + E₄ * E₄))) :
        ℕ) : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at hsq'
    have e : ((R : ℝ) / (1000 * 2 ^ 73)) ^ 2 = (R : ℝ) * R / (1000000 * 2 ^ 146) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have e2 : (((E₀ : ℝ) / 2 ^ 73) ^ 2 + ((E₃ : ℝ) / 2 ^ 73) ^ 2 + ((E₅ : ℝ) / 2 ^ 73) ^ 2 +
        2 * (((E₁ : ℝ) / 2 ^ 73) ^ 2 + ((E₂ : ℝ) / 2 ^ 73) ^ 2 + ((E₄ : ℝ) / 2 ^ 73) ^ 2)) *
          (1000000 * 2 ^ 146) =
        1000000 * ((E₀ : ℝ) * E₀ + E₃ * E₃ + (E₅ * E₅ + 2 * (E₁ * E₁ + E₂ * E₂ + E₄ * E₄))) := by
      field_simp
      ring
    rw [e2]
    exact hsq'

/-- The budget of an inner block. -/
theorem fluidInnerBudget_spec {p q : ℕ} (h : fluidInnerBudgetCheck p q = true) :
    fluidInnerField p q 0 ≤ 4 ∧ fluidInnerField p q 1 ≤ 5 ∧
      ∃ F : ℝ, 0 ≤ F ∧ (fluidInnerField p q 2 : ℝ) / 2 ^ 24 + 3 * (51 / 2 ^ 28) + F = 199 / 1000 ∧
        ((fluidInnerCellError p q 0 : ℝ) / 2 ^ 73) ^ 2 +
          ((fluidInnerCellError p q 3 : ℝ) / 2 ^ 73) ^ 2 +
          ((fluidInnerCellError p q 5 : ℝ) / 2 ^ 73) ^ 2 +
          2 * (((fluidInnerCellError p q 1 : ℝ) / 2 ^ 73) ^ 2 +
            ((fluidInnerCellError p q 2 : ℝ) / 2 ^ 73) ^ 2 +
            ((fluidInnerCellError p q 4 : ℝ) / 2 ^ 73) ^ 2) ≤ F ^ 2 := by
  unfold fluidInnerBudgetCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨ha, hA⟩, hc⟩, -⟩, hb⟩ := h
  obtain ⟨F, hF0, hF, hFro⟩ := fluidBudgetHolds_spec hb
  refine ⟨by omega, hc, F, hF0, ?_, hFro⟩
  have hε : ((Nat.mul 51 (2 ^ 45) : ℕ) : ℝ) / 2 ^ 73 = 51 / 2 ^ 28 := by
    rw [Nat.mul_eq]; push_cast; norm_num
  rw [← hF, hε]

/-- The budget of an outer block. -/
theorem fluidOuterBudget_spec {p q : ℕ} (h : fluidOuterBudgetCheck p q = true) :
    fluidOuterField p q 0 ≤ 3 ∧ fluidOuterField p q 1 ≤ 5 ∧
      ∃ F : ℝ, 0 ≤ F ∧ (fluidOuterField p q 2 : ℝ) / 2 ^ 24 + 3 * (16 / 2 ^ 28) + F = 199 / 1000 ∧
        ((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 0 : ℝ) /
            2 ^ 73) ^ 2 +
          ((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 3 : ℝ) /
            2 ^ 73) ^ 2 +
          ((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 5 : ℝ) /
            2 ^ 73) ^ 2 +
          2 * (((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 1 :
              ℝ) / 2 ^ 73) ^ 2 +
            ((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 2 : ℝ) /
              2 ^ 73) ^ 2 +
            ((fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 4 : ℝ) /
              2 ^ 73) ^ 2) ≤ F ^ 2 := by
  unfold fluidOuterBudgetCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨ha, hA⟩, hc⟩, -⟩, hb⟩ := h
  obtain ⟨F, hF0, hF, hFro⟩ := fluidBudgetHolds_spec hb
  refine ⟨by omega, hc, F, hF0, ?_, hFro⟩
  have hε : ((Nat.mul 16 (2 ^ 45) : ℕ) : ℝ) / 2 ^ 73 = 16 / 2 ^ 28 := by
    rw [Nat.mul_eq]; push_cast; norm_num
  rw [← hF, hε]

/-! ### Cell remainders of the compensation -/

/-- The cell remainder of entry `slot` of the compensation on the cells of block `(p, q)` with
exponents `a`, `c`. -/
theorem compensation_cellRemainder_le {p q a c : ℕ} (slot : Fin 6) (ha : a ≤ 5) (hc : c ≤ 5) :
    compensationMinimumRadialBound p q slot * ((2 : ℝ) ^ (5 - a) * (Real.pi / 4096)) ^ 2 / 8 +
      compensationMinimumAngularBound p q slot * ((2 : ℝ) ^ (5 - c) * (Real.pi / 4096)) ^ 2 / 8 ≤
        (compensationMinimumEntryError
          (Nat.max (compensationMinimumField p q (Nat.add 3 slot.val))
            (compensationMinimumField p (Nat.add q 1) (Nat.add 3 slot.val)))
          (Nat.max (compensationMinimumField p q (Nat.add 9 slot.val))
            (compensationMinimumField p (Nat.add q 1) (Nat.add 9 slot.val)))
          a c (compensationMinimumKt slot.val) (compensationMinimumKh slot.val) : ℝ) / 2 ^ 73 := by
  set bt := Nat.max (compensationMinimumField p q (3 + slot.val))
    (compensationMinimumField p (q + 1) (3 + slot.val))
  set bh := Nat.max (compensationMinimumField p q (9 + slot.val))
    (compensationMinimumField p (q + 1) (9 + slot.val))
  set M4 := publishedCompensation.radialDerivativeBudget slot 4
  set M22 := publishedCompensation.angularSecondDerivativeBudget slot 2
  set A4 := publishedCompensation.angularFourthBudget slot
  have hM4 : 0 ≤ M4 := publishedCompensation.radialDerivativeBudget_nonneg slot 4
  have hM22 : 0 ≤ M22 := publishedCompensation.angularSecondDerivativeBudget_nonneg slot 2
  have hA4 : 0 ≤ A4 := publishedCompensation.angularFourthBudget_nonneg slot
  have hKt := compensationMinimum_Kt slot
  have hKh := compensationMinimum_Kh slot
  have hπ := Real.pi_pos
  have hπ4 := compensationMinimum_pi_four
  have hR : compensationMinimumRadialBound p q slot * (Real.pi / 4096) ^ 2 / 8 =
      (4 * bt + 35) / 2 ^ 31 + Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) := by
    unfold compensationMinimumRadialBound
    field_simp
    ring
  have hA : compensationMinimumAngularBound p q slot * (Real.pi / 4096) ^ 2 / 8 =
      (4 * bh + 35) / 2 ^ 29 + Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) := by
    unfold compensationMinimumAngularBound
    field_simp
    ring
  have hE := compensationMinimumEntryError_cast (bt := bt) (bh := bh)
    (kt := compensationMinimumKt slot.val) (kh := compensationMinimumKh slot.val) ha hc
  simp only [Nat.add_eq] at hE ⊢
  have hcell : compensationMinimumRadialBound p q slot *
        ((2 : ℝ) ^ (5 - a) * (Real.pi / 4096)) ^ 2 / 8 +
      compensationMinimumAngularBound p q slot * ((2 : ℝ) ^ (5 - c) * (Real.pi / 4096)) ^ 2 / 8 =
      (2 ^ (5 - a)) ^ 2 * ((4 * bt + 35) / 2 ^ 31 +
        Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8)) +
      (2 ^ (5 - c)) ^ 2 * ((4 * bh + 35) / 2 ^ 29 +
        Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2)) := by
    rw [← hR, ← hA]
    ring
  have hK1 : Real.pi ^ 4 / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) ≤
      6235 * compensationMinimumKt slot.val / 2 ^ 57 := by
    have h0 : 0 ≤ 11 / 12 * M4 + M22 / 8 := by positivity
    calc _ ≤ (6235 / 64) / 2 ^ 51 * (11 / 12 * M4 + M22 / 8) := by gcongr
      _ ≤ (6235 / 64) / 2 ^ 51 * compensationMinimumKt slot.val := by gcongr
      _ = _ := by ring
  have hK2 : Real.pi ^ 4 / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) ≤
      6235 * compensationMinimumKh slot.val / 2 ^ 57 := by
    have h0 : 0 ≤ 11 / 48 * A4 + M22 / 2 := by positivity
    calc _ ≤ (6235 / 64) / 2 ^ 51 * (11 / 48 * A4 + M22 / 2) := by gcongr
      _ ≤ (6235 / 64) / 2 ^ 51 * compensationMinimumKh slot.val := by gcongr
      _ = _ := by ring
  rw [hcell, hE]
  gcongr

/-! ### Blocks -/

/-- Bilinear interpolation commutes with addition of the sampled functions. -/
theorem bilinearInterpolant_add (f g : ℝ → ℝ → ℝ) (a b c d x y : ℝ) :
    bilinearInterpolant (fun u w ↦ f u w + g u w) a b c d x y =
      bilinearInterpolant f a b c d x y + bilinearInterpolant g a b c d x y := by
  unfold bilinearInterpolant linearInterpolant
  ring

/-- The inner angular mesh `iπ/4096` maps to candidate radius coordinate `i/1408`. -/
theorem fluidInnerScale_node (i : ℕ) :
    fluidInnerScale * ((i : ℝ) * (Real.pi / 4096)) = (i : ℝ) / 1408 := by
  unfold fluidInnerScale
  field_simp
  ring

/-- The radial vertex `32 p + k 2 ^ (5 - a)` of a block lies in band `p` and is an even node. -/
private theorem inner_vertex_index {p k a : ℕ} (hp : p < 64) (ha : a ≤ 4) (hk : k ≤ 2 ^ a) :
    ((32 * p + k * 2 ^ (5 - a) < 2048 ∧ (32 * p + k * 2 ^ (5 - a)) / 32 = p) ∨
      ((32 * p + k * 2 ^ (5 - a)) % 32 = 0 ∧ 0 < 32 * p + k * 2 ^ (5 - a) ∧
        (32 * p + k * 2 ^ (5 - a)) / 32 - 1 = p)) ∧
    (32 * p + k * 2 ^ (5 - a) - 32 * p) % 2 ^ (5 - a) = 0 ∧
    (32 * p + k * 2 ^ (5 - a)) % 2 = 0 ∧ 32 * p + k * 2 ^ (5 - a) ≤ 2048 := by
  have hna : 2 ^ a * 2 ^ (5 - a) = 32 := by
    rw [← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hst2 : 2 ^ (5 - a) % 2 = 0 := by
    rw [show 5 - a = (4 - a) + 1 by omega, pow_succ]; simp
  have hle : k * 2 ^ (5 - a) ≤ 32 := by rw [← hna]; exact Nat.mul_le_mul_right _ hk
  refine ⟨?_, by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _, ?_, by omega⟩
  · rcases Nat.lt_or_ge k (2 ^ a) with h | h
    · have : k * 2 ^ (5 - a) < 32 := by
        rw [← hna]; exact Nat.mul_lt_mul_of_pos_right h (by positivity)
      left; omega
    · have hk' : k = 2 ^ a := le_antisymm hk h
      rw [hk', hna]
      right; omega
  · have : k * 2 ^ (5 - a) % 2 = 0 := by rw [Nat.mul_mod, hst2]; simp
    omega

/-- **Inner block bound.** On inner block `(p, q)` the quadratic form of `Q + S` is at least
`-(199 / 1000) |v| ^ 2`. -/
theorem fluidInner_block_quadForm_ge (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 1024, fluidInnerNodeCheck (2 * m) = true) {p q : ℕ} (hp : p < 64)
    (hq : q < 64) (hbud : fluidInnerBudgetCheck p q = true) {t θ : ℝ}
    (ht : t ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096)) ((32 * p + 32 : ℕ) * (Real.pi / 4096)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096)))
    (v : Fin 3 → ℝ) :
    -(199 / 1000) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * (publishedCompensation.normalizedEntry s t θ +
        fluidSymGrad s (Real.arctan (fluidInnerScale * t)) θ) := by
  obtain ⟨ha4, hc5, F', hF0, hFsum, hFrob⟩ := fluidInnerBudget_spec hbud
  set M : Fin 6 → ℝ → ℝ → ℝ := fun s u w ↦ publishedCompensation.normalizedEntry s u w +
    fluidSymGrad s (Real.arctan (fluidInnerScale * u)) w with hM
  -- the vertex bounds
  have hvertex : ∀ k' l', k' ≤ 2 ^ fluidInnerField p q 0 → l' ≤ 2 ^ fluidInnerField p q 1 →
      ∑ s, -symmetricSixWeight v s *
        M s (((32 * p + k' * 2 ^ (5 - fluidInnerField p q 0) : ℕ) : ℝ) * (Real.pi / 4096))
          (((32 * q + l' * 2 ^ (5 - fluidInnerField p q 1) : ℕ) : ℝ) * (Real.pi / 4096)) ≤
        ((fluidInnerField p q 2 : ℝ) / 2 ^ 24 + 3 * (51 / 2 ^ 28)) * ∑ a, v a ^ 2 := by
    intro k' l' hk' hl'
    obtain ⟨hband, hgrid, heven, hi⟩ := inner_vertex_index hp ha4 hk'
    have h := fluidInner_vertex_quadForm F hnodes hq hband (by omega) hc5 hgrid heven hi hl' v
    simp only [hM, fluidInnerScale_node]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith
  generalize ha_def : fluidInnerField p q 0 = a at *
  generalize hc_def : fluidInnerField p q 1 = c at *
  generalize fluidInnerField p q 2 = τ at *
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  have hst : (32 >>> a : ℕ) = 2 ^ (5 - a) := compensationMinimum_stride (by omega)
  have hsθ : (32 >>> c : ℕ) = 2 ^ (5 - c) := compensationMinimum_stride hc5
  have hna : 2 ^ a * 2 ^ (5 - a) = 32 := by
    rw [← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hnc : 2 ^ c * 2 ^ (5 - c) = 32 := by
    rw [← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  obtain ⟨k, hk, htk⟩ := compensationMinimum_exists_cell (x := t) (A := ((32 * p : ℕ) : ℝ))
    (n := 2 ^ a) (m := 2 ^ (5 - a)) hh (by positivity) (by positivity)
    ⟨by have := ht.1; push_cast at this ⊢; linarith,
      by have := ht.2; have e : ((2 ^ a : ℕ) : ℝ) * ((2 ^ (5 - a) : ℕ) : ℝ) = 32 := by
           exact_mod_cast hna
         push_cast at this e ⊢; rw [e]; linarith⟩
  obtain ⟨l, hl, hθl⟩ := compensationMinimum_exists_cell (x := θ) (A := ((32 * q : ℕ) : ℝ))
    (n := 2 ^ c) (m := 2 ^ (5 - c)) hh (by positivity) (by positivity)
    ⟨by have := hθ.1; push_cast at this ⊢; linarith,
      by have := hθ.2; have e : ((2 ^ c : ℕ) : ℝ) * ((2 ^ (5 - c) : ℕ) : ℝ) = 32 := by
           exact_mod_cast hnc
         push_cast at this e ⊢; rw [e]; linarith⟩
  set a₀ := ((32 * p + k * 2 ^ (5 - a) : ℕ) : ℝ) * (Real.pi / 4096)
  set b₀ := ((32 * p + (k + 1) * 2 ^ (5 - a) : ℕ) : ℝ) * (Real.pi / 4096)
  set c₀ := ((32 * q + l * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)
  set d₀ := ((32 * q + (l + 1) * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)
  have htk' : t ∈ Set.Icc a₀ b₀ := by
    simp only [a₀, b₀]; push_cast
    exact ⟨by have := htk.1; push_cast at this; linarith,
      by have := htk.2; push_cast at this; linarith⟩
  have hθl' : θ ∈ Set.Icc c₀ d₀ := by
    simp only [c₀, d₀]; push_cast
    exact ⟨by have := hθl.1; push_cast at this; linarith,
      by have := hθl.2; push_cast at this; linarith⟩
  have hba : b₀ = a₀ + (2 : ℝ) ^ (5 - a) * (Real.pi / 4096) := by
    simp only [a₀, b₀]; push_cast; ring
  have hdc : d₀ = c₀ + (2 : ℝ) ^ (5 - c) * (Real.pi / 4096) := by
    simp only [c₀, d₀]; push_cast; ring
  have hba' : b₀ - a₀ = (2 : ℝ) ^ (5 - a) * (Real.pi / 4096) := by rw [hba]; ring
  have hdc' : d₀ - c₀ = (2 : ℝ) ^ (5 - c) * (Real.pi / 4096) := by rw [hdc]; ring
  have hab : a₀ < b₀ := by
    have : (0 : ℝ) < 2 ^ (5 - a) * (Real.pi / 4096) := by positivity
    linarith
  have hcd : c₀ < d₀ := by
    have : (0 : ℝ) < 2 ^ (5 - c) * (Real.pi / 4096) := by positivity
    linarith
  have hk1 : (k + 1) * 2 ^ (5 - a) ≤ 32 := by rw [← hna]; exact Nat.mul_le_mul_right _ hk
  have hl1 : (l + 1) * 2 ^ (5 - c) ≤ 32 := by rw [← hnc]; exact Nat.mul_le_mul_right _ hl
  -- the cell lies in the block
  have hinT : ∀ u ∈ Set.Icc a₀ b₀, u ∈ Set.Icc ((32 * p : ℕ) * (Real.pi / 4096))
      ((32 * p + 32 : ℕ) * (Real.pi / 4096)) := by
    intro u hu
    have e1 : ((32 * p : ℕ) : ℝ) * (Real.pi / 4096) ≤ a₀ := by
      simp only [a₀]; gcongr; omega
    have e2 : b₀ ≤ ((32 * p + 32 : ℕ) : ℝ) * (Real.pi / 4096) := by
      simp only [b₀]; gcongr
    exact ⟨e1.trans hu.1, hu.2.trans e2⟩
  have hinΘ : ∀ w ∈ Set.Icc c₀ d₀, w ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096))
      ((32 * q + 32 : ℕ) * (Real.pi / 4096)) := by
    intro w hw
    have e1 : ((32 * q : ℕ) : ℝ) * (Real.pi / 4096) ≤ c₀ := by
      simp only [c₀]; gcongr; omega
    have e2 : d₀ ≤ ((32 * q + 32 : ℕ) : ℝ) * (Real.pi / 4096) := by
      simp only [d₀]; gcongr
    exact ⟨e1.trans hw.1, hw.2.trans e2⟩
  -- cell remainders
  set E : Fin 6 → ℝ := fun s ↦ M s t θ - bilinearInterpolant (M s) a₀ b₀ c₀ d₀ t θ
  have hE : ∀ s, |E s| ≤ (fluidInnerCellError p q s : ℝ) / 2 ^ 73 := by
    intro s
    have hQ := publishedCompensation.abs_sub_bilinearInterpolant_le_of_bounds s hab hcd
      (Dt := compensationMinimumRadialBound p q s) (Dh := compensationMinimumAngularBound p q s)
      (fun u hu w hw ↦ compensationMinimum_radial_block hp hq s (hinT u hu) (hinΘ w hw))
      (fun u hu w hw ↦ compensationMinimum_angular_block hp hq s (hinT u hu) (hinΘ w hw))
      htk' hθl'
    rw [hba', hdc'] at hQ
    have hQ' := hQ.trans (compensation_cellRemainder_le (p := p) (q := q) s (by omega) hc5)
    have hS := fluidInner_gradient_cell (a := a) (c := c) hp (by omega) hc5 s (t₀ := a₀) (θ₀ := c₀)
      (by simp only [a₀]; push_cast; gcongr; norm_num)
      (by rw [← hba]; simp only [b₀]; push_cast; gcongr
          have : ((k + 1) * 2 ^ (5 - a) : ℕ) ≤ 32 := hk1
          exact_mod_cast this)
      (by rw [← hba]; exact htk') (by rw [← hdc]; exact hθl')
    rw [← hba, ← hdc] at hS
    have hsplit : E s = (publishedCompensation.normalizedEntry s t θ - bilinearInterpolant
        (fun u w ↦ publishedCompensation.normalizedEntry s u w) a₀ b₀ c₀ d₀ t θ) +
        (fluidSymGrad s (Real.arctan (fluidInnerScale * t)) θ - bilinearInterpolant
          (fun u w ↦ fluidSymGrad s (Real.arctan (fluidInnerScale * u)) w) a₀ b₀ c₀ d₀ t θ) := by
      simp only [E, hM]
      rw [bilinearInterpolant_add]
      ring
    have hcast : (fluidInnerCellError p q s : ℝ) / 2 ^ 73 =
        (compensationMinimumEntryError
          (Nat.max (compensationMinimumField p q (Nat.add 3 s.val))
            (compensationMinimumField p (Nat.add q 1) (Nat.add 3 s.val)))
          (Nat.max (compensationMinimumField p q (Nat.add 9 s.val))
            (compensationMinimumField p (Nat.add q 1) (Nat.add 9 s.val)))
          a c (compensationMinimumKt s.val) (compensationMinimumKh s.val) : ℝ) / 2 ^ 73 +
        (fluidInnerGradientError p a c s : ℝ) / 2 ^ 73 := by
      rw [fluidInnerCellError, ha_def, hc_def, Nat.add_eq, Nat.cast_add, add_div]
    rw [hsplit, hcast]
    exact (abs_add_le _ _).trans (add_le_add hQ' hS)
  have hE2 : ∀ s, E s ^ 2 ≤ ((fluidInnerCellError p q s : ℝ) / 2 ^ 73) ^ 2 := fun s ↦
    sq_le_sq' (abs_le.mp (hE s)).1 (abs_le.mp (hE s)).2
  have hfro : ∑ a, ∑ b, symmetricMatrixFromSix E a b ^ 2 ≤ F' ^ 2 := by
    rw [sum_sq_symmetricMatrixFromSix]
    have h0 : E 0 ^ 2 ≤ ((fluidInnerCellError p q 0 : ℝ) / 2 ^ 73) ^ 2 := hE2 0
    have h1 : E 1 ^ 2 ≤ ((fluidInnerCellError p q 1 : ℝ) / 2 ^ 73) ^ 2 := hE2 1
    have h2 : E 2 ^ 2 ≤ ((fluidInnerCellError p q 2 : ℝ) / 2 ^ 73) ^ 2 := hE2 2
    have h3 : E 3 ^ 2 ≤ ((fluidInnerCellError p q 3 : ℝ) / 2 ^ 73) ^ 2 := hE2 3
    have h4 : E 4 ^ 2 ≤ ((fluidInnerCellError p q 4 : ℝ) / 2 ^ 73) ^ 2 := hE2 4
    have h5 : E 5 ^ 2 ≤ ((fluidInnerCellError p q 5 : ℝ) / 2 ^ 73) ^ 2 := hE2 5
    linarith
  have hrem := CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius hF0 hfro v
  rw [quadForm_symmetricMatrixFromSix_eq_sum] at hrem
  -- the interpolated form
  set T : ℝ := (τ : ℝ) / 2 ^ 24 + 3 * (51 / 2 ^ 28)
  have hbil : ∑ s, -symmetricSixWeight v s * bilinearInterpolant (M s) a₀ b₀ c₀ d₀ t θ ≤
      T * ∑ a, v a ^ 2 := by
    rw [bilinearInterpolant_linear_combination]
    exact bilinearInterpolant_le hab hcd htk' hθl' (hvertex k l hk.le hl.le)
      (hvertex k (l + 1) hk.le hl) (hvertex (k + 1) l hk hl.le) (hvertex (k + 1) (l + 1) hk hl)
  have hsplit : ∑ s, symmetricSixWeight v s * M s t θ =
      -(∑ s, -symmetricSixWeight v s * bilinearInterpolant (M s) a₀ b₀ c₀ d₀ t θ) +
      ∑ s, symmetricSixWeight v s * E s := by
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    ring
  have hgoal : ∑ s, symmetricSixWeight v s * (publishedCompensation.normalizedEntry s t θ +
      fluidSymGrad s (Real.arctan (fluidInnerScale * t)) θ) =
      ∑ s, symmetricSixWeight v s * M s t θ := rfl
  rw [hgoal, hsplit]
  have hrem' := (abs_le.mp hrem).1
  have hTF : T * ∑ a, v a ^ 2 + F' * ∑ a, v a ^ 2 = 199 / 1000 * ∑ a, v a ^ 2 := by
    rw [← add_mul, show T + F' = 199 / 1000 from hFsum]
  clear_value T
  linarith

/-- The radial vertex `32 p + k 2 ^ (5 - a)` of an outer block lies in band `p` and is a
multiple of `4`. -/
private theorem outer_vertex_index {p k a : ℕ} (hp : p < 22) (ha : a ≤ 3) (hk : k ≤ 2 ^ a) :
    ((32 * p + k * 2 ^ (5 - a) < 704 ∧ (32 * p + k * 2 ^ (5 - a)) / 32 = p) ∨
      ((32 * p + k * 2 ^ (5 - a)) % 32 = 0 ∧ 0 < 32 * p + k * 2 ^ (5 - a) ∧
        (32 * p + k * 2 ^ (5 - a)) / 32 - 1 = p)) ∧
    (32 * p + k * 2 ^ (5 - a) - 32 * p) % 2 ^ (5 - a) = 0 ∧
    (32 * p + k * 2 ^ (5 - a)) % 4 = 0 ∧ 32 * p + k * 2 ^ (5 - a) ≤ 704 := by
  have hna : 2 ^ a * 2 ^ (5 - a) = 32 := by
    rw [← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hst4 : 2 ^ (5 - a) % 4 = 0 := by
    rw [show 5 - a = (3 - a) + 2 by omega, pow_add]; simp
  have hle : k * 2 ^ (5 - a) ≤ 32 := by rw [← hna]; exact Nat.mul_le_mul_right _ hk
  refine ⟨?_, by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _, ?_, by omega⟩
  · rcases Nat.lt_or_ge k (2 ^ a) with h | h
    · have : k * 2 ^ (5 - a) < 32 := by
        rw [← hna]; exact Nat.mul_lt_mul_of_pos_right h (by positivity)
      left; omega
    · have hk' : k = 2 ^ a := le_antisymm hk h
      rw [hk', hna]
      right; omega
  · have : k * 2 ^ (5 - a) % 4 = 0 := by rw [Nat.mul_mod, hst4]; simp
    omega

/-- **Outer block bound.** On outer block `(p, q)` the quadratic form of `S` is at least
`-(199 / 1000) |v| ^ 2`. -/
theorem fluidOuter_block_quadForm_ge (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 176, fluidOuterNodeCheck (4 * m) = true) {p q : ℕ} (hp : p < 22)
    (hq : q < 64) (hbud : fluidOuterBudgetCheck p q = true) {u θ : ℝ}
    (hu : u ∈ Set.Icc (((32 * p : ℕ) : ℝ) * (1 / 1024)) (((32 * p + 32 : ℕ) : ℝ) * (1 / 1024)))
    (hθ : θ ∈ Set.Icc ((32 * q : ℕ) * (Real.pi / 4096)) ((32 * q + 32 : ℕ) * (Real.pi / 4096)))
    (v : Fin 3 → ℝ) :
    -(199 / 1000) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * fluidSymGrad s (Real.pi / 2 - Real.arctan u) θ := by
  obtain ⟨ha3, hc5, F', hF0, hFsum, hFrob⟩ := fluidOuterBudget_spec hbud
  set M : Fin 6 → ℝ → ℝ → ℝ := fun s x w ↦ fluidSymGrad s (Real.pi / 2 - Real.arctan x) w with hM
  have hvertex : ∀ k' l', k' ≤ 2 ^ fluidOuterField p q 0 → l' ≤ 2 ^ fluidOuterField p q 1 →
      ∑ s, -symmetricSixWeight v s *
        M s (((32 * p + k' * 2 ^ (5 - fluidOuterField p q 0) : ℕ) : ℝ) * (1 / 1024))
          (((32 * q + l' * 2 ^ (5 - fluidOuterField p q 1) : ℕ) : ℝ) * (Real.pi / 4096)) ≤
        ((fluidOuterField p q 2 : ℝ) / 2 ^ 24 + 3 * (16 / 2 ^ 28)) * ∑ a, v a ^ 2 := by
    intro k' l' hk' hl'
    obtain ⟨hband, hgrid, h4, hk⟩ := outer_vertex_index hp ha3 hk'
    have h := fluidOuter_vertex_quadForm F hnodes hq hband (by omega) hc5 hgrid h4 hk hl' v
    simp only [hM, mul_one_div]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith
  generalize ha_def : fluidOuterField p q 0 = a at *
  generalize hc_def : fluidOuterField p q 1 = c at *
  generalize fluidOuterField p q 2 = τ at *
  have hh : (0 : ℝ) < 1 / 1024 := by norm_num
  have hh' : (0 : ℝ) < Real.pi / 4096 := by positivity
  have hna : 2 ^ a * 2 ^ (5 - a) = 32 := by
    rw [← pow_add, show a + (5 - a) = 5 by omega]; norm_num
  have hnc : 2 ^ c * 2 ^ (5 - c) = 32 := by
    rw [← pow_add, show c + (5 - c) = 5 by omega]; norm_num
  obtain ⟨k, hk, huk⟩ := compensationMinimum_exists_cell (x := u) (A := ((32 * p : ℕ) : ℝ))
    (n := 2 ^ a) (m := 2 ^ (5 - a)) hh (by positivity) (by positivity)
    ⟨by have := hu.1; push_cast at this ⊢; linarith,
      by have := hu.2; have e : ((2 ^ a : ℕ) : ℝ) * ((2 ^ (5 - a) : ℕ) : ℝ) = 32 := by
           exact_mod_cast hna
         push_cast at this e ⊢; rw [e]; linarith⟩
  obtain ⟨l, hl, hθl⟩ := compensationMinimum_exists_cell (x := θ) (A := ((32 * q : ℕ) : ℝ))
    (n := 2 ^ c) (m := 2 ^ (5 - c)) hh' (by positivity) (by positivity)
    ⟨by have := hθ.1; push_cast at this ⊢; linarith,
      by have := hθ.2; have e : ((2 ^ c : ℕ) : ℝ) * ((2 ^ (5 - c) : ℕ) : ℝ) = 32 := by
           exact_mod_cast hnc
         push_cast at this e ⊢; rw [e]; linarith⟩
  set a₀ := ((32 * p + k * 2 ^ (5 - a) : ℕ) : ℝ) * (1 / 1024)
  set b₀ := ((32 * p + (k + 1) * 2 ^ (5 - a) : ℕ) : ℝ) * (1 / 1024)
  set c₀ := ((32 * q + l * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)
  set d₀ := ((32 * q + (l + 1) * 2 ^ (5 - c) : ℕ) : ℝ) * (Real.pi / 4096)
  have huk' : u ∈ Set.Icc a₀ b₀ := by
    simp only [a₀, b₀]; push_cast
    exact ⟨by have := huk.1; push_cast at this; linarith,
      by have := huk.2; push_cast at this; linarith⟩
  have hθl' : θ ∈ Set.Icc c₀ d₀ := by
    simp only [c₀, d₀]; push_cast
    exact ⟨by have := hθl.1; push_cast at this; linarith,
      by have := hθl.2; push_cast at this; linarith⟩
  have hba : b₀ = a₀ + (2 : ℝ) ^ (5 - a) / 1024 := by
    simp only [a₀, b₀]; push_cast; ring
  have hdc : d₀ = c₀ + (2 : ℝ) ^ (5 - c) * (Real.pi / 4096) := by
    simp only [c₀, d₀]; push_cast; ring
  have hab : a₀ < b₀ := by
    have : (0 : ℝ) < 2 ^ (5 - a) / 1024 := by positivity
    linarith
  have hcd : c₀ < d₀ := by
    have : (0 : ℝ) < 2 ^ (5 - c) * (Real.pi / 4096) := by positivity
    linarith
  have hk1 : (k + 1) * 2 ^ (5 - a) ≤ 32 := by rw [← hna]; exact Nat.mul_le_mul_right _ hk
  -- cell remainders
  set E : Fin 6 → ℝ := fun s ↦ M s u θ - bilinearInterpolant (M s) a₀ b₀ c₀ d₀ u θ
  have hE : ∀ s, |E s| ≤ (fluidOuterGradientError p a c s : ℝ) / 2 ^ 73 := by
    intro s
    have hS := fluidOuter_gradient_cell (a := a) (c := c) hp (by omega) hc5 s (u₀ := a₀)
      (θ₀ := c₀)
      (by simp only [a₀]; push_cast
          have : (0 : ℝ) ≤ (k : ℝ) * 2 ^ (5 - a) := by positivity
          linarith)
      (by rw [← hba]; simp only [b₀]; push_cast
          have : ((k + 1) * 2 ^ (5 - a) : ℕ) ≤ 32 := hk1
          have : ((k : ℝ) + 1) * 2 ^ (5 - a) ≤ 32 := by exact_mod_cast this
          linarith)
      (by rw [← hba]; exact huk') (by rw [← hdc]; exact hθl')
    rw [← hba, ← hdc] at hS
    exact hS
  have hfro : ∑ a, ∑ b, symmetricMatrixFromSix E a b ^ 2 ≤ F' ^ 2 := by
    rw [sum_sq_symmetricMatrixFromSix]
    have hE2 : ∀ s, E s ^ 2 ≤ ((fluidOuterGradientError p a c s : ℝ) / 2 ^ 73) ^ 2 :=
      fun s ↦ sq_le_sq' (abs_le.mp (hE s)).1 (abs_le.mp (hE s)).2
    have h0 : E 0 ^ 2 ≤ ((fluidOuterGradientError p a c 0 : ℝ) / 2 ^ 73) ^ 2 := hE2 0
    have h1 : E 1 ^ 2 ≤ ((fluidOuterGradientError p a c 1 : ℝ) / 2 ^ 73) ^ 2 := hE2 1
    have h2 : E 2 ^ 2 ≤ ((fluidOuterGradientError p a c 2 : ℝ) / 2 ^ 73) ^ 2 := hE2 2
    have h3 : E 3 ^ 2 ≤ ((fluidOuterGradientError p a c 3 : ℝ) / 2 ^ 73) ^ 2 := hE2 3
    have h4 : E 4 ^ 2 ≤ ((fluidOuterGradientError p a c 4 : ℝ) / 2 ^ 73) ^ 2 := hE2 4
    have h5 : E 5 ^ 2 ≤ ((fluidOuterGradientError p a c 5 : ℝ) / 2 ^ 73) ^ 2 := hE2 5
    linarith
  have hrem := CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius hF0 hfro v
  rw [quadForm_symmetricMatrixFromSix_eq_sum] at hrem
  set T : ℝ := (τ : ℝ) / 2 ^ 24 + 3 * (16 / 2 ^ 28)
  have hbil : ∑ s, -symmetricSixWeight v s * bilinearInterpolant (M s) a₀ b₀ c₀ d₀ u θ ≤
      T * ∑ a, v a ^ 2 := by
    rw [bilinearInterpolant_linear_combination]
    exact bilinearInterpolant_le hab hcd huk' hθl' (hvertex k l hk.le hl.le)
      (hvertex k (l + 1) hk.le hl) (hvertex (k + 1) l hk hl.le) (hvertex (k + 1) (l + 1) hk hl)
  have hsplit : ∑ s, symmetricSixWeight v s * M s u θ =
      -(∑ s, -symmetricSixWeight v s * bilinearInterpolant (M s) a₀ b₀ c₀ d₀ u θ) +
      ∑ s, symmetricSixWeight v s * E s := by
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [E]
    ring
  have hgoal : ∑ s, symmetricSixWeight v s * fluidSymGrad s (Real.pi / 2 - Real.arctan u) θ =
      ∑ s, symmetricSixWeight v s * M s u θ := rfl
  rw [hgoal, hsplit]
  have hrem' := (abs_le.mp hrem).1
  have hTF : T * ∑ a, v a ^ 2 + F' * ∑ a, v a ^ 2 = 199 / 1000 * ∑ a, v a ^ 2 := by
    rw [← add_mul, show T + F' = 199 / 1000 from hFsum]
  clear_value T
  linarith

/-! ### The quarter planes -/

/-- **Inside.** On `[0, π / 2] × [0, π / 2]` the quadratic form of `Q + S` at `β = arctan (κ t)`
is at least `-(199 / 1000) |v| ^ 2`. -/
theorem fluidInner_quadForm_ge (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 1024, fluidInnerNodeCheck (2 * m) = true)
    (hbud : ∀ p < 64, ∀ q < 64, fluidInnerBudgetCheck p q = true) {t θ : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    -(199 / 1000) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * (publishedCompensation.normalizedEntry s t θ +
        fluidSymGrad s (Real.arctan (fluidInnerScale * t)) θ) := by
  have hh : (0 : ℝ) < Real.pi / 4096 := by positivity
  obtain ⟨p, hp, htp⟩ := compensationMinimum_exists_cell (x := t) (A := 0) (n := 64) (m := 32) hh
    (by norm_num) (by norm_num) ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
  obtain ⟨q, hq, hθq⟩ := compensationMinimum_exists_cell (x := θ) (A := 0) (n := 64) (m := 32) hh
    (by norm_num) (by norm_num) ⟨by have := hθ.1; linarith, by have := hθ.2; linarith⟩
  refine fluidInner_block_quadForm_ge F hnodes hp hq (hbud p hp q hq) ⟨?_, ?_⟩ ⟨?_, ?_⟩ v
  · have := htp.1; push_cast; linarith
  · have := htp.2; push_cast; linarith
  · have := hθq.1; push_cast; linarith
  · have := hθq.2; push_cast; linarith

/-- **Outside.** On `[0, 11 / 16] × [0, π / 2]` the quadratic form of `S` at
`β = π / 2 - arctan u` is at least `-(199 / 1000) |v| ^ 2`. -/
theorem fluidOuter_quadForm_ge (F : FluidTableFacts)
    (hnodes : ∀ m ≤ 176, fluidOuterNodeCheck (4 * m) = true)
    (hbud : ∀ p < 22, ∀ q < 64, fluidOuterBudgetCheck p q = true) {u θ : ℝ}
    (hu : u ∈ Set.Icc 0 (11 / 16)) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (v : Fin 3 → ℝ) :
    -(199 / 1000) * ∑ a, v a ^ 2 ≤
      ∑ s, symmetricSixWeight v s * fluidSymGrad s (Real.pi / 2 - Real.arctan u) θ := by
  have hh : (0 : ℝ) < 1 / 1024 := by norm_num
  have hh' : (0 : ℝ) < Real.pi / 4096 := by positivity
  obtain ⟨p, hp, hup⟩ := compensationMinimum_exists_cell (x := u) (A := 0) (n := 22) (m := 32) hh
    (by norm_num) (by norm_num) ⟨by have := hu.1; linarith, by have := hu.2; linarith⟩
  obtain ⟨q, hq, hθq⟩ := compensationMinimum_exists_cell (x := θ) (A := 0) (n := 64) (m := 32)
    hh' (by norm_num) (by norm_num) ⟨by have := hθ.1; linarith, by have := hθ.2; linarith⟩
  refine fluidOuter_block_quadForm_ge F hnodes hp hq (hbud p hp q hq) ⟨?_, ?_⟩ ⟨?_, ?_⟩ v
  · have := hup.1; push_cast; linarith
  · have := hup.2; push_cast; linarith
  · have := hθq.1; push_cast; linarith
  · have := hθq.2; push_cast; linarith

end NavierStokes.SpectralProfile
