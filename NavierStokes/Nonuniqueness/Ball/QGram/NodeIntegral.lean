/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TrigVectors
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular integral at a node of the Gram kernel

For three two-sided trigonometric sums `u`, `m`, `v` (the last two two-sided)
`∫₀^π u m v sin θ dθ` is the triple sum `∑ u_j m_l v_n μ(j + l + n - K)` of the moments
`μ = trigMoment` of the type of the product, times the signs of the two products
(`integral_trigSum_mul_trigSum_mul_trigSum_mul_sin`). The first factor need not be two-sided,
and replacing the last factor by its two-sided part changes the triple sum by the triple sum of
the two parts that are not two-sided (`tripleSum_eq_symPart_add`): the sums of these parts
vanish, and the triple sum is symmetric in the outer factors.

At a node the pairing `∑_{I,J} ∫₀^π ψ^a_I (∑_i P_iI P_iJ) ψ^b_J sin θ dθ` of two fields
(`nodePairing`) is therefore the sum over the frame components of the rational form of the part
of `M_IJ = ∑_i P_iI P_iJ` paired with the cosine moments and `π / 2` times the form of the part
paired with the sine moments, with the field rows as they are, minus the same forms of the parts
of the field rows that are not two-sided (`nodePairing_eq_forms`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics

/-! ### Linear operations -/

/-- Centered trigonometric synthesis is additive in its coefficient row, with the same frequency
center and cosine or sine convention on both summands. -/
theorem trigSum_add (K : ℕ) (u v : ℕ → ℝ) (s : Bool) (θ : ℝ) :
    trigSum K (fun q ↦ u q + v q) s θ = trigSum K u s θ + trigSum K v s θ := by
  unfold trigSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ ↦ by ring

/-- A finite sum of coefficient rows can be synthesized term by term; all rows use the same centered
frequency window and trigonometric type. -/
theorem trigSum_sum {ι : Type*} (S : Finset ι) (K : ℕ) (f : ι → ℕ → ℝ) (s : Bool) (θ : ℝ) :
    trigSum K (fun q ↦ ∑ i ∈ S, f i q) s θ = ∑ i ∈ S, trigSum K (f i) s θ := by
  unfold trigSum
  simp_rw [sum_mul]
  exact sum_comm

/-- A scalar factor in a centered trigonometric sum can be absorbed into every coefficient without
changing its frequency window. -/
theorem const_mul_trigSum (c : ℝ) (K : ℕ) (v : ℕ → ℝ) (s : Bool) (θ : ℝ) :
    c * trigSum K v s θ = trigSum K (fun q ↦ c * v q) s θ := by
  unfold trigSum
  rw [mul_sum]
  exact sum_congr rfl fun q _ ↦ by ring

/-- A sum of type `b` as the sum over the types `τ` of the sums of type `τ` that are kept only
for `τ = b`. -/
theorem trigSum_eq_sum_bool (K : ℕ) (v : ℕ → ℝ) (b : Bool) (θ : ℝ) :
    trigSum K v b θ = ∑ τ : Bool, trigSum K (fun q ↦ if b = τ then v q else 0) τ θ := by
  rw [Fintype.sum_bool]
  cases b <;> simp [trigSum]

/-- Every finite centered cosine or sine sum is continuous, regardless of symmetry or bounds on its
coefficient row. -/
theorem continuous_trigSum (K : ℕ) (v : ℕ → ℝ) (s : Bool) : Continuous (trigSum K v s) := by
  unfold trigSum
  exact continuous_finsetSum _ fun q _ ↦ continuous_const.mul
    ((continuous_trigFun s).comp (continuous_const.mul continuous_id))

/-- Finite sums preserve the signed reflection symmetry about `K` when all summands have the same
trigonometric type. -/
theorem isTwoSided_sum {ι : Type*} (S : Finset ι) {K : ℕ} {s : Bool} {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, IsTwoSided K s (f i)) : IsTwoSided K s fun q ↦ ∑ i ∈ S, f i q := by
  intro q hq
  dsimp only
  rw [sum_congr rfl fun i hi ↦ h i hi q hq]
  split_ifs
  · exact sum_neg_distrib _
  · rfl

/-- Scaling preserves the signed reflection symmetry of a two-sided coefficient row. -/
theorem IsTwoSided.const_mul {K : ℕ} {s : Bool} {v : ℕ → ℝ} (hv : IsTwoSided K s v) (c : ℝ) :
    IsTwoSided K s fun q ↦ c * v q := by
  intro q hq
  dsimp only
  rw [hv q hq]
  split_ifs <;> ring

/-- A conditional coefficient row has the required reflection symmetry if its active branch does;
the inactive branch is identically zero. -/
theorem isTwoSided_ite {K : ℕ} {s : Bool} {v : ℕ → ℝ} (p : Prop) [Decidable p]
    (hv : p → IsTwoSided K s v) : IsTwoSided K s fun q ↦ if p then v q else 0 := by
  intro q hq
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact hv hp q hq
  · simp [hp]

/-! ### Two-sided parts -/

/-- The reflection `± v (2K - q)` of a vector, with the sign `-1` for sines. -/
def trigReflect (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) (q : ℕ) : ℝ :=
  if isSin then -v (2 * K - q) else v (2 * K - q)

/-- The two-sided part `(v q ± v (2K - q)) / 2` of a vector. -/
def symPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) (q : ℕ) : ℝ := (v q + trigReflect K isSin v q) / 2

/-- The part `(v q ∓ v (2K - q)) / 2` of a vector that is not two-sided. -/
def antiPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) (q : ℕ) : ℝ := (v q - trigReflect K isSin v q) / 2

/-- A vector of the reflection type opposite to `isSin`: its sum of type `isSin` vanishes. -/
def IsAntiTwoSided (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) : Prop :=
  ∀ q ≤ 2 * K, v (2 * K - q) = if isSin then v q else -v q

/-- Every coefficient splits into its reflection-compatible part and its reflection-opposite part.
This decomposition holds even outside the centered window. -/
theorem symPart_add_antiPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) (q : ℕ) :
    symPart K isSin v q + antiPart K isSin v q = v q := by
  unfold symPart antiPart; ring

/-- Averaging a row with its signed reflection gives the two-sided symmetry appropriate to its
cosine or sine synthesis. -/
theorem isTwoSided_symPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) :
    IsTwoSided K isSin (symPart K isSin v) := by
  intro q hq
  unfold symPart trigReflect
  rw [Nat.sub_sub_self hq]
  split_ifs <;> ring

/-- Subtracting the signed reflection gives the opposite symmetry, whose trigonometric synthesis
cancels in reflected pairs. -/
theorem isAntiTwoSided_antiPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) :
    IsAntiTwoSided K isSin (antiPart K isSin v) := by
  intro q hq
  unfold antiPart trigReflect
  rw [Nat.sub_sub_self hq]
  split_ifs <;> ring

/-- A row with the reflection symmetry opposite to its trigonometric type synthesizes to zero.
Pairing opposite frequencies also covers the central coefficient. -/
theorem trigSum_eq_zero_of_isAntiTwoSided {K : ℕ} {isSin : Bool} {w : ℕ → ℝ}
    (hw : IsAntiTwoSided K isSin w) (θ : ℝ) : trigSum K w isSin θ = 0 := by
  have h : ∑ q ∈ range (2 * K + 1), w q * trigFun isSin (trigArg K q θ) =
      ∑ q ∈ range (2 * K + 1), -(w q * trigFun isSin (trigArg K q θ)) := by
    conv_lhs => rw [← PDE.Analysis.sum_reflect_window K]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq' : q ≤ 2 * K := Nat.lt_succ_iff.mp (mem_range.mp hq)
    rw [hw q hq', trigArg_reflect hq']
    cases isSin <;> simp [trigFun, sin_neg, cos_neg]
  rw [sum_neg_distrib] at h
  unfold trigSum
  linarith

/-- A sum equals the sum of its two-sided part. -/
theorem trigSum_symPart (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) (θ : ℝ) :
    trigSum K (symPart K isSin v) isSin θ = trigSum K v isSin θ := by
  have h := trigSum_add K (symPart K isSin v) (antiPart K isSin v) isSin θ
  rw [trigSum_eq_zero_of_isAntiTwoSided (isAntiTwoSided_antiPart K isSin v), add_zero] at h
  rw [← h]
  congr 1
  funext q
  exact symPart_add_antiPart K isSin v q

/-! ### Triple products -/

/-- Testing a finite coefficient convolution against a row equals testing every pair of input
coefficients at their summed index. The output window contains every such index. -/
theorem sum_trigConv_mul (K K' : ℕ) (u v f : ℕ → ℝ) :
    ∑ Q ∈ range (2 * (K + K') + 1), trigConv K K' u v Q * f Q =
      ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1), u j * v l * f (j + l) := by
  unfold trigConv
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hj hl
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq (range (2 * (K + K') + 1)) (j + l), ite_eq_left (mem_range.mpr (by omega))]

/-- The triple sum `∑_{j, l, n} u_j m_l v_n μ_ρ (j + l + n - (K₁ + K₂ + K₃))` of three
two-sided vectors against the moments `μ_ρ = trigMoment ρ`. -/
def tripleSum (K₁ K₂ K₃ : ℕ) (u m v : ℕ → ℝ) (ρ : Bool) : ℝ :=
  ∑ j ∈ range (2 * K₁ + 1), ∑ l ∈ range (2 * K₂ + 1), ∑ n ∈ range (2 * K₃ + 1),
    u j * m l * v n * trigMoment ρ (((j + l + n : ℕ) : ℤ) - ((K₁ + K₂ + K₃ : ℕ) : ℤ))

/-- Testing two successive finite convolutions expands into a triple sum indexed by the sum of the
three input positions; no coefficient symmetry is required. -/
theorem sum_trigConv_trigConv_mul (K₁ K₂ K₃ : ℕ) (u m v f : ℕ → ℝ) :
    ∑ Q ∈ range (2 * (K₁ + K₂ + K₃) + 1),
        trigConv (K₁ + K₂) K₃ (trigConv K₁ K₂ u m) v Q * f Q =
      ∑ j ∈ range (2 * K₁ + 1), ∑ l ∈ range (2 * K₂ + 1), ∑ n ∈ range (2 * K₃ + 1),
        u j * m l * v n * f (j + l + n) := by
  rw [sum_trigConv_mul (K₁ + K₂) K₃]
  have h : ∀ c, ∑ n ∈ range (2 * K₃ + 1), trigConv K₁ K₂ u m c * v n * f (c + n) =
      trigConv K₁ K₂ u m c * ∑ n ∈ range (2 * K₃ + 1), v n * f (c + n) := fun c ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  simp_rw [h]
  rw [sum_trigConv_mul K₁ K₂ u m (fun c ↦ ∑ n ∈ range (2 * K₃ + 1), v n * f (c + n))]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ ↦ by ring

/-- **Integrals of triple products.** For a two-sided second factor of type `τ` and a two-sided
third factor of type `t`, the integral of the product of three trigonometric sums against
`sin θ` on `(0, π)` is the triple sum of the vectors against the moments of the type
`s xor τ xor t` of the product, with the signs of the two products. -/
theorem integral_trigSum_mul_trigSum_mul_trigSum_mul_sin {K₁ K₂ K₃ : ℕ} {s τ t : Bool}
    (u : ℕ → ℝ) {m v : ℕ → ℝ} (hm : IsTwoSided K₂ τ m) (hv : IsTwoSided K₃ t v) :
    ∫ θ in (0 : ℝ)..π, trigSum K₁ u s θ * trigSum K₂ m τ θ * trigSum K₃ v t θ * sin θ =
      trigSign s τ * trigSign (s != τ) t * tripleSum K₁ K₂ K₃ u m v ((s != τ) != t) := by
  have h : ∀ θ, trigSum K₁ u s θ * trigSum K₂ m τ θ * trigSum K₃ v t θ * sin θ =
      trigSign s τ * trigSign (s != τ) t * (trigSum (K₁ + K₂ + K₃)
        (trigConv (K₁ + K₂) K₃ (trigConv K₁ K₂ u m) v) ((s != τ) != t) θ * sin θ) := fun θ ↦ by
    rw [trigSum_mul_trigSum hm, mul_assoc (trigSign s τ), trigSum_mul_trigSum hv]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_trigSum_mul_sin, tripleSum,
    sum_trigConv_trigConv_mul]

/-- The cosine/sine product sign is always nonzero, so it can be cancelled when passing from an
integral identity to a coefficient identity. -/
theorem trigSign_ne_zero (s t : Bool) : trigSign s t ≠ 0 := by
  unfold trigSign; split_ifs <;> norm_num

/-- The trigonometric type of a triple product is unchanged when the outer factors are exchanged. -/
theorem bne_bne_comm (s τ t : Bool) : ((s != τ) != t) = ((t != τ) != s) := by
  cases s <;> cases τ <;> cases t <;> rfl

/-- The triple sum is symmetric in the outer factors. -/
theorem tripleSum_swap (K₁ K₂ K₃ : ℕ) (u m v : ℕ → ℝ) (ρ : Bool) :
    tripleSum K₁ K₂ K₃ u m v ρ = tripleSum K₃ K₂ K₁ v m u ρ := by
  unfold tripleSum
  rw [show K₃ + K₂ + K₁ = K₁ + K₂ + K₃ by ring]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [show n + l + j = j + l + n by ring]
  ring

/-- The moment pairing of three coefficient rows is additive in the first row. The supplied
decomposition holds at every index, including the centered window. -/
theorem tripleSum_add_left {K₁ K₂ K₃ : ℕ} {u u₁ u₂ : ℕ → ℝ} (m v : ℕ → ℝ) (ρ : Bool)
    (h : ∀ q, u q = u₁ q + u₂ q) :
    tripleSum K₁ K₂ K₃ u m v ρ = tripleSum K₁ K₂ K₃ u₁ m v ρ + tripleSum K₁ K₂ K₃ u₂ m v ρ := by
  unfold tripleSum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [h j]
  ring

/-- The moment pairing of three coefficient rows is additive in the last row, with the frequency
windows and moment type fixed. -/
theorem tripleSum_add_right {K₁ K₂ K₃ : ℕ} (u m : ℕ → ℝ) {v v₁ v₂ : ℕ → ℝ} (ρ : Bool)
    (h : ∀ q, v q = v₁ q + v₂ q) :
    tripleSum K₁ K₂ K₃ u m v ρ = tripleSum K₁ K₂ K₃ u m v₁ ρ + tripleSum K₁ K₂ K₃ u m v₂ ρ := by
  unfold tripleSum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [h n]
  ring

/-- A reflection-opposite first row has zero moment pairing with two reflection-compatible rows of
the matching types. Its trigonometric sum vanishes, and the product signs are invertible. -/
theorem tripleSum_eq_zero_of_isAntiTwoSided {K₁ K₂ K₃ : ℕ} {s τ t : Bool} {w m v : ℕ → ℝ}
    (hw : IsAntiTwoSided K₁ s w) (hm : IsTwoSided K₂ τ m) (hv : IsTwoSided K₃ t v) :
    tripleSum K₁ K₂ K₃ w m v ((s != τ) != t) = 0 := by
  have h := integral_trigSum_mul_trigSum_mul_trigSum_mul_sin (K₁ := K₁) (s := s) w hm hv
  simp only [trigSum_eq_zero_of_isAntiTwoSided hw, zero_mul,
    intervalIntegral.integral_zero] at h
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact absurd h1 (mul_ne_zero (trigSign_ne_zero _ _) (trigSign_ne_zero _ _))
  · exact h1

/-- **Two-sided parts of the outer factors.** For a two-sided middle factor, replacing the last
factor by its two-sided part changes the triple sum by the triple sum of the parts of the outer
factors that are not two-sided. -/
theorem tripleSum_eq_symPart_add (K₁ K₂ K₃ : ℕ) {s τ t : Bool} (u : ℕ → ℝ) {m : ℕ → ℝ}
    (v : ℕ → ℝ) (hm : IsTwoSided K₂ τ m) :
    tripleSum K₁ K₂ K₃ u m v ((s != τ) != t) =
      tripleSum K₁ K₂ K₃ u m (symPart K₃ t v) ((s != τ) != t) +
        tripleSum K₁ K₂ K₃ (antiPart K₁ s u) m (antiPart K₃ t v) ((s != τ) != t) := by
  have h0 : tripleSum K₁ K₂ K₃ (symPart K₁ s u) m (antiPart K₃ t v) ((s != τ) != t) = 0 := by
    rw [tripleSum_swap, bne_bne_comm]
    exact tripleSum_eq_zero_of_isAntiTwoSided (isAntiTwoSided_antiPart K₃ t v) hm
      (isTwoSided_symPart K₁ s u)
  rw [tripleSum_add_right u m (v₁ := symPart K₃ t v) (v₂ := antiPart K₃ t v) _
      fun q ↦ (symPart_add_antiPart K₃ t v q).symm,
    tripleSum_add_left (u₁ := symPart K₁ s u) (u₂ := antiPart K₁ s u) m (antiPart K₃ t v) _
      fun q ↦ (symPart_add_antiPart K₁ s u q).symm, h0, zero_add]

/-! ### The node -/

/-- The frame component `I` of a field row (`199` slots on the grid `2 ^ (-56)`) on the line. -/
def fieldReal (p : Fin 3 → ℕ → ℤ) (I : Fin 3) (q : ℕ) : ℝ := (p I q : ℝ) / 2 ^ 56

/-- The frame component `I` of a field row as a trigonometric sum. -/
def fieldTrig (p : Fin 3 → ℕ → ℤ) (I : Fin 3) (θ : ℝ) : ℝ :=
  trigSum 99 (fieldReal p I) (compIsSin I) θ

/-- The doubled entry row `s` (`601` slots on the grid `2 ^ (-52)`) on the line. -/
def entryReal (Qc : Fin 6 → ℕ → ℤ) (s : Fin 6) (x : ℕ) : ℝ := (Qc s x : ℝ) / 2 ^ 52

/-- The doubled entry row `s` as a trigonometric sum. -/
def entryTrig (Qc : Fin 6 → ℕ → ℤ) (s : Fin 6) (θ : ℝ) : ℝ :=
  trigSum 300 (entryReal Qc s) (entryIsSin s) θ

/-- The pairing `∑_{I, J} ∫₀^π ψ^a_I (∑_i P_iI P_iJ) ψ^b_J sin θ dθ` of the field rows `pa`,
`pb` with the doubled entry rows `P` at a node. -/
def nodePairing (Qc : Fin 6 → ℕ → ℤ) (pa pb : Fin 3 → ℕ → ℤ) : ℝ :=
  ∑ I : Fin 3, ∑ J : Fin 3, ∫ θ in (0 : ℝ)..π, fieldTrig pa I θ *
    (∑ i : Fin 3, entryTrig Qc (compensationSlot i I) θ * entryTrig Qc (compensationSlot i J) θ) *
      fieldTrig pb J θ * sin θ

/-- The coefficients of the part of type `τ` of `M_IJ` (`1201` slots, grid `2 ^ (-104)`) on the
line. -/
def mReal (Qc : Fin 6 → ℕ → ℤ) (τ : Bool) (I J : Fin 3) (x : ℕ) : ℝ :=
  (mCoeff Qc I J τ x : ℝ) / 2 ^ 104

/-- The type of the product `P_iI P_iJ`. -/
def entryType (I J i : Fin 3) : Bool :=
  entryIsSin (compensationSlot i I) != entryIsSin (compensationSlot i J)

/-- The coefficients of the product `P_iI P_iJ` as a two-sided sum, with its sign. -/
def entryProd (Qc : Fin 6 → ℕ → ℤ) (I J i : Fin 3) (x : ℕ) : ℝ :=
  trigSign (entryIsSin (compensationSlot i I)) (entryIsSin (compensationSlot i J)) *
    trigConv 300 300 (entryReal Qc (compensationSlot i I)) (entryReal Qc (compensationSlot i J)) x

/-- The real product sign used by trigonometric synthesis agrees with the integer sign used by the
packed kernel. -/
theorem trigSign_eq_zSign (s t : Bool) : trigSign s t = (zSign s t : ℝ) := by
  cases s <;> cases t <;> simp [trigSign, zSign]

/-- The kernel sign for a field component, a matrix type and a second component is the product of
the two corresponding real trigonometric multiplication signs. -/
theorem tripleSign_eq (I J : Fin 3) (τ : Bool) :
    (tripleSign I J τ : ℝ) =
      trigSign (compIsSin I) τ * trigSign (compIsSin I != τ) (compIsSin J) := by
  unfold tripleSign
  push_cast
  rw [trigSign_eq_zSign, trigSign_eq_zSign]

/-- Every real cast of a kernel triple-product sign has absolute value one, so it does not amplify
an error estimate. -/
theorem abs_tripleSign_real (I J : Fin 3) (τ : Bool) : |(tripleSign I J τ : ℝ)| = 1 := by
  have h := abs_tripleSign I J τ
  rw [← Int.cast_abs, h, Int.cast_one]

/-- Convolving two 601-slot entry rows at 52 fractional bits agrees with their integer convolution
divided by `2^104`. This identity precedes any rounding of the product. -/
theorem trigConv_entryReal (Qc : Fin 6 → ℕ → ℤ) (s t : Fin 6) (x : ℕ) :
    trigConv 300 300 (entryReal Qc s) (entryReal Qc t) x =
      (zConv 601 601 (Qc s) (Qc t) x : ℝ) / 2 ^ 104 := by
  unfold trigConv zConv entryReal
  rw [show 2 * 300 + 1 = 601 from rfl]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

/-- The matrix-product row of type `τ` is the sum of the three signed entry convolutions of that
type; components of the opposite type contribute zero. -/
theorem mReal_eq (Qc : Fin 6 → ℕ → ℤ) (τ : Bool) (I J : Fin 3) (x : ℕ) :
    mReal Qc τ I J x = ∑ i : Fin 3, if entryType I J i = τ then entryProd Qc I J i x else 0 := by
  unfold mReal mCoeff
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold entryType entryProd
  split_ifs
  · rw [trigConv_entryReal, trigSign_eq_zSign]
    ring
  · simp

section TwoSided

variable {Qc : Fin 6 → ℕ → ℤ}

/-- Dividing entry numerators by `2^52` preserves their signed reflection symmetry about slot 300.
-/
theorem isTwoSided_entryReal (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (s : Fin 6) : IsTwoSided 300 (entryIsSin s) (entryReal Qc s) := by
  intro q hq
  have h := hQ s q hq
  dsimp only at h
  unfold entryReal
  rw [h]
  split_ifs <;> ring

/-- The exact product rows inherit reflection symmetry about slot 600 from the two-sided entry rows,
separately for their cosine and sine types. -/
theorem isTwoSided_mReal (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (τ : Bool) (I J : Fin 3) : IsTwoSided 600 τ (mReal Qc τ I J) := by
  have h : mReal Qc τ I J = fun x ↦
      ∑ i : Fin 3, if entryType I J i = τ then entryProd Qc I J i x else 0 :=
    funext (mReal_eq Qc τ I J)
  rw [h]
  refine isTwoSided_sum _ fun i _ ↦ isTwoSided_ite _ fun hτ ↦ ?_
  have := (isTwoSided_trigConv (isTwoSided_entryReal hQ (compensationSlot i I))
    (isTwoSided_entryReal hQ (compensationSlot i J))).const_mul
      (trigSign (entryIsSin (compensationSlot i I)) (entryIsSin (compensationSlot i J)))
  rw [show (300 + 300 : ℕ) = 600 from rfl] at this
  unfold entryType at hτ
  rw [hτ] at this
  exact this

/-- A product of two two-sided entry sums is synthesized by their signed convolution, centered at
600 and with the product trigonometric type. -/
theorem entryTrig_mul_entryTrig (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (I J i : Fin 3) (θ : ℝ) :
    entryTrig Qc (compensationSlot i I) θ * entryTrig Qc (compensationSlot i J) θ =
      trigSum 600 (entryProd Qc I J i) (entryType I J i) θ := by
  unfold entryTrig
  rw [trigSum_mul_trigSum (isTwoSided_entryReal hQ _), show (300 + 300 : ℕ) = 600 from rfl,
    const_mul_trigSum]
  rfl

/-- The products of the entries summed over `i` are the parts of `M_IJ` of the two types. -/
theorem sum_entryTrig_mul (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (I J : Fin 3) (θ : ℝ) :
    ∑ i : Fin 3, entryTrig Qc (compensationSlot i I) θ * entryTrig Qc (compensationSlot i J) θ =
      ∑ τ : Bool, trigSum 600 (mReal Qc τ I J) τ θ := by
  have h : ∀ τ, mReal Qc τ I J = fun x ↦
      ∑ i : Fin 3, if entryType I J i = τ then entryProd Qc I J i x else 0 :=
    fun τ ↦ funext (mReal_eq Qc τ I J)
  simp_rw [h, trigSum_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [entryTrig_mul_entryTrig hQ, trigSum_eq_sum_bool]

/-- Each synthesized frame component of a field row is continuous, which supplies integrability of
its products on the angular interval. -/
theorem continuous_fieldTrig (p : Fin 3 → ℕ → ℤ) (I : Fin 3) : Continuous (fieldTrig p I) :=
  continuous_trigSum _ _ _

/-- **The pairing as triple sums.** -/
theorem nodePairing_eq (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ))
    (pa pb : Fin 3 → ℕ → ℤ) :
    nodePairing Qc pa pb = ∑ I : Fin 3, ∑ J : Fin 3, ∑ τ : Bool,
      trigSign (compIsSin I) τ * trigSign (compIsSin I != τ) (compIsSin J) *
        tripleSum 99 600 99 (fieldReal pa I) (mReal Qc τ I J)
          (symPart 99 (compIsSin J) (fieldReal pb J)) ((compIsSin I != τ) != compIsSin J) := by
  unfold nodePairing
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  have h : ∀ θ, fieldTrig pa I θ * (∑ i : Fin 3, entryTrig Qc (compensationSlot i I) θ *
      entryTrig Qc (compensationSlot i J) θ) * fieldTrig pb J θ * sin θ =
      ∑ τ : Bool, trigSum 99 (fieldReal pa I) (compIsSin I) θ * trigSum 600 (mReal Qc τ I J) τ θ *
        trigSum 99 (symPart 99 (compIsSin J) (fieldReal pb J)) (compIsSin J) θ * sin θ :=
    fun θ ↦ by
      rw [sum_entryTrig_mul hQ, trigSum_symPart, mul_sum, sum_mul, sum_mul]
      rfl
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun τ _ ↦ integral_trigSum_mul_trigSum_mul_trigSum_mul_sin _
      (isTwoSided_mReal hQ τ I J) (isTwoSided_symPart 99 _ _)
  · intro τ _
    exact ((((continuous_trigSum _ _ _).mul (continuous_trigSum _ _ _)).mul
      (continuous_trigSum _ _ _)).mul continuous_sin).intervalIntegrable _ _

end TwoSided

/-! ### The rational and the `π` forms -/

/-- The cosine moment `∫₀^π cos ((k - 798) θ) sin θ dθ` at slot `k` of the moment row. -/
def nodeMoment (k : ℕ) : ℝ := trigMoment false ((k : ℤ) - 798)

/-- The rational form `∑_{q, n} a_q v_n ∑_l m_l μ(1596 - q - n - l)` of rows of `199`, `1201`
and `199` slots, in the order of the kernel. -/
def ratForm (a m v : ℕ → ℝ) : ℝ :=
  ∑ q ∈ range 199, ∑ n ∈ range 199, a q * v n *
    ∑ l ∈ range 1201, m l * nodeMoment (1596 - q - n - l)

/-- The form `∑_{q, n} a_q v_n (m_{799 - q - n} - m_{797 - q - n})` multiplying `π / 2`. -/
def piForm (a m v : ℕ → ℝ) : ℝ :=
  ∑ q ∈ range 199, ∑ n ∈ range 199, a q * v n * (m (799 - q - n) - m (797 - q - n))

/-- Cosine moments are even in their integer frequency, allowing the kernel to reverse the
moment-row index. -/
theorem trigMoment_false_neg (k : ℤ) : trigMoment false (-k) = trigMoment false k := by
  unfold trigMoment
  simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.cast_neg, neg_sq]

/-- For the 199 by 1,201 by 199 coefficient windows, the cosine moment triple sum is exactly the
rational form used by the kernel. Evenness of the moments reverses the total index. -/
theorem tripleSum_false (a m v : ℕ → ℝ) : tripleSum 99 600 99 a m v false = ratForm a m v := by
  unfold tripleSum ratForm
  rw [show 2 * 99 + 1 = 199 from rfl, show 2 * 600 + 1 = 1201 from rfl]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [mem_range] at hq hn hl
  have hk : (((1596 - q - n - l : ℕ) : ℤ) - 798) =
      -(((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ)) := by omega
  rw [nodeMoment, hk, trigMoment_false_neg]
  ring

/-- The sine moment in the centered triple product is supported only at frequencies `1` and `-1`.
For field positions below 199 these occur at matrix positions `799-q-n` and `797-q-n`, with
opposite signs. -/
theorem trigMoment_true_eq {q n l : ℕ} (hq : q < 199) (hn : n < 199) :
    trigMoment true (((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ)) =
      π / 2 * ((if l = 799 - q - n then 1 else 0) - (if l = 797 - q - n then 1 else 0)) := by
  unfold trigMoment
  simp only [↓reduceIte]
  rcases (by omega : l = 799 - q - n ∨ l = 797 - q - n ∨ (l ≠ 799 - q - n ∧ l ≠ 797 - q - n))
    with h | h | ⟨h1, h2⟩
  · have e1 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) = 1 := by omega
    have e2 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) ≠ -1 := by omega
    have h2 : l ≠ 797 - q - n := by omega
    rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left h, ite_eq_right h2]
    ring
  · have e1 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) ≠ 1 := by omega
    have e2 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) = -1 := by omega
    have h1 : l ≠ 799 - q - n := by omega
    rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right h1, ite_eq_left h]
    ring
  · have e1 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) ≠ 1 := by omega
    have e2 : ((q + l + n : ℕ) : ℤ) - ((99 + 600 + 99 : ℕ) : ℤ) ≠ -1 := by omega
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right h1, ite_eq_right h2]
    ring

/-- For the kernel coefficient windows, the sine moment triple sum reduces to `π/2` times the
difference of two selected matrix coefficients. -/
theorem tripleSum_true (a m v : ℕ → ℝ) :
    tripleSum 99 600 99 a m v true = π / 2 * piForm a m v := by
  unfold tripleSum piForm
  rw [show 2 * 99 + 1 = 199 from rfl, show 2 * 600 + 1 = 1201 from rfl, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mem_range] at hq hn
  rw [sum_congr rfl fun l _ ↦ by rw [trigMoment_true_eq hq hn]]
  simp_rw [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  ring

/-- The matrix type selected by `ratType` makes the full field-matrix-field product a cosine type,
hence gives the rational moment contribution. -/
theorem ratType_rho (I J : Fin 3) :
    ((compIsSin I != ratType I J) != compIsSin J) = false := by
  unfold ratType; cases compIsSin I <;> cases compIsSin J <;> rfl

/-- The matrix type opposite to `ratType` makes the full field-matrix-field product a sine type,
hence gives the contribution proportional to `π/2`. -/
theorem ratType_rho' (I J : Fin 3) :
    ((compIsSin I != !ratType I J) != compIsSin J) = true := by
  unfold ratType; cases compIsSin I <;> cases compIsSin J <;> rfl

/-- A sum over the two trigonometric types can be ordered starting with either chosen type, followed
by its complement. -/
theorem sum_bool_split (r : Bool) (g : Bool → ℝ) : ∑ τ : Bool, g τ = g r + g (!r) := by
  cases r <;> simp [add_comm]

/-- **The pairing in the forms of the kernel.** The pairing is the sum over the frame components
of the rational form and `π / 2` times the `π` form of the field rows as they are, minus the
same forms of their parts that are not two-sided. -/
theorem nodePairing_eq_forms {Qc : Fin 6 → ℕ → ℤ}
    (hQ : ∀ s, IsTwoSided 300 (entryIsSin s) fun x ↦ (Qc s x : ℝ)) (pa pb : Fin 3 → ℕ → ℤ) :
    nodePairing Qc pa pb = ∑ I : Fin 3, ∑ J : Fin 3,
      ((tripleSign I J (ratType I J) : ℝ) *
          (ratForm (fieldReal pa I) (mReal Qc (ratType I J) I J) (fieldReal pb J) -
            ratForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (ratType I J) I J)
              (antiPart 99 (compIsSin J) (fieldReal pb J))) +
        (tripleSign I J (!ratType I J) : ℝ) * (π / 2) *
          (piForm (fieldReal pa I) (mReal Qc (!ratType I J) I J) (fieldReal pb J) -
            piForm (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc (!ratType I J) I J)
              (antiPart 99 (compIsSin J) (fieldReal pb J)))) := by
  rw [nodePairing_eq hQ]
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  have key : ∀ τ : Bool, tripleSum 99 600 99 (fieldReal pa I) (mReal Qc τ I J)
      (symPart 99 (compIsSin J) (fieldReal pb J)) ((compIsSin I != τ) != compIsSin J) =
      tripleSum 99 600 99 (fieldReal pa I) (mReal Qc τ I J) (fieldReal pb J)
        ((compIsSin I != τ) != compIsSin J) -
      tripleSum 99 600 99 (antiPart 99 (compIsSin I) (fieldReal pa I)) (mReal Qc τ I J)
        (antiPart 99 (compIsSin J) (fieldReal pb J)) ((compIsSin I != τ) != compIsSin J) :=
    fun τ ↦ by
      rw [tripleSum_eq_symPart_add 99 600 99 (fieldReal pa I) (fieldReal pb J)
        (isTwoSided_mReal hQ τ I J)]
      ring
  rw [sum_bool_split (ratType I J), key, key, ratType_rho, ratType_rho', tripleSum_false,
    tripleSum_false, tripleSum_true, tripleSum_true, tripleSign_eq, tripleSign_eq]
  ring

end NavierStokes.Nonuniqueness.Ball
