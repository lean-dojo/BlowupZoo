/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyGram
public import NavierStokes.Nonuniqueness.Determinant.EnergyLinear

/-!
# The energy node sums from the kernel sums

For an energy kernel that encodes fields `B a` (`EnergyKernel.Sound`), every Gram value at a node
is within `gramErr X XE εν` of its sine-rule pairing, where `X = √(q R) / 2^e` bounds the scaled
rows of square sums at most `R` and `XE` bounds the `ℓ¹` distances `xiErr`
(`abs_gram_sub_le`). Summed over the nine gradient programs and the three mass programs
(`abs_gradientTerms_sub_le`, `abs_massTerms_sub_le`) and over the `β` nodes with the trapezoid
weights, the energy node sums `gradientNodeSum + c massNodeSum` of two fields are within
`π/2 (27/(4 s²) + 3c) gramErr X XE εν` of the weighted kernel sums of their pair
(`abs_energyNodeSum_sub_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank FiniteRank.OddCoefficients
open CAS.Analysis

variable {M L : ℕ}

/-- The node-independent absolute-mass allowance for a scalar energy row is nonnegative, for every
program and precision. -/
theorem xiErr_nonneg (B : OddCoefficients M L) (comp q qK : ℕ) : 0 ≤ xiErr B comp q qK := by
  unfold xiErr
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  refine sum_nonneg fun l _ ↦ mul_nonneg (EnergyKernel.stageBound_nonneg _ _ _) ?_
  have : 0 ≤ famNorm L q y.2 l := sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- The per-node error of one Gram value: rows within `ℓ¹` distance `XE` of rows of `ℓ¹` norm at
most `X`, moments within `εν`. -/
def gramErr (X XE εν : ℝ) : ℝ := XE * (X + XE) + X * XE + εν * X ^ 2

namespace EnergyKernel

/-- An energy kernel whose slot bounds hold and which encodes the fields `B` at `2^P`, the angular
rows at `2^{qK}` and the moments within `εν` at `2^{r₀}`. -/
structure Sound (K : EnergyKernel) (B : ℕ → OddCoefficients M L) (P qK r₀ : ℕ) (εν : ℝ) :
    Prop where
  /-- Some data, angular-row and off-central-moment bounds make every packed energy step exact. -/
  valid : ∃ Dmax Kmax Nmax, K.Valid Dmax Kmax Nmax
  /-- The data slots encode the odd-field source coefficients exactly at scale `2^P`. -/
  data : K.DataSpec B P
  /-- The angular family slots have error at most one at scale `2^qK`. -/
  rows : K.RowsSpec (L := L) qK
  /-- The stored angular rows preserve exact zeros, frequency parity and reflection signs. -/
  shape : K.Shape L
  /-- At even index sums, the moment weights have error at most `εν` after division by `2^r₀`. -/
  moment : K.MomentSpec L r₀ εν
  /-- The moment error allowance is nonnegative. -/
  hεν : 0 ≤ εν
  /-- The `β` quadrature mesh has a positive number of subintervals. -/
  hN : 0 < K.N
  /-- The literal encodes `trigTable N 62` exactly in 64-bit cosine and sine slots. -/
  trig : StoredTrig K.N K.lit

variable {K : EnergyKernel} {B : ℕ → OddCoefficients M L} {P qK r₀ : ℕ} {εν : ℝ}

/-- One Gram value at a node, with a uniform bound `XE` of the row distances. -/
theorem abs_gram_sub_le (hK : K.Sound B P qK r₀ εν) {a b : ℕ} (ha : a < K.F) (hb : b < K.F)
    {comp : ℕ} (hc : comp < 12) (j : ℕ) {isCos : Bool}
    (hsign : cond isCos (1 : ℝ) (-1) = energySign comp) {R XE : ℝ}
    (hRa : (energySign comp * K.selfGram a comp j : ℝ) ≤ R)
    (hRb : (energySign comp * K.selfGram b comp j : ℝ) ≤ R)
    (hXa : xiErr (B a) comp K.q qK ≤ XE) (hXb : xiErr (B b) comp K.q qK ≤ XE) :
    |laurentGram isCos (2 * L) (energyCore (B a) comp (j * Real.pi / (2 * K.N)))
        (energyCore (B b) comp (j * Real.pi / (2 * K.N))) -
      energySign comp * K.gram a b comp j / 2 ^ (2 * (62 + P + qK) + r₀)| ≤
      gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν := by
  obtain ⟨Dmax, Kmax, Nmax, hV⟩ := hK.valid
  refine (abs_laurentGram_sub_gram_le hV hK.data hK.rows hK.shape hK.moment hK.hεν hK.hN
    hK.trig ha hb hc j hsign hRa hRb).trans ?_
  have h0a := xiErr_nonneg (B a) comp K.q qK
  have h0b := xiErr_nonneg (B b) comp K.q qK
  have hX : 0 ≤ √(K.q * R) / 2 ^ (62 + P + qK) := by positivity
  unfold gramErr
  gcongr
  linarith

section Rows

variable (hK : K.Sound B P qK r₀ εν) {a b : ℕ} (ha : a < K.F) (hb : b < K.F) (j : ℕ) {R XE : ℝ}
  (hR : ∀ a' < K.F, ∀ comp < 12, (energySign comp * K.selfGram a' comp j : ℝ) ≤ R)
  (hXE : ∀ a' < K.F, ∀ comp < 12, xiErr (B a') comp K.q qK ≤ XE)
include hK ha hb hR hXE

/-- The gradient programs at a node. -/
theorem abs_gradientTerms_sub_le (s : ℝ) (hs : s ≠ 0) :
    |∑ c : Fin 3 × Fin 3, energyFactor s (gradientIndex c.1 c.2) ^ 2 *
        laurentGram (gradientIsCos c.1 c.2) (2 * L)
          (energyCore (B a) (gradientIndex c.1 c.2) (j * Real.pi / (2 * K.N)))
          (energyCore (B b) (gradientIndex c.1 c.2) (j * Real.pi / (2 * K.N))) -
      K.gradRow a b j / (4 * s ^ 2 * 2 ^ (2 * (62 + P + qK) + r₀))| ≤
      27 / (4 * s ^ 2) * gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν := by
  set δ := gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν
  set E := 2 * (62 + P + qK) + r₀
  set β := j * Real.pi / (2 * K.N)
  have e : ∀ comp < 12, ∀ isCos : Bool, cond isCos (1 : ℝ) (-1) = energySign comp →
      |laurentGram isCos (2 * L) (energyCore (B a) comp β) (energyCore (B b) comp β) -
        energySign comp * K.gram a b comp j / 2 ^ E| ≤ δ := fun comp hc isCos hsign ↦
    abs_gram_sub_le hK ha hb hc j hsign (hR a ha comp hc) (hR b hb comp hc)
      (hXE a ha comp hc) (hXE b hb comp hc)
  have e3 := abs_le.mp (e 3 (by norm_num) true (by simp [energySign]))
  have e4 := abs_le.mp (e 4 (by norm_num) false (by simp [energySign]))
  have e5 := abs_le.mp (e 5 (by norm_num) false (by simp [energySign]))
  have e6 := abs_le.mp (e 6 (by norm_num) false (by simp [energySign]))
  have e7 := abs_le.mp (e 7 (by norm_num) false (by simp [energySign]))
  have e8 := abs_le.mp (e 8 (by norm_num) true (by simp [energySign]))
  have e9 := abs_le.mp (e 9 (by norm_num) true (by simp [energySign]))
  have e10 := abs_le.mp (e 10 (by norm_num) true (by simp [energySign]))
  have e11 := abs_le.mp (e 11 (by norm_num) true (by simp [energySign]))
  simp only [energySign, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_div] at e3 e4 e5 e6
  simp only [energySign, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_div] at e7 e8 e9 e10 e11
  have hu : (0 : ℝ) < 1 / (4 * s ^ 2) := by positivity
  have key : (∑ c : Fin 3 × Fin 3, energyFactor s (gradientIndex c.1 c.2) ^ 2 *
        laurentGram (gradientIsCos c.1 c.2) (2 * L) (energyCore (B a) (gradientIndex c.1 c.2) β)
          (energyCore (B b) (gradientIndex c.1 c.2) β)) -
      K.gradRow a b j / (4 * s ^ 2 * 2 ^ E) =
      1 / (4 * s ^ 2) * (
        (laurentGram true (2 * L) (energyCore (B a) 3 β) (energyCore (B b) 3 β) -
          K.gram a b 3 j / 2 ^ E) +
        (laurentGram false (2 * L) (energyCore (B a) 4 β) (energyCore (B b) 4 β) -
          -(K.gram a b 4 j / 2 ^ E)) +
        (laurentGram false (2 * L) (energyCore (B a) 5 β) (energyCore (B b) 5 β) -
          -(K.gram a b 5 j / 2 ^ E)) +
        4 * (laurentGram false (2 * L) (energyCore (B a) 6 β) (energyCore (B b) 6 β) -
          -(K.gram a b 6 j / 2 ^ E)) +
        4 * (laurentGram false (2 * L) (energyCore (B a) 7 β) (energyCore (B b) 7 β) -
          -(K.gram a b 7 j / 2 ^ E)) +
        4 * (laurentGram true (2 * L) (energyCore (B a) 8 β) (energyCore (B b) 8 β) -
          K.gram a b 8 j / 2 ^ E) +
        4 * (laurentGram true (2 * L) (energyCore (B a) 9 β) (energyCore (B b) 9 β) -
          K.gram a b 9 j / 2 ^ E) +
        4 * (laurentGram true (2 * L) (energyCore (B a) 10 β) (energyCore (B b) 10 β) -
          K.gram a b 10 j / 2 ^ E) +
        4 * (laurentGram true (2 * L) (energyCore (B a) 11 β) (energyCore (B b) 11 β) -
          K.gram a b 11 j / 2 ^ E)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, gradientIndex, gradientIsCos,
      energyFactor, gradRow, gradientWeight, energySign, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos hu, show 27 / (4 * s ^ 2) * δ = 1 / (4 * s ^ 2) * (27 * δ) by ring]
  obtain ⟨_, _⟩ := e3; obtain ⟨_, _⟩ := e4; obtain ⟨_, _⟩ := e5; obtain ⟨_, _⟩ := e6
  obtain ⟨_, _⟩ := e7; obtain ⟨_, _⟩ := e8; obtain ⟨_, _⟩ := e9; obtain ⟨_, _⟩ := e10
  obtain ⟨_, _⟩ := e11
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hu.le

/-- The mass programs at a node. -/
theorem abs_massTerms_sub_le :
    |∑ k : Fin 3, laurentGram (massIsCos k) (2 * L)
        (energyCore (B a) k (j * Real.pi / (2 * K.N)))
        (energyCore (B b) k (j * Real.pi / (2 * K.N))) -
      K.massRow a b j / 2 ^ (2 * (62 + P + qK) + r₀)| ≤
      3 * gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν := by
  set E := 2 * (62 + P + qK) + r₀
  set β := j * Real.pi / (2 * K.N)
  have e : ∀ comp < 12, ∀ isCos : Bool, cond isCos (1 : ℝ) (-1) = energySign comp →
      |laurentGram isCos (2 * L) (energyCore (B a) comp β) (energyCore (B b) comp β) -
        energySign comp * K.gram a b comp j / 2 ^ E| ≤
        gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν := fun comp hc isCos hsign ↦
    abs_gram_sub_le hK ha hb hc j hsign (hR a ha comp hc) (hR b hb comp hc)
      (hXE a ha comp hc) (hXE b hb comp hc)
  have e0 := abs_le.mp (e 0 (by norm_num) true (by simp [energySign]))
  have e1 := abs_le.mp (e 1 (by norm_num) false (by simp [energySign]))
  have e2 := abs_le.mp (e 2 (by norm_num) false (by simp [energySign]))
  simp only [energySign, Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_div] at e0 e1 e2
  have key : (∑ k : Fin 3, laurentGram (massIsCos k) (2 * L) (energyCore (B a) k β)
        (energyCore (B b) k β)) - K.massRow a b j / 2 ^ E =
      (laurentGram true (2 * L) (energyCore (B a) 0 β) (energyCore (B b) 0 β) -
          K.gram a b 0 j / 2 ^ E) +
        (laurentGram false (2 * L) (energyCore (B a) 1 β) (energyCore (B b) 1 β) -
          -(K.gram a b 1 j / 2 ^ E)) +
        (laurentGram false (2 * L) (energyCore (B a) 2 β) (energyCore (B b) 2 β) -
          -(K.gram a b 2 j / 2 ^ E)) := by
    simp only [Fin.sum_univ_three, massIsCos, massRow, energySign, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring
  rw [key]
  obtain ⟨_, _⟩ := e0; obtain ⟨_, _⟩ := e1; obtain ⟨_, _⟩ := e2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Rows

private theorem quarterTrapezoidWeight_eq (K : EnergyKernel) (hN : 0 < K.N) (j : ℕ) :
    quarterTrapezoidWeight K.N j = Real.pi / (4 * K.N) * (K.nodeWeight j : ℝ) := by
  have hN' : (0 : ℝ) < K.N := by exact_mod_cast hN
  unfold quarterTrapezoidWeight trapezoidFactor nodeWeight
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- **The energy node sums.** The energy node sums of two fields of one scale are within
`π/2 (27/(4 s²) + 3c) gramErr` of the weighted kernel sums of their pair over the nodes
`j ≤ N`. -/
theorem abs_energyNodeSum_sub_le (hK : K.Sound B P qK r₀ εν) {a b : ℕ} (ha : a < K.F)
    (hb : b < K.F) (hss : (B b).scale = (B a).scale) (hs : (B a).scale ≠ 0) {P' : ℕ}
    (hP' : 0 < P') (hLP : 2 * L ≤ P') {c : ℝ} (hc : 0 ≤ c) {R XE : ℝ}
    (hR : ∀ j ≤ K.N, ∀ a' < K.F, ∀ comp < 12, (energySign comp * K.selfGram a' comp j : ℝ) ≤ R)
    (hXE : ∀ a' < K.F, ∀ comp < 12, xiErr (B a') comp K.q qK ≤ XE) :
    |(B a).gradientNodeSum (B b) K.N P' + c * (B a).massNodeSum (B b) K.N P' -
      Real.pi / (4 * K.N) *
        ((∑ j ∈ range (K.N + 1), (K.nodeWeight j * K.gradRow a b j : ℤ) : ℝ) /
            (4 * (B a).scale ^ 2 * 2 ^ (2 * (62 + P + qK) + r₀)) +
          c * (∑ j ∈ range (K.N + 1), (K.nodeWeight j * K.massRow a b j : ℤ) : ℝ) /
            2 ^ (2 * (62 + P + qK) + r₀))| ≤
      Real.pi / 2 * (27 / (4 * (B a).scale ^ 2) + 3 * c) *
        gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν := by
  set s := (B a).scale
  set E := 2 * (62 + P + qK) + r₀
  set δ := gramErr (√(K.q * R) / 2 ^ (62 + P + qK)) XE εν
  rw [gradientNodeSum_eq_energyCore _ _ hss hP' hLP, massNodeSum_eq_energyCore _ _ hP' hLP]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (K.nodeWeight j : ℝ) * K.gradRow a b j),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (K.nodeWeight j : ℝ) * K.massRow a b j)]
  have hsplit : Real.pi / (4 * K.N) *
      ((∑ j : Fin (K.N + 1), (K.nodeWeight j : ℝ) * K.gradRow a b j) / (4 * s ^ 2 * 2 ^ E) +
        c * (∑ j : Fin (K.N + 1), (K.nodeWeight j : ℝ) * K.massRow a b j) / 2 ^ E) =
      ∑ j : Fin (K.N + 1), quarterTrapezoidWeight K.N j *
        (K.gradRow a b j / (4 * s ^ 2 * 2 ^ E) + c * (K.massRow a b j / 2 ^ E)) := by
    simp only [quarterTrapezoidWeight_eq K hK.hN, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have hδ0 : 0 ≤ δ := by
    have h := abs_massTerms_sub_le hK ha hb 0 (hR 0 (Nat.zero_le _)) hXE
    have : 0 ≤ 3 * δ := (abs_nonneg _).trans h
    linarith
  calc |∑ j : Fin (K.N + 1), _|
      ≤ ∑ j : Fin (K.N + 1), quarterTrapezoidWeight K.N j * (27 / (4 * s ^ 2) * δ + c * (3 * δ)) :=
        by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
        have hq : 0 ≤ quarterTrapezoidWeight K.N j := by
          unfold quarterTrapezoidWeight
          have := trapezoidFactor_pos K.N j
          positivity
        rw [show ∀ w x y z u : ℝ, w * x + c * (w * y) - w * (z + c * u) =
          w * ((x - z) + c * (y - u)) from fun w x y z u ↦ by ring, abs_mul, abs_of_nonneg hq]
        refine mul_le_mul_of_nonneg_left ?_ hq
        have hj : (j : ℕ) ≤ K.N := Nat.lt_succ_iff.mp j.isLt
        have h1 := abs_gradientTerms_sub_le hK ha hb j (hR j hj) hXE s hs
        have h2 := abs_massTerms_sub_le hK ha hb j (hR j hj) hXE
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left h2 hc
    _ = Real.pi / 2 * (27 / (4 * s ^ 2) + 3 * c) * δ := by
        rw [← sum_mul, sum_quarterTrapezoidWeight hK.hN]
        ring

end EnergyKernel

end NavierStokes.Nonuniqueness.Determinant
