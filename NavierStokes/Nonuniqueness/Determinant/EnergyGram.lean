/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyBounds

/-!
# The Gram values of the energy kernel against the sine-rule pairings

The Gram value of two kernel rows is the bilinear form of the rows with the kernel weights
`ν̃_0 = c0` on the antidiagonal minus the moment row (`gram_eq_bilinear`). When the angular rows
keep the zeros and the symmetry of the families (`Shape`), every kernel row has the parity and
the symmetry of its program (`xi_parity`, `xi_symm`), and its square sum is the signed
`selfGram`. With weights within `εν` of the moments (`MomentSpec`), the Gram value is within an
explicit bound of `2^{2e + r₀}` times the sine-rule pairing of the exact rows
(`abs_laurentGram_sub_gram_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset FiniteRank

variable {M L : ℕ}

/-- The symmetry sign of a family: `1` for cosine rows, `-1` for sine rows. -/
def familySign (f : ℕ) : ℤ :=
  match f with
  | 1 => -1
  | 2 => -1
  | 5 => -1
  | _ => 1

/-- The parity of the slots of a family. -/
def familyParity (f : ℕ) : ℕ := if f < 5 then 1 else 0

/-- The parity of the slots of a program. -/
def energyParity (comp : ℕ) : ℕ :=
  match comp with
  | 2 => 0
  | 5 => 0
  | 7 => 0
  | 9 => 0
  | 10 => 0
  | _ => 1

/-- Every term of a valid energy program has that program's common reflection sign and frequency
parity, even when the program combines two angular families. -/
theorem energyTerms_shape {comp : ℕ} (hc : comp < 12) : ∀ x ∈ energyTerms comp,
    familySign x.2 = energySign comp ∧ familyParity x.2 = energyParity comp := by
  intro x hx
  interval_cases comp <;> simp only [energyTerms, List.mem_cons, List.not_mem_nil, or_false]
    at hx <;> rcases hx with rfl | rfl <;> decide

namespace EnergyKernel

/-- The kernel weight of the slots `t, s`. -/
def kernelWeight (K : EnergyKernel) (t s : ℕ) : ℤ :=
  (if s = K.q - 1 - t then (K.c0 : ℤ) else 0) - K.momentValue (2 * K.q - 2 - t - s)

/-- The angular rows keep the zeros and the symmetry of the families. -/
structure Shape (K : EnergyKernel) (L : ℕ) : Prop where
  /-- Within each of the eight family rows, an exactly zero angular coefficient is stored as
  signed zero. -/
  zero : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q, energyFamily L f l t = 0 →
    signedSlot K.W t (K.rows f l) = 0
  /-- Slots of the wrong family parity are signed zero in all eight families. -/
  parity : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q, t % 2 ≠ familyParity f →
    signedSlot K.W t (K.rows f l) = 0
  /-- Reflection of a slot about the middle of the row multiplies its signed value by the family
  sign. -/
  symm : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q,
    signedSlot K.W (K.q - 1 - t) (K.rows f l) = familySign f * signedSlot K.W t (K.rows f l)

/-- The weights are within `εν` of the moments at the even sums. -/
structure MomentSpec (K : EnergyKernel) (L r₀ : ℕ) (εν : ℝ) : Prop where
  /-- The central moment is stored exactly as `2^r₀`. -/
  hc0 : K.c0 = 2 ^ r₀
  /-- For even `t+s`, the kernel weight divided by `2^r₀` approximates the sine-rule Laurent
  moment at integer frequency `t+s-4*L` within `εν`. -/
  weight : ∀ t < K.q, ∀ s < K.q, (t + s) % 2 = 0 →
    |(K.kernelWeight t s : ℝ) / 2 ^ r₀ -
      quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * (2 * L))| ≤ εν

end EnergyKernel


namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ}

/-- **The Gram value as a bilinear form.** -/
theorem gram_eq_bilinear (hK : K.Valid Dmax Kmax Nmax) {a b : ℕ} (ha : a < K.F) (hb : b < K.F)
    (comp j : ℕ) : K.gram a b comp j = ∑ t ∈ range K.q, ∑ s ∈ range K.q,
      K.xi a comp j t * K.xi b comp j s * K.kernelWeight t s := by
  rw [gram_eq hK ha hb]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.mp ht
  simp only [uValue, kernelWeight, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_eq_single (K.q - 1 - t)]
    · simp only [↓reduceIte]
      ring
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · refine sum_congr rfl fun s hs ↦ ?_
    rw [show K.q - 1 - t + (K.q - 1) - s = 2 * K.q - 2 - t - s by
      have := mem_range.mp hs; omega]
    ring

variable {B : ℕ → OddCoefficients M L} {P qK : ℕ}

/-- If angular rows preserve their family parity, every second-stage scalar term vanishes at output
positions of the wrong parity. -/
theorem termValue_parity (hS : K.Shape L) (hL : K.L = L) {f : ℕ} (hf : f < 8) (v a j : ℕ)
    {t : ℕ} (hq : t < K.q) (ht : t % 2 ≠ familyParity f) : K.termValue v f a j t = 0 := by
  unfold termValue
  refine sum_eq_zero fun l hl ↦ ?_
  have hl' : l < L := hL ▸ mem_range.mp hl
  have := hS.parity f hf ⟨l, hl'⟩ t hq ht
  simp only at this
  rw [this, mul_zero]

/-- If angular rows preserve signed reflection, every second-stage scalar term inherits its family's
reflection symmetry across the output window. -/
theorem termValue_symm (hS : K.Shape L) (hL : K.L = L) {f : ℕ} (hf : f < 8) (v a j : ℕ)
    {t : ℕ} (ht : t < K.q) :
    K.termValue v f a j (K.q - 1 - t) = familySign f * K.termValue v f a j t := by
  unfold termValue
  rw [mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' : l < L := hL ▸ mem_range.mp hl
  have := hS.symm f hf ⟨l, hl'⟩ t ht
  simp only at this
  rw [this]
  ring

/-- A nonzero coefficient of any of the twelve energy programs lies in its prescribed parity class
whenever the angular rows satisfy the shape conditions. -/
theorem xi_parity (hS : K.Shape L) (hL : K.L = L) {comp : ℕ} (hc : comp < 12) (a j : ℕ)
    {t : ℕ} (hq : t < K.q) (h : K.xi a comp j t ≠ 0) : t % 2 = energyParity comp := by
  by_contra hne
  apply h
  rw [xi_eq_termValue]
  have : ∀ x ∈ energyTerms comp, K.termValue x.1 x.2 a j t = 0 := fun x hx ↦
    termValue_parity hS hL (energyTerms_lt comp x hx).2 x.1 a j hq
      (by rw [(energyTerms_shape hc x hx).2]; exact hne)
  rw [List.map_congr_left this]
  simp

/-- Each of the twelve scalar program rows inherits the cosine or sine reflection sign of its
component from the angular row shape conditions. -/
theorem xi_symm (hS : K.Shape L) (hL : K.L = L) {comp : ℕ} (hc : comp < 12) (a j : ℕ)
    {t : ℕ} (ht : t < K.q) : K.xi a comp j (K.q - 1 - t) = energySign comp * K.xi a comp j t := by
  rw [xi_eq_termValue, xi_eq_termValue]
  have : ∀ x ∈ energyTerms comp, K.termValue x.1 x.2 a j (K.q - 1 - t) =
      energySign comp * K.termValue x.1 x.2 a j t := fun x hx ↦ by
    rw [termValue_symm hS hL (energyTerms_lt comp x hx).2 x.1 a j ht,
      (energyTerms_shape hc x hx).1]
  rw [List.map_congr_left this]
  induction (energyTerms comp) with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- The square sum of a row is its signed self Gram value. -/
theorem selfGram_eq_sq (hK : K.Valid Dmax Kmax Nmax) (hS : K.Shape L) (hL : K.L = L)
    {a : ℕ} (ha : a < K.F) {comp : ℕ} (hc : comp < 12) (j : ℕ) :
    energySign comp * K.selfGram a comp j = ∑ t ∈ range K.q, K.xi a comp j t ^ 2 := by
  rw [selfGram_eq hK ha, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [xi_symm hS hL hc a j (mem_range.mp ht)]
  have : energySign comp * energySign comp = 1 := by
    interval_cases comp <;> decide
  linear_combination (K.xi a comp j t) ^ 2 * this

end EnergyKernel


/-- Every quarter-sine Laurent moment has magnitude at most one, including the central and
zero-frequency cases used by the energy pairing. -/
theorem abs_quarterSinLaurentMoment_le (u : ℤ) : |quarterSinLaurentMoment u| ≤ 1 := by
  unfold quarterSinLaurentMoment
  set k : ℝ := ((u.natAbs / 2 : ℕ) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h]; norm_num
  · have hk1 : 1 ≤ k := by
      have : (1 : ℕ) ≤ u.natAbs / 2 := by
        by_contra hc
        have : u.natAbs / 2 = 0 := by omega
        simp only [k, this, Nat.cast_zero, lt_irrefl] at h
      simp only [k]
      exact_mod_cast this
    have hden : 1 - 4 * k ^ 2 < 0 := by nlinarith
    rw [abs_div, abs_one, abs_of_neg hden, div_le_one (by linarith)]
    nlinarith

namespace EnergyKernel

variable {K : EnergyKernel} {Dmax Kmax Nmax : ℕ} {B : ℕ → OddCoefficients M L} {P qK r₀ : ℕ}
  {εν : ℝ}

/-- **The Gram values against the sine-rule pairings.** With `X = √(q R) / 2^e` bounding the ℓ¹
norms of the scaled kernel rows, `e = 62 + P + qK`. -/
theorem abs_laurentGram_sub_gram_le (hK : K.Valid Dmax Kmax Nmax) (hD : K.DataSpec B P)
    (hR : K.RowsSpec (L := L) qK) (hS : K.Shape L) (hm : K.MomentSpec L r₀ εν) (hεν : 0 ≤ εν)
    (hN : 0 < K.N) (hT : StoredTrig K.N K.lit) {a b : ℕ} (ha : a < K.F) (hb : b < K.F)
    {comp : ℕ} (hc : comp < 12) (j : ℕ) {isCos : Bool}
    (hsign : cond isCos (1 : ℝ) (-1) = energySign comp) {Rb : ℝ}
    (hRa : (energySign comp * K.selfGram a comp j : ℝ) ≤ Rb)
    (hRb : (energySign comp * K.selfGram b comp j : ℝ) ≤ Rb) :
    |laurentGram isCos (2 * L) (energyCore (B a) comp (j * Real.pi / (2 * K.N)))
        (energyCore (B b) comp (j * Real.pi / (2 * K.N))) -
      energySign comp * K.gram a b comp j / 2 ^ (2 * (62 + P + qK) + r₀)| ≤
      xiErr (B a) comp K.q qK * (√(K.q * Rb) / 2 ^ (62 + P + qK) + xiErr (B b) comp K.q qK) +
        √(K.q * Rb) / 2 ^ (62 + P + qK) * xiErr (B b) comp K.q qK +
        εν * (√(K.q * Rb) / 2 ^ (62 + P + qK)) ^ 2 := by
  set e := 62 + P + qK
  set β := j * Real.pi / (2 * K.N)
  have hL := hD.hL
  have hq : K.q = 2 * (2 * L) + 1 := by unfold q; rw [hL]; ring
  set φ := energyCore (B a) comp β
  set ψ := energyCore (B b) comp β
  set φ' : ℕ → ℝ := fun t ↦ (K.xi a comp j t : ℝ) / 2 ^ e
  set ψ' : ℕ → ℝ := fun t ↦ (K.xi b comp j t : ℝ) / 2 ^ e
  have he : (0 : ℝ) < 2 ^ e := by positivity
  -- the two bilinear forms
  have hA : laurentGram isCos (2 * L) φ ψ = cond isCos (1 : ℝ) (-1) *
      ∑ i ∈ range K.q, ∑ j ∈ range K.q,
        φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L)) := by
    rw [laurentGram, hq]
    push_cast
    rfl
  have hB : (K.gram a b comp j : ℝ) / 2 ^ (2 * e + r₀) = ∑ i ∈ range K.q, ∑ j' ∈ range K.q,
      φ' i * ψ' j' * ((K.kernelWeight i j' : ℝ) / 2 ^ r₀) := by
    rw [gram_eq_bilinear hK ha hb]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
    refine sum_congr rfl fun j' _ ↦ ?_
    simp only [φ', ψ']
    rw [show (2 : ℝ) ^ (2 * e + r₀) = 2 ^ e * 2 ^ e * 2 ^ r₀ by rw [pow_add, two_mul, pow_add]]
    field_simp
  -- ℓ¹ bounds
  have hsq : ∀ c, c < K.F → (energySign comp * K.selfGram c comp j : ℝ) ≤ Rb →
      ∑ t ∈ range K.q, |(K.xi c comp j t : ℝ) / 2 ^ e| ≤ √(K.q * Rb) / 2 ^ e := by
    intro c hc' hRc
    have h1 := sum_abs_le_sqrt (q := K.q) (fun t ↦ (K.xi c comp j t : ℝ) / 2 ^ e)
    have h2 : ∑ t ∈ range K.q, ((K.xi c comp j t : ℝ) / 2 ^ e) ^ 2 =
        (energySign comp * K.selfGram c comp j : ℝ) / (2 ^ e) ^ 2 := by
      have := selfGram_eq_sq hK hS hL hc' hc j
      simp only [div_pow, ← sum_div]
      congr 1
      exact_mod_cast this.symm
    refine h1.trans ?_
    rw [h2, show √(K.q * Rb) / 2 ^ e = √(K.q * Rb / (2 ^ e) ^ 2) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq he.le]]
    gcongr
    calc (K.q : ℝ) * ((energySign comp : ℝ) * K.selfGram c comp j / (2 ^ e) ^ 2)
        ≤ K.q * (Rb / (2 ^ e) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRc (by positivity))
            (Nat.cast_nonneg _)
      _ = K.q * Rb / (2 ^ e) ^ 2 := by ring
  have hXa := hsq a ha hRa
  have hXb := hsq b hb hRb
  have hδa : ∑ t ∈ range K.q, |φ t - φ' t| ≤ xiErr (B a) comp K.q qK := by
    have := sum_abs_xi_sub_le hD hR hN hT ha comp j
    simpa only [abs_sub_comm] using this
  have hδb : ∑ t ∈ range K.q, |ψ t - ψ' t| ≤ xiErr (B b) comp K.q qK := by
    have := sum_abs_xi_sub_le hD hR hN hT hb comp j
    simpa only [abs_sub_comm] using this
  have hψ : ∑ t ∈ range K.q, |ψ t| ≤ √(K.q * Rb) / 2 ^ e + xiErr (B b) comp K.q qK := by
    calc ∑ t ∈ range K.q, |ψ t| ≤ ∑ t ∈ range K.q, (|ψ' t| + |ψ t - ψ' t|) :=
          sum_le_sum fun t _ ↦ by
            have := abs_add_le (ψ' t) (ψ t - ψ' t); rwa [add_sub_cancel] at this
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hXb hδb
  have hbil := abs_bilinear_sub_le (q := K.q) φ ψ φ' ψ'
    (fun i j ↦ quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - 2 * (2 * L)))
    (fun i j ↦ (K.kernelWeight i j : ℝ) / 2 ^ r₀)
    (fun i _ j _ ↦ abs_quarterSinLaurentMoment_le _)
    (fun i hi t ht hne ↦ by
      have h1 : K.xi a comp j i ≠ 0 := fun h0 ↦ hne (by simp [φ', h0])
      have h2 : K.xi b comp j t ≠ 0 := fun h0 ↦ hne (by simp [ψ', h0])
      have p1 := xi_parity hS hL hc a j hi h1
      have p2 := xi_parity hS hL hc b j ht h2
      rw [abs_sub_comm]; exact hm.weight i hi t ht (by omega)) hεν
  rw [hA, show (energySign comp : ℝ) * (K.gram a b comp j : ℝ) / 2 ^ (2 * e + r₀) =
      cond isCos (1 : ℝ) (-1) * ((K.gram a b comp j : ℝ) / 2 ^ (2 * e + r₀)) by
    rw [hsign]; ring, hB, ← mul_sub, abs_mul]
  have hs1 : |cond isCos (1 : ℝ) (-1)| = 1 := by cases isCos <;> simp
  rw [hs1, one_mul]
  refine hbil.trans ?_
  have h0a : 0 ≤ xiErr (B a) comp K.q qK := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hδa
  have h0b : 0 ≤ xiErr (B b) comp K.q qK := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hδb
  have hX0 : 0 ≤ √(K.q * Rb) / 2 ^ e := by positivity
  have hn1 : 0 ≤ ∑ t ∈ range K.q, |φ' t| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn2 : 0 ≤ ∑ t ∈ range K.q, |ψ' t| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn3 : 0 ≤ ∑ t ∈ range K.q, |ψ t| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hXa' : ∑ t ∈ range K.q, |φ' t| ≤ √(K.q * Rb) / 2 ^ e := hXa
  have hXb' : ∑ t ∈ range K.q, |ψ' t| ≤ √(K.q * Rb) / 2 ^ e := hXb
  calc (∑ t ∈ range K.q, |φ t - φ' t|) * (∑ t ∈ range K.q, |ψ t|) +
        (∑ t ∈ range K.q, |φ' t|) * (∑ t ∈ range K.q, |ψ t - ψ' t|) +
        εν * ((∑ t ∈ range K.q, |φ' t|) * (∑ t ∈ range K.q, |ψ' t|))
      ≤ xiErr (B a) comp K.q qK * (√(K.q * Rb) / 2 ^ e + xiErr (B b) comp K.q qK) +
        √(K.q * Rb) / 2 ^ e * xiErr (B b) comp K.q qK +
        εν * ((√(K.q * Rb) / 2 ^ e) * (√(K.q * Rb) / 2 ^ e)) := by gcongr
    _ = _ := by ring

end EnergyKernel

end NavierStokes.Nonuniqueness.Determinant
