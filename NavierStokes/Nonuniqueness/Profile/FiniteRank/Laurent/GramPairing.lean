/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.PairingSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Angular
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct

/-!
# The pairings of the Gram series of the cosine parts

The cosine part `v` of the field `j` at the node `a` is the series with the coefficients
`φ_{jv} = cosPartVal / 2^p` on the window `T` (`cosPartReal`), and the Gram series of two parts
is `G_{vv'}(θ) = ∑ⱼ φ_{jv}(θ) φ_{jv'}(θ)` (`gramReal`). For symmetric parts of fixed parities,
bounded by `B`, the program's pairing of the Gram rows `(v₁, v₂)` and `(v₃, v₄)` with
`(2 cos θ)^e`, divided by `2^{r₀ + 4p + e}`, is within
`(q_p F q B₁ B₂)(q_p F q B₃ B₄) / 2^{r₀ + 4p}` of the node sum of `cos^e θ G_{v₁v₂} G_{v₃v₄}`
(`abs_pairing_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

variable (K) in
/-- The coefficients of the cosine part `v` of the field `j` at the node `a`, on the scale `2^p`
and the window `T`. -/
def cosPartReal (p a v j i : ℕ) : ℝ := if i < K.q then (K.cosPartVal a v j i : ℝ) / 2 ^ p else 0

variable (K) in
/-- The Gram series `∑ⱼ φ_{jv}(θ) φ_{jv'}(θ)` of two cosine parts at the node `a`. -/
def gramReal (p a v v' : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ range K.F,
    laurentCos K.T (K.cosPartReal p a v j) θ * laurentCos K.T (K.cosPartReal p a v' j) θ

/-! ### Casts of the integer rows -/

/-- Casting one integer cosine step to ℝ gives the real Laurent operation for multiplication by
`2 cos θ`. -/
theorem cast_cosStep (T : ℕ) (g : ℕ → ℤ) (k : ℕ) :
    ((cosStep (2 * T + 1) g k : ℤ) : ℝ) = laurentCosStep T (fun i ↦ (g i : ℝ)) k := by
  unfold cosStep laurentCosStep
  push_cast [apply_ite (Int.cast : ℤ → ℝ)]
  rfl

/-- Casting the iterated integer cosine step gives the corresponding iterated real Laurent
operation. -/
theorem cast_cosPowVal (T : ℕ) (g : ℕ → ℤ) (e k : ℕ) :
    ((cosPowVal (2 * T + 1) g e k : ℤ) : ℝ) = laurentCosPow T (fun i ↦ (g i : ℝ)) e k := by
  induction e generalizing k with
  | zero => rfl
  | succ e ih =>
    change ((cosStep (2 * T + 1 + 2 * e) (cosPowVal (2 * T + 1) g e) k : ℤ) : ℝ) =
      laurentCosStep (T + e) (laurentCosPow T (fun i ↦ (g i : ℝ)) e) k
    rw [show 2 * T + 1 + 2 * e = 2 * (T + e) + 1 by ring, cast_cosStep]
    exact congrArg (fun f ↦ laurentCosStep (T + e) f k) (funext ih)

/-- Casting a widened integer row gives the real Laurent shift to the larger centered window. -/
theorem cast_widenVal (T e : ℕ) (g : ℕ → ℤ) (k : ℕ) :
    ((widenVal (2 * T + 1) e g k : ℤ) : ℝ) = laurentShift T e (fun i ↦ (g i : ℝ)) k := by
  unfold widenVal laurentShift
  push_cast [apply_ite (Int.cast : ℤ → ℝ)]
  rfl

/-- The restricted integer part of the cosine part `v` of the field `j`. -/
private def partInt (K : LaurentKernel) (a v j i : ℕ) : ℝ :=
  if i < K.q then (K.cosPartVal a v j i : ℝ) else 0

private theorem cast_gramVal (a v v' k : ℕ) :
    ((K.gramVal a v v' k : ℤ) : ℝ) =
      ∑ j ∈ range K.F, laurentConv K.T (partInt K a v j) (partInt K a v' j) k := by
  unfold gramVal rowConv laurentConv
  push_cast
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i hi ↦ ?_
  have hq : K.q = 2 * K.T + 1 := rfl
  rw [mem_range, ← hq] at hi
  unfold partInt
  rw [← hq]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem cosPartReal_eq (p a v j : ℕ) :
    K.cosPartReal p a v j = fun i ↦ (2 ^ p : ℝ)⁻¹ * partInt K a v j i := by
  funext i
  unfold cosPartReal partInt
  split_ifs <;> ring

/-- The Gram series has the coefficients `gramVal / 2^{2p}` on the window `2T`. -/
theorem gramReal_eq (p a v v' : ℕ)
    (hsym : ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v' j (2 * K.T - i) = K.cosPartVal a v' j i)
    (θ : ℝ) : K.gramReal p a v v' θ =
      laurentCos (2 * K.T) (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) θ / 2 ^ (2 * p) := by
  have hq : K.q = 2 * K.T + 1 := rfl
  have hs : ∀ j < K.F, IsLaurentSymm K.T (partInt K a v' j) := by
    intro j hj i hi
    unfold partInt
    rw [ite_eq_left (show 2 * K.T - i < K.q by omega), ite_eq_left (show i < K.q by omega),
      hsym j hj i (by omega)]
  unfold gramReal
  simp only [cosPartReal_eq, laurentCos_smul]
  rw [show (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) =
      fun k ↦ ∑ j ∈ range K.F, laurentConv K.T (partInt K a v j) (partInt K a v' j) k from
    funext fun k ↦ cast_gramVal a v v' k, laurentCos_sum, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← laurentCos_mul_laurentCos _ (hs j (mem_range.mp hj))]
  field_simp
  ring

/-! ### Bounds of the rows -/

/-- Uniform bounds on two families of cosine-part coefficients bound their summed Gram convolution
by `F * q * B₁ * B₂`. -/
theorem abs_gramVal_le {a v v' B₁ B₂ : ℕ}
    (h₁ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v j i| ≤ B₁)
    (h₂ : ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v' j i| ≤ B₂) (k : ℕ) :
    |K.gramVal a v v' k| ≤ ((K.F * K.q * B₁ * B₂ : ℕ) : ℤ) := by
  unfold gramVal rowConv
  calc _ ≤ ∑ j ∈ range K.F, |∑ i ∈ range K.q, if i ≤ k ∧ k - i < K.q then
        K.cosPartVal a v j i * K.cosPartVal a v' j (k - i) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range K.F, ∑ i ∈ range K.q, ((B₁ * B₂ : ℕ) : ℤ) := by
        refine sum_le_sum fun j hj ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [mem_range] at hj hi
        split_ifs with h
        · rw [abs_mul]
          push_cast
          exact mul_le_mul (h₁ j hj i hi) (h₂ j hj (k - i) h.2) (abs_nonneg _) (by positivity)
        · simp only [abs_zero]
          positivity
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- One multiplication by `2 cos θ` increases a uniform coefficient bound by at most a factor of
two. -/
theorem abs_cosStep_le {n : ℕ} {g : ℕ → ℤ} {G : ℤ} (hg : ∀ k, |g k| ≤ G) (k : ℕ) :
    |cosStep n g k| ≤ 2 * G := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  unfold cosStep
  refine (abs_add_le _ _).trans ?_
  have h1 : |(if k < n then g k else 0)| ≤ G := by split_ifs <;> simp [hg, hG]
  have h2 : |(if 2 ≤ k ∧ k - 2 < n then g (k - 2) else 0)| ≤ G := by
    split_ifs <;> simp [hg, hG]
  linarith

/-- After `e` cosine steps, a uniform coefficient bound grows by at most `2^e`. -/
theorem abs_cosPowVal_le {n : ℕ} {g : ℕ → ℤ} {G : ℤ} (hg : ∀ k, |g k| ≤ G) (e k : ℕ) :
    |cosPowVal n g e k| ≤ 2 ^ e * G := by
  induction e generalizing k with
  | zero =>
    change |g k| ≤ 2 ^ 0 * G
    simpa using hg k
  | succ e ih =>
    refine (abs_cosStep_le ih k).trans (le_of_eq ?_)
    ring

/-- Widening a Laurent row preserves its uniform coefficient bound. -/
theorem abs_widenVal_le {n e : ℕ} {g : ℕ → ℤ} {G : ℤ} (hg : ∀ k, |g k| ≤ G) (k : ℕ) :
    |widenVal n e g k| ≤ G := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  unfold widenVal
  split_ifs <;> simp [hg, hG]

/-! ### The pairing of two Gram rows -/

private theorem hasLaurentParity_partInt {a v j r : ℕ}
    (h : ∀ i < K.q, K.cosPartVal a v j i ≠ 0 → i % 2 = r) :
    HasLaurentParity r (partInt K a v j) := by
  intro i hi
  unfold partInt at hi
  split_ifs at hi with hq
  · exact h i hq (by exact_mod_cast hi)
  · exact absurd rfl hi

private theorem isLaurentSymm_partInt {a v j : ℕ}
    (h : ∀ i < K.q, K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i) :
    IsLaurentSymm K.T (partInt K a v j) := by
  intro i hi
  have hq : K.q = 2 * K.T + 1 := rfl
  unfold partInt
  rw [ite_eq_left (show 2 * K.T - i < K.q by omega), ite_eq_left (show i < K.q by omega),
    h i (by omega)]

private theorem gram_parity {a v v' r r' : ℕ}
    (h₁ : ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v j i ≠ 0 → i % 2 = r)
    (h₂ : ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v' j i ≠ 0 → i % 2 = r') :
    HasLaurentParity ((r + r') % 2) (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) := by
  rw [show (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) =
      fun k ↦ ∑ j ∈ range K.F, laurentConv K.T (partInt K a v j) (partInt K a v' j) k from
    funext fun k ↦ cast_gramVal a v v' k]
  exact hasLaurentParity_sum _ fun j hj ↦ hasLaurentParity_laurentConv
    (hasLaurentParity_partInt (h₁ j (mem_range.mp hj)))
    (hasLaurentParity_partInt (h₂ j (mem_range.mp hj)))

private theorem gram_symm {a v v' : ℕ}
    (h₁ : ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i)
    (h₂ : ∀ j < K.F, ∀ i < K.q, K.cosPartVal a v' j (2 * K.T - i) = K.cosPartVal a v' j i) :
    IsLaurentSymm (2 * K.T) (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) := by
  rw [show (fun k ↦ ((K.gramVal a v v' k : ℤ) : ℝ)) =
      fun k ↦ ∑ j ∈ range K.F, laurentConv K.T (partInt K a v j) (partInt K a v' j) k from
    funext fun k ↦ cast_gramVal a v v' k]
  exact isLaurentSymm_sum _ fun j hj ↦ isLaurentSymm_laurentConv
    (isLaurentSymm_partInt (h₁ j (mem_range.mp hj)))
    (isLaurentSymm_partInt (h₂ j (mem_range.mp hj)))

/-- **The pairing of two Gram rows.** -/
theorem abs_pairing_sub_le (hK : K.Valid Dmax Lmax) (hG' : K.ValidG) {Nmax : ℕ}
    (hP : K.ValidP Nmax) {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hP0 : 0 < P) (hTP : K.Tp ≤ P) (hT1 : 1 ≤ K.T)
    (hc : K.c ≤ slotBias K.W) (a p : ℕ) {v₁ v₂ v₃ v₄ e : ℕ} (hTe : 2 * K.T + e ≤ K.Tp)
    {B : ℕ → ℕ}
    (hB : ∀ v ∈ [v₁, v₂, v₃, v₄], ∀ j < K.F, ∀ i < K.q, |K.cosPartVal a v j i| ≤ B v)
    (hBc : ∀ v ∈ [v₁, v₂, v₃, v₄], B v ≤ K.c)
    (hfit₁ : K.F * K.q * B v₁ * B v₂ ≤ K.cG) (hfit₂ : 2 ^ e * (K.F * K.q * B v₃ * B v₄) ≤ K.cG)
    (hsym : ∀ v ∈ [v₁, v₂, v₃, v₄], ∀ j < K.F, ∀ i < K.q,
      K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i)
    {par : ℕ → ℕ} (hpar : ∀ v ∈ [v₁, v₂, v₃, v₄], ∀ j < K.F, ∀ i < K.q,
      K.cosPartVal a v j i ≠ 0 → i % 2 = par v)
    (hparity : ((par v₁ + par v₂) % 2 + (K.Tp - 2 * K.T)) % 2 =
      ((par v₃ + par v₄) % 2 + (K.Tp - 2 * K.T - e)) % 2) :
    |(K.pairing a v₁ v₂ v₃ v₄ e : ℝ) / 2 ^ (r₀ + 4 * p + e) -
      ∑ n : Fin (P + 1), quarterSinWeight P n * (Real.cos (n * Real.pi / (2 * P)) ^ e *
        (K.gramReal p a v₁ v₂ (n * Real.pi / (2 * P)) *
          K.gramReal p a v₃ v₄ (n * Real.pi / (2 * P))))| ≤
      ((K.qp * (K.F * K.q * B v₁ * B v₂) : ℕ) : ℝ) * ((K.qp * (K.F * K.q * B v₃ * B v₄) : ℕ) : ℝ) /
        2 ^ (r₀ + 4 * p) := by
  have hqG : K.qG = 2 * (2 * K.T) + 1 := by unfold qG; ring
  have hqp : K.qp = 2 * K.Tp + 1 := rfl
  have m1 : v₁ ∈ [v₁, v₂, v₃, v₄] := by simp
  have m2 : v₂ ∈ [v₁, v₂, v₃, v₄] := by simp
  have m3 : v₃ ∈ [v₁, v₂, v₃, v₄] := by simp
  have m4 : v₄ ∈ [v₁, v₂, v₃, v₄] := by simp
  set GS : ℕ := K.F * K.q * B v₁ * B v₂ with hGS
  set GT : ℕ := K.F * K.q * B v₃ * B v₄ with hGT
  have hγS : ∀ k, |K.gramVal a v₁ v₂ k| ≤ (GS : ℤ) := abs_gramVal_le (hB v₁ m1) (hB v₂ m2)
  have hγT : ∀ k, |K.gramVal a v₃ v₄ k| ≤ (GT : ℤ) := abs_gramVal_le (hB v₃ m3) (hB v₄ m4)
  have hcGW : 2 * (K.cG : ℤ) < 2 ^ K.Wp := by
    have h1 := hG'.hcGp
    have h2 : 2 ^ K.W ≤ 2 ^ K.Wp := Nat.pow_le_pow_right (by norm_num) hG'.hWp
    exact_mod_cast h1.trans_le h2
  have hS : (GS : ℤ) ≤ K.cG := by exact_mod_cast hfit₁
  have hT : 2 ^ e * (GT : ℤ) ≤ K.cG := by exact_mod_cast hfit₂
  have hT0 : (0 : ℤ) ≤ GT := by positivity
  have hcp : ∀ i ≤ e, ∀ k, |cosPowVal K.qG (K.gramVal a v₃ v₄) i k| ≤ 2 ^ e * (GT : ℤ) := by
    intro i hi k
    refine (abs_cosPowVal_le hγT i k).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hT0
  set ξ := widenVal K.qG (K.Tp - 2 * K.T) (K.gramVal a v₁ v₂) with hξdef
  set η := widenVal (K.qG + 2 * e) (K.Tp - 2 * K.T - e) (cosPowVal K.qG (K.gramVal a v₃ v₄) e)
    with hηdef
  have hξb : ∀ t, |ξ t| ≤ (GS : ℤ) := abs_widenVal_le hγS
  have hηb : ∀ s, |η s| ≤ 2 ^ e * (GT : ℤ) := abs_widenVal_le (hcp e le_rfl)
  have hfit : ∀ {x G : ℤ}, |x| ≤ G → G ≤ K.cG → 0 ≤ x + K.cG ∧ x + K.cG < 2 ^ K.Wp := by
    intro x G hx hG
    have := abs_le.mp (hx.trans hG)
    constructor <;> linarith
  -- the program rows
  have hgS : K.gramRow a v₁ v₂ = packSlots K.Wp K.qG (fun k ↦ (K.gramVal a v₁ v₂ k + K.cG).toNat) :=
    gramRow_eq hK hG' a v₁ v₂ hc
      (fun j hj i hi ↦ (hB v₁ m1 j hj i hi).trans (by exact_mod_cast hBc v₁ m1))
      (fun j hj i hi ↦ (hB v₂ m2 j hj i hi).trans (by exact_mod_cast hBc v₂ m2))
      (fun k _ ↦ (hγS k).trans hS)
  have hgT : K.gramRow a v₃ v₄ = packSlots K.Wp K.qG (fun k ↦ (K.gramVal a v₃ v₄ k + K.cG).toNat) :=
    gramRow_eq hK hG' a v₃ v₄ hc
      (fun j hj i hi ↦ (hB v₃ m3 j hj i hi).trans (by exact_mod_cast hBc v₃ m3))
      (fun j hj i hi ↦ (hB v₄ m4 j hj i hi).trans (by exact_mod_cast hBc v₄ m4))
      (fun k _ ↦ (hγT k).trans ((le_mul_of_one_le_left hT0 (one_le_pow₀ (by norm_num))).trans hT))
  have hX : K.widen K.qG (K.Tp - 2 * K.T) (K.gramRow a v₁ v₂) =
      packSlots K.Wp K.qp (fun t ↦ (ξ t + K.cG).toNat) := by
    rw [hgS, widen_eq hG' (fun k _ ↦ hfit (hξb k) hS) (fun k _ ↦ (hfit (hγS k) hS).1)]
    congr 1
    omega
  have hY : K.widen (K.qG + 2 * e) (K.Tp - 2 * K.T - e) (K.cosPow e (K.gramRow a v₃ v₄)) =
      packSlots K.Wp K.qp (fun s ↦ (η s + K.cG).toNat) := by
    rw [hgT, cosPow_eq hG' (by omega) e (fun i hi k _ ↦ hfit (hcp i hi k) hT),
      widen_eq hG' (fun k _ ↦ hfit (hηb k) hT) (fun k _ ↦ (hfit (hcp e le_rfl k) hT).1)]
    congr 1
    omega
  have hpair : K.pairing a v₁ v₂ v₃ v₄ e =
      ∑ t ∈ range K.qp, ∑ s ∈ range K.qp, ξ t * η s * K.kernelWeight t s := by
    unfold pairing
    rw [pairing_eq_of_rows hP hX hY (fun t _ ↦ (hξb t).trans hS) (fun s _ ↦ (hηb s).trans hT),
      sum_mul_uVal_eq]
  -- the real rows
  have hξr : (fun t ↦ ((ξ t : ℤ) : ℝ)) =
      laurentShift (2 * K.T) (K.Tp - 2 * K.T) (fun k ↦ ((K.gramVal a v₁ v₂ k : ℤ) : ℝ)) :=
    funext fun t ↦ by rw [hξdef, hqG, cast_widenVal]
  have hηr : (fun s ↦ ((η s : ℤ) : ℝ)) = laurentShift (2 * K.T + e) (K.Tp - 2 * K.T - e)
      (laurentCosPow (2 * K.T) (fun k ↦ ((K.gramVal a v₃ v₄ k : ℤ) : ℝ)) e) := by
    funext s
    rw [hηdef, show K.qG + 2 * e = 2 * (2 * K.T + e) + 1 by rw [hqG]; ring, cast_widenVal]
    congr 1
    funext k
    rw [hqG, cast_cosPowVal]
  have hpS : ∀ θ, laurentCos K.Tp (fun t ↦ ((ξ t : ℤ) : ℝ)) θ =
      2 ^ (2 * p) * K.gramReal p a v₁ v₂ θ := by
    intro θ
    have hw := (laurentCos_widen (2 * K.T) (K.Tp - 2 * K.T)
      (fun k ↦ ((K.gramVal a v₁ v₂ k : ℤ) : ℝ)) θ).symm
    rw [show 2 * K.T + (K.Tp - 2 * K.T) = K.Tp by omega] at hw
    rw [hξr, hw, gramReal_eq p a v₁ v₂ (hsym v₂ m2) θ]
    field_simp
  have hpT : ∀ θ, laurentCos K.Tp (fun s ↦ ((η s : ℤ) : ℝ)) θ =
      2 ^ e * Real.cos θ ^ e * (2 ^ (2 * p) * K.gramReal p a v₃ v₄ θ) := by
    intro θ
    have hw := (laurentCos_widen (2 * K.T + e) (K.Tp - 2 * K.T - e)
      (laurentCosPow (2 * K.T) (fun k ↦ ((K.gramVal a v₃ v₄ k : ℤ) : ℝ)) e) θ).symm
    rw [show 2 * K.T + e + (K.Tp - 2 * K.T - e) = K.Tp by omega] at hw
    rw [hηr, hw, ← two_cos_pow_mul_laurentCos, gramReal_eq p a v₃ v₄ (hsym v₄ m4) θ, mul_pow]
    field_simp
  -- parities and symmetry
  set r := ((par v₁ + par v₂) % 2 + (K.Tp - 2 * K.T)) % 2 with hr
  have hξpar : ∀ t, ξ t ≠ 0 → t % 2 = r := by
    intro t ht
    have hp := HasLaurentParity.shift (T := 2 * K.T)
      (gram_parity (a := a) (hpar v₁ m1) (hpar v₂ m2)) (K.Tp - 2 * K.T)
    rw [← hξr] at hp
    exact hp t (show ((ξ t : ℤ) : ℝ) ≠ 0 by exact_mod_cast ht)
  have hηpar : ∀ s, η s ≠ 0 → s % 2 = r := by
    intro s hs
    have hp := HasLaurentParity.shift (T := 2 * K.T + e)
      (hasLaurentParity_laurentCosPow (T := 2 * K.T) (Nat.mod_lt _ (by norm_num))
        (gram_parity (a := a) (hpar v₃ m3) (hpar v₄ m4)) e) (K.Tp - 2 * K.T - e)
    rw [← hηr] at hp
    rw [hparity]
    exact hp s (show ((η s : ℤ) : ℝ) ≠ 0 by exact_mod_cast hs)
  have hηsym : ∀ s < 2 * K.Tp + 1, η (2 * K.Tp - s) = η s := by
    intro s hs
    have hsy := IsLaurentSymm.shift (isLaurentSymm_laurentCosPow
      (gram_symm (a := a) (hsym v₃ m3) (hsym v₄ m4)) e) (K.Tp - 2 * K.T - e)
    rw [← hηr, show 2 * K.T + e + (K.Tp - 2 * K.T - e) = K.Tp by omega] at hsy
    have h := hsy s hs
    simp only at h
    exact_mod_cast h
  have hA : ∑ t ∈ range K.qp, |((ξ t : ℤ) : ℝ)| ≤ ((K.qp * GS : ℕ) : ℝ) := by
    calc _ ≤ ∑ _t ∈ range K.qp, (GS : ℝ) :=
          sum_le_sum fun t _ ↦ by rw [← Int.cast_abs]; exact_mod_cast hξb t
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hB' : ∑ s ∈ range K.qp, |((η s : ℤ) : ℝ)| ≤ ((K.qp * GT : ℕ) : ℝ) * 2 ^ e := by
    calc _ ≤ ∑ _s ∈ range K.qp, (2 ^ e * GT : ℝ) :=
          sum_le_sum fun s _ ↦ by rw [← Int.cast_abs]; exact_mod_cast hηb s
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hmain := abs_sum_kernelWeight_sub_le hmom hW hc0 hP0 hTP hξpar hηpar hηsym hA hB'
  rw [← hpair] at hmain
  simp only [hpS, hpT] at hmain
  have hsum : ∑ n : Fin (P + 1), quarterSinWeight P n *
      (2 ^ (2 * p) * K.gramReal p a v₁ v₂ (n * Real.pi / (2 * P)) *
        (2 ^ e * Real.cos (n * Real.pi / (2 * P)) ^ e *
          (2 ^ (2 * p) * K.gramReal p a v₃ v₄ (n * Real.pi / (2 * P))))) =
      2 ^ (4 * p + e) * ∑ n : Fin (P + 1), quarterSinWeight P n *
        (Real.cos (n * Real.pi / (2 * P)) ^ e * (K.gramReal p a v₁ v₂ (n * Real.pi / (2 * P)) *
          K.gramReal p a v₃ v₄ (n * Real.pi / (2 * P)))) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show 4 * p + e = 2 * p + 2 * p + e by ring, pow_add, pow_add]
    ring
  rw [hsum] at hmain
  have hp4 : (0 : ℝ) < 2 ^ (4 * p + e) := by positivity
  have hp0 : (0 : ℝ) < 2 ^ r₀ := by positivity
  set Y := ∑ n : Fin (P + 1), quarterSinWeight P n * (Real.cos (n * Real.pi / (2 * P)) ^ e *
    (K.gramReal p a v₁ v₂ (n * Real.pi / (2 * P)) *
      K.gramReal p a v₃ v₄ (n * Real.pi / (2 * P)))) with hYdef
  have hrw : (K.pairing a v₁ v₂ v₃ v₄ e : ℝ) / 2 ^ (r₀ + 4 * p + e) - Y =
      ((K.pairing a v₁ v₂ v₃ v₄ e : ℝ) / 2 ^ r₀ - 2 ^ (4 * p + e) * Y) / 2 ^ (4 * p + e) := by
    rw [show r₀ + 4 * p + e = r₀ + (4 * p + e) by ring, pow_add]
    field_simp
  rw [hrw, abs_div, abs_of_pos hp4, div_le_iff₀ hp4]
  refine hmain.trans (le_of_eq ?_)
  rw [pow_add (2 : ℝ) r₀ (4 * p), pow_add (2 : ℝ) (4 * p) e]
  push_cast
  field_simp

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
