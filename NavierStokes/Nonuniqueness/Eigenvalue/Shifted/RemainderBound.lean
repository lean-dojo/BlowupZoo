/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ConversionRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderSound
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The remainder of the shifted tables

For the tables `Q` of a shifted family `𝒟`, the remainder coefficients
`r = Q - P / 4 + μ W` (`remainderCoeff`), with `P` the table of the route at the spectral
parameter `0` and `W` the odd-sine coefficients `weightedCoeffTrunc` of the weighted velocity of
the stored field, are bounded by a passing remainder check of every row:

* the `β` coefficients of the weighted tables are the `β` sums of the energy data over `2^37`
  (`two_pow_mul_weightedRadialBeta`, `two_pow_mul_weightedPolarBeta`,
  `two_pow_mul_weightedSwirlBeta`): the radial and swirl ones directly, the polar ones with the
  factor `-(2 μ_l)⁻¹` of the doubled polar stencil;
* the rounded conversion entries are within `1/2` of `2^64` times the conversion
  (`abs_convRound_sub_le`);
* hence `|r| ≤ η` for the guard exponents of the check (**`abs_remainderCoeff_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open PDE.Analysis CAS.Numerics Finset FiniteRank
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)

set_option linter.missingDocs true

/-! ### The weighted coefficients from the energy data -/

/-- A column read by `∑_m c_m [t = m]` is the column extended by zero. -/
theorem sum_mul_ite_eq_extCol {N : ℕ} (c : Fin N → ℝ) (t : ℕ) :
    ∑ m : Fin N, c m * (if t = m then 1 else 0) = extCol c t := by
  unfold extCol
  split_ifs with h
  · rw [sum_eq_single ⟨t, h⟩ (fun b _ hb ↦ by
      rw [ite_eq_right fun e ↦ hb (Fin.ext e.symm), mul_zero]) (by simp), ite_eq_left rfl,
      mul_one]
  · exact sum_eq_zero fun m _ ↦ by rw [ite_eq_right (by omega), mul_zero]

/-- The odd cosine coefficients of a column are its `c`-form. -/
theorem radialCosineCoefficients_eq_cFormOf {N : ℕ} (l : ℕ) (c : Fin N → ℝ) (k : Fin (N + 1)) :
    radialCosineCoefficients l c k = cFormOf l c k := by
  classical
  have h₁ : ∀ m : Fin N, (Pi.single m.castSucc (1 : ℝ) : Fin (N + 1) → ℝ) k =
      if (k : ℕ) = m then 1 else 0 := fun m ↦ by
    rw [Pi.single_apply]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_castSucc]) rfl rfl
  have h₂ : ∀ m : Fin N, (Pi.single m.succ (1 : ℝ) : Fin (N + 1) → ℝ) k =
      if (k : ℕ) - 1 = m ∧ 0 < (k : ℕ) then 1 else 0 := fun m ↦ by
    rw [Pi.single_apply]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_succ]; omega) rfl rfl
  simp only [radialCosineCoefficients, Finset.sum_apply, Pi.smul_apply, radialCosineColumn,
    Pi.sub_apply, smul_eq_mul]
  unfold cFormOf predCol
  by_cases hl : l = 0
  · simp only [hl, ite_true, Pi.zero_apply, sub_zero, h₁]
    exact sum_mul_ite_eq_extCol c k
  · simp only [hl, ite_false, mul_sub, sum_sub_distrib, h₁, h₂, sum_mul_ite_eq_extCol]
    congr 1
    by_cases hk : 0 < (k : ℕ)
    · rw [ite_eq_left hk, ← sum_mul_ite_eq_extCol c ((k : ℕ) - 1)]
      exact sum_congr rfl fun m _ ↦ by simp only [hk, and_true]
    · rw [ite_eq_right hk]
      exact sum_eq_zero fun m _ ↦ by simp only [hk, and_false, ite_false, mul_zero]

/-- The polar overwrite is `-(2 μ_l)⁻¹` times the doubled polar stencil of the radial column. -/
theorem polar_eq_polarStencil {M L : ℕ} (B : OddCoefficients M L) (m : Fin (M + 1)) (l : Fin L) :
    B.polar m l = -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ *
      polarStencil l (fun k ↦ B.radial k l) m := by
  rw [B.polar_eq, OddTrig.oddPolarOverwrite, ← two_mul_sum_oddDivergenceColumnOf]
  field_simp

/-- The stored fields have scale `22`. -/
theorem TableFamily.fieldN_scale (𝒟 : TableFamily) (a : ℕ) : (𝒟.fieldN a).scale = 22 :=
  𝒟.field_scale _

variable {𝒟 : TableFamily} {a : ℕ}

/-- The `β` coefficients of the weighted radial table are the radial `β` sums over `2^37`. -/
theorem two_pow_mul_weightedRadialBeta (ha : a < 25) (i : Fin 302) (l : Fin 150) :
    2 ^ 37 * (𝒟.fieldN a).weightedRadialBeta i l = tanInt 𝒟 0 a l i := by
  unfold OddCoefficients.weightedRadialBeta tanInt
  rw [mul_sum, show Determinant.srcRows 300 0 = 301 from rfl, Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [radialCosineCoefficients_eq_cFormOf, Int.cast_mul, dataInt_eq 𝒟 ha (by norm_num) l k]
  simp only [Determinant.srcCoeff]
  ring

/-- The `β` coefficients of the weighted polar table are `-(2 μ_l)⁻¹` times the stencil `β`
sums over `2^37`. -/
theorem two_pow_mul_weightedPolarBeta (ha : a < 25) (i : Fin 302) (l : Fin 150) :
    2 ^ 37 * (𝒟.fieldN a).weightedPolarBeta i l =
      -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ * tanInt 𝒟 1 a l i := by
  unfold OddCoefficients.weightedPolarBeta tanInt
  rw [mul_sum, show Determinant.srcRows 300 1 = 302 from rfl, Int.cast_sum, mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [radialCosineCoefficients_eq_cFormOf, Int.cast_mul, dataInt_eq 𝒟 ha (by norm_num) l k]
  have hp : (fun m : Fin 301 ↦ (𝒟.fieldN a).polar m l) = fun m : Fin 301 ↦
      -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ *
        polarStencil l (fun k ↦ (𝒟.fieldN a).radial k l) (m : ℕ) :=
    funext fun m ↦ polar_eq_polarStencil _ m l
  rw [hp, cFormOf_smul]
  simp only [Determinant.srcCoeff]
  ring

/-- The `β` coefficients of the weighted swirl table are the swirl `β` sums over `2^37`. -/
theorem two_pow_mul_weightedSwirlBeta (ha : a < 25) (i : Fin 302) (l : Fin 150) :
    2 ^ 37 * (𝒟.fieldN a).weightedSwirlBeta i l = tanInt 𝒟 2 a l i := by
  unfold OddCoefficients.weightedSwirlBeta tanInt
  rw [mul_sum, show Determinant.srcRows 300 2 = 301 from rfl, Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [radialCosineCoefficients_eq_cFormOf, Int.cast_mul, dataInt_eq 𝒟 ha (by norm_num) l k]
  simp only [Determinant.srcCoeff, vanishingCosineBranch]
  ring

/-! ### The rounded conversion -/

/-- The rounded conversion entries are within `1/2` of `2^64` times numerator over denominator. -/
theorem abs_convRound_sub_le (c l j : ℕ) :
    |(convRound c l j : ℝ) - 2 ^ 64 * convRoundNum c l j / convRoundDen c l| ≤ 1 / 2 := by
  have hD : 0 < convRoundDen c l := by
    unfold convRoundDen
    cases Nat.beq c 0 <;> simp only [Bool.cond_true, Bool.cond_false, Nat.mul_eq, Nat.pow_eq] <;>
      positivity
  set N := 2 ^ 65 * convRoundNum c l j + convRoundDen c l
  set D := 2 * convRoundDen c l
  have hq : convRound c l j = N / D := rfl
  have hD' : (0 : ℝ) < D := by positivity
  have h₁ : ((N / D : ℕ) : ℝ) * D ≤ N := by exact_mod_cast Nat.div_mul_le_self N D
  have h₂ : (N : ℝ) < ((N / D : ℕ) + 1) * D := by
    have := Nat.lt_div_mul_add (a := N) (show 0 < D by positivity)
    exact_mod_cast (by linarith : N < (N / D + 1) * D)
  have hND : (N : ℝ) / D = 2 ^ 64 * convRoundNum c l j / convRoundDen c l + 1 / 2 := by
    simp only [N, D]
    push_cast
    field_simp
    ring
  rw [hq, abs_le]
  have e₁ : ((N / D : ℕ) : ℝ) ≤ N / D := by rw [le_div_iff₀ hD']; exact h₁
  have e₂ : (N : ℝ) / D < (N / D : ℕ) + 1 := by rw [div_lt_iff₀ hD']; exact h₂
  constructor <;> linarith

/-- The radial conversion as a quotient of the rounded entries' numerator and denominator. -/
theorem angularConversion_eq_convRound_zero (hcb : ∀ n < 303,
    slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n) (l j : Fin 150) :
    (angularConversion 150 l j : ℝ) = convRoundNum 0 l j / convRoundDen 0 l := by
  rw [Determinant.angularConversion_eq_int]
  simp only [convRoundNum, convRoundDen, show Nat.beq 0 0 = true from rfl, Bool.cond_true,
    Determinant.oddCosineFast_eq hcb (by omega : (l : ℕ) < 151), Nat.pow_eq]
  push_cast
  rfl

/-- The polar conversion `(2j+1) conv_{lj} / (2 μ_l)` as the quotient of the rounded entries'
numerator and denominator. -/
theorem angularConversion_eq_convRound_one (hcb : ∀ n < 303,
    slot 640 n SpectralProfile.centralBinomLiteral = centralBinomRec n) (l j : Fin 150) :
    (2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ * ((2 * ((j : ℕ) : ℝ) + 1) *
      (angularConversion 150 l j : ℝ)) = convRoundNum 1 l j / convRoundDen 1 l := by
  rw [Determinant.angularConversion_eq_int]
  simp only [convRoundNum, convRoundDen, show Nat.beq 1 0 = false from rfl, Bool.cond_false,
    Determinant.oddCosineFast_eq hcb (by omega : (l : ℕ) < 151), Nat.pow_eq, Nat.mul_eq]
  push_cast
  field_simp

/-! ### The stored conversion rows -/

/-- The stored conversion rows are the packed rounded entries. -/
theorem convRowsAt_getD {c l : ℕ} (hc : c < 2) (hl : l < 150) :
    (convRowsAt c).getD l 0 = convRoundRow c l :=
  (convRows_check ⟨c, hc⟩ ⟨l, hl⟩).1

/-- The rounded conversion entries are below `2^66`. -/
theorem convRound_lt {c l j : ℕ} (hc : c < 2) (hl : l < 150) (hj : j < 150) :
    convRound c l j < 2 ^ 66 :=
  Nat.blt_eq.mp (natAll_spec (convRows_check ⟨c, hc⟩ ⟨l, hl⟩).2 hj)

/-- The stored sums are the sums of the stored conversion rows. -/
theorem convSumAt_eq {c : ℕ} (hc : c < 2) : convSumAt c = listRowSum (convRowsAt c) :=
  (convSum_check ⟨c, hc⟩).1

/-- There are `150` stored conversion rows. -/
theorem length_convRowsAt {c : ℕ} (hc : c < 2) : (convRowsAt c).length = 150 :=
  (convSum_check ⟨c, hc⟩).2

/-! ### The remainder -/

/-- The coefficients of the table `Q` of the field `a`: the entries `150 a + l` of the rows of
`Q` over `2^37`. -/
def qCoeff (Q : ℕ → ℕ → ℕ) (a : ℕ) (k : Fin 3) (m : Fin 301) (l : Fin 150) : ℝ :=
  (signedSlot 128 (150 * a + l) (Q k m) : ℝ) / 2 ^ 37

/-- The table `Q` of the field `a`, read at the degrees of the residual kernel. -/
def qTable (Q : ℕ → ℕ → ℕ) (a : ℕ) (k : Fin 3) :
    PDE.Analysis.TrigPoly2 (2 * 1200 + 1 + (2 * 300 + 3) + 3) (2 * 150 + 2 * 150 + 1) ℝ :=
  (Determinant.oddPTable (qCoeff Q a) k).resize

/-- **The remainder coefficients** `Q - P / 4 + μ W` of the field `a`. -/
def remainderCoeff (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (μ : ℝ) (a : ℕ) (k : Fin 3) (m : Fin 301)
    (l : Fin 150) : ℝ :=
  qCoeff Q a k m l - Determinant.storedPCoeff Determinant.residualKernel a k m l / 4 +
    μ * (𝒟.fieldN a).weightedCoeffTrunc k m l

variable {T Q : ℕ → ℕ → ℕ} {n d gMix gSw : ℕ}

/-- The weighted radial coefficients from the radial `β` sums and the conversion quotients. -/
theorem weightedCoeffTrunc_zero (ha : a < 25) (i : Fin 301) (j : Fin 150) :
    (𝒟.fieldN a).weightedCoeffTrunc 0 i j = (∑ l ∈ range 150, (tanInt 𝒟 0 a l i : ℝ) *
      (convRoundNum 0 l j / convRoundDen 0 l)) / 2 ^ 37 := by
  -- `rw`, not `simp only`: as a definitional step this unfolding takes the kernel minutes and tens
  -- of gigabytes once every body is visible, as in leanchecker's replay
  rw [OddCoefficients.weightedCoeffTrunc, OddCoefficients.weightedCoeff, Matrix.cons_val_zero]
  rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun l ↦ (tanInt 𝒟 0 a l i : ℝ) *
    (convRoundNum 0 l j / convRoundDen 0 l) / 2 ^ 37)]
  refine sum_congr rfl fun l _ ↦ ?_
  have h := two_pow_mul_weightedRadialBeta (𝒟 := 𝒟) ha i.castSucc l
  rw [Fin.val_castSucc] at h
  rw [angularConversion_eq_convRound_zero (fun n hn ↦ slot_centralBinomLiteral hn), ← h]
  ring

/-- The weighted polar coefficients from the stencil `β` sums and the conversion quotients. -/
theorem weightedCoeffTrunc_one (ha : a < 25) (i : Fin 301) (j : Fin 150) :
    (𝒟.fieldN a).weightedCoeffTrunc 1 i j = -(∑ l ∈ range 150, (tanInt 𝒟 1 a l i : ℝ) *
      (convRoundNum 1 l j / convRoundDen 1 l)) / 2 ^ 37 := by
  rw [OddCoefficients.weightedCoeffTrunc, OddCoefficients.weightedCoeff, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [neg_div, sum_div, ← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun l ↦
    -((tanInt 𝒟 1 a l i : ℝ) * (convRoundNum 1 l j / convRoundDen 1 l) / 2 ^ 37))]
  refine sum_congr rfl fun l _ ↦ ?_
  have h := two_pow_mul_weightedPolarBeta (𝒟 := 𝒟) ha i.castSucc l
  rw [Fin.val_castSucc] at h
  rw [← angularConversion_eq_convRound_one (fun n hn ↦ slot_centralBinomLiteral hn)]
  have e : (𝒟.fieldN a).weightedPolarBeta i.castSucc l =
      -(2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)))⁻¹ * tanInt 𝒟 1 a l i / 2 ^ 37 := by
    rw [← h]; ring
  rw [e]
  ring

/-- The weighted swirl coefficients from the swirl `β` sums. -/
theorem weightedCoeffTrunc_two (ha : a < 25) (i : Fin 301) (j : Fin 150) :
    (𝒟.fieldN a).weightedCoeffTrunc 2 i j = (tanInt 𝒟 2 a j i : ℝ) / 2 ^ 37 := by
  rw [OddCoefficients.weightedCoeffTrunc, OddCoefficients.weightedCoeff, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have h := two_pow_mul_weightedSwirlBeta (𝒟 := 𝒟) ha i.castSucc j
  rw [Fin.val_castSucc] at h
  rw [← h]
  ring

/-- The error of the rounded conversion in a mixed row: `∑_l t_l (2^64 x_l - R_l)` is at most
`75 · 2^44` for `β` sums within `2^44`. -/
theorem abs_sum_convRound_err_le {c : ℕ} {t : ℕ → ℤ} (ht : ∀ l < 150, |t l| ≤ 2 ^ 44) (j : ℕ) :
    |∑ l ∈ range 150, (t l : ℝ) *
      (2 ^ 64 * (convRoundNum c l j / convRoundDen c l) - convRound c l j)| ≤ 75 * 2 ^ 44 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ ↦ (2 ^ 44 * (1 / 2) : ℝ)) fun l hl ↦ ?_).trans
    (by rw [sum_const, card_range, nsmul_eq_mul]; norm_num)
  rw [abs_mul]
  have h₁ : |(t l : ℝ)| ≤ 2 ^ 44 := by exact_mod_cast ht l (mem_range.mp hl)
  have h₂ := abs_convRound_sub_le c l j
  rw [mul_div_assoc, abs_sub_comm] at h₂
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)

/-- The coefficients of `Q` are the entries of its rows over `2^37`. -/
theorem qCoeff_apply (Q : ℕ → ℕ → ℕ) (a : ℕ) (k : Fin 3) (i : Fin 301) (j : Fin 150) :
    qCoeff Q a k i j = (signedSlot 128 (150 * a + j) (Q k i) : ℝ) / 2 ^ 37 :=
  rfl

/-- The coefficients of `P` are the entries of its rows over `2^37`. -/
theorem storedPCoeff_apply (a : ℕ) (k : Fin 3) (i : Fin 301) (j : Fin 150) :
    Determinant.storedPCoeff Determinant.residualKernel a k i j =
      (signedSlot 128 (150 * a + j) (pRow k i) : ℝ) / 2 ^ 37 :=
  rfl

section Remainder

variable (hT : IsDataTable 𝒟 T) (hn : n ≤ 64) (hd : d ≤ 1024) (hd₀ : 0 < d)
  (hcheck : ∀ k < 3, ∀ i < 301, remainderRowCheck T Q convRowsAt convSumAt n d gMix gSw k i = true)
include hT hn hd hd₀ hcheck

/-- The radial and polar remainders: `4d 2^101 r` is the checked integer plus `±4n` times the
error of the rounded conversion, for the weighted coefficients `σ ∑_l t_l x_l / 2^37` and the
sign `mixSign n k = σ 4n`. -/
theorem abs_remainderCoeff_mix_le {k : ℕ} (hk : k < 2) (ha : a < 25)
    (i : Fin 301) (j : Fin 150) {σ : ℝ} (hσ : (mixSign n k : ℝ) = σ * (4 * n)) (hσ₁ : |σ| = 1)
    (hW : (𝒟.fieldN a).weightedCoeffTrunc ⟨k, by omega⟩ i j = σ * (∑ l ∈ range 150,
      (tanInt 𝒟 k a l i : ℝ) * (convRoundNum k l j / convRoundDen k l)) / 2 ^ 37) :
    |remainderCoeff 𝒟 Q ((n : ℝ) / d) a ⟨k, by omega⟩ i j| ≤
      ((2 : ℝ) ^ (gMix - 1) + 300 * n * 2 ^ 44) / (4 * d * 2 ^ 101) := by
  have hm := abs_mixInt_le hT (fun l hl ↦ convRowsAt_getD hk hl) (length_convRowsAt hk)
    (convSumAt_eq hk) (fun l hl j hj ↦ convRound_lt hk hl hj) hn hd hk i.isLt
    (hcheck k (by omega) i i.isLt) ha j.isLt
  have ht : ∀ l < 150, |tanInt 𝒟 k a l i| ≤ 2 ^ 44 := fun l hl ↦
    abs_tanInt_le_of_check hT (by omega) i.isLt (hcheck k (by omega) i i.isLt) ha hl
  have hE := abs_sum_convRound_err_le (c := k) ht j
  have hES : ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) *
      (2 ^ 64 * (convRoundNum k l j / convRoundDen k l) - convRound k l j) =
      2 ^ 64 * ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) * (convRoundNum k l j / convRoundDen k l) -
        ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) * (convRound k l j : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ ↦ by ring
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hq := qCoeff_apply Q a ⟨k, by omega⟩ i j
  have hp := storedPCoeff_apply a ⟨k, by omega⟩ i j
  have key : (4 * d * 2 ^ 101 : ℝ) * remainderCoeff 𝒟 Q ((n : ℝ) / d) a ⟨k, by omega⟩ i j =
      mixInt 𝒟 Q n d k i a j + mixSign n k * ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) *
        (2 ^ 64 * (convRoundNum k l j / convRoundDen k l) - convRound k l j) := by
    unfold remainderCoeff mixInt
    rw [hq, hp, hW, hES]
    push_cast
    rw [hσ]
    generalize ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) * (convRoundNum k l j / convRoundDen k l) =
      Sx
    generalize ∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) * (convRound k l j : ℝ) = S₂
    field_simp
    ring
  have hs : |(mixSign n k : ℝ)| ≤ 4 * n := by
    rw [hσ, abs_mul, hσ₁, one_mul, abs_of_nonneg (by positivity)]
  rw [le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (by positivity : (0 : ℝ) < 4 * d * 2 ^ 101), ← abs_mul, key]
  refine (abs_add_le _ _).trans (add_le_add (by exact_mod_cast hm) ?_)
  rw [abs_mul]
  calc |(mixSign n k : ℝ)| * |∑ l ∈ range 150, (tanInt 𝒟 k a l i : ℝ) *
        (2 ^ 64 * (convRoundNum k l j / convRoundDen k l) - convRound k l j)| ≤
        4 * n * (75 * 2 ^ 44) := mul_le_mul hs hE (abs_nonneg _) (by positivity)
    _ = 300 * n * 2 ^ 44 := by ring

/-- The swirl remainders: `4d 2^37 r` is the checked integer. -/
theorem abs_remainderCoeff_swirl_le (ha : a < 25) (i : Fin 301) (j : Fin 150) :
    |remainderCoeff 𝒟 Q ((n : ℝ) / d) a 2 i j| ≤ (2 : ℝ) ^ (gSw - 1) / (4 * d * 2 ^ 37) := by
  have hm := abs_swirlInt_le hT hn hd i.isLt (hcheck 2 (by norm_num) i i.isLt) ha j.isLt
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hq := qCoeff_apply Q a 2 i j
  have hp := storedPCoeff_apply a 2 i j
  have key : (4 * d * 2 ^ 37 : ℝ) * remainderCoeff 𝒟 Q ((n : ℝ) / d) a 2 i j =
      swirlInt 𝒟 Q n d i a j := by
    unfold remainderCoeff swirlInt
    rw [hq, hp, weightedCoeffTrunc_two ha, show ((2 : Fin 3) : ℕ) = 2 from rfl]
    push_cast
    field_simp
  rw [le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (by positivity : (0 : ℝ) < 4 * d * 2 ^ 37), ← abs_mul, key]
  exact_mod_cast hm

/-- **The remainder of the shifted tables.** If every row of every component passes the
remainder check, every remainder coefficient `Q - P / 4 + (n / d) W` of every field is at most
`η`, for `η` above the bounds of the guard exponents. -/
theorem abs_remainderCoeff_le {η : ℝ}
    (hηm : ((2 : ℝ) ^ (gMix - 1) + 300 * n * 2 ^ 44) / (4 * d * 2 ^ 101) ≤ η)
    (hηs : (2 : ℝ) ^ (gSw - 1) / (4 * d * 2 ^ 37) ≤ η) (ha : a < 25) (k : Fin 3) (i : Fin 301)
    (j : Fin 150) : |remainderCoeff 𝒟 Q ((n : ℝ) / d) a k i j| ≤ η := by
  fin_cases k
  · refine (abs_remainderCoeff_mix_le hT hn hd hd₀ hcheck (k := 0) (by norm_num) ha i j
      (σ := 1) (by simp [mixSign]) (by simp) ?_).trans hηm
    rw [one_mul]
    exact weightedCoeffTrunc_zero ha i j
  · refine (abs_remainderCoeff_mix_le hT hn hd hd₀ hcheck (k := 1) (by norm_num) ha i j
      (σ := -1) (by simp [mixSign]) (by simp) ?_).trans hηm
    rw [neg_one_mul]
    exact weightedCoeffTrunc_one ha i j
  · exact (abs_remainderCoeff_swirl_le hT hn hd hd₀ hcheck ha i j).trans hηs

end Remainder

end NavierStokes.Nonuniqueness.Shifted
