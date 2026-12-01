/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.OddTableEnergy
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedTrig

/-!
# The weighted velocity of an odd finite-rank field as an odd-sine table

The weighted frame components `sin β / cos² β ⟪e_k, F⟫` of an odd finite-rank field `F` are the
values of `weightedVelocityTrig k = sin β · (U_k / cos β)`, where the velocity tables `U_k` are
odd cosines `cos ((2k+1)β)` in `β`. Since

`tan β · cos ((2k+1)β) = sin ((2k+1)β) + 2 ∑_{i<k} (-1)^(k-i) sin ((2i+1)β)`

(`sin_mul_cos_odd`, with the integer coefficients `tanCosCoeff`), the weighted components are
odd-sine tables in the form of `Determinant.oddPTable`, with the explicit coefficients
`weightedCoeff` (`eval_weightedVelocityTrig_eq_oddPTable`):

* radial: `∑_l A⁰_{il} conv_{lj}` on `sin ((2i+1)β) cos ((2j+1)θ)`;
* polar: `∑_l A¹_{il} (2j+1) conv_{lj}` on `sin ((2i+1)β) sin ((2j+1)θ)`;
* swirl: `A²_{il}` on `sin ((2i+1)β) sin ((2l+2)θ)`;

where `conv = Eigenpair.angularConversion` and `Aᵏ_{il} = ∑_k' d_{k'l} tanCosCoeff k' i` with the
odd cosine coefficients `d = radialCosineCoefficients` of the radial, polar and swirl columns
(`weightedRadialBeta`, `weightedPolarBeta`, `weightedSwirlBeta`). The coefficients reach
`sin ((2M+3)β)`; when the top radial row vanishes the last one is zero (`weightedCoeff_last`), so
the table fits `oddPTable` with `K = M` (`eval_oddPTable_weightedCoeffTrunc`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Real Finset PDE.Analysis PDE.Analysis.TrigPoly2
  PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Determinant OddTrig
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)
open scoped RealInnerProductSpace

set_option linter.missingDocs true

/-! ### `tan β` times the odd cosines -/

/-- The coefficient of `sin ((2i+1)β)` in `tan β · cos ((2k+1)β)`: `1` at `i = k`,
`2 (-1)^(k-i)` for `i < k` and `0` for `i > k`. -/
def tanCosCoeff (k i : ℕ) : ℤ :=
  if i = k then 1 else if i < k then 2 * (-1) ^ (k - i) else 0

/-- The coefficients at `k + 1` from those at `k`. -/
theorem tanCosCoeff_succ_of_le {k i : ℕ} (hi : i ≤ k) :
    (tanCosCoeff (k + 1) i : ℝ) = -tanCosCoeff k i - if i = k then 1 else 0 := by
  unfold tanCosCoeff
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left rfl,
      show i + 1 - i = 1 by omega]
    push_cast
    ring
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left hlt, ite_eq_right (by omega), show k + 1 - i = (k - i) + 1 by omega, pow_succ]
    push_cast
    ring

/-- The coefficients vanish above the diagonal. -/
theorem tanCosCoeff_eq_zero {k i : ℕ} (hi : k < i) : tanCosCoeff k i = 0 := by
  unfold tanCosCoeff
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **`tan β cos ((2k+1)β)` in odd sines**, multiplied out by `cos β`:
`sin β cos ((2k+1)β) = cos β ∑_{i ≤ k} tanCosCoeff k i sin ((2i+1)β)`. -/
theorem sin_mul_cos_odd (k : ℕ) (β : ℝ) :
    sin β * cos ((2 * (k : ℝ) + 1) * β) =
      cos β * ∑ i ∈ range (k + 1), (tanCosCoeff k i : ℝ) * sin ((2 * (i : ℝ) + 1) * β) := by
  induction k with
  | zero => simp [tanCosCoeff, mul_comm]
  | succ k ih =>
    have hsum : ∑ i ∈ range (k + 1 + 1), (tanCosCoeff (k + 1) i : ℝ) *
          sin ((2 * (i : ℝ) + 1) * β) =
        sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * β) - sin ((2 * (k : ℝ) + 1) * β) -
          ∑ i ∈ range (k + 1), (tanCosCoeff k i : ℝ) * sin ((2 * (i : ℝ) + 1) * β) := by
      rw [sum_range_succ, show (tanCosCoeff (k + 1) (k + 1) : ℝ) = 1 by simp [tanCosCoeff],
        one_mul]
      have h : ∀ i ∈ range (k + 1), (tanCosCoeff (k + 1) i : ℝ) * sin ((2 * (i : ℝ) + 1) * β) =
          -((tanCosCoeff k i : ℝ) * sin ((2 * (i : ℝ) + 1) * β)) -
            (if i = k then sin ((2 * (i : ℝ) + 1) * β) else 0) := fun i hi ↦ by
        rw [tanCosCoeff_succ_of_le (by simpa [Nat.lt_succ_iff] using hi)]
        split_ifs <;> ring
      rw [sum_congr rfl h, sum_sub_distrib, sum_neg_distrib, sum_ite_eq' (range (k + 1)) k,
        ite_eq_left (mem_range.mpr (Nat.lt_succ_self k))]
      ring
    rw [hsum, mul_sub, ← ih]
    have e1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * β = (2 * (k : ℝ) + 2) * β + β := by push_cast; ring
    have e2 : (2 * (k : ℝ) + 1) * β = (2 * (k : ℝ) + 2) * β - β := by ring
    rw [e1, e2, cos_add, sin_add, cos_sub, sin_sub]
    ring

/-- The identity with the sum over `Fin N`, for any `N > k`. -/
theorem sin_mul_cos_odd_eq_sum_fin {N k : ℕ} (hk : k < N) (β : ℝ) :
    sin β * cos ((2 * (k : ℝ) + 1) * β) =
      cos β * ∑ i : Fin N, (tanCosCoeff k i : ℝ) * sin ((2 * ((i : ℕ) : ℝ) + 1) * β) := by
  rw [sin_mul_cos_odd, Fin.sum_univ_eq_sum_range
    (fun i ↦ (tanCosCoeff k i : ℝ) * sin ((2 * (i : ℝ) + 1) * β))]
  congr 1
  refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi ↦ ?_
  rw [tanCosCoeff_eq_zero (by simpa using hi), Int.cast_zero, zero_mul]

/-! ### Reordering finite sums -/

/-- Four finite sums in the order `(c, d, b, a)`. -/
private theorem sum_comm₄ {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        sum_congr rfl fun a _ ↦ sum_comm_cycle.symm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_comm_cycle.symm
    _ = _ := sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ sum_comm

/-! ### The angular modes -/

/-- The radial angular modes are `cos ((2l+1)θ)`. -/
theorem oddThetaMode_zero (l : ℕ) (θ : ℝ) :
    oddThetaMode 0 l θ = cos ((2 * (l : ℝ) + 1) * θ) := by
  simp [oddThetaMode, thetaKind, oddThetaFreq]

/-- The polar angular modes are `sin ((2l+1)θ)`. -/
theorem oddThetaMode_one (l : ℕ) (θ : ℝ) :
    oddThetaMode 1 l θ = sin ((2 * (l : ℝ) + 1) * θ) := by
  simp [oddThetaMode, thetaKind, oddThetaFreq]

/-- The swirl angular modes are `sin ((2l+2)θ)`. -/
theorem oddThetaMode_two (l : ℕ) (θ : ℝ) :
    oddThetaMode 2 l θ = sin ((2 * (l : ℝ) + 2) * θ) := by
  simp [oddThetaMode, thetaKind, oddThetaFreq]

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-! ### The coefficients -/

/-- The `β` coefficients of the weighted radial table: `∑_k d_{kl} tanCosCoeff k i`, with the odd
cosine coefficients `d` of the radial column `l`. -/
def weightedRadialBeta (i : Fin (M + 2)) (l : Fin L) : ℝ :=
  ∑ k : Fin (M + 1), radialCosineCoefficients l (fun m ↦ B.radial m l) k * tanCosCoeff k i

/-- The `β` coefficients of the weighted polar table, from the polar overwrite. -/
def weightedPolarBeta (i : Fin (M + 2)) (l : Fin L) : ℝ :=
  ∑ k : Fin (M + 2), radialCosineCoefficients l (fun m ↦ B.polar m l) k * tanCosCoeff k i

/-- The `β` coefficients of the weighted swirl table. -/
def weightedSwirlBeta (i : Fin (M + 2)) (l : Fin L) : ℝ :=
  ∑ k : Fin (M + 1),
    radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l) k * tanCosCoeff k i

/-- **The odd-sine coefficients of the weighted velocity tables**, on
`sin ((2i+1)β) · oddThetaMode k j θ`: the radial and polar `β` coefficients against the angular
conversion `conv_{lj}` (times `2j+1` for the polar component), and the swirl ones directly. -/
def weightedCoeff : Fin 3 → Fin (M + 2) → Fin L → ℝ :=
  ![fun i j ↦ ∑ l, B.weightedRadialBeta i l * (angularConversion L l j : ℝ),
    fun i j ↦ ∑ l, B.weightedPolarBeta i l * ((2 * ((j : ℕ) : ℝ) + 1) *
      (angularConversion L l j : ℝ)),
    fun i j ↦ B.weightedSwirlBeta i j]

/-! ### The weighted tables are the odd-sine tables -/

/-- The radial component of `cos_mul_eval_oddPTable_weightedCoeff`. -/
theorem cos_mul_eval_oddPTable_weightedCoeff_zero (β θ : ℝ) :
    cos β * (oddPTable B.weightedCoeff 0).eval β θ = sin β * (B.velocityTrig 0).eval β θ := by
  have hU : (B.velocityTrig 0).eval β θ = ∑ l : Fin L, ∑ k : Fin (M + 1), ∑ j : Fin L,
      radialCosineCoefficients l (fun m ↦ B.radial m l) k * (angularConversion L l j : ℝ) *
        cos ((2 * ((k : ℕ) : ℝ) + 1) * β) * cos ((2 * ((j : ℕ) : ℝ) + 1) * θ) := by
    simp only [velocityTrig, Matrix.cons_val_zero, radialTrig, radialTable, eval_sum,
      eval_monomial, trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    rfl
  rw [eval_oddPTable, hU, mul_sum, mul_sum]
  simp only [weightedCoeff, Matrix.cons_val_zero, weightedRadialBeta, oddThetaMode_zero,
    sum_mul, mul_sum]
  rw [sum_comm₄]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  have h := sin_mul_cos_odd_eq_sum_fin (N := M + 2) (k := k) (by omega) β
  calc ∑ i : Fin (M + 2), cos β * (radialCosineCoefficients l (fun m ↦ B.radial m l) k *
        (tanCosCoeff k i : ℝ) * (angularConversion L l j : ℝ) * sin ((2 * ((i : ℕ) : ℝ) + 1) * β) *
        cos ((2 * ((j : ℕ) : ℝ) + 1) * θ)) =
      radialCosineCoefficients l (fun m ↦ B.radial m l) k * (angularConversion L l j : ℝ) *
        cos ((2 * ((j : ℕ) : ℝ) + 1) * θ) * (cos β * ∑ i : Fin (M + 2), (tanCosCoeff k i : ℝ) *
          sin ((2 * ((i : ℕ) : ℝ) + 1) * β)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [← h]; ring

/-- The polar component of `cos_mul_eval_oddPTable_weightedCoeff`. -/
theorem cos_mul_eval_oddPTable_weightedCoeff_one (β θ : ℝ) :
    cos β * (oddPTable B.weightedCoeff 1).eval β θ = sin β * (B.velocityTrig 1).eval β θ := by
  have hU : (B.velocityTrig 1).eval β θ = ∑ l : Fin L, ∑ k : Fin (M + 2), ∑ j : Fin L,
      radialCosineCoefficients l (fun m ↦ B.polar m l) k *
        ((2 * ((j : ℕ) : ℝ) + 1) * (angularConversion L l j : ℝ)) *
        cos ((2 * ((k : ℕ) : ℝ) + 1) * β) * sin ((2 * ((j : ℕ) : ℝ) + 1) * θ) := by
    simp only [velocityTrig, Matrix.cons_val_one, Matrix.cons_val_zero, polarTrig, polarTable,
      eval_sum, eval_monomial, trigMode_zero, trigMode_one, Algebra.algebraMap_self,
      RingHom.id_apply]
    push_cast
    rfl
  rw [eval_oddPTable, hU, mul_sum, mul_sum]
  simp only [weightedCoeff, Matrix.cons_val_one, Matrix.cons_val_zero, weightedPolarBeta,
    oddThetaMode_one, sum_mul, mul_sum]
  rw [sum_comm₄]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  have h := sin_mul_cos_odd_eq_sum_fin (N := M + 2) (k := k) k.isLt β
  calc ∑ i : Fin (M + 2), cos β * (radialCosineCoefficients l (fun m ↦ B.polar m l) k *
        (tanCosCoeff k i : ℝ) * ((2 * ((j : ℕ) : ℝ) + 1) * (angularConversion L l j : ℝ)) *
        sin ((2 * ((i : ℕ) : ℝ) + 1) * β) * sin ((2 * ((j : ℕ) : ℝ) + 1) * θ)) =
      radialCosineCoefficients l (fun m ↦ B.polar m l) k *
        ((2 * ((j : ℕ) : ℝ) + 1) * (angularConversion L l j : ℝ)) *
        sin ((2 * ((j : ℕ) : ℝ) + 1) * θ) * (cos β * ∑ i : Fin (M + 2), (tanCosCoeff k i : ℝ) *
          sin ((2 * ((i : ℕ) : ℝ) + 1) * β)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [← h]; ring

/-- The swirl component of `cos_mul_eval_oddPTable_weightedCoeff`. -/
theorem cos_mul_eval_oddPTable_weightedCoeff_two (β θ : ℝ) :
    cos β * (oddPTable B.weightedCoeff 2).eval β θ = sin β * (B.velocityTrig 2).eval β θ := by
  have hU : (B.velocityTrig 2).eval β θ = ∑ l : Fin L, ∑ k : Fin (M + 1),
      radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l) k *
        cos ((2 * ((k : ℕ) : ℝ) + 1) * β) * sin ((2 * ((l : ℕ) : ℝ) + 2) * θ) := by
    simp only [velocityTrig, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, swirlTrig,
      swirlTable, eval_sum, eval_monomial, trigMode_zero, trigMode_one, Algebra.algebraMap_self,
      RingHom.id_apply]
    push_cast
    rfl
  rw [eval_oddPTable, hU, mul_sum]
  simp only [weightedCoeff, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    weightedSwirlBeta, oddThetaMode_two, sum_mul, mul_sum]
  rw [← sum_comm_cycle]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ ?_
  have h := sin_mul_cos_odd_eq_sum_fin (N := M + 2) (k := k) (by omega) β
  calc ∑ i : Fin (M + 2), cos β *
        (radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l) k *
          (tanCosCoeff k i : ℝ) * sin ((2 * ((i : ℕ) : ℝ) + 1) * β) *
          sin ((2 * ((l : ℕ) : ℝ) + 2) * θ)) =
      radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l) k *
        sin ((2 * ((l : ℕ) : ℝ) + 2) * θ) * (cos β * ∑ i : Fin (M + 2),
          (tanCosCoeff k i : ℝ) * sin ((2 * ((i : ℕ) : ℝ) + 1) * β)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [← h]; ring

/-- **The odd-sine table times `cos β` is `sin β` times the velocity table**, at every
`(β, θ)`. -/
theorem cos_mul_eval_oddPTable_weightedCoeff (k : Fin 3) (β θ : ℝ) :
    cos β * (oddPTable B.weightedCoeff k).eval β θ = sin β * (B.velocityTrig k).eval β θ := by
  fin_cases k
  · exact B.cos_mul_eval_oddPTable_weightedCoeff_zero β θ
  · exact B.cos_mul_eval_oddPTable_weightedCoeff_one β θ
  · exact B.cos_mul_eval_oddPTable_weightedCoeff_two β θ

/-- **The weighted velocity tables are odd-sine tables.** Where `cos β ≠ 0`, the weighted
velocity table `sin β · U_k / cos β` takes the values of `oddPTable B.weightedCoeff k`. -/
theorem eval_weightedVelocityTrig_eq_oddPTable {β : ℝ} (hβ : cos β ≠ 0) (k : Fin 3) (θ : ℝ) :
    (B.weightedVelocityTrig k).eval β θ = (oddPTable B.weightedCoeff k).eval β θ := by
  have hq := eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ
  refine mul_left_cancel₀ hβ ?_
  rw [B.cos_mul_eval_oddPTable_weightedCoeff k β θ, weightedVelocityTrig,
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ, ← hq]
  ring

/-! ### The top coefficient -/

/-- The odd cosine coefficient of degree `2N + 1` of a column vanishes when its top entry
does. -/
theorem radialCosineCoefficients_last {N : ℕ} (l : ℕ) (c : Fin N → ℝ)
    (hc : ∀ m : Fin N, (m : ℕ) + 1 = N → c m = 0) :
    radialCosineCoefficients l c (Fin.last N) = 0 := by
  simp only [radialCosineCoefficients, radialCosineColumn, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  refine sum_eq_zero fun m _ ↦ ?_
  have h1 : (Pi.single m.castSucc (1 : ℝ) : Fin (N + 1) → ℝ) (Fin.last N) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' _
  by_cases hm : (m : ℕ) + 1 = N
  · rw [hc m hm, zero_mul]
  · have h2 : (Pi.single m.succ (1 : ℝ) : Fin (N + 1) → ℝ) (Fin.last N) = 0 :=
      Pi.single_eq_of_ne (fun h ↦ hm (by simpa [Fin.ext_iff] using h.symm)) _
    rw [h1]
    split_ifs
    · rw [Pi.zero_apply, sub_zero, mul_zero]
    · rw [h2, sub_zero, mul_zero]

/-- The top row of the polar overwrite vanishes when the top radial row does. -/
theorem polar_last (htop : ∀ (m : Fin M) (l : Fin L), (m : ℕ) + 1 = M → B.radial m l = 0)
    (l : Fin L) : B.polar (Fin.last M) l = 0 := by
  rw [B.polar_eq]
  unfold oddPolarOverwrite
  have h : (∑ k, B.radial k l • oddDivergenceColumnOf (R := ℝ) (l : ℕ) k) (Fin.last M) = 0 := by
    rw [Finset.sum_apply]
    refine sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (k : ℕ) + 1 = M
    · rw [Pi.smul_apply, htop k l hk, zero_smul]
    · have h1 : (Pi.single k.castSucc (1 : ℝ) : Fin (M + 1) → ℝ) (Fin.last M) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne' _
      have h2 : (Pi.single k.succ (1 : ℝ) : Fin (M + 1) → ℝ) (Fin.last M) = 0 :=
        Pi.single_eq_of_ne (fun h ↦ hk (by simpa [Fin.ext_iff] using h.symm)) _
      have h3 : (Pi.single (SpectralProfile.lowerRadialIndex k) (1 : ℝ) : Fin (M + 1) → ℝ)
          (Fin.last M) = 0 :=
        Pi.single_eq_of_ne (fun h ↦ by
          have := congrArg Fin.val h
          simp [SpectralProfile.lowerRadialIndex] at this
          omega) _
      simp only [Pi.smul_apply, oddDivergenceColumnOf, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        h1, h2, h3, mul_zero, add_zero, sub_zero]
  rw [h, mul_zero]

/-- **The degree of the weighted tables.** When the top radial row vanishes, the coefficients
of `sin ((2M+3)β)` vanish. -/
theorem weightedCoeff_last (htop : ∀ (m : Fin M) (l : Fin L), (m : ℕ) + 1 = M → B.radial m l = 0)
    (k : Fin 3) (j : Fin L) : B.weightedCoeff k (Fin.last (M + 1)) j = 0 := by
  have hlow : ∀ k' : Fin (M + 1), (tanCosCoeff k' (M + 1) : ℝ) = 0 := fun k' ↦ by
    rw [tanCosCoeff_eq_zero (by omega), Int.cast_zero]
  fin_cases k
  · simp [weightedCoeff, weightedRadialBeta, hlow]
  · have hpol : ∀ l : Fin L, B.weightedPolarBeta (Fin.last (M + 1)) l = 0 := fun l ↦ by
      rw [weightedPolarBeta, Fin.sum_univ_castSucc]
      have hcs : ∀ k' : Fin (M + 1), (tanCosCoeff (k'.castSucc : Fin (M + 2))
          (Fin.last (M + 1)) : ℝ) = 0 := fun k' ↦ by
        rw [tanCosCoeff_eq_zero (by simp; omega), Int.cast_zero]
      simp only [hcs, mul_zero, sum_const_zero, zero_add]
      rw [radialCosineCoefficients_last _ _ fun m hm ↦ by
        have hm' : m = Fin.last M := Fin.ext (by simp; omega)
        rw [hm', B.polar_last htop l], zero_mul]
    simp [weightedCoeff, hpol]
  · simp [weightedCoeff, weightedSwirlBeta, hlow]

/-- The weighted coefficients without the top `β` row, the form of `oddPTable` with `K = M`. -/
def weightedCoeffTrunc (k : Fin 3) (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  B.weightedCoeff k m.castSucc l

/-- When the top radial row vanishes, the truncated coefficients give the same tables. -/
theorem eval_oddPTable_weightedCoeffTrunc
    (htop : ∀ (m : Fin M) (l : Fin L), (m : ℕ) + 1 = M → B.radial m l = 0) (k : Fin 3)
    (β θ : ℝ) :
    (oddPTable B.weightedCoeffTrunc k).eval β θ = (oddPTable B.weightedCoeff k).eval β θ := by
  rw [eval_oddPTable, eval_oddPTable, Fin.sum_univ_castSucc (n := M + 1)]
  simp only [B.weightedCoeff_last htop, zero_mul, sum_const_zero, add_zero, weightedCoeffTrunc,
    Fin.val_castSucc]

/-! ### The field against an odd-sine table -/

variable {K Dβ Dθ : ℕ}

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
