/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.SobolevRegularity
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2QuotientParity
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant

/-!
# The mass of a combination of decaying fields as a node sum

The compactified change of variables `x = s tan β · ω` carries the volume element
`s³ tan² β / cos² β dβ dω`. The velocity tables `U_k` of a decaying field vanish at `β = π/2`
(the radial family `sin ((2m+2) β)`), so they are divisible by `cos β`, and the weighted frame
components `(sin β / cos² β) ⟪e_k, φ⟫` are the values of the tables
`weightedVelocityTrig k = sin β · (U_k / cos β)` (`inner_frame_cartesianVelocity_weighted`):
`tan β · U_k` where `cos β ≠ 0` and `-∂_β U_k` at `β = π/2`. They are even about `β = 0` and
`β = π/2` and have the parities of the velocity in `θ`, so for fields of one scale `s` the mass
of every combination `∑ⱼ cⱼ φⱼ` is `4π s³` times the trapezoid rule in `β` and the sine rule in
`θ` of the summed squares of the combined weighted tables
(`integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
open CAS.Analysis
  PDE.CoordinateSystems.Spherical Set Finset
open scoped RealInnerProductSpace

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The velocity tables have no cosine of odd and no sine of even frequency in `β`, so they
are divisible by `cos β`. -/
theorem velocityTrig_coeff_of_even (c : Fin 3) (i j : Fin 2) (k : Fin (2 * M + 2 + 1))
    (l : Fin (2 * L + 1)) (h : Even (i.val + k.val)) : (B.velocityTrig c).coeff i j k l = 0 := by
  fin_cases c <;>
    simp only [velocityTrig, radialTrig, polarTrig, swirlTrig, DecayingTrig.radialTable,
      DecayingTrig.polarTable, DecayingTrig.swirlTable, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coeff_sum, monomial] <;>
    refine Finset.sum_eq_zero fun _ _ ↦ ?_ <;>
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
  all_goals
    try refine Finset.sum_eq_zero fun _ _ ↦ ?_
    refine ite_eq_right fun hc ↦ absurd h ?_
    rw [hc.1, hc.2.2.1]
    simp only [Fin.val_one, Nat.not_even_iff_odd, Nat.odd_iff]
    omega

/-- Every decaying velocity table is odd about β zero. -/
theorem velocityTrig_parityAtβ_zero (k : Fin 3) : ParityAtβ 0 false (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  · exact parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  · exact parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero

/-- Every decaying velocity table is odd about `β = π/2`. -/
theorem velocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_pi_div_two
  · exact parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_pi_div_two
  · exact parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_pi_div_two

/-- At θ zero, the radial velocity is even and the polar and swirl velocities are odd. -/
theorem velocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  · exact parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  · exact parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero

/-- About `θ = π/2`, the radial and swirl velocities are even and the polar velocity is odd. -/
theorem velocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![true, false, true] k) (B.velocityTrig k) := by
  fin_cases k
  · exact parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  · exact parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  · exact parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two

/-! ### Weighted velocity tables -/

/-- The weighted velocity tables `sin β · (U_k / cos β)`. -/
def weightedVelocityTrig (k : Fin 3) : TrigPoly2 (2 * M + 2) (2 * L) ℝ :=
  (sinβ.mul (divCosβ (B.velocityTrig k))).resize

/-- The weighted velocity tables are `tan β` times the velocity tables. -/
theorem eval_weightedVelocityTrig {β : ℝ} (hc : Real.cos β ≠ 0) (θ : ℝ) (k : Fin 3) :
    (B.weightedVelocityTrig k).eval β θ =
      Real.sin β / Real.cos β * (B.velocityTrig k).eval β θ := by
  have hq := eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ
  rw [weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, ← hq]
  field_simp

/-- At `β = π/2` the weighted velocity tables are `-∂_β U_k`. -/
theorem eval_weightedVelocityTrig_pi_div_two (θ : ℝ) (k : Fin 3) :
    (B.weightedVelocityTrig k).eval (Real.pi / 2) θ =
      -(B.velocityTrig k).dβ.eval (Real.pi / 2) θ := by
  rw [weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    Real.sin_pi_div_two, one_mul]
  exact eval_pi_div_two_of_eval_mul_cos_β
    (eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k)) θ

/-- Every mass-weighted velocity table is even about β zero. -/
theorem weightedVelocityTrig_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 true (B.weightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_zero (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_zero k)
  unfold weightedVelocityTrig
  trig_parity

/-- Every mass-weighted velocity table is even about `β = π/2`. -/
theorem weightedVelocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.weightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_pi_div_two (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_pi_div_two k)
  unfold weightedVelocityTrig
  trig_parity

/-- Mass weighting preserves the radial-even, polar/swirl-odd θ-zero parities. -/
theorem weightedVelocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_zero k)
  unfold weightedVelocityTrig
  fin_cases k <;> trig_parity

/-- Mass weighting preserves the radial/swirl-even, polar-odd parities about `θ = π/2`. -/
theorem weightedVelocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![true, false, true] k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtθ_pi_div_two k)
  unfold weightedVelocityTrig
  fin_cases k <;> trig_parity

variable {β : ℝ}

/-- The weighted frame components of the field are the values of the weighted velocity
tables. -/
theorem inner_frame_cartesianVelocity_weighted (hs : 0 < B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (θ φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.weightedVelocityTrig k).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  rw [B.cartesianVelocity_point_eq_frameVector hr, inner_frame_frameVector,
    compactifiedProfile_mul_tan _ hs.ne' ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩,
    B.eval_weightedVelocityTrig hc]
  simp only [SpectralProfile.CompactifiedTrig.profile]
  field_simp

end DecayingCoefficients

/-! ### The mass of a combination -/

variable {M L n : ℕ}

/-- The combined weighted velocity table `∑ⱼ cⱼ Tⱼₖ` of a family. -/
def combinedWeightedVelocity (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ)
    (k : Fin 3) : TrigPoly2 (2 * M + 2) (2 * L) ℝ :=
  ∑ j, c j • (F j).weightedVelocityTrig k

/-- The combined mass-weighted velocity table evaluates to the same linear combination of the
individual weighted tables. -/
theorem eval_combinedWeightedVelocity (F : Fin n → DecayingCoefficients M L) (c : Fin n → ℝ)
    (k : Fin 3) (β θ : ℝ) : (combinedWeightedVelocity F c k).eval β θ =
      ∑ j, c j * ((F j).weightedVelocityTrig k).eval β θ := by
  simp only [combinedWeightedVelocity, eval_sum, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]

private theorem parityAtβ_sum {a : ℝ} {e : Bool} {ι : Type*} (s : Finset ι)
    (p : ι → TrigPoly2 (2 * M + 2) (2 * L) ℝ) (h : ∀ i ∈ s, ParityAtβ a e (p i)) :
    ParityAtβ a e (∑ i ∈ s, p i) := fun θ x ↦ by
  simp only [eval_sum, mul_sum]
  exact sum_congr rfl fun i hi ↦ h i hi θ x

private theorem parityAtθ_sum {a : ℝ} {e : Bool} {ι : Type*} (s : Finset ι)
    (p : ι → TrigPoly2 (2 * M + 2) (2 * L) ℝ) (h : ∀ i ∈ s, ParityAtθ a e (p i)) :
    ParityAtθ a e (∑ i ∈ s, p i) := fun β x ↦ by
  simp only [eval_sum, mul_sum]
  exact sum_congr rfl fun i hi ↦ h i hi β x

/-- **The mass of a combination of decaying fields as a node sum.** For fields of one scale
`s > 0`, `∫ ‖∑ⱼ cⱼ φⱼ‖² = 4π s³ ∑ₐ ∑_b wₐ w'_b ∑ₖ (∑ⱼ cⱼ Tⱼₖ(βₐ, θ_b))²` with the trapezoid weights
`w` on `N + 1` nodes and the sine weights `w'` on `P + 1` nodes, when `2M + 2 < 2N` and
`2L ≤ P`. -/
theorem integral_norm_sq_sum_smul_cartesianVelocity_eq_nodes
    (F : Fin n → DecayingCoefficients M L) {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    (c : Fin n → ℝ) {N P : ℕ} (hN : 2 * M + 2 < 2 * N) (hP : 0 < P) (hLP : 2 * L ≤ P) :
    ∫ x, ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2 =
      4 * Real.pi * s ^ 3 * ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P b *
          ∑ k, ((combinedWeightedVelocity F c k).eval (a * Real.pi / (2 * N))
            (b * Real.pi / (2 * P))) ^ 2 := by
  have hFs : ∀ j, 0 < (F j).scale := fun j ↦ (hF j).symm ▸ hs
  have hmem : MemLp (fun x ↦ ∑ j, c j • (F j).cartesianVelocity x) 2 volume := by
    have h := memLp_finsetSum' (μ := volume) (p := 2) univ
      fun j _ ↦ ((F j).memLp_two_cartesianVelocity (hFs j)).const_smul (c j)
    convert h using 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
  have hint : Integrable (fun x ↦ ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2) :=
    hmem.integrable_norm_pow two_ne_zero
  set T := combinedWeightedVelocity F c
  rw [integral_eq_quadrant_of_compactified hint hs (G := fun β θ ↦ ∑ k, (T k).eval β θ ^ 2)
    (continuous_finsetSum _ fun k _ ↦ (T k).continuous_eval.pow 2) ?_ ?_]
  · have hrule := integral_integral_sum_mul_mul_sin_eq_rule univ T T (N := N) (P := P)
      (by omega) hP hLP
      (fun k _ ↦ ⟨true, parityAtβ_sum _ _ fun j _ ↦
        ((F j).weightedVelocityTrig_parityAtβ_zero k).smul (c j),
        parityAtβ_sum _ _ fun j _ ↦ ((F j).weightedVelocityTrig_parityAtβ_zero k).smul (c j)⟩)
      (fun k _ ↦ ⟨true, parityAtβ_sum _ _ fun j _ ↦
        ((F j).weightedVelocityTrig_parityAtβ_pi_div_two k).smul (c j),
        parityAtβ_sum _ _ fun j _ ↦
          ((F j).weightedVelocityTrig_parityAtβ_pi_div_two k).smul (c j)⟩)
      (fun k _ ↦ ⟨_, parityAtθ_sum _ _ fun j _ ↦
        ((F j).weightedVelocityTrig_parityAtθ_zero k).smul (c j),
        parityAtθ_sum _ _ fun j _ ↦ ((F j).weightedVelocityTrig_parityAtθ_zero k).smul (c j)⟩)
      (fun k _ ↦ ⟨_, parityAtθ_sum _ _ fun j _ ↦
        ((F j).weightedVelocityTrig_parityAtθ_pi_div_two k).smul (c j),
        parityAtθ_sum _ _ fun j _ ↦
          ((F j).weightedVelocityTrig_parityAtθ_pi_div_two k).smul (c j)⟩)
    simp only [← sq] at hrule
    rw [hrule]
  · intro β hβ θ _ φ
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_frame θ φ, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk : ∀ j, Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, (F j).cartesianVelocity (point (s * Real.tan β) θ φ)⟫ =
        ((F j).weightedVelocityTrig k).eval β θ := fun j ↦ by
      rw [← hF j]
      exact (F j).inner_frame_cartesianVelocity_weighted (hFs j) hβ θ φ k
    have e : (T k).eval β θ = Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, ∑ j, c j • (F j).cartesianVelocity (point (s * Real.tan β) θ φ)⟫ := by
      rw [eval_combinedWeightedVelocity, inner_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, ← hk j]
      ring
    rw [e]
    ring
  · intro β θ
    refine sum_congr rfl fun k _ ↦ ?_
    have h := parityAtθ_sum univ _ (fun j _ ↦
      ((F j).weightedVelocityTrig_parityAtθ_pi_div_two k).smul (c j)) β θ
    rw [show 2 * (Real.pi / 2) - θ = Real.pi - θ by ring] at h
    change (∑ j, c j • (F j).weightedVelocityTrig k).eval β (Real.pi - θ) ^ 2 =
      (∑ j, c j • (F j).weightedVelocityTrig k).eval β θ ^ 2
    rw [h, mul_pow]
    have h1 : (cond (![true, false, true] k) (1 : ℝ) (-1)) ^ 2 = 1 := by
      cases ![true, false, true] k <;> norm_num
    rw [h1, one_mul]

end NavierStokes.Nonuniqueness.FiniteRank
