/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorBound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs

/-!
# The stored odd tables along the radius

The odd analogue of `NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallDerivs`. On the
meridian at radius `r > 0`, `β = arctan (r / 22)`, the frame component `k` of the field
`oddTableField 22 (storedP a)` of the stored table `P` of the odd field `a` is
`cos² β / sin β · P_k(β, θ)` with `P_k(β, θ) = ∑_l A_{akl}(β) Θ_{k,l}(θ)` and
`A_{akl}(β) = ∑_m C_{akml} 2^{-37} sin ((2m+1)β)` (`oddInterTerms`). Since `r = 22 tan β`, the
factors of the radial integrand of the ball rule are smooth in `r`:

* `r² · ⟪e_k, P⟫ = ∑_l R_{akl}(r) Θ_{k,l}(θ)` by the frame components
  (`inner_frame_storedTable_eq`), with `R_{akl}(r) = 22 r cos β A_{akl}(β)` (`oddRadialFactor`);
* `r² ∫₀^π ∑_k ⟪e_k, P⟫² sin θ = oddPPRadial a r`, a sum of the angular integrals
  `∫₀^π Θ_{k,l} Θ_{k,l'} sin θ` (at most `2`) times `484 cos² β A_{akl}(β) A_{akl'}(β)`
  (`sq_mul_integral_storedTable_sq_eq`).

The derivative bounds of sums in `arctan (r / 22)` give
`|R_{akl}⁽ⁿ⁾| ≤ ∑_i C(n,i) 22 · 32^{1-i} ‖A_{akl}‖₁ ∏_{t<n-i} (602 + 2t)/22` on `[0, 32]`
(`iteratedDerivBoundOn_oddRadialFactor`) and
`|oddPPRadial⁽ⁿ⁾| ≤ 968 ∑_k (S_{ak} / 2^37)² ∏_{t<n} (1204 + 2t)/22` with the absolute coefficient
sums `S_{ak} ≤ 2^37` (`iteratedDerivBoundOn_oddPPRadial`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Real Finset PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.FiniteRank (cosOneTerms trigTermsEval_cosOneTerms
  trigTermsNorm_cosOneTerms trigTermsDegree_cosOneTerms trigTermsNorm_cosSqTerms
  trigTermsDegree_cosSqTerms trigTermsDegree_trigTermsMul_le contDiff_trigTermsEval_arctan
  iteratedDerivBoundOn_trigTerms_arctan arctan_div_mem sq_mul_cos_sq_div_sin
  integral_sum_range_mul_sum_range_mul_sin thetaKind)
open scoped RealInnerProductSpace ContDiff

/-! ### Sine terms -/

/-- The sine terms `c m sin (f m · θ)`, `m < n`. -/
def sinTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) : List TrigTerm :=
  (List.range n).map fun m ↦ ⟨c m, f m, true⟩

/-- A finite sine-term list evaluates to the corresponding sum of rational amplitudes times sine
modes, with frequencies supplied by the index map. -/
theorem trigTermsEval_sinTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) (θ : ℝ) :
    trigTermsEval (sinTerms n c f) θ = ∑ m ∈ range n, (c m : ℝ) * sin (f m * θ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sinTerms, List.range_succ, List.map_append, trigTermsEval_append, ← sinTerms, ih,
      sum_range_succ]
    simp [trigTermsEval, TrigTerm.eval]

/-- The amplitude norm of a sine-term list is the sum of the absolute rational amplitudes,
independently of its frequencies. -/
theorem trigTermsNorm_sinTerms (n : ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ) :
    trigTermsNorm (sinTerms n c f) = ∑ m ∈ range n, |c m| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sinTerms, List.range_succ, List.map_append, trigTermsNorm_append, ← sinTerms, ih,
      sum_range_succ]
    simp [trigTermsNorm]

/-- An upper bound for all listed frequencies bounds the degree of the sine-term list, including an
empty list. -/
theorem trigTermsDegree_sinTerms_le {n : ℕ} (c : ℕ → ℚ) {f : ℕ → ℕ} {D : ℕ}
    (hf : ∀ m < n, f m ≤ D) : trigTermsDegree (sinTerms n c f) ≤ D := by
  apply trigTermsDegree_le
  intro t ht
  simp only [sinTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨m, hm, rfl⟩ := ht
  simpa using hf m hm

/-! ### The stored tables in the polar angle -/

/-- The terms of `A_{akl}(β) = ∑_m C_{akml} 2^{-37} sin ((2m+1)β)`, the coefficient of `Θ_{k,l}`
in the stored table of the odd field `a`. -/
def oddInterTerms (a : ℕ) (k : Fin 3) (l : ℕ) : List TrigTerm :=
  sinTerms 301 (fun m ↦ (oddPSlot residualKernel k m (150 * a + l) : ℚ) / 2 ^ 37) fun m ↦ 2 * m + 1

/-- The odd intermediate terms evaluate to the 301 radial sine modes of a stored table column, with
source integers rescaled by `2^-37`. -/
theorem trigTermsEval_oddInterTerms (a : ℕ) (k : Fin 3) (l : ℕ) (β : ℝ) :
    trigTermsEval (oddInterTerms a k l) β =
      ∑ m ∈ range 301, (oddPSlot residualKernel k m (150 * a + l) : ℝ) / 2 ^ 37 *
        sin ((2 * m + 1) * β) := by
  rw [oddInterTerms, trigTermsEval_sinTerms]
  push_cast
  rfl

/-- Every stored odd table-column sine series has degree at most 601, its highest odd radial
frequency. -/
theorem trigTermsDegree_oddInterTerms_le (a : ℕ) (k : Fin 3) (l : ℕ) :
    trigTermsDegree (oddInterTerms a k l) ≤ 601 :=
  trigTermsDegree_sinTerms_le _ fun m hm ↦ by omega

/-- The norm of the terms of `A_{akl}`. -/
def oddInterNorm (a : ℕ) (k : Fin 3) (l : ℕ) : ℚ :=
  ∑ m ∈ range 301, |(oddPSlot residualKernel k m (150 * a + l) : ℚ)| / 2 ^ 37

/-- The rational absolute-amplitude sum of a stored odd table column is nonnegative. -/
theorem oddInterNorm_nonneg (a : ℕ) (k : Fin 3) (l : ℕ) : 0 ≤ oddInterNorm a k l :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The trigonometric-term norm of a stored odd column is exactly its absolute source-integer sum
divided by `2^37`. -/
theorem trigTermsNorm_oddInterTerms (a : ℕ) (k : Fin 3) (l : ℕ) :
    trigTermsNorm (oddInterTerms a k l) = oddInterNorm a k l := by
  rw [oddInterTerms, trigTermsNorm_sinTerms, oddInterNorm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 37)]

/-- The absolute sum `∑_{m, l} |C_{akml}| 2^37` of the stored coefficients. -/
def oddAbsSum (a : ℕ) (k : Fin 3) : ℝ :=
  ∑ m ∈ range 301, ∑ l ∈ range 150, |(oddPSlot residualKernel k m (150 * a + l) : ℝ)|

/-- Summing the 150 column amplitude norms gives the total component source absolute sum divided by
`2^37`. -/
theorem sum_oddInterNorm (a : ℕ) (k : Fin 3) :
    ∑ l ∈ range 150, (oddInterNorm a k l : ℝ) = oddAbsSum a k / 2 ^ 37 := by
  unfold oddInterNorm oddAbsSum
  push_cast
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_div]

/-- For each of the 25 stored fields and three table components, the total source-integer absolute
sum is at most `2^37`, hence the unscaled coefficient sum is at most one. -/
theorem oddAbsSum_le {a : ℕ} (ha : a < 25) (k : Fin 3) : oddAbsSum a k ≤ 2 ^ 37 :=
  sum_abs_oddPSlot_le ha k.isLt

/-- The stored odd table separates into 150 angular modes whose radial coefficients are the stored
301-mode sine series, making its radial regularity explicit. -/
theorem eval_storedP_eq_sum (a : ℕ) (k : Fin 3) (β θ : ℝ) :
    (storedP residualKernel a k).eval β θ =
      ∑ l ∈ range 150, trigTermsEval (oddInterTerms a k l) β * oddThetaMode k l θ := by
  rw [eval_storedP_eq_oddPTable, eval_oddPTable, Finset.sum_comm,
    ← Fin.sum_univ_eq_sum_range
      (fun l ↦ trigTermsEval (oddInterTerms a k l) β * oddThetaMode k l θ)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [trigTermsEval_oddInterTerms, sum_mul, ← Fin.sum_univ_eq_sum_range (fun m ↦
    (oddPSlot residualKernel k m (150 * a + l) : ℝ) / 2 ^ 37 * sin ((2 * m + 1) * β) *
      oddThetaMode k l θ)]
  refine sum_congr rfl fun m _ ↦ ?_
  unfold storedPCoeff
  ring

/-! ### The frame components along the radius -/

/-- The terms of `cos β · A_{akl}(β)`. -/
def oddRadialTerms (a : ℕ) (k : Fin 3) (l : ℕ) : List TrigTerm :=
  trigTermsMul cosOneTerms (oddInterTerms a k l)

/-- The radial factor `R_{akl}(r) = 22 r cos β A_{akl}(β)`, `β = arctan (r / 22)`. -/
def oddRadialFactor (a : ℕ) (k : Fin 3) (l : ℕ) (r : ℝ) : ℝ :=
  22 * r * trigTermsEval (oddRadialTerms a k l) (arctan (r / 22))

/-- The radial factor is `22*r*cos β` times the stored column sine series at `β = arctan (r/22)`,
exposing the cancellation of the frame-field radial denominator. -/
theorem oddRadialFactor_eq (a : ℕ) (k : Fin 3) (l : ℕ) (r : ℝ) :
    oddRadialFactor a k l r =
      22 * r * cos (arctan (r / 22)) * trigTermsEval (oddInterTerms a k l) (arctan (r / 22)) := by
  rw [oddRadialFactor, oddRadialTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosOneTerms]
  ring

/-- The field of the stored table of the odd field `a` on the meridian. -/
theorem inner_frame_storedTable_eq (a : ℕ) (k : Fin 3) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    ⟪frame θ 0 k, oddTableField 22 (fun k ↦ storedP residualKernel a k) (point r θ 0)⟫ =
      cos (arctan (r / 22)) ^ 2 / sin (arctan (r / 22)) *
        (storedP residualKernel a k).eval (arctan (r / 22)) θ := by
  have hβ := arctan_div_mem hr
  have hsn : sin (arctan (r / 22)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hcs : cos (arctan (r / 22)) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  have h := inner_frame_compactifiedFrameField (s := 22)
    (T := fun k β θ ↦ (storedP residualKernel a k).eval β θ) (by norm_num) hβ hθ 0 k
  rw [tan_arctan, show (22 : ℝ) * (r / 22) = r by ring] at h
  change ⟪frame θ 0 k, compactifiedFrameField 22 (fun k β θ ↦ (storedP residualKernel a k).eval β θ)
    (point r θ 0)⟫ = _
  rw [← h]
  field_simp

/-! ### The squared table field along the radius -/

/-- The angular integral `∫₀^π Θ_{k,l} Θ_{k,l'} sin θ` of the odd modes. -/
def oddThetaGram (k : Fin 3) (l l' : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, oddThetaMode k l θ * oddThetaMode k l' θ * sin θ

/-- Every component angular mode of the odd table has magnitude at most one, uniformly in its index
and angle. -/
theorem abs_oddThetaMode_le (k : Fin 3) (l : ℕ) (θ : ℝ) : |oddThetaMode k l θ| ≤ 1 := by
  unfold oddThetaMode
  exact abs_trigMode_le_one _ _

/-- Each sine-weighted angular pairing of two odd table modes has magnitude at most two, the
integral of `sin θ` on `[0,π]`. -/
theorem abs_oddThetaGram_le (k : Fin 3) (l l' : ℕ) : |oddThetaGram k l l'| ≤ 2 := by
  unfold oddThetaGram
  have hc : Continuous fun θ ↦ oddThetaMode k l θ * oddThetaMode k l' θ * sin θ :=
    ((continuous_oddThetaMode k l).mul (continuous_oddThetaMode k l')).mul continuous_sin
  calc |∫ θ in (0 : ℝ)..π, oddThetaMode k l θ * oddThetaMode k l' θ * sin θ|
      ≤ ∫ θ in (0 : ℝ)..π, |oddThetaMode k l θ * oddThetaMode k l' θ * sin θ| :=
        intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..π, sin θ := by
        refine intervalIntegral.integral_mono_on pi_pos.le (hc.abs.intervalIntegrable 0 π)
          (continuous_sin.intervalIntegrable 0 π) fun θ hθ ↦ ?_
        have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
        rw [abs_mul, abs_mul, abs_of_nonneg hs]
        have h1 := abs_oddThetaMode_le k l θ
        have h2 := abs_oddThetaMode_le k l' θ
        have h3 : |oddThetaMode k l θ| * |oddThetaMode k l' θ| ≤ 1 := by
          nlinarith [abs_nonneg (oddThetaMode k l θ), abs_nonneg (oddThetaMode k l' θ)]
        nlinarith
    _ = 2 := by rw [integral_sin, cos_zero, cos_pi]; norm_num

/-- The terms of `cos² β A_{akl}(β) A_{akl'}(β)`. -/
def oddPPTerms (a : ℕ) (k : Fin 3) (l l' : ℕ) : List TrigTerm :=
  trigTermsMul cosSqTerms (trigTermsMul (oddInterTerms a k l) (oddInterTerms a k l'))

/-- The smooth radial function `484 cos² β ∑_k ∫₀^π P_k(β, θ)² sin θ` of the squared stored
table field, `β = arctan (r / 22)`. -/
def oddPPRadial (a : ℕ) (r : ℝ) : ℝ :=
  484 * ∑ k : Fin 3, ∑ l ∈ range 150, ∑ l' ∈ range 150,
    oddThetaGram k l l' * trigTermsEval (oddPPTerms a k l l') (arctan (r / 22))

/-- **The squared stored table field along the radius.** -/
theorem sq_mul_integral_storedTable_sq_eq (a : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ k, ⟪frame θ 0 k,
            oddTableField 22 (fun k ↦ storedP residualKernel a k) (point r θ 0)⟫ ^ 2) *
          sin θ = oddPPRadial a r := by
  set β := arctan (r / 22)
  set c := cos β ^ 2 / sin β
  have hpt : ∀ θ ∈ Ioo 0 π,
      (∑ k, ⟪frame θ 0 k,
          oddTableField 22 (fun k ↦ storedP residualKernel a k) (point r θ 0)⟫ ^ 2) * sin θ =
      ∑ k : Fin 3, c ^ 2 * ((∑ l ∈ range 150, trigTermsEval (oddInterTerms a k l) β *
        oddThetaMode k l θ) * (∑ l ∈ range 150, trigTermsEval (oddInterTerms a k l) β *
          oddThetaMode k l θ) * sin θ) := by
    intro θ hθ
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [inner_frame_storedTable_eq a k hr hθ, eval_storedP_eq_sum]
    ring
  rw [intervalIntegral_congr_Ioo pi_pos.le hpt]
  have hc (k : Fin 3) : Continuous fun θ ↦ (∑ l ∈ range 150,
      trigTermsEval (oddInterTerms a k l) β * oddThetaMode k l θ) * (∑ l ∈ range 150,
        trigTermsEval (oddInterTerms a k l) β * oddThetaMode k l θ) * sin θ :=
    ((continuous_finsetSum _ fun l _ ↦ (continuous_oddThetaMode k l).const_mul _).mul
      (continuous_finsetSum _ fun l _ ↦ (continuous_oddThetaMode k l).const_mul _)).mul
      continuous_sin
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((hc k).const_mul _).intervalIntegrable _ _,
    mul_sum]
  unfold oddPPRadial
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_sum_range_mul_sum_range_mul_sin 150 _ _ (fun l ↦ continuous_oddThetaMode k l)]
  simp only [mul_sum]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ ?_
  have hsq : r ^ 2 * c ^ 2 = 484 * cos β ^ 2 := by
    have hβ := arctan_div_mem hr
    have hcs : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
    have hsn : sin β ≠ 0 := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
    have ht : sin β / cos β = r / 22 := by rw [← tan_eq_sin_div_cos, tan_arctan]
    have hr' : r = 22 * (sin β / cos β) := by rw [ht]; ring
    simp only [c]
    rw [hr']
    field_simp
    norm_num
  simp only [oddPPTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosSqTerms]
  unfold oddThetaGram
  linear_combination (trigTermsEval (oddInterTerms a k l) β *
    trigTermsEval (oddInterTerms a k l') β *
      ∫ θ in (0 : ℝ)..π, oddThetaMode k l θ * oddThetaMode k l' θ * sin θ) * hsq

/-! ### Smoothness and derivative bounds -/

/-- The radius-weighted odd table factor is smooth on the whole real line, as a polynomial times a
finite trigonometric sum composed with `arctan (r/22)`. -/
theorem contDiff_oddRadialFactor (a : ℕ) (k : Fin 3) (l : ℕ) :
    ContDiff ℝ ∞ (oddRadialFactor a k l) :=
  (contDiff_const.mul contDiff_id).mul (contDiff_trigTermsEval_arctan _ 22)

/-- The radial representative of the squared stored-table energy is smooth on the whole real line;
its finite angular Gram coefficients introduce no radial singularity. -/
theorem contDiff_oddPPRadial (a : ℕ) : ContDiff ℝ ∞ (oddPPRadial a) :=
  contDiff_const.mul (ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
    contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))

/-- **The derivative bounds of the radial factors.** -/
theorem iteratedDerivBoundOn_oddRadialFactor (a : ℕ) (k : Fin 3) (l : ℕ) :
    IteratedDerivBoundOn (oddRadialFactor a k l) (Icc 0 32) fun n ↦
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        ((oddInterNorm a k l : ℝ) * ∏ t ∈ range (n - i), ((602 + 2 * t : ℕ) : ℝ) / 22) := by
  have hr : IteratedDerivBoundOn (fun r ↦ 22 * r) (Icc 0 32) fun i ↦ 22 * (32 * (1 / 32) ^ i) := by
    have h := (iteratedDerivBoundOn_pow (R := 32) (s := Icc 0 32) (by norm_num)
      (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 1).const_mul 22
    refine (h.congr (funext fun r ↦ by ring)).mono fun i ↦ le_of_eq ?_
    norm_num
  have hdeg : trigTermsDegree (oddRadialTerms a k l) ≤ 602 :=
    (trigTermsDegree_trigTermsMul_le _ _).trans (by
      rw [trigTermsDegree_cosOneTerms]; have := trigTermsDegree_oddInterTerms_le a k l; omega)
  have hg := iteratedDerivBoundOn_trigTerms_arctan (oddRadialTerms a k l) hdeg (Icc 0 32)
  rw [oddRadialTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_cosOneTerms, one_mul,
    trigTermsNorm_oddInterTerms] at hg
  exact hr.mul (contDiff_const.mul contDiff_id) (contDiff_trigTermsEval_arctan _ 22) hg

/-- **The derivative bounds of the squared stored table field along the radius.** -/
theorem iteratedDerivBoundOn_oddPPRadial (a : ℕ) (s : Set ℝ) :
    IteratedDerivBoundOn (oddPPRadial a) s fun n ↦
      968 * (∑ k : Fin 3, (oddAbsSum a k / 2 ^ 37) ^ 2) *
        ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 := by
  have hterm (k : Fin 3) (l l' : ℕ) : IteratedDerivBoundOn
      (fun r ↦ oddThetaGram k l l' * trigTermsEval (oddPPTerms a k l l') (arctan (r / 22))) s
      fun n ↦ 2 * ((oddInterNorm a k l : ℝ) * oddInterNorm a k l') *
        ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 := by
    have hdeg : trigTermsDegree (oddPPTerms a k l l') ≤ 1204 :=
      (trigTermsDegree_trigTermsMul_le _ _).trans (by
        rw [trigTermsDegree_cosSqTerms]
        have := (trigTermsDegree_trigTermsMul_le (oddInterTerms a k l)
          (oddInterTerms a k l')).trans (Nat.add_le_add (trigTermsDegree_oddInterTerms_le a k l)
            (trigTermsDegree_oddInterTerms_le a k l'))
        omega)
    have h := (iteratedDerivBoundOn_trigTerms_arctan _ hdeg s).const_mul (oddThetaGram k l l')
    rw [oddPPTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_trigTermsMul,
      trigTermsNorm_cosSqTerms, one_mul, trigTermsNorm_oddInterTerms,
      trigTermsNorm_oddInterTerms] at h
    refine h.mono fun n ↦ ?_
    have hN : (0 : ℝ) ≤ (oddInterNorm a k l : ℝ) * oddInterNorm a k l' := by
      have h1 := oddInterNorm_nonneg a k l
      have h2 := oddInterNorm_nonneg a k l'
      positivity
    have hP : (0 : ℝ) ≤ ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 :=
      prod_nonneg fun _ _ ↦ by positivity
    rw [Rat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_oddThetaGram_le k l l') hN) hP
  have hsum := (Ball.IteratedDerivBoundOn.finsetSum (t := (univ : Finset (Fin 3)))
    (fun _ _ ↦ ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
      contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
    fun k _ ↦ Ball.IteratedDerivBoundOn.finsetSum (t := range 150)
      (fun _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
      fun l _ ↦ Ball.IteratedDerivBoundOn.finsetSum (t := range 150)
        (fun _ _ ↦ contDiff_const.mul (contDiff_trigTermsEval_arctan _ 22))
        fun l' _ ↦ hterm k l l').const_mul 484
  refine (hsum.congr rfl).mono fun n ↦ le_of_eq ?_
  have e (k : Fin 3) : ∑ l ∈ range 150, ∑ l' ∈ range 150,
      2 * ((oddInterNorm a k l : ℝ) * oddInterNorm a k l') *
        ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 =
      2 * (oddAbsSum a k / 2 ^ 37) ^ 2 * ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 := by
    rw [← sum_oddInterNorm, sq, sum_mul_sum]
    simp only [mul_sum, sum_mul]
  simp only [e]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 484), ← sum_mul, ← mul_sum]
  ring

end NavierStokes.Nonuniqueness.Determinant
