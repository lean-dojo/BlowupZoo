/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.Prop51cAux

/-!
# The propagator on a growth window, Proposition 5.1 (a)

On a window where the amplitude coefficients have the form `ah = ς γ r` and `bh = ς γ / r`, the
amplitude system `Y' = A Y` with `A = [[0, ah], [bh, 0]]` has growth rate `γ = √(ah bh)` and
eigendirection ratio `r`. The moving frame `Tw ς r` diagonalizes `A` up to the drift `r' / (2r)`
(`conj0`, `conj1`), with inverse `TwInv` and derivative `TwDot`. `growth_window_bound` bounds every
propagator on the window by `r0² √(1 + ρs²) exp((1 + ρs) E) ‖y0 t‖ / ‖y0 τ‖`, relative to a solution
`y0` that starts on the growing eigendirection, where `E` bounds the integrated drift.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.Eigenframe

open AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.PropagatorEstimates

/-- The elementary matrix with the single entry 1 in row `i` and column `j`. -/
@[expose] def Eel (i j : Fin 2) : Mat2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i 1)

/-- The `k`-th component of `Eel i j v` is `v_j` for `k = i` and 0 otherwise. -/
private theorem Eel_apply (i j : Fin 2) (v : R2) (k : Fin 2) : (Eel i j v) k = if k =
    i then v j else 0 := by
  simp only [Eel, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The eigenframe of the amplitude matrix at time `s`, with columns scaled by `r(s)^(-1/2)` and
`ς r(s)^(1/2)`. -/
@[expose] def Tw (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) : Mat2 :=
  (Real.sqrt (r s))⁻¹ • (Eel 0 0 + Eel 1 0) + (ς * Real.sqrt (r s)) • (Eel 0 1 - Eel 1 1)

/-- The inverse of the eigenframe `Tw ς r s`. -/
def TwInv (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) : Mat2 :=
  (Real.sqrt (r s) / 2) • (Eel 0 0 + Eel 0 1) + (ς * (Real.sqrt (r s))⁻¹ / 2) • (Eel 1 0 - Eel 1 1)

/-- The time derivative of the eigenframe `Tw ς r`, given the derivative `r'` of `r`. -/
def TwDot (ς : ℝ) (r r' : ℝ → ℝ) (s : ℝ) : Mat2 :=
  (-(r' s / (2 * r s)) * (Real.sqrt (r s))⁻¹) • (Eel 0 0 + Eel 1 0) +
    (ς * ((r' s / (2 * r s)) * Real.sqrt (r s))) • (Eel 0 1 - Eel 1 1)

/-- The first component of `Tw ς r s v`. -/
private theorem Tw_apply0 (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) (v : R2) :
    (Tw ς r s v) 0 = (Real.sqrt (r s))⁻¹ * v 0 + ς * Real.sqrt (r s) * v 1 := by
  simp [Tw, Eel_apply]

/-- The second component of `Tw ς r s v`. -/
theorem Tw_apply1 (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) (v : R2) :
    (Tw ς r s v) 1 = (Real.sqrt (r s))⁻¹ * v 0 - ς * Real.sqrt (r s) * v 1 := by
  simp [Tw, Eel_apply]
  try ring

/-- The first component of `TwInv ς r s v`. -/
private theorem TwInv_apply0 (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) (v : R2) :
    (TwInv ς r s v) 0 = Real.sqrt (r s) / 2 * (v 0 + v 1) := by
  simp [TwInv, Eel_apply]
  try ring

/-- The second component of `TwInv ς r s v`. -/
private theorem TwInv_apply1 (ς : ℝ) (r : ℝ → ℝ) (s : ℝ) (v : R2) :
    (TwInv ς r s v) 1 = ς * (Real.sqrt (r s))⁻¹ / 2 * (v 0 - v 1) := by
  simp [TwInv, Eel_apply]

/-- The first component of `TwDot ς r r' s v`. -/
private theorem TwDot_apply0 (ς : ℝ) (r r' : ℝ → ℝ) (s : ℝ) (v : R2) :
    (TwDot ς r r' s v) 0 = -(r' s / (2 * r s)) * (Real.sqrt (r s))⁻¹ * v 0
      + ς * ((r' s / (2 * r s)) * Real.sqrt (r s)) * v 1 := by
  simp [TwDot, Eel_apply]

/-- The second component of `TwDot ς r r' s v`. -/
private theorem TwDot_apply1 (ς : ℝ) (r r' : ℝ → ℝ) (s : ℝ) (v : R2) :
    (TwDot ς r r' s v) 1 = -(r' s / (2 * r s)) * (Real.sqrt (r s))⁻¹ * v 0
      - ς * ((r' s / (2 * r s)) * Real.sqrt (r s)) * v 1 := by
  simp [TwDot, Eel_apply]
  try ring

/-- `TwInv` inverts `Tw` when `ς² = 1` and `r(s) > 0`. -/
theorem TwInv_Tw {ς : ℝ} {r : ℝ → ℝ} {s : ℝ} (hς : ς * ς = 1) (hr : 0 < r s) (v : R2) :
    TwInv ς r s (Tw ς r s v) = v := by
  have hsq : Real.sqrt (r s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hall : ∀ i : Fin 2, (TwInv ς r s (Tw ς r s v)) i = v i := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [TwInv_apply0, Tw_apply0, Tw_apply1]; field_simp; ring
    · rw [TwInv_apply1, Tw_apply0, Tw_apply1]
      rcases mul_self_eq_one_iff.mp hς with h1 | h1 <;> subst h1 <;> field_simp <;> ring
  exact PiLp.ext hall

/-- In the eigenframe the first component of the system grows at rate `γ`, with the drift
`-(r' / (2r))` times the second component, when `ah = ς γ r` and `bh = ς γ / r`. -/
private theorem conj0 {Acoef : ℝ → Mat2} {ah bh γ r r' : ℝ → ℝ} {ς : ℝ} {s : ℝ} (hς : ς * ς = 1)
    (hr : 0 < r s) (hA0 : ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (hah : ah s = ς * γ s * r s) (hbh : bh s = ς * γ s / r s) (v : R2) :
    (TwDot ς r r' s v + Tw ς r s (Acoef s v)) 0 =
      γ s * (Tw ς r s v) 0 - (r' s / (2 * r s)) * (Tw ς r s v) 1 := by
  have hsq : Real.sqrt (r s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hq : r s = Real.sqrt (r s) ^ 2 := (Real.sq_sqrt hr.le).symm
  rw [PiLp.add_apply, TwDot_apply0, Tw_apply0, Tw_apply0, Tw_apply1, hA0, hA1, hah, hbh]
  generalize Real.sqrt (r s) = q at hsq hq
  rw [hq]
  rcases mul_self_eq_one_iff.mp hς with h1 | h1 <;> subst h1 <;> field_simp <;> ring

/-- In the eigenframe the second component of the system decays at rate `γ`, with the drift
`-(r' / (2r))` times the first component. -/
private theorem conj1 {Acoef : ℝ → Mat2} {ah bh γ r r' : ℝ → ℝ} {ς : ℝ} {s : ℝ} (hς : ς * ς = 1)
    (hr : 0 < r s) (hA0 : ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (hah : ah s = ς * γ s * r s) (hbh : bh s = ς * γ s / r s) (v : R2) :
    (TwDot ς r r' s v + Tw ς r s (Acoef s v)) 1 =
      -(γ s * (Tw ς r s v) 1) - (r' s / (2 * r s)) * (Tw ς r s v) 0 := by
  have hsq : Real.sqrt (r s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hq : r s = Real.sqrt (r s) ^ 2 := (Real.sq_sqrt hr.le).symm
  rw [PiLp.add_apply, TwDot_apply1, Tw_apply1, Tw_apply0, Tw_apply1, hA0, hA1, hah, hbh]
  generalize Real.sqrt (r s) = q at hsq hq
  rw [hq]
  rcases mul_self_eq_one_iff.mp hς with h1 | h1 <;> subst h1 <;> field_simp <;> ring

/-- The eigenframe `Tw ς r` has derivative `TwDot ς r r'` where `r > 0` has derivative `r'`. -/
private theorem hasDerivWithinAt_Tw {ς : ℝ} {r r' : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (hr : 0 < r s) (hr' : HasDerivWithinAt r (r' s) S s) :
    HasDerivWithinAt (Tw ς r) (TwDot ς r r' s) S s := by
  have hq : Real.sqrt (r s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : HasDerivWithinAt (fun x ↦ Real.sqrt (r x)) (r' s / (2 * Real.sqrt (r s))) S s :=
    hr'.sqrt hr.ne'
  have hinv := hsq.inv hq
  have hd := (hinv.smul_const (Eel 0 0 + Eel 1 0)).add
      ((hsq.const_mul ς).smul_const (Eel 0 1 - Eel 1 1))
  have hrr : 2 * r s = 2 * (Real.sqrt (r s) * Real.sqrt (r s)) := by rw [Real.mul_self_sqrt hr.le]
  have c1 : -(r' s / (2 * Real.sqrt (r s))) / Real.sqrt (r s) ^ 2
      = -(r' s / (2 * r s)) * (Real.sqrt (r s))⁻¹ := by cas
  have c2 : ς * (r' s / (2 * Real.sqrt (r s))) = ς * ((r' s / (2 * r s)) * Real.sqrt (r s)) := by
    rw [hrr]; field_simp
  have heq : (-(r' s / (2 * Real.sqrt (r s))) / Real.sqrt (r s) ^ 2) • (Eel 0 0 + Eel 1 0)
      + (ς * (r' s / (2 * Real.sqrt (r s)))) • (Eel 0 1 - Eel 1 1) = TwDot ς r r' s := by
    rw [c1, c2]; rfl
  rw [← heq]
  exact hd

/-- The condition number `‖Tw‖ ‖TwInv‖` is at most `ρ` when `r(s) ≤ ρ` and `1 / r(s) ≤ ρ`. -/
private theorem cond_Tw {ς : ℝ} {r : ℝ → ℝ} {s : ℝ} (hς : ς * ς = 1) (hr : 0 < r s) {ρ : ℝ}
    (hρ1 : r s ≤ ρ) (hρ2 : (r s)⁻¹ ≤ ρ) :
    ‖Tw ς r s‖ * ‖TwInv ς r s‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := hr.le.trans hρ1
  have hq0 : 0 < Real.sqrt (r s) := Real.sqrt_pos.mpr hr
  have hrq : r s = Real.sqrt (r s) ^ 2 := (Real.sq_sqrt hr.le).symm
  have hT : ‖Tw ς r s‖ ≤ Real.sqrt (2 * ρ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v ↦ ?_)
    have h2 : ‖Tw ς r s v‖ ^ 2 ≤ (Real.sqrt (2 * ρ) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_R2, norm_sq_R2, Tw_apply0, Tw_apply1]
      have h1 := mul_le_mul_of_nonneg_right hρ2 (mul_self_nonneg (v 0))
      have h3 := mul_le_mul_of_nonneg_right hρ1 (mul_self_nonneg (v 1))
      rw [hrq] at h1 h3
      generalize Real.sqrt (r s) = q at h1 h3 hq0
      have hq : q ≠ 0 := hq0.ne'
      rcases mul_self_eq_one_iff.mp hς with e | e <;> subst e
      · have ex : (q⁻¹ * v 0 + 1 * q * v 1) * (q⁻¹ * v 0 + 1 * q * v 1)
            + (q⁻¹ * v 0 - 1 * q * v 1) * (q⁻¹ * v 0 - 1 * q * v 1)
            = 2 * ((q ^ 2)⁻¹ * (v 0 * v 0)) + 2 * (q ^ 2 * (v 1 * v 1)) := by ring
        rw [ex]; nlinarith [h1, h3]
      · have ex : (q⁻¹ * v 0 + -1 * q * v 1) * (q⁻¹ * v 0 + -1 * q * v 1)
            + (q⁻¹ * v 0 - -1 * q * v 1) * (q⁻¹ * v 0 - -1 * q * v 1)
            = 2 * ((q ^ 2)⁻¹ * (v 0 * v 0)) + 2 * (q ^ 2 * (v 1 * v 1)) := by ring
        rw [ex]; nlinarith [h1, h3]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  have hTi : ‖TwInv ς r s‖ ≤ Real.sqrt (ρ / 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v ↦ ?_)
    have h2 : ‖TwInv ς r s v‖ ^ 2 ≤ (Real.sqrt (ρ / 2) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_R2, norm_sq_R2, TwInv_apply0, TwInv_apply1]
      have h1 := mul_le_mul_of_nonneg_right hρ1 (mul_self_nonneg (v 0 + v 1))
      have h3 := mul_le_mul_of_nonneg_right hρ2 (mul_self_nonneg (v 0 - v 1))
      rw [hrq] at h1 h3
      generalize Real.sqrt (r s) = q at h1 h3 hq0
      have hq : q ≠ 0 := hq0.ne'
      rcases mul_self_eq_one_iff.mp hς with e | e <;> subst e
      · have ex : q / 2 * (v 0 + v 1) * (q / 2 * (v 0 + v 1))
            + 1 * q⁻¹ / 2 * (v 0 - v 1) * (1 * q⁻¹ / 2 * (v 0 - v 1))
            = (q ^ 2 * ((v 0 + v 1) * (v 0 + v 1)) +
              (q ^ 2)⁻¹ * ((v 0 - v 1) * (v 0 - v 1))) / 4 := by
          ring
        rw [ex]; nlinarith [h1, h3]
      · have ex : q / 2 * (v 0 + v 1) * (q / 2 * (v 0 + v 1))
            + -1 * q⁻¹ / 2 * (v 0 - v 1) * (-1 * q⁻¹ / 2 * (v 0 - v 1))
            = (q ^ 2 * ((v 0 + v 1) * (v 0 + v 1)) +
              (q ^ 2)⁻¹ * ((v 0 - v 1) * (v 0 - v 1))) / 4 := by
          ring
        rw [ex]; nlinarith [h1, h3]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  calc ‖Tw ς r s‖ * ‖TwInv ς r s‖ ≤ Real.sqrt (2 * ρ) * Real.sqrt (ρ / 2) :=
        mul_le_mul hT hTi (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ρ := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [show 2 * ρ * (ρ / 2) = ρ * ρ by ring]
        exact Real.sqrt_mul_self hρ0

/-- On a growth window `[a, b]` with `ah = ς γ r`, `bh = ς γ / r`, `γ ≥ 0` and `∫ |r' / (2r)| ≤ E`,
every propagator of the amplitude system satisfies
`‖R t τ‖ ≤ r0² √(1 + ρs²) exp((1 + ρs) E) ‖y0 t‖ / ‖y0 τ‖` for `τ ≤ t`, where `y0` solves the system
from the growing eigendirection. -/
theorem growth_window_bound {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D Acoef R) {a b : ℝ} (hwin : Icc a b ⊆ D.cdom)
    {ah bh γ r r' : ℝ → ℝ} {ς ρs r0 E : ℝ} (hς : ς * ς = 1)
    (hr : ∀ s ∈ Icc a b, 0 < r s) (hr' : ∀ s ∈ Icc a b, HasDerivWithinAt r (r' s) (Icc a b) s)
    (hrc : ContinuousOn r (Icc a b)) (hr'c : ContinuousOn r' (Icc a b))
    (hγc : ContinuousOn γ (Icc a b)) (hγ : ∀ s ∈ Icc a b, 0 ≤ γ s)
    (hA0 : ∀ s ∈ Icc a b, ∀ v : R2, (Acoef s v) 0 = ah s * v 1)
    (hA1 : ∀ s ∈ Icc a b, ∀ v : R2, (Acoef s v) 1 = bh s * v 0)
    (hah : ∀ s ∈ Icc a b, ah s = ς * γ s * r s) (hbh : ∀ s ∈ Icc a b, bh s = ς * γ s / r s)
    (hr0 : ∀ s ∈ Icc a b, r s ≤ r0 ∧ (r s)⁻¹ ≤ r0)
    (hρs : 0 ≤ ρs) (hρs1 : ρs ≤ 1)
    (hdom : ∀ s ∈ Icc a b, |r' s / (2 * r s)| * (1 + ρs ^ 2) ≤ 2 * γ s * ρs)
    (hE : ∫ s in a..b, |r' s / (2 * r s)| ≤ E)
    (y0 : ℝ → R2) (hy0 : ∀ s ∈ Icc a b, HasDerivWithinAt y0 (Acoef s (y0 s)) (Icc a b) s)
    (hinit : (Tw ς r a (y0 a)) 1 = 0) (hne : (Tw ς r a (y0 a)) 0 ≠ 0) :
    ∀ τ ∈ Icc a b, ∀ t ∈ Icc a b, τ ≤ t →
      ‖R t τ‖ ≤ r0 ^ 2 * Real.sqrt (1 + ρs ^ 2) * Real.exp ((1 + ρs) * E) * ‖y0 t‖ / ‖y0 τ‖ := by
  have hεc : ContinuousOn (fun s ↦ r' s / (2 * r s)) (Icc a b) :=
    hr'c.div (continuousOn_const.mul hrc) (fun s hs ↦ mul_ne_zero two_ne_zero (hr s hs).ne')
  have hT : ∀ s ∈ Icc a b, HasDerivWithinAt (Tw ς r) (TwDot ς r r' s) (Icc a b) s :=
    fun s hs ↦ hasDerivWithinAt_Tw (hr s hs) (hr' s hs)
  have hTinv : ∀ s ∈ Icc a b, ∀ v : R2, TwInv ς r s (Tw ς r s v) = v :=
    fun s hs v ↦ TwInv_Tw hς (hr s hs) v
  have hcond : ∀ s ∈ Icc a b, ‖Tw ς r s‖ * ‖TwInv ς r s‖ ≤ r0 :=
    fun s hs ↦ cond_Tw hς (hr s hs) (hr0 s hs).1 (hr0 s hs).2
  have hc0 : ∀ s ∈ Icc a b, ∀ v : R2, (TwDot ς r r' s v + Tw ς r s (Acoef s v)) 0
      = γ s * (Tw ς r s v) 0 - (r' s / (2 * r s)) * (Tw ς r s v) 1 :=
    fun s hs v ↦ conj0 hς (hr s hs) (hA0 s hs) (hA1 s hs) (hah s hs) (hbh s hs) v
  have hc1 : ∀ s ∈ Icc a b, ∀ v : R2, (TwDot ς r r' s v + Tw ς r s (Acoef s v)) 1
      = -(γ s * (Tw ς r s v) 1) - (r' s / (2 * r s)) * (Tw ς r s v) 0 :=
    fun s hs v ↦ conj1 hς (hr s hs) (hA0 s hs) (hA1 s hs) (hah s hs) (hbh s hs) v
  have hdom' : ∀ s ∈ Icc a b, |r' s / (2 * r s)| * (1 - ρs ^ 2) ≤ 2 * γ s * ρs := by
    intro s hs
    have h' : |r' s / (2 * r s)| * (1 - ρs ^ 2) ≤ |r' s / (2 * r s)| * (1 + ρs ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    linarith [hdom s hs]
  rcases lt_or_gt_of_ne hne with hneg | hposa
  · have hy0' : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ -y0 s) (Acoef s (-y0 s)) (Icc a b) s :=
      fun s hs ↦ by
        have h1 := (hy0 s hs).neg
        rw [← map_neg] at h1
        exact h1
    have hpos0 : 0 < (Tw ς r a (-y0 a)) 0 := by cas
    have hcone0 : |(Tw ς r a (-y0 a)) 1| ≤ ρs * (Tw ς r a (-y0 a)) 0 := by cas
    intro τ hτ t ht hτt
    have hb := bound_of_window_init h hwin (Tw ς r) (TwInv ς r) (TwDot ς r r') γ
      (fun s ↦ r' s / (2 * r s)) hT hTinv hcond hγc hεc hγ hc0 hc1 hρs hρs1 hdom' hE
      (fun s ↦ -y0 s) hy0' hpos0 hcone0 τ hτ t ht hτt
    simpa only [norm_neg] using hb
  · exact bound_of_window_init h hwin (Tw ς r) (TwInv ς r) (TwDot ς r r') γ
      (fun s ↦ r' s / (2 * r s)) hT hTinv hcond hγc hεc hγ hc0 hc1 hρs hρs1 hdom' hE y0 hy0
      hposa (by rw [hinit, abs_zero]; exact mul_nonneg hρs hposa.le)

end AffineCore.Construction.Cascade.Eigenframe
