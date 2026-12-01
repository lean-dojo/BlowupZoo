/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialBounds

/-!
# Derivative bounds of the compensation integrand with one rate per radial mode

The radial integrand of the compensation pairing is bounded here with one rate per radial mode:
every radial mode `m` keeps its own rate `(2m + 2) π / 64`, so that the small coefficients of the
fast modes enter the bound of the derivative of order `64` with their own powers:
`|f⁽ᵏ⁾| ≤ 32² ∑ᵢⱼ aᵢ a'ⱼ ∑ₘ |cᵢⱼₘ| (2 / 32 + ρ + ρ' + (2m + 2) π / 64) ^ k` on `[0, 32]`
(`iteratedDerivBoundOn_compensationRadialFunction_rates`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Set Real Finset
open PDE.Analysis PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open scoped ContDiff

/-- Bounds add along finite sums of smooth functions. -/
theorem IteratedDerivBoundOn.finsetSum {ι : Type*} {t : Finset ι} {f : ι → ℝ → ℝ} {s : Set ℝ}
    {B : ι → ℕ → ℝ} (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i))
    (h : ∀ i ∈ t, IteratedDerivBoundOn (f i) s (B i)) :
    IteratedDerivBoundOn (fun x ↦ ∑ i ∈ t, f i x) s fun k ↦ ∑ i ∈ t, B i k := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro k x _
    simp
  | @insert i t hi ih =>
    have hf' : ∀ j ∈ t, ContDiff ℝ ∞ (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h' := (h i (Finset.mem_insert_self i t)).add (hf i (Finset.mem_insert_self i t))
      (ContDiff.sum fun j hj ↦ hf' j hj) (ih hf' fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h'

/-- The radial modes of the compensation entries have the rate `(2m + 2) π / 64` in `r`. -/
theorem iteratedDerivBoundOn_compensationRadialMode_rate (slot : Fin 6) (m : ℕ) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ compensationRadialMode slot m (π * r / 64)) s
      fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k := by
  have hcos : IteratedDerivBoundOn (fun r ↦ cos ((2 * m + 1) * π / 64 * r)) s
      fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k :=
    (iteratedDerivBoundOn_cos_mul _ s).mono fun k ↦ by
      rw [one_mul]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_of_nonneg (by positivity)]
      have := pi_pos
      gcongr
      linarith
  have hsin : IteratedDerivBoundOn (fun r ↦ sin ((2 * m + 2) * π / 64 * r)) s
      fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k :=
    (iteratedDerivBoundOn_sin_mul _ s).mono fun k ↦ by
      rw [one_mul, abs_of_nonneg (by positivity)]
  have ec (r : ℝ) : (2 * (m : ℝ) + 1) * (π * r / 64) = (2 * m + 1) * π / 64 * r := by ring
  have es (r : ℝ) : (2 * (m : ℝ) + 2) * (π * r / 64) = (2 * m + 2) * π / 64 * r := by ring
  fin_cases slot <;>
    simp only [compensationRadialMode, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ec, es] <;>
    first | exact hcos | exact hsin

/-- A smooth function with a bound `a ρ ^ k` times a smooth function with a bound of exponential
type has a bound of exponential type with amplitudes `a bₜ` and rates `ρ + σₜ`. -/
theorem IteratedDerivBoundOn.mul_pow_expSum {κ : Type*} [Fintype κ] {f g : ℝ → ℝ} {s : Set ℝ}
    {a ρ : ℝ} {b σ : κ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfB : IteratedDerivBoundOn f s fun k ↦ a * ρ ^ k)
    (hgC : IteratedDerivBoundOn g s (expSum b σ)) :
    IteratedDerivBoundOn (fun x ↦ f x * g x) s fun k ↦ ∑ t, a * b t * (ρ + σ t) ^ k := by
  have hf' : IteratedDerivBoundOn f s (expSum (fun _ : Unit ↦ a) fun _ ↦ ρ) :=
    hfB.mono fun k ↦ by simp [expSum]
  refine (hf'.mul_expSum hf hg hgC).mono fun k ↦ le_of_eq ?_
  simp only [expSum, Fintype.sum_prod_type, Fintype.sum_unique]

/-- **Derivative bounds with one rate per radial mode.** The radial integrand of the
compensation pairing has the bound
`32² ∑ᵢⱼ aᵢ a'ⱼ ∑ₘ |cᵢⱼₘ| (2 / 32 + ρ + ρ' + (2m + 2) π / 64) ^ k` on `[0, 32]`. -/
theorem iteratedDerivBoundOn_compensationRadialFunction_rates {M L : ℕ}
    (Q : CompensationCoefficients M L) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ)
    (α' : ℝ) :
    IteratedDerivBoundOn (compensationRadialFunction Q k l α k' l' α') (Icc 0 32) fun n ↦
      32 ^ 2 * ∑ i, ∑ j, basisRadialAmplitude k l α i * basisRadialAmplitude k' l' α' j *
        ∑ m : Fin M, |compensationRadialCoefficient Q k l k' l' i j m| *
          (2 / 32 + (basisRadialRate 32 l α + basisRadialRate 32 l' α' +
            (2 * (m : ℝ) + 2) * π / 64)) ^ n := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hpow := iteratedDerivBoundOn_pow h32 (s := Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 2
  have hmodec (i j : Fin 3) (m : Fin M) : ContDiff ℝ ∞ fun r : ℝ ↦
      compensationRadialCoefficient Q k l k' l' i j m *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) :=
    contDiff_const.mul ((contDiff_compensationRadialMode _ _).comp (by fun_prop))
  have hG (i j : Fin 3) : IteratedDerivBoundOn (fun r ↦ ∑ m : Fin M,
      compensationRadialCoefficient Q k l k' l' i j m *
        compensationRadialMode (compensationSlot i j) m (π * r / 64)) (Icc 0 32)
      (expSum (fun m : Fin M ↦ |compensationRadialCoefficient Q k l k' l' i j m|)
        fun m ↦ (2 * (m : ℝ) + 2) * π / 64) := by
    refine (IteratedDerivBoundOn.finsetSum (t := Finset.univ) (fun m _ ↦ hmodec i j m)
      fun m _ ↦ ((iteratedDerivBoundOn_compensationRadialMode_rate (compensationSlot i j) m
        (Icc (0 : ℝ) 32)).const_mul (compensationRadialCoefficient Q k l k' l' i j m))).mono
      fun n ↦ le_of_eq ?_
    simp only [expSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hR (i j : Fin 3) := (iteratedDerivBoundOn_basisFrameRadial h32 k l α i).mul_pow
    (contDiff_basisFrameRadial 32 k l α i) (contDiff_basisFrameRadial 32 k' l' α' j)
    (iteratedDerivBoundOn_basisFrameRadial h32 k' l' α' j)
  have hRc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦
      basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j :=
    (contDiff_basisFrameRadial 32 k l α i).mul (contDiff_basisFrameRadial 32 k' l' α' j)
  have hGc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦ ∑ m : Fin M,
      compensationRadialCoefficient Q k l k' l' i j m *
        compensationRadialMode (compensationSlot i j) m (π * r / 64) :=
    ContDiff.sum fun m _ ↦ hmodec i j m
  have hterm (i j : Fin 3) :=
    IteratedDerivBoundOn.mul_pow_expSum (hRc i j) (hGc i j) (hR i j) (hG i j)
  have hsq : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 2 := by fun_prop
  have htc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦
      basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j *
        ∑ m : Fin M, compensationRadialCoefficient Q k l k' l' i j m *
          compensationRadialMode (compensationSlot i j) m (π * r / 64) :=
    (hRc i j).mul (hGc i j)
  have hfull (i j : Fin 3) := IteratedDerivBoundOn.mul_pow_expSum hsq (htc i j) hpow (hterm i j)
  have hall := IteratedDerivBoundOn.finsetSum (t := Finset.univ)
    (f := fun i r ↦ ∑ j, r ^ 2 * (basisFrameRadial 32 k l α r i *
      basisFrameRadial 32 k' l' α' r j * ∑ m : Fin M,
        compensationRadialCoefficient Q k l k' l' i j m *
          compensationRadialMode (compensationSlot i j) m (π * r / 64)))
    (fun i _ ↦ ContDiff.sum fun j _ ↦ hsq.mul (htc i j))
    fun i _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
      (fun j _ ↦ hsq.mul (htc i j)) fun j _ ↦ hfull i j
  refine (hall.congr ?_).mono fun n ↦ le_of_eq ?_
  · funext r
    rw [compensationRadialFunction_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    ring

end NavierStokes.Nonuniqueness.Ball
