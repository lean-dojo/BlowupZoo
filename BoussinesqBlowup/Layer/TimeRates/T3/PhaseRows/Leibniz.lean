/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import BoussinesqBlowup.Layer.TimeRates.Core.Propagator
import CAS.CEGA

/-!
# Time rows of envelopes, reciprocals and oscillating products

Defines the time rows of an envelope and of a phase (`EnvTimeRows`, `PhaseTimeRows`) and the
convolution size `phaseConv`. It bounds the time derivatives of reciprocals (`timeRows_recip`) and,
through the twisted amplitudes `twistRe` and `twistIm`, of the oscillating factors of a packet
(`phaseLeibniz_rows`); the phase of a layer has time rows (`timeRows_phaseFactors`). The amplitudes
`parA k` of the local expansion of the velocity are jointly smooth (`timeRows_parA_smooth`), and
`PhaseRows0` records what the later time-row lemmas use about a phase family.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of an envelope family `g` on `J`: `g` is jointly smooth and, for every `n ≤ jm` and
time `t`, the `n`-th time derivative of `g` satisfies `EnvHyp` with size `G n t`, so it is supported
in the ball of radius `ℓ'` and its `C^i` norm is at most `G n t λ ^ i` for `i ≤ imax`. -/
@[expose] def EnvTimeRows (J : Set ℝ) (g : ℝ → R2 → ℝ) (ℓ' : ℝ) (G : ℕ → ℝ → ℝ) (lam Nl : ℝ)
    (jm imax : ℕ) : Prop :=
  EnvSmooth J g ∧ ∀ n ≤ jm, ∀ t ∈ J, EnvHyp (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x) J t) ℓ'
    (G n t) lam Nl imax

/-- Time rows of a phase family `X` on `J`: `X` is jointly smooth, `Ξ₀, μ, Θ ≥ 1`, and for
`1 ≤ n ≤ jm` every space derivative of order `|w|` of the `n`-th time derivative of `X` is at most
`Ξ₀ μ ^ (|w| - 1) Θ ^ n` on the ball of radius `r`. So `Θ` is the cost of one time derivative and
`μ` that of one space derivative. -/
@[expose] def PhaseTimeRows (J : Set ℝ) (X : ℝ → R2 → ℝ) (r : ℝ) (jm : ℕ) (Ξ₀ μ Θ : ℝ) : Prop :=
  EnvSmooth J X ∧ 1 ≤ Ξ₀ ∧ 1 ≤ μ ∧ 1 ≤ Θ ∧
    ∀ (n : ℕ), 1 ≤ n → n ≤ jm → ∀ t ∈ J, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) r,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ X s x) J t) y| ≤
          Ξ₀ * μ ^ (w.length - 1) * Θ ^ n

/-- The sum `∑_(i ≤ n) G i t Θ ^ (n - i)`, the size of the `n`-th time derivative of the product of
an envelope with time rows `G` and a factor whose `k`-th time derivative costs `Θ ^ k`. -/
@[expose] def phaseConv (G : ℕ → ℝ → ℝ) (Θ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), G i t * Θ ^ (n - i)

/-- A space partial derivative of the `n`-th time derivative of a jointly smooth family is the
`n`-th time derivative of its space partial derivative. -/
theorem timeRows_recip_aux_comm {a b : ℝ} (hab : a < b) (i : Fin 2) :
    ∀ (n : ℕ) (f : ℝ → R2 → ℝ), EnvSmooth (Icc a b) f → ∀ t ∈ Icc a b, ∀ x : R2,
      pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x =
        iteratedDerivWithin n (fun s ↦ pd i (f s) x) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  intro n
  induction n with
  | zero =>
    intro f _ t _ x
    simp only [iteratedDerivWithin_zero]
  | succ n ih =>
    intro f hf t ht x
    have hf₁ : EnvSmooth (Icc a b) (fun s y ↦ derivWithin (fun s' ↦ f s' y) (Icc a b) s) := by
      have hG1 := (((contDiffOn_infty_iff_fderivWithin hT).1 hf).2).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : R2))))
      refine hG1.congr ?_
      rintro ⟨s', y⟩ ⟨hs', -⟩
      exact (biotSavart_iteratedDerivWithin_comm_aux_slice_t f hf s' hs' y).derivWithin (hU s' hs')
    simp only [iteratedDerivWithin_succ']
    have h1 := ih (fun s y ↦ derivWithin (fun s' ↦ f s' y) (Icc a b) s) hf₁ t ht x
    have h2 : EqOn (fun s ↦ pd i (fun y ↦ derivWithin (fun s' ↦ f s' y) (Icc a b) s) x)
        (derivWithin (fun s ↦ pd i (f s) x) (Icc a b)) (Icc a b) := by
      intro s hs
      have hC := biotSavart_iteratedDerivWithin_comm_aux_comm hab f hf s hs x
      have hCi :=
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp_hasDerivWithinAt s hC).derivWithin
            (hU s hs)
      simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hCi
      exact hCi.symm
    calc pd i (fun y ↦ iteratedDerivWithin n (derivWithin (fun s ↦ f s y) (Icc a b)) (Icc a b) t) x
        = iteratedDerivWithin n (fun s ↦ pd i (fun y ↦ derivWithin (fun s' ↦ f s' y) (Icc a b) s) x)
          (Icc a b) t := h1
      _ = iteratedDerivWithin n (derivWithin (fun s ↦ pd i (f s) x) (Icc a b)) (Icc a b) t :=
          iteratedDerivWithin_congr h2 ht

/-- The first time derivative of a jointly smooth family is jointly smooth, and its `n`-th time
derivative is the `(n + 1)`-th time derivative of the family. -/
private theorem timeRows_recip_aux_dt {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f) :
    EnvSmooth (Icc a b) (fun s x ↦ derivWithin (fun s' ↦ f s' x) (Icc a b) s) ∧
    ∀ (n : ℕ) (t : ℝ) (x : R2),
      iteratedDerivWithin n (fun s ↦ derivWithin (fun s' ↦ f s' x) (Icc a b) s) (Icc a b) t =
      iteratedDerivWithin (n + 1) (fun s ↦ f s x) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) := hU.prod uniqueDiffOn_univ
  refine ⟨?_, fun n t x ↦ ?_⟩
  · have hG1 := (((contDiffOn_infty_iff_fderivWithin hT).1 hf).2).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : R2))))
    refine hG1.congr ?_
    rintro ⟨s', y⟩ ⟨hs', -⟩
    exact (biotSavart_iteratedDerivWithin_comm_aux_slice_t f hf s' hs' y).derivWithin (hU s' hs')
  · rw [iteratedDerivWithin_succ']

/-- A space partial derivative of a jointly smooth family is jointly smooth. -/
theorem timeRows_recip_aux_pd {a b : ℝ} (f : ℝ → R2 → ℝ) (hf : EnvSmooth (Icc a b) f) (i : Fin 2) :
    EnvSmooth (Icc a b) (fun s x ↦ pd i (f s) x) :=
  (Kit.fderiv_slice_contDiffOn f a b hf).2.clm_apply contDiffOn_const

/-- Each time slice of a jointly smooth family on `[a, b]` is smooth on the plane. -/
theorem timeRows_recip_aux_slice {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f)
    (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (f t) := by
  simpa [iteratedDerivWithin_zero] using timeRows_mul_fun_aux_xsmooth hab f hf 0 t ht

/-- An iterated partial derivative of a finite linear combination of smooth functions is the same
combination of their iterated partial derivatives. -/
theorem timeRows_recip_aux_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i)) (w : List (Fin 2)) (y : R2) :
    iteratedPartialDeriv w (fun x ↦ ∑ i ∈ I, c i * F i x) y = ∑ i ∈ I,
      c i * iteratedPartialDeriv w (F i) y := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h0 : (fun x : R2 ↦ ∑ i ∈ (∅ : Finset ι), c i * F i x) = fun _ ↦ (0 : ℝ) * (0 : ℝ) := by
      norm_num
    rw [h0, Analysis.iterPartial_const_mul]
    simp
  | insert j I hj ih =>
    have hFj : ContDiff ℝ ∞ (F j) := hF j (Finset.mem_insert_self j I)
    have hFI : ∀ i ∈ I, ContDiff ℝ ∞ (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have h1 : ContDiff ℝ w.length (fun x ↦ c j * F j x) :=
      (contDiff_const.mul hFj).of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ w.length (fun x ↦ ∑ i ∈ I, c i * F i x) :=
      (ContDiff.sum fun i hi ↦ contDiff_const.mul (hFI i hi)).of_le (by exact_mod_cast le_top)
    have hfun : (fun x ↦ ∑ i ∈ insert j I, c i * F i x) = fun x ↦ c j * F j x + ∑ i ∈ I,
        c i * F i x := by
      grind
    rw [hfun, Analysis.iterPartial_add h1 h2 w le_rfl, Finset.sum_insert hj]
    simp only []
    rw [Analysis.iterPartial_const_mul, ih hFI]

/-- Leibniz rule with geometric rows on an open set `S`: if the space derivatives up to order `k` of
the time derivatives up to order `n` of `u` and `v` are at most `U μ ^ |w| Θ ^ n'` and
`W μ ^ |w| Θ ^ n'`, those of the `n`-th time derivative of `u v` are at most
`2 ^ n 2 ^ |w| U W μ ^ |w| Θ ^ n`. -/
theorem timeRows_recip_aux_leib {a b : ℝ} (hab : a < b) {S : Set R2} (hS : IsOpen S)
    (u v : ℝ → R2 → ℝ)
    (hu : EnvSmooth (Icc a b) u) (hv : EnvSmooth (Icc a b) v) (n k : ℕ) (U W μ Θ : ℝ)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ u s x) (Icc a b) t) y| ≤
          U * μ ^ w.length * Θ ^ n')
    (hvb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ v s x) (Icc a b) t) y| ≤
          W * μ ^ w.length * Θ ^ n') :
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) y| ≤
        2 ^ n * 2 ^ w.length * U * W * μ ^ w.length * Θ ^ n := by
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro w hw y hy
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab u hu x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ v s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab v hv x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hUq hfx hgx
    have hfg : (fun s ↦ u s x * v s x) = (fun s ↦ u s x) * (fun s ↦ v s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsmF : ∀ i ∈ Finset.range (n + 1), ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
        (fun s ↦ v s x) (Icc a b) t) :=
    fun i _ ↦ (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).mul
      (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht)
  rw [hLeib, timeRows_recip_aux_sum (Finset.range (n + 1)) (fun i ↦ (n.choose i : ℝ)) _ hsmF w y]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) y| ≤
      (n.choose i : ℝ) * (2 ^ w.length * (U * Θ ^ i) * (W * Θ ^ (n - i)) * μ ^ w.length) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.choose i : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hF := (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).contDiffOn (s := S)
    have hG := (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht).contDiffOn (s := S)
    refine Evolution.abs_iterPartial_mul_le_graded hS w _ _ (U * Θ ^ i) (W * Θ ^ (n - i))
        hF hG ?_ ?_ y hy
    · intro v' hv' z hz
      have := hub i hi' v' (hv'.trans hw) z hz
      calc _ ≤ U * μ ^ v'.length * Θ ^ i := this
        _ = U * Θ ^ i * μ ^ v'.length := by ring
    · intro v' hv' z hz
      have := hvb (n - i) (Nat.sub_le n i) v' (hv'.trans hw) z hz
      calc _ ≤ W * μ ^ v'.length * Θ ^ (n - i) := this
        _ = W * Θ ^ (n - i) * μ ^ v'.length := by ring
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (2 ^ w.length * (U * Θ ^ i) * (W * Θ ^ (n - i)) * μ ^ w.length) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
        (2 ^ w.length * U * W * μ ^ w.length * Θ ^ n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : Θ ^ i * Θ ^ (n - i) = Θ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
        calc (n.choose i : ℝ) * (2 ^ w.length * (U * Θ ^ i) * (W * Θ ^ (n - i)) * μ ^ w.length)
            = (n.choose i : ℝ) * (2 ^ w.length * U * W * μ ^ w.length * (Θ ^ i * Θ ^ (n - i))) := by
              ring
          _ = _ := by rw [this]
    _ = 2 ^ n * 2 ^ w.length * U * W * μ ^ w.length * Θ ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

/-- Derivatives of a reciprocal: where `q f = 1` on an open set, `∂ᵢq = -q² ∂ᵢf` and
`∂ₜq = -q² ∂ₜf`. -/
private theorem timeRows_recip_aux_ids {a b : ℝ} (hab : a < b) (q f : ℝ → R2 → ℝ) (V : Set R2)
    (hV : IsOpen V)
    (hq : EnvSmooth (Icc a b) q) (hf : EnvSmooth (Icc a b) f)
    (hprod : ∀ t ∈ Icc a b, ∀ y ∈ V, q t y * f t y = 1) :
    (∀ t ∈ Icc a b, ∀ y ∈ V, ∀ i : Fin 2, pd i (q t) y = -(q t y * q t y * pd i (f t) y)) ∧
    (∀ t ∈ Icc a b, ∀ y ∈ V, derivWithin (fun s ↦ q s y) (Icc a b) t =
      -(q t y * q t y * derivWithin (fun s ↦ f s y) (Icc a b) t)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  constructor
  · intro t ht y hy i
    have hqd : DifferentiableAt ℝ (q t) y :=
      ((timeRows_recip_aux_slice hab q hq t ht).differentiable (by simp)) y
    have hfd : DifferentiableAt ℝ (f t) y :=
      ((timeRows_recip_aux_slice hab f hf t ht).differentiable (by simp)) y
    have hev : (q t * f t) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hV.mem_nhds hy] with x hx using hprod t ht x hx
    have h0 : fderiv ℝ (q t * f t) y = 0 := by
      rw [hev.fderiv_eq]; simp
    have h1 := (hqd.hasFDerivAt.mul hfd.hasFDerivAt).fderiv
    rw [h0] at h1
    have h2 : q t y * fderiv ℝ (f t) y (e i) + f t y * fderiv ℝ (q t) y (e i) = 0 := by
      have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (e i)) h1
      simpa using this.symm
    have hp := hprod t ht y hy
    change fderiv ℝ (q t) y (e i) = -(q t y * q t y * fderiv ℝ (f t) y (e i))
    linear_combination (q t y) * h2 - (fderiv ℝ (q t) y (e i)) * hp
  · intro t ht y hy
    have hqd : DifferentiableWithinAt ℝ (fun s ↦ q s y) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab q hq y) t ht).differentiableWithinAt (by simp)
    have hfd : DifferentiableWithinAt ℝ (fun s ↦ f s y) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab f hf y) t ht).differentiableWithinAt (by simp)
    have h0 : derivWithin ((fun s ↦ q s y) * fun s ↦ f s y) (Icc a b) t = 0 := by
      change derivWithin (fun s ↦ q s y * f s y) (Icc a b) t = 0
      rw [derivWithin_congr (f := fun _ ↦ (1 : ℝ)) (fun s hs ↦ hprod s hs y hy) (hprod t ht y hy),
          derivWithin_fun_const]
    have h1 := (hqd.hasDerivWithinAt.mul hfd.hasDerivWithinAt).derivWithin (hU t ht)
    rw [h0] at h1
    have hp := hprod t ht y hy
    linear_combination (-(q t y)) * h1 - (derivWithin (fun s ↦ q s y) (Icc a b) t) * hp

/-- Differentiating last in direction `i` is differentiating `∂ᵢF`: `∂_(v ++ [i]) F = ∂_v (∂ᵢF)`. -/
private theorem timeRows_recip_aux_snoc (v : List (Fin 2)) (i : Fin 2) (F : R2 → ℝ) (z : R2) :
    iteratedPartialDeriv (v ++ [i]) F z = iteratedPartialDeriv v (∂[i] F) z := by
  rw [Analysis.iterPartial_append]; rfl

/-- The numerical bound `2 ^ p 4 ^ N ≤ 16 ^ (N + 1)` for `p ≤ N + 1`, used in the induction of
`timeRows_recip_aux_main`. -/
private theorem timeRows_recip_aux_pow (p N : ℕ) (hp : p ≤ N + 1) : (2 : ℝ) ^ p * 4 ^ N ≤
    16 ^ (N + 1) := by
  have h1 : (2 : ℝ) ^ p ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hp
  have h2 : (4 : ℝ) ^ N ≤ 4 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ p * 4 ^ N ≤ 2 ^ (N + 1) * 4 ^ (N + 1) := mul_le_mul h1 h2 (by positivity)
        (by positivity)
    _ = 8 ^ (N + 1) := by rw [← mul_pow]; norm_num
    _ ≤ 16 ^ (N + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- The induction behind `timeRows_recip`, on the total order `n + |w| ≤ Ntot`. Where `q f = 1` on
an open set `V`, `|q| ≤ B` and `f` has rows `B μ ^ |w| Θ ^ n`, the mixed derivatives of `q` of total
order at most `Ntot` are at most `Q B ^ e μ ^ |w| Θ ^ n`. Each step differentiates `q` once with
`timeRows_recip_aux_ids`. -/
private theorem timeRows_recip_aux_main (jm m : ℕ) : ∀ Ntot : ℕ, ∃ Q : ℝ, 1 ≤ Q ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (q f : ℝ → R2 → ℝ) (V : Set R2) (B μ Θ : ℝ), IsOpen V →
    EnvSmooth (Icc a b) q → EnvSmooth (Icc a b) f → 1 ≤ B → 1 ≤ μ → 1 ≤ Θ →
    (∀ t ∈ Icc a b, ∀ y ∈ V, q t y * f t y = 1) →
    (∀ t ∈ Icc a b, ∀ y ∈ V, |q t y| ≤ B) →
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          B * μ ^ w.length * Θ ^ n) →
    ∀ (n : ℕ) (w : List (Fin 2)), n + w.length ≤ Ntot → n ≤ jm → w.length ≤ m →
          ∀ t ∈ Icc a b, ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x) (Icc a b) t) y| ≤
        Q * B ^ e * μ ^ w.length * Θ ^ n
  | 0 => by
      refine ⟨1, le_rfl, 1, ?_⟩
      intro a b _ q f V B μ Θ _ _ _ _ _ _ _ hqB _ n w hN hn hw t ht y hy
      have hn0 : n = 0 := by omega
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hn0; subst hw0
      simpa [iteratedDerivWithin_zero, iteratedPartialDeriv_word] using hqB t ht y hy
  | Ntot + 1 => by
      obtain ⟨Q, hQ1, e, IH⟩ := timeRows_recip_aux_main jm m Ntot
      refine ⟨Q + 16 ^ (Ntot + 1) * Q ^ 2,
          by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Ntot + 1), sq_nonneg Q],
        2 * e + 1, ?_⟩
      intro a b hab q f V B μ Θ hV hq hf hB hμ hΘ hprod hqB hfB n w hN hn hw t ht y hy
      have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have IH' := IH hab q f V B μ Θ hV hq hf hB hμ hΘ hprod hqB hfB
      have hmono : Q * B ^ e * μ ^ w.length * Θ ^ n ≤
          (Q + 16 ^ (Ntot + 1) * Q ^ 2) * B ^ (2 * e + 1) * μ ^ w.length * Θ ^ n := by
        have h1 : B ^ e ≤ B ^ (2 * e + 1) := pow_le_pow_right₀ hB (by omega)
        have h2 : Q ≤ Q + 16 ^ (Ntot + 1) * Q ^ 2 := by cas
        gcongr
      by_cases hlow : n + w.length ≤ Ntot
      · exact (IH' n w hlow hn hw t ht y hy).trans hmono
      obtain ⟨hidx, hidt⟩ := timeRows_recip_aux_ids hab q f V hV hq hf hprod
      have hqq : EnvSmooth (Icc a b) (fun s x ↦ q s x * q s x) := hq.mul hq
      have hrect : ∀ n₀ k₀ : ℕ, n₀ + k₀ ≤ Ntot → n₀ ≤ jm → k₀ ≤ m → ∀ n' ≤ n₀, ∀ w' : List (Fin 2),
          w'.length ≤ k₀ →
          ∀ z ∈ V, |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin n' (fun s ↦ q s x) (Icc a b) t) z| ≤
            (Q * B ^ e) * μ ^ w'.length * Θ ^ n' := by grind
      have hqqb : ∀ n₀ k₀ : ℕ, n₀ + k₀ ≤ Ntot → n₀ ≤ jm → k₀ ≤ m → ∀ n' ≤ n₀, ∀ w' : List (Fin 2),
          w'.length ≤ k₀ →
          ∀ z ∈ V, |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin n' (fun s ↦ q s x * q s x) (Icc a b) t) z| ≤
            (4 ^ Ntot * (Q * B ^ e) ^ 2) * μ ^ w'.length * Θ ^ n' := by
        intro n₀ k₀ h0 hn₀ hk₀ n' hn' w' hw' z hz
        have h := timeRows_recip_aux_leib hab hV q q hq hq n' w'.length (Q * B ^ e) (Q * B ^ e) μ Θ
          t ht
          (fun n'' hn'' v hv zz hzz ↦
            hrect n₀ k₀ h0 hn₀ hk₀ n'' (hn''.trans hn') v (hv.trans hw') zz hzz)
          (fun n'' hn'' v hv zz hzz ↦
            hrect n₀ k₀ h0 hn₀ hk₀ n'' (hn''.trans hn') v (hv.trans hw') zz hzz) w' le_rfl z hz
        refine h.trans ?_
        have h2n : (2 : ℝ) ^ n' * 2 ^ w'.length ≤ 4 ^ Ntot := by
          rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hrest : 0 ≤ (Q * B ^ e) * (Q * B ^ e) * μ ^ w'.length * Θ ^ n' := by positivity
        calc 2 ^ n' * 2 ^ w'.length * (Q * B ^ e) * (Q * B ^ e) * μ ^ w'.length * Θ ^ n'
            = (2 ^ n' * 2 ^ w'.length) *
              ((Q * B ^ e) * (Q * B ^ e) * μ ^ w'.length * Θ ^ n') := by ring
          _ ≤ 4 ^ Ntot * ((Q * B ^ e) * (Q * B ^ e) * μ ^ w'.length * Θ ^ n') :=
              mul_le_mul_of_nonneg_right h2n hrest
          _ = _ := by ring
      induction w using List.reverseRecOn with
      | nil =>
        have hn1 : n = Ntot + 1 := by
          simpa using (by omega : n + ([] : List (Fin 2)).length = Ntot + 1)
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨Ntot, hn1⟩
        obtain ⟨hft, hfts⟩ := timeRows_recip_aux_dt hab f hf
        have hqt := (timeRows_recip_aux_dt hab q hq).2
        have hstep : iteratedDerivWithin (n' + 1) (fun s ↦ q s y) (Icc a b) t =
            iteratedDerivWithin n' (fun s ↦
              (-1 : ℝ) * ((q s y * q s y) * derivWithin (fun s' ↦ f s' y) (Icc a b) s))
              (Icc a b) t := by
          rw [← hqt n' t y]
          refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
          show derivWithin (fun s' ↦ q s' y) (Icc a b) s = _
          rw [hidt s hs y hy]; ring
        have hcm : ContDiffWithinAt ℝ (n' : ℕ) (fun s ↦
            (q s y * q s y) * derivWithin (fun s' ↦ f s' y) (Icc a b) s)
            (Icc a b) t :=
          ((timeRows_mul_fun_aux_tslice hab (fun s x ↦
            (q s x * q s x) * derivWithin (fun s' ↦ f s' x) (Icc a b) s)
            (hqq.mul hft) y) t ht).of_le (by exact_mod_cast le_top)
        simp only [List.length_nil, pow_zero, mul_one]
        rw [show iteratedPartialDeriv [] (fun x ↦
            iteratedDerivWithin (n' + 1) (fun s ↦ q s x) (Icc a b) t) y =
          iteratedDerivWithin (n' + 1) (fun s ↦ q s y) (Icc a b) t from rfl, hstep,
          iteratedDerivWithin_const_mul ht hU _ hcm, abs_mul, abs_neg, abs_one, one_mul]
        have hL := timeRows_recip_aux_leib hab hV (fun s x ↦ q s x * q s x)
          (fun s x ↦ derivWithin (fun s' ↦ f s' x) (Icc a b) s) hqq hft n' 0
          (4 ^ Ntot * (Q * B ^ e) ^ 2) (B * Θ) μ Θ t ht
          (fun n'' hn'' v hv z hz ↦ hqqb n' 0 (by omega) (by omega) (by omega) n'' hn'' v hv z hz)
          (fun n'' hn'' v hv z hz ↦ by
            have hv0 : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hv)
            subst hv0
            have hb := hfB (n'' + 1) (by omega) t ht [] (by simp) z hz
            simp only [List.length_nil, pow_zero, mul_one] at hb ⊢
            change |iteratedDerivWithin n'' (fun s ↦ derivWithin (fun s' ↦ f s' z) (Icc a b) s)
                (Icc a b) t| ≤ _
            rw [hfts n'' t z]
            calc _ ≤ B * Θ ^ (n'' + 1) := hb
              _ = B * Θ * Θ ^ n'' := by ring)
          [] le_rfl y hy
        have hL' : |iteratedDerivWithin n' (fun s ↦
            q s y * q s y * derivWithin (fun s' ↦ f s' y) (Icc a b) s) (Icc a b) t| ≤
            2 ^ n' * (4 ^ Ntot * (Q * B ^ e) ^ 2) * (B * Θ) * Θ ^ n' := by
          simpa [iteratedPartialDeriv_word] using hL
        refine hL'.trans ?_
        have hA := timeRows_recip_aux_pow n' Ntot (by omega)
        have hrest : 0 ≤ Q ^ 2 * B ^ (2 * e + 1) * Θ ^ (n' + 1) := by positivity
        calc 2 ^ n' * (4 ^ Ntot * (Q * B ^ e) ^ 2) * (B * Θ) * Θ ^ n'
            = (2 ^ n' * 4 ^ Ntot) * (Q ^ 2 * B ^ (2 * e + 1) * Θ ^ (n' + 1)) := by ring
          _ ≤ 16 ^ (Ntot + 1) * (Q ^ 2 * B ^ (2 * e + 1) * Θ ^ (n' + 1)) :=
            mul_le_mul_of_nonneg_right hA hrest
          _ ≤ (Q + 16 ^ (Ntot + 1) * Q ^ 2) * B ^ (2 * e + 1) * Θ ^ (n' + 1) := by nlinarith
      | append_singleton w' i _ =>
        simp only [List.length_append, List.length_singleton] at hN hw hlow ⊢
        have hpf := timeRows_recip_aux_pd f hf i
        have hcommq : ∂[i] (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x) (Icc a b) t) =
            fun x ↦ iteratedDerivWithin n (fun s ↦ pd i (q s) x) (Icc a b) t := by
          funext x; exact timeRows_recip_aux_comm hab i n q hq t ht x
        have hVeq : EqOn (fun x ↦ iteratedDerivWithin n (fun s ↦ pd i (q s) x) (Icc a b) t)
            (fun x ↦ (-1 : ℝ) * iteratedDerivWithin n (fun s ↦
              (q s x * q s x) * pd i (f s) x) (Icc a b) t) V := by
          intro x hx
          have hcm : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦
              (q s x * q s x) * pd i (f s) x) (Icc a b) t :=
            ((timeRows_mul_fun_aux_tslice hab (fun s x ↦
              (q s x * q s x) * pd i (f s) x) (hqq.mul hpf) x) t ht).of_le
              (by exact_mod_cast le_top)
          change iteratedDerivWithin n (fun s ↦ pd i (q s) x) (Icc a b) t =
            (-1 : ℝ) * iteratedDerivWithin n (fun s ↦ (q s x * q s x) * pd i (f s) x) (Icc a b) t
          rw [← iteratedDerivWithin_const_mul ht hU _ hcm]
          refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
          show pd i (q s) x = _
          rw [hidx s hs x hx i]; ring
        rw [timeRows_recip_aux_snoc, hcommq, Evolution.iterPartial_congr hV hVeq w' hy,
            Analysis.iterPartial_const_mul,
          abs_mul, abs_neg, abs_one, one_mul]
        have hL := timeRows_recip_aux_leib hab hV (fun s x ↦ q s x * q s x) (fun s x ↦ pd i (f s) x)
          hqq hpf n w'.length (4 ^ Ntot * (Q * B ^ e) ^ 2) (B * μ) μ Θ t ht
          (fun n'' hn'' v hv z hz ↦ hqqb n w'.length (by omega) hn (by omega) n'' hn'' v hv z hz)
          (fun n'' hn'' v hv z hz ↦ by
            have hb := hfB n'' (hn''.trans hn) t ht (v ++ [i]) (by simp; omega) z hz
            have hcf : ∂[i] (fun x ↦ iteratedDerivWithin n'' (fun s ↦ f s x) (Icc a b) t) =
                fun x ↦ iteratedDerivWithin n'' (fun s ↦ pd i (f s) x) (Icc a b) t := by
              funext x; exact timeRows_recip_aux_comm hab i n'' f hf t ht x
            rw [timeRows_recip_aux_snoc, hcf] at hb
            simp only [List.length_append, List.length_singleton] at hb
            calc _ ≤ B * μ ^ (v.length + 1) * Θ ^ n'' := hb
              _ = B * μ * μ ^ v.length * Θ ^ n'' := by ring)
          w' le_rfl y hy
        refine hL.trans ?_
        have hA := timeRows_recip_aux_pow (n + w'.length) Ntot (by omega)
        have hrest : 0 ≤ Q ^ 2 * B ^ (2 * e + 1) * μ ^ (w'.length + 1) * Θ ^ n := by positivity
        calc 2 ^ n * 2 ^ w'.length * (4 ^ Ntot * (Q * B ^ e) ^ 2) * (B * μ) * μ ^ w'.length * Θ ^ n
            = (2 ^ (n + w'.length) * 4 ^ Ntot) *
              (Q ^ 2 * B ^ (2 * e + 1) * μ ^ (w'.length + 1) * Θ ^ n) := by ring
          _ ≤ 16 ^ (Ntot + 1) * (Q ^ 2 * B ^ (2 * e + 1) * μ ^ (w'.length + 1) * Θ ^ n) :=
              mul_le_mul_of_nonneg_right hA hrest
          _ ≤ (Q + 16 ^ (Ntot + 1) * Q ^ 2) * B ^ (2 * e + 1) * μ ^ (w'.length + 1) * Θ ^ n := by
              nlinarith

/-- Time rows of a reciprocal. If `q f = 1` and `|q| ≤ B` on an open set `V`, with `B, μ, Θ ≥ 1` and
the mixed derivatives of `f` of time order `n ≤ jm` and space order `|w| ≤ m` at most
`B μ ^ |w| Θ ^ n` there, then those of `q` are at most `Q B ^ e μ ^ |w| Θ ^ n`, with `Q` and `e`
depending only on `jm` and `m`. -/
theorem timeRows_recip : ∀ jm m : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (q f : ℝ → R2 → ℝ) (V : Set R2) (B μ Θ : ℝ), IsOpen V →
    EnvSmooth (Icc a b) q → EnvSmooth (Icc a b) f → 1 ≤ B → 1 ≤ μ → 1 ≤ Θ →
    (∀ t ∈ Icc a b, ∀ y ∈ V, q t y * f t y = 1) →
    (∀ t ∈ Icc a b, ∀ y ∈ V, |q t y| ≤ B) →
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          B * μ ^ w.length * Θ ^ n) →
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ q s x) (Icc a b) t) y| ≤
        Q * B ^ e * μ ^ w.length * Θ ^ n := by
  intro jm m
  obtain ⟨Q, hQ1, e, h⟩ := timeRows_recip_aux_main jm m (jm + m)
  refine ⟨Q, by linarith, e, ?_⟩
  intro a b hab q f V B μ Θ hV hq hf hB hμ hΘ hprod hqB hfB n hn t ht w hw y hy
  exact h hab q f V B μ Θ hV hq hf hB hμ hΘ hprod hqB hfB n w (by omega) hn hw t ht y hy

/-- The `n`-th time derivative within `J` of `cos(Nφ) Tr - sin(Nφ) Ti`, the real part of
`e^(iNφ) (Tr + i Ti)`. -/
def oscRe (J : Set ℝ) (N : ℝ) (φ Tr Ti : ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (y : R2) : ℝ :=
  iteratedDerivWithin n (fun s ↦ Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) J t

/-- The `n`-th time derivative within `J` of `sin(Nφ) Tr + cos(Nφ) Ti`, the imaginary part of
`e^(iNφ) (Tr + i Ti)`. -/
def oscIm (J : Set ℝ) (N : ℝ) (φ Tr Ti : ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (y : R2) : ℝ :=
  iteratedDerivWithin n (fun s ↦ Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) J t

/-- The real part of `e^(-iNφ)` times the `n`-th time derivative of `e^(iNφ) (Tr + i Ti)`, the
amplitude that the `n`-th time derivative of the oscillating product leaves in front of the
cosine. -/
def twistRe (J : Set ℝ) (N : ℝ) (φ Tr Ti : ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (y : R2) : ℝ :=
  Real.cos (N * φ t y) * oscRe J N φ Tr Ti n t y + Real.sin (N * φ t y) * oscIm J N φ Tr Ti n t y

/-- The imaginary part of `e^(-iNφ)` times the `n`-th time derivative of `e^(iNφ) (Tr + i Ti)`, the
amplitude in front of the sine. -/
def twistIm (J : Set ℝ) (N : ℝ) (φ Tr Ti : ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (y : R2) : ℝ :=
  -Real.sin (N * φ t y) * oscRe J N φ Tr Ti n t y + Real.cos (N * φ t y) * oscIm J N φ Tr Ti n t y

/-- Every time derivative of a jointly smooth family, seen as a family in time, is jointly
smooth. -/
theorem phaseLeibniz_rows_aux_dtn {a b : ℝ} (hab : a < b) : ∀ (n : ℕ) (F : ℝ → R2 → ℝ),
    EnvSmooth (Icc a b) F →
    EnvSmooth (Icc a b) (fun s x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) s) := by
  intro n
  induction n with
  | zero => intro F hF; simpa only [iteratedDerivWithin_zero] using hF
  | succ n ih =>
    intro F hF
    obtain ⟨hdF, hshift⟩ := timeRows_recip_aux_dt hab F hF
    exact (ih _ hdF).congr (fun z _ ↦ (hshift n z.1 z.2).symm)

/-- An iterated partial derivative of a difference of smooth functions is the difference of their
iterated partial derivatives. -/
private theorem phaseLeibniz_rows_aux_ipsub (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 2)) (y : R2) :
    iteratedPartialDeriv w (fun x ↦ f x - g x) y = iteratedPartialDeriv w f y -
      iteratedPartialDeriv w g y := by
  exact congrFun (iteratedPartialDeriv_sub_of_contDiff w (contDiff_infty.1 hf _)
      (contDiff_infty.1 hg _)) y

/-- For jointly smooth `φ`, `Tr` and `Ti`, the oscillating factors `cos(Nφ)`, `sin(Nφ)`, the two
rotated combinations of `Tr` and `Ti`, and for every `n` the families `oscRe`, `oscIm`, `twistRe`
and `twistIm` are jointly smooth. -/
private theorem phaseLeibniz_rows_aux_smooth {a b : ℝ} (hab : a < b) (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ)
    (hφ : EnvSmooth (Icc a b) φ) (hTr : EnvSmooth (Icc a b) Tr) (hTi : EnvSmooth (Icc a b) Ti) :
    EnvSmooth (Icc a b) (fun s y ↦ Real.cos (N * φ s y)) ∧
    EnvSmooth (Icc a b) (fun s y ↦ Real.sin (N * φ s y)) ∧
    EnvSmooth (Icc a b) (fun s y ↦ Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) ∧
    EnvSmooth (Icc a b) (fun s y ↦ Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) ∧
    (∀ n : ℕ, EnvSmooth (Icc a b) (oscRe (Icc a b) N φ Tr Ti n) ∧
      EnvSmooth (Icc a b) (oscIm (Icc a b) N φ Tr Ti n) ∧
      EnvSmooth (Icc a b) (twistRe (Icc a b) N φ Tr Ti n) ∧
      EnvSmooth (Icc a b) (twistIm (Icc a b) N φ Tr Ti n)) := by
  have hNφ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ N * φ z.1 z.2) (Icc a b ×ˢ univ) :=
    contDiffOn_const.mul hφ
  have hc : EnvSmooth (Icc a b) (fun s y ↦ Real.cos (N * φ s y)) :=
    Real.contDiff_cos.comp_contDiffOn hNφ
  have hs : EnvSmooth (Icc a b) (fun s y ↦ Real.sin (N * φ s y)) :=
    Real.contDiff_sin.comp_contDiffOn hNφ
  have hre : EnvSmooth (Icc a b) (fun s y ↦
      Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) :=
    (hc.mul hTr).sub (hs.mul hTi)
  have him : EnvSmooth (Icc a b) (fun s y ↦
      Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) :=
    (hs.mul hTr).add (hc.mul hTi)
  refine ⟨hc, hs, hre, him, fun n ↦ ?_⟩
  have ho1 : EnvSmooth (Icc a b) (oscRe (Icc a b) N φ Tr Ti n) :=
    phaseLeibniz_rows_aux_dtn hab n _ hre
  have ho2 : EnvSmooth (Icc a b) (oscIm (Icc a b) N φ Tr Ti n) :=
    phaseLeibniz_rows_aux_dtn hab n _ him
  exact ⟨ho1, ho2, (hc.mul ho1).add (hs.mul ho2), (hs.neg.mul ho1).add (hc.mul ho2)⟩

/-- The `n`-th time derivative of `cos(Nφ + ϑ) Tr - sin(Nφ + ϑ) Ti` is
`cos(Nφ + ϑ) twistRe - sin(Nφ + ϑ) twistIm` of order `n`, for every shift `ϑ`. -/
private theorem phaseLeibniz_rows_aux_theta {a b : ℝ} (hab : a < b) (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ)
    (hφ : EnvSmooth (Icc a b) φ) (hTr : EnvSmooth (Icc a b) Tr) (hTi : EnvSmooth (Icc a b) Ti)
    (n : ℕ) (ϑ : ℝ) (t : ℝ) (ht : t ∈ Icc a b) (y : R2) :
    iteratedDerivWithin n (fun s ↦
      Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y) (Icc a b) t =
      Real.cos (N * φ t y + ϑ) * twistRe (Icc a b) N φ Tr Ti n t y -
        Real.sin (N * φ t y + ϑ) * twistIm (Icc a b) N φ Tr Ti n t y := by
  obtain ⟨-, -, hre, him, -⟩ := phaseLeibniz_rows_aux_smooth hab φ Tr Ti N hφ hTr hTi
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have e1 : (fun s ↦ Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y) =
      fun s ↦ Real.cos ϑ * (Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) +
        (-Real.sin ϑ) * (Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) := by
    funext s; rw [Real.cos_add, Real.sin_add]; ring
  have hA : ContDiffWithinAt ℝ n (fun s ↦
      Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) (Icc a b) t :=
    ((timeRows_mul_fun_aux_tslice hab _ hre y) t ht).of_le (by exact_mod_cast le_top)
  have hB : ContDiffWithinAt ℝ n (fun s ↦
      Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) (Icc a b) t :=
    ((timeRows_mul_fun_aux_tslice hab _ him y) t ht).of_le (by exact_mod_cast le_top)
  rw [e1, iteratedDerivWithin_fun_add ht hU (contDiffWithinAt_const.mul hA)
      (contDiffWithinAt_const.mul hB),
    iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field]
  unfold twistRe twistIm oscRe oscIm
  rw [Real.cos_add, Real.sin_add]
  linear_combination (-(Real.cos ϑ *
      iteratedDerivWithin n (fun s ↦
        Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) (Icc a b) t -
    Real.sin ϑ * iteratedDerivWithin n (fun s ↦
      Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) (Icc a b) t)) *
    Real.sin_sq_add_cos_sq (N * φ t y)

/-- At a point where `Tr` and `Ti` vanish at all times, the twisted amplitudes of every order
vanish. -/
private theorem phaseLeibniz_rows_aux_vanish {a b : ℝ} (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ)
    (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) (y : R2)
    (hz : ∀ s ∈ Icc a b, Tr s y = 0 ∧ Ti s y = 0) :
    twistRe (Icc a b) N φ Tr Ti n t y = 0 ∧ twistIm (Icc a b) N φ Tr Ti n t y = 0 := by
  have h1 : oscRe (Icc a b) N φ Tr Ti n t y = 0 := by
    unfold oscRe
    rw [iteratedDerivWithin_congr (f := fun s ↦
        Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y)
      (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by simp [(hz s hs).1, (hz s hs).2]) ht,
        iteratedDerivWithin_const]
    split_ifs <;> rfl
  have h2 : oscIm (Icc a b) N φ Tr Ti n t y = 0 := by
    unfold oscIm
    rw [iteratedDerivWithin_congr (f := fun s ↦
        Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y)
      (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by simp [(hz s hs).1, (hz s hs).2]) ht,
        iteratedDerivWithin_const]
    split_ifs <;> rfl
  unfold twistRe twistIm
  rw [h1, h2]
  simp

/-- The recursion of the twisted amplitudes: `twistRe (k + 1) = ∂ₜ twistRe k - N ∂ₜφ twistIm k` and
`twistIm (k + 1) = ∂ₜ twistIm k + N ∂ₜφ twistRe k`. -/
private theorem phaseLeibniz_rows_aux_rec {a b : ℝ} (hab : a < b) (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ)
    (hφ : EnvSmooth (Icc a b) φ) (hTr : EnvSmooth (Icc a b) Tr) (hTi : EnvSmooth (Icc a b) Ti)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (y : R2) :
    twistRe (Icc a b) N φ Tr Ti (k + 1) t y =
      derivWithin (fun s ↦ twistRe (Icc a b) N φ Tr Ti k s y) (Icc a b) t -
        N * derivWithin (fun s ↦ φ s y) (Icc a b) t * twistIm (Icc a b) N φ Tr Ti k t y ∧
    twistIm (Icc a b) N φ Tr Ti (k + 1) t y =
      derivWithin (fun s ↦ twistIm (Icc a b) N φ Tr Ti k s y) (Icc a b) t +
        N * derivWithin (fun s ↦ φ s y) (Icc a b) t * twistRe (Icc a b) N φ Tr Ti k t y := by
  obtain ⟨-, -, hre, him, -⟩ := phaseLeibniz_rows_aux_smooth hab φ Tr Ti N hφ hTr hTi
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdφ : HasDerivWithinAt (fun s ↦ φ s y)
      (derivWithin (fun s ↦ φ s y) (Icc a b) t) (Icc a b) t :=
    (((timeRows_mul_fun_aux_tslice hab φ hφ y).differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hdNφ : HasDerivWithinAt (fun s ↦ N * φ s y)
      (N * derivWithin (fun s ↦ φ s y) (Icc a b) t) (Icc a b) t :=
    hdφ.const_mul N
  have hdcos := hdNφ.cos
  have hdsin := hdNφ.sin
  have hdR : HasDerivWithinAt (fun s ↦ oscRe (Icc a b) N φ Tr Ti k s y)
      (oscRe (Icc a b) N φ Tr Ti (k + 1) t y) (Icc a b) t := by
    have hd : DifferentiableWithinAt ℝ
        (iteratedDerivWithin k (fun s ↦
          Real.cos (N * φ s y) * Tr s y - Real.sin (N * φ s y) * Ti s y) (Icc a b)) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ hre y).differentiableOn_iteratedDerivWithin (m := k)
        (by exact_mod_cast ENat.natCast_lt_top k) hU) t ht
    have h := hd.hasDerivWithinAt
    unfold oscRe
    rw [iteratedDerivWithin_succ]
    exact h
  have hdI : HasDerivWithinAt (fun s ↦ oscIm (Icc a b) N φ Tr Ti k s y)
      (oscIm (Icc a b) N φ Tr Ti (k + 1) t y) (Icc a b) t := by
    have hd : DifferentiableWithinAt ℝ
        (iteratedDerivWithin k (fun s ↦
          Real.sin (N * φ s y) * Tr s y + Real.cos (N * φ s y) * Ti s y) (Icc a b)) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab _ him y).differentiableOn_iteratedDerivWithin (m := k)
        (by exact_mod_cast ENat.natCast_lt_top k) hU) t ht
    have h := hd.hasDerivWithinAt
    unfold oscIm
    rw [iteratedDerivWithin_succ]
    exact h
  constructor
  · have hP : HasDerivWithinAt (fun s ↦ twistRe (Icc a b) N φ Tr Ti k s y) _ (Icc a b)
        t := (hdcos.mul hdR).add (hdsin.mul hdI)
    rw [hP.derivWithin (hU t ht)]
    unfold twistRe twistIm
    ring
  · have hQ : HasDerivWithinAt (fun s ↦ twistIm (Icc a b) N φ Tr Ti k s y) _ (Icc a b)
        t := (hdsin.neg.mul hdR).add (hdcos.mul hdI)
    rw [hQ.derivWithin (hU t ht)]
    unfold twistRe twistIm
    simp only [Pi.neg_apply]
    ring

/-- The induction behind `phaseLeibniz_rows`. If the time derivatives of order `n' ≥ 1` of the phase
are at most `Φ₁ ν ^ |w| Θ ^ n'` and those of `Tr`, `Ti` at most `U ν ^ |w| Θ ^ n'` on an open set
`V`, then `n'` further time derivatives of the twisted amplitudes of order `k` are at most
`(2 ^ (jm + m)) ^ k (1 + N Φ₁) ^ k U ν ^ |w| Θ ^ (n' + k)` there. -/
private theorem phaseLeibniz_rows_aux_rows (jm m : ℕ) {a b : ℝ} (hab : a < b)
    (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ)
    (hφ : EnvSmooth (Icc a b) φ) (hTr : EnvSmooth (Icc a b) Tr)
    (hTi : EnvSmooth (Icc a b) Ti) (hN : 0 ≤ N)
    (V : Set R2) (Φ₁ ν Θ U : ℝ) (hV : IsOpen V) (hΦ₁ : 0 ≤ Φ₁) (hν : 1 ≤ ν)
    (hΘ : 1 ≤ Θ) (hU0 : 0 ≤ U)
    (hφr : ∀ n', 1 ≤ n' → n' ≤ jm → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ φ s x) (Icc a b) t) y| ≤
          Φ₁ * ν ^ w.length * Θ ^ n')
    (hTT : ∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Tr s x) (Icc a b) t) y| ≤
          U * ν ^ w.length * Θ ^ n' ∧
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Ti s x) (Icc a b) t) y| ≤
          U * ν ^ w.length * Θ ^ n') :
    ∀ k ≤ jm, ∀ n', n' + k ≤ jm → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦ twistRe (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y| ≤
        (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^ (n' + k) ∧
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦ twistIm (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y| ≤
        (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^ (n' + k) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨-, -, -, -, hosc⟩ := phaseLeibniz_rows_aux_smooth hab φ Tr Ti N hφ hTr hTi
  obtain ⟨hdφs, hdφshift⟩ := timeRows_recip_aux_dt hab φ hφ
  intro k
  induction k with
  | zero =>
    intro _ n' hn' t ht w hw y hy
    have e1 : ∀ x, EqOn (fun s ↦ twistRe (Icc a b) N φ Tr Ti 0 s x) (fun s ↦ Tr s x) (Icc a b) :=
      fun x s _ ↦ by
      change Real.cos (N * φ s x) * oscRe (Icc a b) N φ Tr Ti 0 s x + Real.sin (N * φ s x) *
          oscIm (Icc a b) N φ Tr Ti 0 s x = Tr s x
      unfold oscRe oscIm
      simp only [iteratedDerivWithin_zero]
      linear_combination (Tr s x) * Real.sin_sq_add_cos_sq (N * φ s x)
    have e2 : ∀ x, EqOn (fun s ↦ twistIm (Icc a b) N φ Tr Ti 0 s x) (fun s ↦ Ti s x) (Icc a b) :=
      fun x s _ ↦ by
      change -Real.sin (N * φ s x) * oscRe (Icc a b) N φ Tr Ti 0 s x + Real.cos (N * φ s x) *
          oscIm (Icc a b) N φ Tr Ti 0 s x = Ti s x
      unfold oscRe oscIm
      simp only [iteratedDerivWithin_zero]
      linear_combination (Ti s x) * Real.sin_sq_add_cos_sq (N * φ s x)
    have e1' :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦ twistRe (Icc a b) N φ Tr Ti 0 s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ Tr s x) (Icc a b) t :=
          funext fun x ↦ iteratedDerivWithin_congr (e1 x) ht
    have e2' :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦ twistIm (Icc a b) N φ Tr Ti 0 s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n' (fun s ↦ Ti s x) (Icc a b) t :=
          funext fun x ↦ iteratedDerivWithin_congr (e2 x) ht
    rw [e1', e2']
    simp only [pow_zero, add_zero, one_mul]
    exact hTT n' (by omega) t ht w hw y hy
  | succ k ih =>
    intro hk n' hn' t ht w hw y hy
    have ih' := ih (by omega)
    obtain ⟨-, -, hP, hQ⟩ := hosc k
    have hu : EnvSmooth (Icc a b) (fun s x ↦ N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s) :=
      contDiffOn_const.mul hdφs
    have hur : ∀ i ≤ n', ∀ w' : List (Fin 2), w'.length ≤ m → ∀ y' ∈ V,
        |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin i (fun s ↦
              N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s) (Icc a b) t) y'| ≤
          (N * Φ₁ * Θ) * ν ^ w'.length * Θ ^ i := by
      intro i hi w' hw' y' hy'
      have e :
          (fun x ↦ iteratedDerivWithin i (fun s ↦
            N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s) (Icc a b) t) =
          fun x ↦ N * iteratedDerivWithin (i + 1) (fun s ↦ φ s x) (Icc a b) t := by cas
      rw [e, Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg hN]
      have h := hφr (i + 1) (by omega) (by omega) t ht w' hw' y' hy'
      calc N * |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin (i + 1) (fun s ↦ φ s x) (Icc a b) t) y'|
          ≤ N * (Φ₁ * ν ^ w'.length * Θ ^ (i + 1)) := mul_le_mul_of_nonneg_left h hN
        _ = (N * Φ₁ * Θ) * ν ^ w'.length * Θ ^ i := by ring
    have hPr : ∀ i ≤ n', ∀ w' : List (Fin 2), w'.length ≤ m → ∀ y' ∈ V,
        |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin i (fun s ↦ twistRe (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y'| ≤
          ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) * ν ^ w'.length * Θ ^ i := by
      intro i hi w' hw' y' hy'
      have h := (ih' i (by omega) t ht w' hw' y' hy').1
      calc _ ≤ (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w'.length * Θ ^ (i + k) := h
        _ = ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) * ν ^ w'.length * Θ ^ i := by ring
    have hQr : ∀ i ≤ n', ∀ w' : List (Fin 2), w'.length ≤ m → ∀ y' ∈ V,
        |iteratedPartialDeriv w' (fun x ↦
            iteratedDerivWithin i (fun s ↦ twistIm (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y'| ≤
          ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) * ν ^ w'.length * Θ ^ i := by
      intro i hi w' hw' y' hy'
      have h := (ih' i (by omega) t ht w' hw' y' hy').2
      calc _ ≤ (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w'.length * Θ ^ (i + k) := h
        _ = ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) * ν ^ w'.length * Θ ^ i := by ring
    have hLQ := timeRows_recip_aux_leib hab hV _ _ hu hQ n' m (N * Φ₁ * Θ) _ ν Θ t ht
        hur hQr w hw y hy
    have hLP := timeRows_recip_aux_leib hab hV _ _ hu hP n' m (N * Φ₁ * Θ) _ ν Θ t ht
        hur hPr w hw y hy
    have hP1 := (ih' (n' + 1) (by omega) t ht w hw y hy).1
    have hQ1 := (ih' (n' + 1) (by omega) t ht w hw y hy).2
    have ePx : ∀ x, EqOn (fun s ↦ twistRe (Icc a b) N φ Tr Ti (k + 1) s x)
        (fun s ↦ derivWithin (fun s' ↦ twistRe (Icc a b) N φ Tr Ti k s' x) (Icc a b) s -
          N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistIm (Icc a b) N φ Tr Ti k s
            x) (Icc a b) :=
      fun x s hs ↦ (phaseLeibniz_rows_aux_rec hab φ Tr Ti N hφ hTr hTi k s hs x).1
    have eQx : ∀ x, EqOn (fun s ↦ twistIm (Icc a b) N φ Tr Ti (k + 1) s x)
        (fun s ↦ derivWithin (fun s' ↦ twistIm (Icc a b) N φ Tr Ti k s' x) (Icc a b) s +
          N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistRe (Icc a b) N φ Tr Ti k s
            x) (Icc a b) :=
      fun x s hs ↦ (phaseLeibniz_rows_aux_rec hab φ Tr Ti N hφ hTr hTi k s hs x).2
    obtain ⟨hdP, hdPshift⟩ := timeRows_recip_aux_dt hab _ hP
    obtain ⟨hdQ, hdQshift⟩ := timeRows_recip_aux_dt hab _ hQ
    have huQ : EnvSmooth (Icc a b) (fun s x ↦
        N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistIm (Icc a b) N φ Tr Ti k s x) :=
      hu.mul hQ
    have huP : EnvSmooth (Icc a b) (fun s x ↦
        N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistRe (Icc a b) N φ Tr Ti k s x) :=
      hu.mul hP
    have eP :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          twistRe (Icc a b) N φ Tr Ti (k + 1) s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin (n' + 1) (fun s ↦
          twistRe (Icc a b) N φ Tr Ti k s x) (Icc a b) t -
          iteratedDerivWithin n' (fun s ↦
            N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistIm (Icc a b) N φ Tr Ti k s x)
            (Icc a b) t := by
      funext x
      rw [iteratedDerivWithin_congr (ePx x) ht]
      have e2 : (fun s ↦ derivWithin (fun s' ↦ twistRe (Icc a b) N φ Tr Ti k s' x) (Icc a b) s -
          N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistIm (Icc a b) N φ Tr Ti k s x) =
          (fun s ↦ derivWithin (fun s' ↦ twistRe (Icc a b) N φ Tr Ti k s' x) (Icc a b) s) -
          (fun s ↦ N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s *
            twistIm (Icc a b) N φ Tr Ti k s x) := rfl
      rw [e2, iteratedDerivWithin_sub ht hU
          (((timeRows_mul_fun_aux_tslice hab _ hdP x) t ht).of_le (by exact_mod_cast le_top))
        (((timeRows_mul_fun_aux_tslice hab _ huQ x) t ht).of_le (by exact_mod_cast le_top)),
          hdPshift n' t x]
    have eQ :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          twistIm (Icc a b) N φ Tr Ti (k + 1) s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin (n' + 1) (fun s ↦
          twistIm (Icc a b) N φ Tr Ti k s x) (Icc a b) t +
          iteratedDerivWithin n' (fun s ↦
            N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistRe (Icc a b) N φ Tr Ti k s x)
            (Icc a b) t := by
      funext x
      rw [iteratedDerivWithin_congr (eQx x) ht,
        iteratedDerivWithin_fun_add ht hU
          (((timeRows_mul_fun_aux_tslice hab _ hdQ x) t ht).of_le (by exact_mod_cast le_top))
          (((timeRows_mul_fun_aux_tslice hab _ huP x) t ht).of_le (by exact_mod_cast le_top)),
            hdQshift n' t x]
    have hsP1 := timeRows_mul_fun_aux_xsmooth hab _ hP (n' + 1) t ht
    have hsQ1 := timeRows_mul_fun_aux_xsmooth hab _ hQ (n' + 1) t ht
    have hsuQ := timeRows_mul_fun_aux_xsmooth hab _ huQ n' t ht
    have hsuP := timeRows_mul_fun_aux_xsmooth hab _ huP n' t ht
    have h2pow : (2 : ℝ) ^ n' * 2 ^ w.length ≤ 2 ^ (jm + m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : 0 ≤ (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^
        (n' + 1 + k) := by positivity
    have hkey : (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^ (n' + 1 + k) +
        2 ^ n' * 2 ^ w.length * (N * Φ₁ * Θ) * ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) *
          ν ^ w.length * Θ ^ n' ≤
        (2 ^ (jm + m)) ^ (k + 1) * (1 + N * Φ₁) ^ (k + 1) * U * ν ^ w.length * Θ ^
          (n' + (k + 1)) := by
      have hX : 0 ≤ (2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^
          (n' + 1 + k) := hbase
      have e1 : 2 ^ n' * 2 ^ w.length * (N * Φ₁ * Θ) *
          ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * Θ ^ k) * ν ^ w.length * Θ ^ n' =
          (2 ^ n' * 2 ^ w.length) * (N * Φ₁) *
            ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^ (n' + 1 + k)) := by ring
      have e2 : (2 ^ (jm + m)) ^ (k + 1) * (1 + N * Φ₁) ^ (k + 1) * U * ν ^ w.length * Θ ^
          (n' + (k + 1)) =
          2 ^ (jm + m) * (1 + N * Φ₁) *
            ((2 ^ (jm + m)) ^ k * (1 + N * Φ₁) ^ k * U * ν ^ w.length * Θ ^ (n' + 1 + k)) := by
        ring
      rw [e1, e2]
      have hNΦ : 0 ≤ N * Φ₁ := mul_nonneg hN hΦ₁
      have h1 : (1 : ℝ) ≤ 2 ^ (jm + m) := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg hNΦ hX, mul_le_mul_of_nonneg_right h2pow (mul_nonneg hNΦ hX),
          mul_nonneg (sub_nonneg.mpr h1) hX]
    constructor
    · rw [eP, phaseLeibniz_rows_aux_ipsub _ _ hsP1 hsuQ]
      refine (abs_sub _ _).trans (le_trans ?_ hkey)
      exact add_le_add hP1 hLQ
    · rw [eQ]
      have eadd : iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin (n' + 1) (fun s ↦ twistIm (Icc a b) N φ Tr Ti k s x) (Icc a b) t +
          iteratedDerivWithin n' (fun s ↦
            N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s * twistRe (Icc a b) N φ Tr Ti k s x)
            (Icc a b) t) y =
          iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin (n' + 1) (fun s ↦
              twistIm (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y +
          iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n' (fun s ↦ N * derivWithin (fun s' ↦ φ s' x) (Icc a b) s *
            twistRe (Icc a b) N φ Tr Ti k s x) (Icc a b) t) y := by
        rw [Analysis.iterPartial_add (n := w.length) (hsQ1.of_le (by exact_mod_cast le_top))
            (hsuP.of_le (by exact_mod_cast le_top)) w le_rfl]
      rw [eadd]
      refine (abs_add_le _ _).trans (le_trans ?_ hkey)
      exact add_le_add hQ1 hLP

/-- Time derivatives of an oscillating product. For jointly smooth `φ`, `Tr`, `Ti` and `N ≥ 0`, the
`n`-th time derivative of `cos(Nφ + ϑ) Tr - sin(Nφ + ϑ) Ti` is
`cos(Nφ + ϑ) twistRe - sin(Nφ + ϑ) twistIm`, where the twisted amplitudes are jointly smooth and
vanish wherever `Tr` and `Ti` vanish at all times.

With rows `Φ₁ ν ^ |w| Θ ^ n'` for the time derivatives of `φ` and `U ν ^ |w| Θ ^ n'` for `Tr` and
`Ti` on an open set, the twisted amplitudes of order `n` are at most
`C (1 + N Φ₁) ^ n U ν ^ |w| Θ ^ n` there. Each time derivative costs a factor `(1 + N Φ₁) Θ`. -/
theorem phaseLeibniz_rows : ∀ jm m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ),
    EnvSmooth (Icc a b) φ → EnvSmooth (Icc a b) Tr → EnvSmooth (Icc a b) Ti → 0 ≤ N →
    ∀ n ≤ jm,
      EnvSmooth (Icc a b) (twistRe (Icc a b) N φ Tr Ti n) ∧
      EnvSmooth (Icc a b) (twistIm (Icc a b) N φ Tr Ti n) ∧
      (∀ (ϑ : ℝ), ∀ t ∈ Icc a b, ∀ (y : R2),
        iteratedDerivWithin n (fun s ↦
          Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y)
            (Icc a b) t =
          Real.cos (N * φ t y + ϑ) * twistRe (Icc a b) N φ Tr Ti n t y -
            Real.sin (N * φ t y + ϑ) * twistIm (Icc a b) N φ Tr Ti n t y) ∧
      (∀ t ∈ Icc a b, ∀ (y : R2), (∀ s ∈ Icc a b, Tr s y = 0 ∧ Ti s y = 0) →
        twistRe (Icc a b) N φ Tr Ti n t y = 0 ∧ twistIm (Icc a b) N φ Tr Ti n t y = 0) ∧
      ∀ (V : Set R2) (Φ₁ ν Θ U : ℝ), IsOpen V → 0 ≤ Φ₁ → 1 ≤ ν → 1 ≤ Θ → 0 ≤ U →
        (∀ n', 1 ≤ n' → n' ≤ jm → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ φ s x) (Icc a b) t) y| ≤
            Φ₁ * ν ^ w.length * Θ ^ n') →
        (∀ n' ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Tr s x) (Icc a b) t) y| ≤
              U * ν ^ w.length * Θ ^ n' ∧
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Ti s x) (Icc a b) t) y| ≤
              U * ν ^ w.length * Θ ^ n') →
        ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ V,
          |iteratedPartialDeriv w (twistRe (Icc a b) N φ Tr Ti n t) y| ≤
              C * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n ∧
          |iteratedPartialDeriv w (twistIm (Icc a b) N φ Tr Ti n t) y| ≤
              C * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n := by
  intro jm m
  refine ⟨(2 ^ (jm + m)) ^ jm, by positivity, ?_⟩
  intro a b hab φ Tr Ti N hφ hTr hTi hN n hn
  obtain ⟨-, -, -, -, hosc⟩ := phaseLeibniz_rows_aux_smooth hab φ Tr Ti N hφ hTr hTi
  obtain ⟨-, -, hP, hQ⟩ := hosc n
  refine ⟨hP, hQ, fun ϑ t ht y ↦ phaseLeibniz_rows_aux_theta hab φ Tr Ti N hφ hTr hTi n ϑ t ht y,
    fun t ht y hz ↦ phaseLeibniz_rows_aux_vanish φ Tr Ti N n t ht y hz, ?_⟩
  intro V Φ₁ ν Θ U hV hΦ₁ hν hΘ hU0 hφr hTT t ht w hw y hy
  have h := phaseLeibniz_rows_aux_rows jm m hab φ Tr Ti N hφ hTr hTi hN V Φ₁ ν Θ U hV hΦ₁ hν hΘ hU0
      hφr hTT n hn 0 (by omega)
    t ht w hw y hy
  simp only [iteratedDerivWithin_zero, zero_add] at h
  have hC : ((2 : ℝ) ^ (jm + m)) ^ n ≤ (2 ^ (jm + m)) ^ jm :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn
  have hrest : 0 ≤ (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n := by positivity
  have hmono : (2 ^ (jm + m)) ^ n * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n ≤
      (2 ^ (jm + m)) ^ jm * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n := by nlinarith
  exact ⟨h.1.trans hmono, h.2.trans hmono⟩

/-- The phase of a layer has time rows. Above a frequency threshold depending on `β` and `Cg`, for a
recipe `R` with the gauge hypotheses, `S4Hyp`, `AmpBound` and background time data of order `j` with
constant `L ≥ 1`, and a bound `MX` on the phase polynomials `R.Xt`, the phase `R.X` has
`PhaseTimeRows` of order `j + 1` on the ball of radius `2γ* ℓ` with `Ξ₀ = c (1 + |MX|)`, `μ = K.P`
and `Θ = rowG c (j + 1) (L + K.P²)`. -/
theorem timeRows_phaseFactors (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ L →
      PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) (j + 1) (c * (1 + |MX|)) K.P
        (rowG c (j + 1) * (L + K.P ^ 2)) := by
  obtain ⟨c, hc1, Nthr, hXN⟩ := timeRows_X_node β Cg
  refine ⟨c, hc1, Nthr, ?_⟩
  intro p hpβ hNp κ B R K Nprev hG hS hA j L hBT MX hMX hL1
  obtain ⟨hCoef, -⟩ := hXN p hpβ hNp R K Nprev hG hS hA j L hBT MX hMX
  obtain ⟨hXs, hrows⟩ := hCoef
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hMX1 : 1 ≤ 1 + |MX| := by have := abs_nonneg MX; linarith
  have hMXle : MX ≤ 1 + |MX| := by have := le_abs_self MX; linarith
  have hrowG1 : 1 ≤ rowG c (j + 1) := one_le_pow₀ hc1
  refine ⟨hXs, by nlinarith, hP1, by nlinarith, ?_⟩
  intro n hn1 hnj t ht w y hy
  have hy' : y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell) := by rw [mul_assoc]; exact hy
  have hnn : 0 ≤ rowG c n * (L + K.P ^ 2) ^ n * K.P ^ (w.length - 1) * MX := by
    have hMX0 : 0 ≤ MX := le_trans (norm_nonneg _) (hMX t ht)
    have : 0 ≤ rowG c n := pow_nonneg (zero_le_one.trans hc1) _
    positivity
  have hb := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hnn
      (hrows n hnj w.length t ht) w le_rfl y hy'
  refine hb.trans ?_
  have hG : rowG c n * (L + K.P ^ 2) ^ n ≤ (rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold rowG
    rw [← pow_mul]
    refine pow_le_pow_right₀ hc1 ?_
    have h1 : n + 2 ≤ j + 1 + 2 := by omega
    calc (n + 2) ^ 2 ≤ (j + 1 + 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (j + 1 + 2) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (j + 1 + 2) ^ 2 * n := Nat.mul_le_mul_left _ hn1
  have hMX0 : 0 ≤ MX := le_trans (norm_nonneg _) (hMX t ht)
  have hpow0 : 0 ≤ K.P ^ (w.length - 1) := pow_nonneg hP0 _
  calc rowG c n * (L + K.P ^ 2) ^ n * K.P ^ (w.length - 1) * MX
      = (rowG c n * (L + K.P ^ 2) ^ n) * K.P ^ (w.length - 1) * MX := by ring
    _ ≤ (rowG c (j + 1) * (L + K.P ^ 2)) ^ n * K.P ^ (w.length - 1) * (1 + |MX|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hG hpow0) hMXle hMX0 (by positivity)
    _ = 1 * (1 + |MX|) * K.P ^ (w.length - 1) * (rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by ring
    _ ≤ c * (1 + |MX|) * K.P ^ (w.length - 1) * (rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by
        gcongr

/-- Restricting a curve smooth on `[a, b]` to a subinterval `[a', b']` keeps it smooth, leaves its
derivatives within the interval unchanged at points of `[a', b']`, and keeps every `FunTimeRows`
bound. -/
theorem funTimeRows_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b a' b' : ℝ}
    (hab' : a' < b')
    (ha : a ≤ a') (hb : b' ≤ b) (f : ℝ → E) (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ContDiffOn ℝ ∞ f (Icc a' b') ∧
    (∀ (n : ℕ), ∀ t ∈ Icc a' b', iteratedDerivWithin n f (Icc a' b') t =
      iteratedDerivWithin n f (Icc a b) t) ∧
    ∀ (jm : ℕ) (c : ℕ → ℝ), FunTimeRows (Icc a b) f jm c → FunTimeRows (Icc a' b') f jm c := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hab : a < b := lt_of_le_of_lt ha (lt_of_lt_of_le hab' hb)
  have h1 : ContDiffOn ℝ ∞ f (Icc a' b') := hf.mono hsub
  have h2 : ∀ (n : ℕ), ∀ t ∈ Icc a' b', iteratedDerivWithin n f (Icc a' b') t =
      iteratedDerivWithin n f (Icc a b) t := by
    intro n t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab') (uniqueDiffOn_Icc hab)
        (hf.of_le (by exact_mod_cast le_top)) ht]
  refine ⟨h1, h2, fun jm c hF ↦ ⟨h1, fun j' hj' t ht ↦ ?_⟩⟩
  rw [h2 j' t ht]
  exact hF.2 j' hj' t (hsub ht)

/-- Phase time rows and envelope time rows on `[a, b]` restrict to every subinterval `[a', b']`. -/
theorem phaseTimeRows_restrict {a b a' b' : ℝ} (hab' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) :
    (∀ (X : ℝ → R2 → ℝ) (r : ℝ) (jm : ℕ) (Ξ₀ μ Θ : ℝ),
      PhaseTimeRows (Icc a b) X r jm Ξ₀ μ Θ → PhaseTimeRows (Icc a' b') X r jm Ξ₀ μ Θ) ∧
    ∀ (g : ℝ → R2 → ℝ) (ℓ' : ℝ) (G : ℕ → ℝ → ℝ) (lam Nl : ℝ) (jm imax : ℕ),
      EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax →
      EnvTimeRows (Icc a' b') g ℓ' G lam Nl jm imax := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hab : a < b := lt_of_le_of_lt ha (lt_of_lt_of_le hab' hb)
  have hsm : ∀ {f : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) f → EnvSmooth (Icc a' b') f := fun hf ↦
    ContDiffOn.mono hf (Set.prod_mono hsub le_rfl)
  have hfun : ∀ {f : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) f → ∀ (n : ℕ), ∀ t ∈ Icc a' b',
      (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a' b') t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t := by
    intro f hf n t ht
    funext x
    exact (funTimeRows_restrict hab' ha hb (fun s ↦ f s x)
        (timeRows_mul_fun_aux_tslice hab f hf x)).2.1 n t ht
  refine ⟨fun X r jm Ξ₀ μ Θ hP ↦ ?_, fun g ℓ' G lam Nl jm imax hE ↦ ?_⟩
  · obtain ⟨hs, h1, h2, h3, hrow⟩ := hP
    refine ⟨hsm hs, h1, h2, h3, fun n hn hnj t ht w y hy ↦ ?_⟩
    rw [hfun hs n t ht]
    exact hrow n hn hnj t (hsub ht) w y hy
  · obtain ⟨hs, hrow⟩ := hE
    refine ⟨hsm hs, fun n hn t ht ↦ ?_⟩
    rw [hfun hs n t ht]
    exact hrow n hn t (hsub ht)

/-- A complex family that is smooth on `[a, b]` times the ball of radius `2ℓ'` and vanishes outside
the ball of radius `ℓ'` is smooth on `[a, b]` times the plane. -/
theorem timeRows_parA_smooth_aux_glue {a b ℓ' : ℝ} (hℓ : 0 < ℓ') (F : ℝ × R2 → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')))
    (hz : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → F (s, x) = 0) :
    ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ) := by
  rintro ⟨s, x⟩ ⟨hs, -⟩
  by_cases hin : x ∈ Metric.ball (0 : R2) (2 * ℓ')
  · have hnhds : Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ') ∈
        𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2) := by
      have h1 : (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) (2 * ℓ') ∈ 𝓝 ((s, x) : ℝ × R2) :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hin⟩
      have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2) :=
        self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw1 hw2
      exact ⟨hw2.1, hw1.2⟩
    exact (hF (s, x) ⟨hs, hin⟩).mono_of_mem_nhdsWithin hnhds
  · have hfar : ℓ' < ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hin; linarith
    have hopen : IsOpen {p : ℝ × R2 | ℓ' < ‖p.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : F =ᶠ[𝓝[Icc a b ×ˢ univ] ((s, x) : ℝ × R2)] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hfar), self_mem_nhdsWithin] with p hp hpS
      have hpb : p.2 ∉ Metric.ball (0 : R2) ℓ' := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]; exact le_of_lt hp
      have := hz p.1 hpS.1 p.2 hpb
      simpa using this
    have h0 : F (s, x) = 0 :=
      hz s hs x (by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hfar.le)
    exact (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev h0

/-- A space partial derivative of a jointly smooth complex family is jointly smooth. -/
theorem timeRows_parA_smooth_aux_pdC {a b : ℝ} (A : ℝ → R2 → ℂ)
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ A z.1 z.2) (Icc a b ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdC i (A z.1) z.2) (Icc a b ×ˢ univ) :=
  (Kit.fderiv_slice_contDiffOn A a b hA).2.clm_apply contDiffOn_const

/-- For a jointly smooth phase family and a jointly smooth complex family `A`, the operator `parT`
applied to `A` and the weight `N² |∇(l X)|²` are jointly smooth. -/
theorem timeRows_parA_smooth_aux_ops {a b : ℝ} (X : ℝ → R2 → ℝ) (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (l : ℕ)
    (A : ℝ → R2 → ℂ) (hA : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ A z.1 z.2) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ parT N (phiL l (X z.1)) (A z.1) z.2) (Icc a b ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (((N ^ 2 * gradSq (phiL l (X z.1)) z.2 : ℝ)) : ℂ))
      (Icc a b ×ˢ univ) := by
  have hφ : EnvSmooth (Icc a b) (fun s y ↦ phiL l (X s) y) := by
    unfold EnvSmooth phiL; exact contDiffOn_const.mul hXs
  have hp : ∀ i : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ pd i (phiL l (X s)) y) := fun i ↦
    timeRows_recip_aux_pd (fun s y ↦ phiL l (X s) y) hφ i
  have hpp : ∀ i j : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ pd i (pd j (phiL l (X s))) y) :=
    fun i j ↦
    timeRows_recip_aux_pd (fun s y ↦ pd j (phiL l (X s)) y) (hp j) i
  have hofR : ∀ {H : ℝ → R2 → ℝ}, EnvSmooth (Icc a b) H →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((H z.1 z.2 : ℝ) : ℂ)) (Icc a b ×ˢ univ) := fun hH ↦
    Complex.ofRealCLM.contDiff.comp_contDiffOn hH
  have hA0 := timeRows_parA_smooth_aux_pdC A hA 0
  have hA1 := timeRows_parA_smooth_aux_pdC A hA 1
  have hA00 := timeRows_parA_smooth_aux_pdC (fun s x ↦ pdC 0 (A s) x) hA0 0
  have hA11 := timeRows_parA_smooth_aux_pdC (fun s x ↦ pdC 1 (A s) x) hA1 1
  have hlap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((lap (phiL l (X z.1)) z.2 : ℝ) : ℂ))
      (Icc a b ×ˢ univ) := by
    have h := hofR (H := fun s y ↦ pd 0 (pd 0 (phiL l (X s))) y + pd 1 (pd 1 (phiL l (X s))) y)
        ((hpp 0 0).add (hpp 1 1))
    unfold lap; exact h
  have hgs : EnvSmooth (Icc a b) (fun s y ↦ N ^ 2 * gradSq (phiL l (X s)) y) := by
    unfold EnvSmooth gradSq; exact contDiffOn_const.mul (((hp 0).pow 2).add ((hp 1).pow 2))
  refine ⟨?_, hofR hgs⟩
  unfold parT lapC
  exact ((hA00.add hA11).add
      (contDiffOn_const.mul (((hofR (hp 0)).mul hA0).add ((hofR (hp 1)).mul hA1)))).add
    ((contDiffOn_const.mul hA).mul hlap)

/-- Every amplitude `parA k` of the local inversion of the Laplacian is jointly smooth in time and
space, for a jointly smooth phase family with `PhaseHyp` and a jointly smooth envelope family
supported in the ball of radius `ℓ'`. The proof is by induction on `k`. -/
private theorem timeRows_parA_smooth_aux_ind {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : ℝ → R2 → ℝ) (hg : EnvSmooth (Icc a b) g)
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ parA N (phiL l (X z.1)) (g z.1) k z.2)
      (Icc a b ×ˢ univ) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) := fun s hs ↦ timeRows_recip_aux_slice hab g hg s hs
  have hsub : Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ') ⊆ Icc a b ×ˢ (univ : Set R2) :=
    prod_mono le_rfl (subset_univ _)
  have hDne : ∀ z ∈ Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ'),
      (((N ^ 2 * gradSq (phiL l (X z.1)) z.2 : ℝ)) : ℂ) ≠ 0 := fun z hz ↦
    (contDiff_amplitude_denominator (X z.1) M γ CX ℓ' (hX z.1 hz.1) N hN l hl).2.2 z.2 hz.2
  have hzero : ∀ k, ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      parA N (phiL l (X s)) (g s) k x = 0 := by
    intro k s hs x hx
    have hks :=
      (contDiff_parA_tsupport_subset (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s)
          (hgsl s hs) (hsupp s hs) k).2
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs (hks h))
  intro k
  induction k with
  | zero =>
    have hgc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((g z.1 z.2 : ℝ) : ℂ)) (Icc a b ×ˢ univ) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hg
    have hops := timeRows_parA_smooth_aux_ops X hXs N l (fun s x ↦ ((g s x : ℝ) : ℂ)) hgc
    have hD := hops.2
    have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        -(((g z.1 z.2 : ℝ) : ℂ) * ((((N ^ 2 * gradSq (phiL l (X z.1)) z.2 : ℝ)) : ℂ))⁻¹))
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) :=
          ((hgc.mono hsub).mul ((hD.mono hsub).inv hDne)).neg
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ parA N (phiL l (X z.1)) (g z.1) 0 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) := by
      refine hsm.congr fun z _ ↦ ?_
      change -((g z.1 z.2 : ℂ) / ((N ^ 2 * gradSq (phiL l (X z.1)) z.2 : ℝ) : ℂ)) = _
      rw [div_eq_mul_inv]
    exact timeRows_parA_smooth_aux_glue hℓ (fun z : ℝ × R2 ↦
        parA N (phiL l (X z.1)) (g z.1) 0 z.2) hF
      (fun s hs x hx ↦ hzero 0 s hs x hx)
  | succ k ih =>
    have hops := timeRows_parA_smooth_aux_ops X hXs N l (fun s ↦ parA N (phiL l (X s)) (g s) k) ih
    have hT := hops.1
    have hD := hops.2
    have hsm := (hT.mono hsub).mul ((hD.mono hsub).inv hDne)
    have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ parA N (phiL l (X z.1)) (g z.1) (k + 1) z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (2 * ℓ')) := by
      refine hsm.congr fun z _ ↦ ?_
      change parT N (phiL l (X z.1)) (parA N (phiL l (X z.1)) (g z.1) k) z.2 /
          ((N ^ 2 * gradSq (phiL l (X z.1)) z.2 : ℝ) : ℂ) = _
      rw [div_eq_mul_inv]
      rfl
    exact timeRows_parA_smooth_aux_glue hℓ (fun z : ℝ × R2 ↦
        parA N (phiL l (X z.1)) (g z.1) (k + 1) z.2) hF
      (fun s hs x hx ↦ hzero (k + 1) s hs x hx)

/-- The real and imaginary parts of each amplitude `parA k` are jointly smooth in time and space,
and at each time they are supported in the support of the envelope. -/
theorem timeRows_parA_smooth {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : ℝ → R2 → ℝ) (hg : EnvSmooth (Icc a b) g)
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') (k : ℕ) :
    EnvSmooth (Icc a b) (fun t x ↦ (parA N (phiL l (X t)) (g t) k x).re) ∧
    EnvSmooth (Icc a b) (fun t x ↦ (parA N (phiL l (X t)) (g t) k x).im) ∧
    ∀ t ∈ Icc a b, tsupport (fun x ↦ (parA N (phiL l (X t)) (g t) k x).re) ⊆ tsupport (g t) ∧
      tsupport (fun x ↦ (parA N (phiL l (X t)) (g t) k x).im) ⊆ tsupport (g t) := by
  have hA := timeRows_parA_smooth_aux_ind hab X M γ CX ℓ' hX hXs N hN l hl g hg hsupp k
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) := fun s hs ↦ timeRows_recip_aux_slice hab g hg s hs
  refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hA,
      Complex.imCLM.contDiff.comp_contDiffOn hA, fun t ht ↦ ?_⟩
  obtain ⟨-, -, h3, h4⟩ := contDiff_parA_re_im (X t) M γ CX ℓ' (hX t ht) N hN l hl (g t)
      (hgsl t ht) (hsupp t ht) k
  exact ⟨h3, h4⟩

/-- Every iterated space partial derivative of a jointly smooth family is jointly smooth. -/
theorem timeRows_parA_aux_pdw {a b : ℝ} (f : ℝ → R2 → ℝ) (hf : EnvSmooth (Icc a b) f) :
    ∀ v : List (Fin 2), EnvSmooth (Icc a b) (fun s x ↦ iteratedPartialDeriv v (f s) x)
  | [] => hf
  | i :: v => by
      have h := timeRows_recip_aux_pd (fun s x ↦ iteratedPartialDeriv v (f s) x)
          (timeRows_parA_aux_pdw f hf v) i
      exact h

/-- The `n`-th time derivative commutes with every iterated space partial derivative of a jointly
smooth family. -/
theorem timeRows_parA_aux_commw {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ∀ (v : List (Fin 2)) (f : ℝ → R2 → ℝ), EnvSmooth (Icc a b) f →
      (fun y ↦ iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv v (f s) y) (Icc a b) t) =
        iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t)
  | [], _, _ => rfl
  | i :: v, f, hf => by
      have hfv := timeRows_parA_aux_pdw f hf v
      have ih := timeRows_parA_aux_commw hab n t ht v f hf
      change (fun y ↦ iteratedDerivWithin n (fun s ↦
          pd i (fun x ↦ iteratedPartialDeriv v (f s) x) y) (Icc a b) t) =
        ∂[i] (iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t))
      rw [← ih]
      funext y
      exact (timeRows_recip_aux_comm hab i n (fun s x ↦
          iteratedPartialDeriv v (f s) x) hfv t ht y).symm

/-- Space derivatives `∂_w` of the `n`-th time derivative of `∂_v f` are the space derivatives
`∂_(w ++ v)` of the `n`-th time derivative of `f`. -/
theorem timeRows_parA_aux_appw {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b)
    (w v : List (Fin 2)) (f : ℝ → R2 → ℝ) (hf : EnvSmooth (Icc a b) f) (y : R2) :
    iteratedPartialDeriv w (fun x ↦
      iteratedDerivWithin n (fun s ↦ iteratedPartialDeriv v (f s) x) (Icc a b) t) y =
      iteratedPartialDeriv (w ++ v) (fun x ↦
        iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y := by
  rw [timeRows_parA_aux_commw hab n t ht v f hf, Analysis.iterPartial_append]

/-- Leibniz rule on an open set with general time rows: if the space derivatives up to order `k` of
the time derivatives of order `n' ≤ n` of `u` and `v` are at most `U n' λ ^ |w|` and `W n' λ ^ |w|`,
those of the `n`-th time derivative of `u v` are at most
`2 ^ |w| (∑_i n.choose i · U i W (n - i)) λ ^ |w|`. -/
theorem timeRows_quad_pres_aux_leib2 {a b : ℝ} (hab : a < b) {S : Set R2} (hS : IsOpen S)
    (u v : ℝ → R2 → ℝ)
    (hu : EnvSmooth (Icc a b) u) (hv : EnvSmooth (Icc a b) v) (n k : ℕ) (U W : ℕ → ℝ) (lam : ℝ)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ u s x) (Icc a b) t) y| ≤
          U n' * lam ^ w.length)
    (hvb : ∀ n' ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ v s x) (Icc a b) t) y| ≤
          W n' * lam ^ w.length) :
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) y| ≤
        2 ^ w.length * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * W (n - i)) *
          lam ^ w.length := by
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro w hw y hy
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab u hu x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ v s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab v hv x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hUq hfx hgx
    have hfg : (fun s ↦ u s x * v s x) = (fun s ↦ u s x) * (fun s ↦ v s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsmF : ∀ i ∈ Finset.range (n + 1), ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
        (fun s ↦ v s x) (Icc a b) t) :=
    fun i _ ↦ (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).mul
      (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht)
  rw [hLeib, timeRows_recip_aux_sum (Finset.range (n + 1)) (fun i ↦ (n.choose i : ℝ)) _ hsmF w y]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) y| ≤
      (n.choose i : ℝ) * (2 ^ w.length * U i * W (n - i) * lam ^ w.length) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.choose i : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hF := (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).contDiffOn (s := S)
    have hG := (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht).contDiffOn (s := S)
    exact Evolution.abs_iterPartial_mul_le_graded hS w _ _ (U i) (W (n - i)) hF hG
      (fun v' hv' z hz ↦ hub i hi' v' (hv'.trans hw) z hz)
      (fun v' hv' z hz ↦ hvb (n - i) (Nat.sub_le n i) v' (hv'.trans hw) z hz) y hy
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (2 ^ w.length * U i * W (n - i) * lam ^ w.length) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ w.length * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * W (n - i)) *
        lam ^ w.length := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A Leibniz sum of rows `U i ≤ A phaseConv G R i t` against geometric rows `W i ≤ Wc R ^ i` is at
most `(n + 1) 2 ^ n A Wc phaseConv G R n t`. Multiplying by a factor with geometric rows keeps the
shape `phaseConv`. -/
theorem timeRows_parA_aux_convGeo (n : ℕ) (U W : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (A Wc R : ℝ) (t : ℝ)
    (hG : ∀ i ≤ n, 0 ≤ G i t) (hA : 0 ≤ A) (hWc : 0 ≤ Wc) (hR : 0 ≤ R)
    (hU : ∀ i ≤ n, U i ≤ A * phaseConv G R i t) (hW : ∀ i ≤ n, W i ≤ Wc * R ^ i)
    (hU0 : ∀ i ≤ n, 0 ≤ U i) (hW0 : ∀ i ≤ n, 0 ≤ W i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * W (n - i) ≤
      ((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t := by
  have hpc : ∀ i ≤ n, phaseConv G R i t * R ^ (n - i) ≤ phaseConv G R n t := by
    intro i hi
    unfold phaseConv
    rw [Finset.sum_mul]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range (i + 1), G j t * R ^ (i - j) * R ^ (n - i)
        = ∑ j ∈ Finset.range (i + 1), G j t * R ^ (n - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [mul_assoc, ← pow_add, show i - j + (n - i) = n - j by omega]
      _ ≤ ∑ j ∈ Finset.range (n + 1), G j t * R ^ (n - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ ↦
            mul_nonneg (hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (pow_nonneg hR _))
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * W (n - i) ≤
      2 ^ n * A * Wc * phaseConv G R n t := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (n.choose i : ℝ) ≤ 2 ^ n := by
      have := Nat.choose_le_two_pow n i
      exact_mod_cast this.trans le_rfl
    have h1 := hU i hi'
    have h2 := hW (n - i) (Nat.sub_le n i)
    have hpc' := hpc i hi'
    have hP0 : 0 ≤ phaseConv G R i t := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hG j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi')) (pow_nonneg hR _)
    calc (n.choose i : ℝ) * U i * W (n - i) ≤
          2 ^ n * (A * phaseConv G R i t) * (Wc * R ^ (n - i)) := by
          apply mul_le_mul (mul_le_mul hc h1 (hU0 i hi') (by positivity)) h2
              (hW0 _ (Nat.sub_le n i)) (by positivity)
      _ = 2 ^ n * A * Wc * (phaseConv G R i t * R ^ (n - i)) := by ring
      _ ≤ 2 ^ n * A * Wc * phaseConv G R n t := mul_le_mul_of_nonneg_left hpc' (by positivity)
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * W (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), 2 ^ n * A * Wc * phaseConv G R n t := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G R n t := by cas

/-- At each time of `[a, b]` the phase `X t` of a family with `PhaseHyp` is smooth, its derivatives
of order at least one are at most `2γ + CX` on the ball of radius `2ℓ'` and `|∇X t|² ≥ 1/9`
there. -/
theorem timeRows_parA_aux_phase0 {a b : ℝ} (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (X t) ∧
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (X t) y| ≤ 2 * γ + CX) ∧
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq (X t) y) := by
  obtain ⟨h1, h2⟩ := abs_iteratedPartialDeriv_phase_le (X t) M γ CX ℓ' (hX t ht)
  exact ⟨h1, h2, one_ninth_le_gradSq (X t) M γ CX ℓ' (hX t ht)⟩

/-- What the time-row lemmas use about a phase family `X` on `[a, b]`: the constants are positive
and at each time `X t` is smooth, has derivatives bounded by `2 * γ + CX` and `gradSq (X t) ≥ 1 / 9`
on the ball of radius `2 * ℓ'`. -/
structure PhaseRows0 (X : ℝ → R2 → ℝ) (a b γ CX ℓ' : ℝ) : Prop where
  /-- The size `γ` of the phase is at least one. -/
  one_le_γ : 1 ≤ γ
  /-- The phase constant `CX` is positive. -/
  CX_pos : 0 < CX
  /-- The radius `ℓ'` is positive. -/
  ℓ'_pos : 0 < ℓ'
  /-- At each time `X t` is smooth, its derivatives of order at least one are at most `2γ + CX` on
  the ball of radius `2ℓ'`, and `|∇X t|² ≥ 1/9` there. -/
  phase0 : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (X t) ∧
    (∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (X t) y| ≤ 2 * γ + CX) ∧
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq (X t) y)

/-- A phase family with `PhaseHyp` at every time of `[a, b]` satisfies `PhaseRows0`. -/
theorem PhaseRows0.of_phaseHyp {a b : ℝ} (hab : a ≤ b) {X : ℝ → R2 → ℝ} {M : ℕ} {γ CX ℓ' : ℝ}
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') : PhaseRows0 X a b γ CX ℓ' :=
  ⟨(hX a ⟨le_rfl, hab⟩).one_le_γ, (hX a ⟨le_rfl, hab⟩).CX_pos, (hX a ⟨le_rfl, hab⟩).ℓ'_pos,
    timeRows_parA_aux_phase0 X M γ CX ℓ' hX⟩

/-- Time rows of `∂ⱼ X` with the frozen rate `Θ ^ n`. -/
theorem PhaseRows0.frozen_rowsP {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ) (jm : ℕ)
    (hX : PhaseRows0 X a b γ CX ℓ')
    (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ) (j : Fin 2) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (w : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ pd j (X s) x) (Icc a b) t) y| ≤
        (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ n := by
  obtain ⟨hXs, hΞ₀, hμ, hΘ, hrows⟩ := hXr
  intro n hn t ht w y hy
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hcomm := timeRows_Xt_aux_comm hab [j] X hXs n t ht
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ pd j (X s) x) (Icc a b) t) =
      iteratedPartialDeriv [j] (fun x ↦ iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) := by
    funext x; exact hcomm x
  rw [hfun, ← Analysis.iterPartial_append]
  have hμw : 1 ≤ μ ^ w.length := one_le_pow₀ hμ
  have hΘn : 1 ≤ Θ ^ n := one_le_pow₀ hΘ
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have h0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ X s x) (Icc a b) t) = X t := by rfl
    rw [h0]
    have hb := (hX.phase0 t ht).2.1 (w ++ [j]) (by simp) y hy
    calc |iteratedPartialDeriv (w ++ [j]) (X t) y| ≤ 2 * γ + CX := hb
      _ = (2 * γ + CX) * 1 * 1 := by ring
      _ ≤ (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ 0 := by nlinarith
  · have hb := hrows n hnpos hn t ht (w ++ [j]) y hy
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hb
    calc _ ≤ Ξ₀ * μ ^ w.length * Θ ^ n := hb
      _ ≤ (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ n := by gcongr; linarith

end Layer
end BoussinesqBlowup
