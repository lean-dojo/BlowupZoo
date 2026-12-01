/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.PieceRows

/-!
# Time rows of the real packets

Bounds the time derivatives of the realised temperature and vorticity of a presentation on the
phase of a layer (`timeRows_realPacket`). The oscillating factors `sin(ν X + ϑ)` and `cos(ν X + ϑ)`
are jointly smooth, and the Leibniz rule gives their mixed time and space derivatives
(`timeRows_realPacket_aux_trig`) with constants `K n = (2^n D n)^n` that close the induction. The
rows of one presentation follow slot by slot (`timeRows_realPacket_aux_slot`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- If the phase `X` is jointly smooth in time and space on `[a, b] × R2`, so are `sin(ν X + ϑ)` and
`cos(ν X + ϑ)`. -/
theorem timeRows_realPacket_aux_smooth {a b : ℝ} (X : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc a b) X) (ν ϑ : ℝ) :
    EnvSmooth (Icc a b) (fun s x ↦ Real.sin (ν * X s x + ϑ)) ∧
    EnvSmooth (Icc a b) (fun s x ↦ Real.cos (ν * X s x + ϑ)) := by
  have hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ν * X z.1 z.2 + ϑ) (Icc a b ×ˢ univ) :=
    (contDiffOn_const.mul hX).add contDiffOn_const
  exact ⟨Real.contDiff_sin.comp_contDiffOn hΦ, Real.contDiff_cos.comp_contDiffOn hΦ⟩

/-- One time derivative of `sin(ν X + ϑ)` and `cos(ν X + ϑ)` at a point, expanded by the Leibniz
rule: the derivative of order `m + 1` of the sine is the binomial sum of the derivatives of order
`i` of the cosine times `ν` times the derivatives of order `m - i + 1` of `X`, and the cosine
likewise with the sine and `-ν`. This is the recursion step of `timeRows_realPacket_aux_trig`. -/
private theorem timeRows_realPacket_aux_tstep {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc a b) X)
    (ν ϑ : ℝ) (x : R2) (m : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin (m + 1) (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc a b) t =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc a b) t *
          (ν * iteratedDerivWithin (m - i + 1) (fun s ↦ X s x) (Icc a b) t)) ∧
    iteratedDerivWithin (m + 1) (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc a b) t =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc a b) t *
          (-ν * iteratedDerivWithin (m - i + 1) (fun s ↦ X s x) (Icc a b) t)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hXs : ContDiffOn ℝ ∞ (fun s ↦ X s x) (Icc a b) := timeRows_mul_fun_aux_tslice hab X hX x
  obtain ⟨hSs, hCs⟩ := timeRows_realPacket_aux_smooth X hX ν ϑ
  have hSx : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc a b) :=
    timeRows_mul_fun_aux_tslice hab _ hSs x
  have hCx : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc a b) :=
    timeRows_mul_fun_aux_tslice hab _ hCs x
  have hDX : ∀ n : ℕ, ContDiffOn ℝ n (derivWithin (fun s ↦ X s x) (Icc a b)) (Icc a b) := fun n ↦
    hXs.derivWithin hU (by exact_mod_cast le_top)
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ ν * X s x + ϑ)
      (ν * derivWithin (fun s ↦ X s x) (Icc a b) s) (Icc a b) s := fun s hs ↦
    (((hXs s hs).differentiableWithinAt (by simp)).hasDerivWithinAt.const_mul ν).add_const ϑ
  have hdS : EqOn (derivWithin (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc a b))
      (fun s ↦ Real.cos (ν * X s x + ϑ) * (ν * derivWithin (fun s ↦ X s x) (Icc a b) s))
        (Icc a b) :=
    fun s hs ↦ (hd s hs).sin.derivWithin (hU s hs)
  have hdC : EqOn (derivWithin (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc a b))
      (fun s ↦ Real.sin (ν * X s x + ϑ) * (-ν * derivWithin (fun s ↦ X s x) (Icc a b) s))
        (Icc a b) := by
    intro s hs
    rw [(hd s hs).cos.derivWithin (hU s hs)]
    ring
  have hf : ∀ c : ℝ, ContDiffWithinAt ℝ (m : ℕ) (fun s ↦
      c * derivWithin (fun s ↦ X s x) (Icc a b) s) (Icc a b) t :=
    fun c ↦ (contDiffWithinAt_const.mul (hDX m t ht))
  have hterm : ∀ (c : ℝ) (i : ℕ),
      iteratedDerivWithin (m - i) (fun s ↦ c * derivWithin (fun s ↦ X s x) (Icc a b) s)
      (Icc a b) t = c * iteratedDerivWithin (m - i + 1) (fun s ↦ X s x) (Icc a b) t := by
    intro c i
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_succ']
  constructor
  · rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdS ht,
      show (fun s ↦ Real.cos (ν * X s x + ϑ) * (ν * derivWithin (fun s ↦ X s x) (Icc a b) s)) =
        (fun s ↦ Real.cos (ν * X s x + ϑ)) * (fun s ↦
          ν * derivWithin (fun s ↦ X s x) (Icc a b) s) from rfl,
      iteratedDerivWithin_mul ht hU ((hCx t ht).of_le (hle m)) (hf ν)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm]; ring
  · rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdC ht,
      show (fun s ↦ Real.sin (ν * X s x + ϑ) * (-ν * derivWithin (fun s ↦ X s x) (Icc a b) s)) =
        (fun s ↦ Real.sin (ν * X s x + ϑ)) * (fun s ↦
          -ν * derivWithin (fun s ↦ X s x) (Icc a b) s) from rfl,
      iteratedDerivWithin_mul ht hU ((hSx t ht).of_le (hle m)) (hf (-ν))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm]; ring

/-- Arithmetic of the constants `K n = (2^n D n)^n` built from a sequence `D ≥ 1` that increases:
every `K n` is at least one, `2^n D i K n ≤ K (n + 1)` for `i ≤ n + 1`, and `K` increases. These are
the facts the induction of `timeRows_realPacket_aux_trig` needs. -/
theorem timeRows_realPacket_aux_K (D : ℕ → ℝ) (hD1 : ∀ n, 1 ≤ D n)
    (hDm : ∀ n n', n ≤ n' → D n ≤ D n') :
    (∀ n : ℕ, (1 : ℝ) ≤ (2 ^ n * D n) ^ n) ∧
    (∀ n i : ℕ, i ≤ n + 1 → (2 : ℝ) ^ n * D i * (2 ^ n * D n) ^ n ≤
      (2 ^ (n + 1) * D (n + 1)) ^ (n + 1)) ∧
    (∀ n n' : ℕ, n ≤ n' → ((2 : ℝ) ^ n * D n) ^ n ≤ (2 ^ n' * D n') ^ n') := by
  have hD0 : ∀ n, 0 ≤ D n := fun n ↦ zero_le_one.trans (hD1 n)
  have hK1 : ∀ n : ℕ, (1 : ℝ) ≤ (2 ^ n * D n) ^ n := fun n ↦
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hD1 n))
  have hK0 : ∀ n : ℕ, (0 : ℝ) ≤ (2 ^ n * D n) ^ n := fun n ↦ zero_le_one.trans (hK1 n)
  have hKstep : ∀ n i : ℕ, i ≤ n + 1 → (2 : ℝ) ^ n * D i * (2 ^ n * D n) ^ n ≤
      (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) := by
    intro n i hi
    have hDn := hD0 n
    have hDn1 := hD0 (n + 1)
    have h1 : (2 : ℝ) ^ n * D i ≤ 2 ^ (n + 1) * D (n + 1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) (hDm i (n + 1) hi) (hD0 i)
        (by positivity)
    have h2 : ((2 : ℝ) ^ n * D n) ^ n ≤ (2 ^ (n + 1) * D (n + 1)) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
        (hDm n (n + 1) (Nat.le_succ n)) (hD0 n) (by positivity)) n
    rw [pow_succ, mul_comm (((2 : ℝ) ^ (n + 1) * D (n + 1)) ^ n)]
    exact mul_le_mul h1 h2 (hK0 n) (by positivity)
  have hKsucc : ∀ n : ℕ, ((2 : ℝ) ^ n * D n) ^ n ≤ (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) := by
    intro n
    have h1 : ((2 : ℝ) ^ n * D n) ^ n ≤ 2 ^ n * D n * (2 ^ n * D n) ^ n :=
      le_mul_of_one_le_left (hK0 n)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hD1 n))
    exact h1.trans (hKstep n n (Nat.le_succ n))
  have hmono : Monotone (fun n : ℕ ↦ ((2 : ℝ) ^ n * D n) ^ n) := monotone_nat_of_le_succ hKsucc
  exact ⟨hK1, hKstep, fun n n' h ↦ hmono h⟩

/-- Mixed derivatives of an oscillating factor. Suppose that on a set `S`, at time `t`, the space
derivatives of `ν ∂_t^m X` (for `1 ≤ m ≤ jm`) are at most `D m τ^m σ^|v|` and the space derivatives
of order at least one of `ν X` are at most `D 0 σ^|v|`. Then `m` time and `v` space derivatives of
`sin(ν X + ϑ)` and of `cos(ν X + ϑ)`, with `m + |v| ≤ n`, are at most `(2^n D n)^n τ^m σ^|v|` on
`S`. So each time derivative costs `τ` and each space derivative `σ`, up to a constant that depends
only on the order. -/
theorem timeRows_realPacket_aux_trig {t₁ t₂ : ℝ} (hab : t₁ < t₂) (S : Set R2) (X : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc t₁ t₂) X) (ν ϑ : ℝ) {t : ℝ} (ht : t ∈ Icc t₁ t₂) {σ τ : ℝ}
    (hσ : 1 ≤ σ) (hτ : 0 ≤ τ)
    (D : ℕ → ℝ) (hD1 : ∀ n, 1 ≤ D n) (hDm : ∀ n n', n ≤ n' → D n ≤ D n') (jm : ℕ)
    (hT : ∀ m, 1 ≤ m → m ≤ jm → ∀ (v : List (Fin 2)), ∀ y ∈ S,
      |ν * iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ X s x) (Icc t₁ t₂) t) y| ≤
        D m * τ ^ m * σ ^ v.length)
    (hSx : ∀ (v : List (Fin 2)), 1 ≤ v.length → ∀ y ∈ S,
      |ν * iteratedPartialDeriv v (fun x ↦ X t x) y| ≤ D 0 * σ ^ v.length) :
    ∀ n : ℕ, ∀ m ≤ jm, ∀ (v : List (Fin 2)), m + v.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t) y| ≤
          (2 ^ n * D n) ^ n * τ ^ m * σ ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t) y| ≤
          (2 ^ n * D n) ^ n * τ ^ m * σ ^ v.length := by
  obtain ⟨hSs, hCs⟩ := timeRows_realPacket_aux_smooth X hX ν ϑ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hXx : ∀ m, ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin m (fun s ↦ X s x) (Icc t₁ t₂) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab X hX m t ht
  have hSx' : ∀ m, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin m (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab _ hSs m t ht
  have hCx' : ∀ m, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin m (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab _ hCs m t ht
  have hXt : ContDiff ℝ ∞ (fun x ↦ X t x) := by simpa only [iteratedDerivWithin_zero] using hXx 0
  have hXd : Differentiable ℝ (fun x ↦ X t x) := hXt.differentiable (by simp)
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ
  have hD0 : ∀ n, 0 ≤ D n := fun n ↦ zero_le_one.trans (hD1 n)
  obtain ⟨hK1, hKstep, hKle⟩ := timeRows_realPacket_aux_K D hD1 hDm
  have hK0 : ∀ n : ℕ, (0 : ℝ) ≤ (2 ^ n * D n) ^ n := fun n ↦ zero_le_one.trans (hK1 n)
  have hKmono : ∀ n : ℕ, ((2 : ℝ) ^ n * D n) ^ n ≤ (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) :=
    fun n ↦ hKle n (n + 1) (Nat.le_succ n)
  have hΦ : ∀ y, HasFDerivAt (fun x ↦ ν * X t x + ϑ) (ν • fderiv ℝ (fun x ↦ X t x) y) y := fun y ↦
    ((hXd y).hasFDerivAt.const_mul ν).add_const ϑ
  have hdS : ∀ i : Fin 2, ∂[i] (fun x ↦ Real.sin (ν * X t x + ϑ)) =
      fun y ↦ (ν * ∂[i] (fun x ↦ X t x) y) * Real.cos (ν * X t y + ϑ) := by
    intro i; funext y
    simp only [PDE.partialDeriv]
    rw [(hΦ y).sin.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hdC : ∀ i : Fin 2, ∂[i] (fun x ↦ Real.cos (ν * X t x + ϑ)) =
      fun y ↦ (-ν * ∂[i] (fun x ↦ X t x) y) * Real.sin (ν * X t y + ϑ) := by
    intro i; funext y
    simp only [PDE.partialDeriv]
    rw [(hΦ y).cos.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, neg_mul]
    ring
  intro n
  induction n with
  | zero =>
    intro m hm v hmv y _
    have hm0 : m = 0 := by omega
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hm0 hv0
    simp only [iteratedDerivWithin_zero, iteratedPartialDeriv_word, pow_zero,
        mul_one, List.length_nil]
    exact ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  | succ n ih =>
    intro m hm v hmv y hy
    have hKn := hK0 n
    have hD00 := hD0 0
    have hDn1 := hD0 (n + 1)
    rcases Nat.lt_or_ge (m + v.length) (n + 1) with hlt | hge
    · obtain ⟨h1, h2⟩ := ih m hm v (by omega) y hy
      have hmn : ((2 : ℝ) ^ n * D n) ^ n * τ ^ m * σ ^ v.length ≤
          (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) * τ ^ m * σ ^ v.length :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKmono n) (pow_nonneg hτ _))
          (pow_nonneg hσ0 _)
      exact ⟨h1.trans hmn, h2.trans hmn⟩
    have heq : m + v.length = n + 1 := le_antisymm hmv hge
    rcases m with _ | a
    · obtain ⟨u, i, rfl⟩ : ∃ u i, v = u ++ [i] := by
        rcases List.eq_nil_or_concat v with h0 | ⟨u, i, h0⟩
        · subst h0; simp at heq
        · exact ⟨u, i, by rw [h0, List.concat_eq_append]⟩
      simp only [List.length_append, List.length_singleton] at heq ⊢
      have hu : u.length = n := by omega
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      have hM : ∀ (G : R2 → ℝ), (∀ u₂ : List (Fin 2), u₂.length ≤ u.length → ∀ z ∈ S,
            |iteratedPartialDeriv u₂ G z| ≤ (2 ^ n * D n) ^ n * σ ^ u₂.length) →
          ∀ (c : ℝ), |c| = |ν| → ∀ u₁ u₂ : List (Fin 2), u₁.length + u₂.length ≤ u.length → ∀ z ∈ S,
            |iteratedPartialDeriv u₁ (fun y ↦ c * ∂[i] (fun x ↦ X t x) y) z| *
                |iteratedPartialDeriv u₂ G z| ≤
              D 0 * (2 ^ n * D n) ^ n * σ ^ (u.length + 1) := by
        intro G hG c hc u₁ u₂ huu z hz
        have h1 : |iteratedPartialDeriv u₁ (fun y ↦ c * ∂[i] (fun x ↦ X t x) y) z| ≤
            D 0 * σ ^ (u₁.length + 1) := by
          rw [Analysis.iterPartial_const_mul, show ∂[i] (fun x ↦ X t x) =
              iteratedPartialDeriv [i] (fun x ↦ X t x) from rfl,
            ← Analysis.iterPartial_append, abs_mul, hc, ← abs_mul]
          have h := hSx (u₁ ++ [i]) (by simp) z hz
          simpa only [List.length_append, List.length_singleton] using h
        have h2 := hG u₂ (by omega) z hz
        have h3 : σ ^ (u₁.length + 1) * σ ^ u₂.length ≤ σ ^ (u.length + 1) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hσ (by omega)
        calc |iteratedPartialDeriv u₁ (fun y ↦ c * ∂[i] (fun x ↦ X t x) y) z| *
              |iteratedPartialDeriv u₂ G z|
            ≤ (D 0 * σ ^ (u₁.length + 1)) * ((2 ^ n * D n) ^ n * σ ^ u₂.length) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = D 0 * (2 ^ n * D n) ^ n * (σ ^ (u₁.length + 1) * σ ^ u₂.length) := by ring
          _ ≤ D 0 * (2 ^ n * D n) ^ n * σ ^ (u.length + 1) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      have hGc : ∀ u₂ : List (Fin 2), u₂.length ≤ u.length → ∀ z ∈ S,
          |iteratedPartialDeriv u₂ (fun x ↦ Real.cos (ν * X t x + ϑ)) z| ≤
              (2 ^ n * D n) ^ n * σ ^ u₂.length := by
        intro u₂ hu₂ z hz
        have h := (ih 0 (Nat.zero_le _) u₂ (by omega) z hz).2
        simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h
      have hGs : ∀ u₂ : List (Fin 2), u₂.length ≤ u.length → ∀ z ∈ S,
          |iteratedPartialDeriv u₂ (fun x ↦ Real.sin (ν * X t x + ϑ)) z| ≤
              (2 ^ n * D n) ^ n * σ ^ u₂.length := by
        intro u₂ hu₂ z hz
        have h := (ih 0 (Nat.zero_le _) u₂ (by omega) z hz).1
        simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using h
      have hfin : (2 : ℝ) ^ u.length * (D 0 * (2 ^ n * D n) ^ n * σ ^ (u.length + 1)) ≤
          (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) * σ ^ (u.length + 1) := by
        rw [hu, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hKstep n 0 (Nat.zero_le _)) (by positivity)
      have hPc : ∀ c : ℝ, ContDiff ℝ u.length (fun y ↦ c * ∂[i] (fun x ↦ X t x) y) := fun c ↦
        (contDiff_const.mul (contDiff_top_iteratedPartialDeriv hXt [i])).of_le (hle _)
      have hSt : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.sin (ν * X t x + ϑ)) := by fun_prop
      have hCt : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Real.cos (ν * X t x + ϑ)) := by fun_prop
      constructor
      · rw [Analysis.iterPartial_append]
        change |iteratedPartialDeriv u (∂[i] (fun x ↦ Real.sin (ν * X t x + ϑ))) y| ≤ _
        rw [hdS i]
        have key := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S u _ _ _ (hPc ν)
            (hCt.of_le (hle _))
          (hM _ hGc ν rfl) y hy
        exact key.trans hfin
      · rw [Analysis.iterPartial_append]
        change |iteratedPartialDeriv u (∂[i] (fun x ↦ Real.cos (ν * X t x + ϑ))) y| ≤ _
        rw [hdC i]
        have key := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S u _ _ _ (hPc (-ν))
            (hSt.of_le (hle _))
          (hM _ hGs (-ν) (abs_neg ν)) y hy
        exact key.trans hfin
    · have ha : a + v.length = n := by omega
      have hM : ∀ (G : ℕ → R2 → ℝ), (∀ i ≤ a, ∀ u₁ : List (Fin 2), u₁.length ≤ v.length → ∀ z ∈ S,
            |iteratedPartialDeriv u₁ (G i) z| ≤ (2 ^ n * D n) ^ n * τ ^ i * σ ^ u₁.length) →
          ∀ (c : ℝ), |c| = |ν| → ∀ i ≤ a, ∀ u₁ u₂ : List (Fin 2), u₁.length + u₂.length ≤
                v.length → ∀ z ∈ S,
            |iteratedPartialDeriv u₁ (G i) z| *
              |iteratedPartialDeriv u₂ (fun x ↦
                  c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t) z| ≤
              (2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length := by
        intro G hG c hc i hi u₁ u₂ huu z hz
        have h1 := hG i hi u₁ (by omega) z hz
        have h2 : |iteratedPartialDeriv u₂ (fun x ↦
            c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t) z| ≤
            D (a - i + 1) * τ ^ (a - i + 1) * σ ^ u₂.length := by
          rw [Analysis.iterPartial_const_mul, abs_mul, hc, ← abs_mul]
          exact hT (a - i + 1) (by omega) (by omega) u₂ z hz
        have e1 : τ ^ i * τ ^ (a - i + 1) = τ ^ (a + 1) := by rw [← pow_add]; congr 1; omega
        have e2 : σ ^ u₁.length * σ ^ u₂.length ≤ σ ^ v.length := by
          rw [← pow_add]; exact pow_le_pow_right₀ hσ (by omega)
        have e3 : D (a - i + 1) ≤ D (n + 1) := hDm _ _ (by omega)
        calc |iteratedPartialDeriv u₁ (G i) z| *
              |iteratedPartialDeriv u₂ (fun x ↦
                  c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t) z|
            ≤ ((2 ^ n * D n) ^ n * τ ^ i * σ ^ u₁.length) *
                  (D (a - i + 1) * τ ^ (a - i + 1) * σ ^ u₂.length) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (2 ^ n * D n) ^ n * D (a - i + 1) * (τ ^ i * τ ^ (a - i + 1)) *
              (σ ^ u₁.length * σ ^ u₂.length) := by ring
          _ ≤ (2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length := by
              rw [e1]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left e3 hKn) (pow_nonneg hτ _)) e2
                (by positivity) (by positivity)
      have hGc : ∀ i ≤ a, ∀ u₁ : List (Fin 2), u₁.length ≤ v.length → ∀ z ∈ S,
          |iteratedPartialDeriv u₁ (fun x ↦
              iteratedDerivWithin i (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t) z| ≤
            (2 ^ n * D n) ^ n * τ ^ i * σ ^ u₁.length :=
        fun i hi u₁ hu₁ z hz ↦ (ih i (by omega) u₁ (by omega) z hz).2
      have hGs : ∀ i ≤ a, ∀ u₁ : List (Fin 2), u₁.length ≤ v.length → ∀ z ∈ S,
          |iteratedPartialDeriv u₁ (fun x ↦
              iteratedDerivWithin i (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t) z| ≤
            (2 ^ n * D n) ^ n * τ ^ i * σ ^ u₁.length :=
        fun i hi u₁ hu₁ z hz ↦ (ih i (by omega) u₁ (by omega) z hz).1
      have hDXc : ∀ (c : ℝ) (i : ℕ),
          ContDiff ℝ ∞ (fun x ↦ c * iteratedDerivWithin (a - i + 1)
            (fun s ↦ X s x) (Icc t₁ t₂) t) :=
        fun c i ↦ contDiff_const.mul (hXx _)
      have hsumC : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = 2 ^ a := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
      have hfin : (2 : ℝ) ^ a *
          (2 ^ v.length * ((2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length)) ≤
          (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) * τ ^ (a + 1) * σ ^ v.length := by
        have h := hKstep n (n + 1) le_rfl
        calc (2 : ℝ) ^ a * (2 ^ v.length *
            ((2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length))
            = (2 ^ n * D (n + 1) * (2 ^ n * D n) ^ n) * τ ^ (a + 1) * σ ^ v.length := by
              rw [← ha, pow_add]; ring
          _ ≤ (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) * τ ^ (a + 1) * σ ^ v.length :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hτ _))
                (pow_nonneg hσ0 _)
      have hsum : ∀ (G : ℕ → R2 → ℝ) (c : ℝ), (∀ i, ContDiff ℝ ∞ (G i)) →
          (∀ i ≤ a, ∀ u₁ u₂ : List (Fin 2), u₁.length + u₂.length ≤ v.length → ∀ z ∈ S,
            |iteratedPartialDeriv u₁ (G i) z| *
              |iteratedPartialDeriv u₂ (fun x ↦
                  c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t) z| ≤
              (2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length) →
          |iteratedPartialDeriv v (fun x ↦ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
              (G i x * (c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t))) y| ≤
            (2 ^ (n + 1) * D (n + 1)) ^ (n + 1) * τ ^ (a + 1) * σ ^ v.length := by
        intro G c hGs hGM
        rw [Analysis.iterPartial_finset_sum _ _ (fun i _ ↦
            contDiff_const.mul ((hGs i).mul (hDXc c i))) v]
        dsimp only
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ Finset.range (a + 1),
            |iteratedPartialDeriv v (fun x ↦ (a.choose i : ℝ) *
                (G i x * (c * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t))) y| ≤
              (a.choose i : ℝ) * (2 ^ v.length *
                ((2 ^ n * D n) ^ n * D (n + 1) * τ ^ (a + 1) * σ ^ v.length)) := by
          intro i hi
          have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left
              (Analysis.abs_iteratedPartialDeriv_mul_le_of_prod S v _ _ _ ((hGs i).of_le (hle _))
            ((hDXc c i).of_le (hle _)) (hGM i hi') y hy) (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, hsumC]
        exact hfin
      constructor
      · have hfun :
            (fun x ↦ iteratedDerivWithin (a + 1) (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t) =
            fun x ↦ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
              (iteratedDerivWithin i (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t *
                (ν * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t)) := by
          funext x; exact (timeRows_realPacket_aux_tstep hab X hX ν ϑ x a ht).1
        rw [hfun]
        exact hsum (fun i x ↦ iteratedDerivWithin i (fun s ↦
            Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t) ν hCx'
          (hM _ hGc ν rfl)
      · have hfun :
            (fun x ↦ iteratedDerivWithin (a + 1) (fun s ↦ Real.cos (ν * X s x + ϑ)) (Icc t₁ t₂) t) =
            fun x ↦ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
              (iteratedDerivWithin i (fun s ↦ Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t *
                (-ν * iteratedDerivWithin (a - i + 1) (fun s ↦ X s x) (Icc t₁ t₂) t)) := by
          funext x; exact (timeRows_realPacket_aux_tstep hab X hX ν ϑ x a ht).2
        rw [hfun]
        exact hsum (fun i x ↦ iteratedDerivWithin i (fun s ↦
            Real.sin (ν * X s x + ϑ)) (Icc t₁ t₂) t) (-ν) hSx'
          (hM _ hGs (-ν) (abs_neg ν))

/-- Puts the time rows of the phase `X` in the form `timeRows_realPacket_aux_trig` asks for. From
`C^k` bounds `rowG c a L^a Pk^(k - 1) MX` on the ball of radius `2γℓ` for the time derivatives of
`X` and the node bound `|∂_t^a X(y)| ≤ rowG c a L^a MX |y|`, with `Nℓ = e`, it gives for every
harmonic `l ≤ Lp` the bounds on the phase `N l X` on the ball of radius `γℓ`, with time cost
`e (Lp + 1) γ (MX + 1) L` and space cost `N (Lp + 1) (MX + 1)`. -/
theorem timeRows_realPacket_aux_budget {J : Set ℝ} (X : ℝ → R2 → ℝ) (c L MX N γ ℓ e Pk : ℝ) (jm : ℕ)
    (hc : 1 ≤ c) (hL : 1 ≤ L) (hMX : 0 ≤ MX) (hN : 1 ≤ N) (hγ : 1 ≤ γ) (hℓ : 0 < ℓ) (he : 1 ≤ e)
    (hNℓ : N * ℓ = e)
    (hPk : 0 ≤ Pk) (hPkN : Pk ≤ N)
    (hrows : ∀ a ≤ jm, ∀ (k : ℕ), ∀ t ∈ J, Analysis.cnormOn (Metric.ball (0 : R2) (2 * γ * ℓ)) k
      (fun x ↦ iteratedDerivWithin a (fun s ↦ X s x) J t) ≤
        ENNReal.ofReal (rowG c a * L ^ a * Pk ^ (k - 1) * MX))
    (hnode : ∀ a ≤ jm, ∀ t ∈ J, ∀ y ∈ Metric.ball (0 : R2) (2 * γ * ℓ),
      |iteratedDerivWithin a (fun s ↦ X s y) J t| ≤ rowG c a * L ^ a * MX * ‖y‖)
    (Lp : ℕ) : ∀ l ≤ Lp, ∀ t ∈ J,
      (∀ m, 1 ≤ m → m ≤ jm → ∀ (v : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (γ * ℓ),
        |N * l * iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ X s x) J t) y| ≤
          rowG c m * (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m *
            (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ v.length) ∧
      (∀ (v : List (Fin 2)), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (γ * ℓ),
        |N * l * iteratedPartialDeriv v (fun x ↦ X t x) y| ≤
            rowG c 0 * (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ v.length) := by
  intro l hl t ht
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlL : (l : ℝ) ≤ (Lp : ℝ) + 1 := by
    have : (l : ℝ) ≤ Lp := by exact_mod_cast hl
    linarith
  have hNl0 : 0 ≤ N * l := mul_nonneg hN0 hl0
  have hrG0 : ∀ n, 0 ≤ rowG c n := fun n ↦ pow_nonneg (zero_le_one.trans hc) _
  have hSb1 : 1 ≤ N * ((Lp : ℝ) + 1) * (MX + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN (by linarith)) (by linarith)
  have hSb0 : 0 ≤ N * ((Lp : ℝ) + 1) * (MX + 1) := zero_le_one.trans hSb1
  have hNSb : N ≤ N * ((Lp : ℝ) + 1) * (MX + 1) := by
    have h1 : N ≤ N * ((Lp : ℝ) + 1) := le_mul_of_one_le_right hN0 (by linarith)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hNlMX : N * l * MX ≤ N * ((Lp : ℝ) + 1) * (MX + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlL hN0) (by linarith) hMX (by positivity)
  have hTb1 : 1 ≤ e * ((Lp : ℝ) + 1) * γ * (MX + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le he (by linarith)) hγ) (by linarith)
  have hTbL : L ≤ e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L := le_mul_of_one_le_left hL0 hTb1
  have hTb0 : 0 ≤ e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L := hL0.trans hTbL
  have hLm : ∀ m : ℕ, L ^ m ≤ (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m :=
    fun m ↦ pow_le_pow_left₀ hL0 hTbL m
  have hfee : ∀ i : ℕ, Pk ^ (i - 1) ≤ (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ (i - 1) := fun i ↦
    pow_le_pow_left₀ hPk (hPkN.trans hNSb) _
  have hball : Metric.ball (0 : R2) (γ * ℓ) ⊆ Metric.ball (0 : R2) (2 * γ * ℓ) :=
    Metric.ball_subset_ball (by nlinarith)
  have hx : ∀ (m i : ℕ), 1 ≤ i → ∀ z : ℝ, |z| ≤ rowG c m * L ^ m * Pk ^ (i - 1) * MX →
      |N * l * z| ≤ rowG c m * (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m *
          (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ i := by
    intro m i hi z hz
    rw [abs_mul, abs_of_nonneg hNl0]
    have hrm := hrG0 m
    calc N * l * |z| ≤ N * l *
          (rowG c m * L ^ m * Pk ^ (i - 1) * MX) := mul_le_mul_of_nonneg_left hz hNl0
      _ = rowG c m * L ^ m * ((N * l * MX) * Pk ^ (i - 1)) := by ring
      _ ≤ rowG c m * (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m *
            ((N * ((Lp : ℝ) + 1) * (MX + 1)) * (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ (i - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hLm m) hrm)
            (mul_le_mul hNlMX (hfee i) (by positivity) hSb0)
            (by positivity) (by positivity)
      _ = rowG c m * (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m *
          (N * ((Lp : ℝ) + 1) * (MX + 1)) ^ i := by
          rw [← pow_succ', show i - 1 + 1 = i by omega]
  constructor
  · intro m hm1 hm v y hy
    rcases v with _ | ⟨i₀, v'⟩
    · have hy2 : ‖y‖ ≤ γ * ℓ := (mem_ball_zero_iff.mp hy).le
      have h1 := hnode m hm t ht y (hball hy)
      change |N * l * iteratedDerivWithin m (fun s ↦ X s y) J t| ≤ _
      rw [abs_mul, abs_of_nonneg hNl0, List.length_nil, pow_zero, mul_one]
      have hrm := hrG0 m
      calc N * l * |iteratedDerivWithin m (fun s ↦ X s y) J t| ≤
            N * l * (rowG c m * L ^ m * MX * ‖y‖) :=
            mul_le_mul_of_nonneg_left h1 hNl0
        _ ≤ N * l * (rowG c m * L ^ m * MX * (γ * ℓ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy2 (by positivity)) hNl0
        _ = rowG c m * (((N * ℓ) * l * γ * MX * L) * L ^ (m - 1)) := by
            rw [show L ^ m = L * L ^ (m - 1) by rw [← pow_succ', show m - 1 + 1 = m by omega]]; ring
        _ ≤ rowG c m * ((e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) *
            (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ (m - 1)) := by
            rw [hNℓ]
            refine mul_le_mul_of_nonneg_left
                (mul_le_mul ?_ ((pow_le_pow_left₀ hL0 hTbL (m - 1))) (by positivity) hTb0) hrm
            have he0 : 0 ≤ e := zero_le_one.trans he
            exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlL he0) le_rfl hγ0
              (by positivity)) (by linarith) hMX (by positivity)) hL0
        _ = rowG c m * (e * ((Lp : ℝ) + 1) * γ * (MX + 1) * L) ^ m := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]
    · have hlen : 1 ≤ (i₀ :: v').length := by simp
      have h1 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
          (by have := hrG0 m; positivity)
          (hrows m hm _ t ht) (i₀ :: v') le_rfl y (hball hy)
      exact hx m _ hlen _ h1
  · intro v hv y hy
    have h0 := hrows 0 (Nat.zero_le _) v.length t ht
    simp only [iteratedDerivWithin_zero] at h0
    have h1 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by have := hrG0 0; positivity) h0 v
        le_rfl y (hball hy)
    have h2 := hx 0 _ hv _ h1
    simpa only [pow_zero, mul_one] using h2

/-- Time rows of the realised sums of one presentation `P`. If its coefficients are jointly smooth,
supported in the ball of radius `r`, and have `i` time derivatives of `C^m` norm at most
`A i t Λ^m`, and the phases `N l X` satisfy the hypotheses of `timeRows_realPacket_aux_trig` on that
ball with costs `τ` and `σ ≥ Λ`, then `j'` time derivatives of the sine sum and of the cosine sum
have `C^k` norm at most `2 · 4^n (2^n D n)^n (L + 1) σ^k ∑_i τ^i A (j' - i) t` with `n = j' + k`.
Each time derivative falls either on a coefficient or on the phase. -/
theorem timeRows_realPacket_aux_slot {t₁ t₂ : ℝ} (hab : t₁ < t₂) (r : ℝ) (X : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc t₁ t₂) X)
    (N σ τ : ℝ) (hτ : 0 ≤ τ) (D : ℕ → ℝ) (hD1 : ∀ n, 1 ≤ D n)
    (hDm : ∀ n n', n ≤ n' → D n ≤ D n')
    (jm kmax : ℕ) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) (hΛσ : Λ ≤ σ) (P : Analysis.Pres) (A : ℕ → ℝ → ℝ)
    (hA0 : ∀ i t, 0 ≤ A i t)
    (hPs : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc t₁ t₂) (P.g l q))
    (hPr : ∀ i ≤ jm, ∀ m ≤ kmax, ∀ t ∈ Icc t₁ t₂, ∀ l ≤ P.L, ∀ (q : Fin 2),
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ P.g l q s x) (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (A i t * Λ ^ m))
    (hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc t₁ t₂, tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) r)
    (hT : ∀ l ≤ P.L, ∀ t ∈ Icc t₁ t₂, ∀ m, 1 ≤ m → m ≤ jm → ∀ (v : List (Fin 2)),
      ∀ y ∈ Metric.ball (0 : R2) r,
      |N * l * iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s ↦ X s x) (Icc t₁ t₂) t) y| ≤
        D m * τ ^ m * σ ^ v.length)
    (hSx : ∀ l ≤ P.L, ∀ t ∈ Icc t₁ t₂, ∀ (v : List (Fin 2)), 1 ≤ v.length →
          ∀ y ∈ Metric.ball (0 : R2) r,
      |N * l * iteratedPartialDeriv v (fun x ↦ X t x) y| ≤ D 0 * σ ^ v.length) :
    ∀ j' ≤ jm, ∀ k ≤ kmax, ∀ t ∈ Icc t₁ t₂,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q s x * Real.sin (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (2 * 4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) *
          ((P.L : ℝ) + 1) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q s x * Real.cos (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (2 * 4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) *
          ((P.L : ℝ) + 1) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t) := by
  have hσ : 1 ≤ σ := by linarith
  intro j' hj' k hk t ht
  have hU : UniqueDiffOn ℝ (Icc t₁ t₂) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  obtain ⟨hK1, -, hKle⟩ := timeRows_realPacket_aux_K D hD1 hDm
  have hK0 : ∀ n : ℕ, (0 : ℝ) ≤ (2 ^ n * D n) ^ n := fun n ↦ zero_le_one.trans (hK1 n)
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hτ _) (hA0 _ _)
  have hKn := hK0 (j' + k)
  have hBnd0 : 0 ≤ 4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
      ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t := by positivity
  have hch : ∀ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) ≤ 2 ^ j' := by
    intro i hi
    have h := Finset.single_le_sum (fun m _ ↦ Nat.zero_le (j'.choose m)) hi
    rw [Nat.sum_range_choose] at h
    exact_mod_cast h
  have h24 : (2 : ℝ) ^ j' * 2 ^ k ≤ 4 ^ (j' + k) := by
    rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hband : ∀ l ∈ Finset.range (P.L + 1), ∀ (q : Fin 2) (trig : ℝ → ℝ),
      (trig = Real.sin ∨ trig = Real.cos) →
      EnvSmooth (Icc t₁ t₂) (fun s x ↦ P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
        P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q))
          (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t) := by
    intro l hl q trig htrig
    have hl' : l ≤ P.L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨hSs, hCs⟩ := timeRows_realPacket_aux_smooth X hX (N * l) (Analysis.slotPhase q)
    have hcs : EnvSmooth (Icc t₁ t₂) (fun s x ↦ trig (N * l * X s x + Analysis.slotPhase q)) := by
      rcases htrig with rfl | rfl
      · exact hSs
      · exact hCs
    have hg : EnvSmooth (Icc t₁ t₂) (P.g l q) := hPs l q
    refine ⟨hg.mul hcs, ?_⟩
    have hHs : ∀ i, ContDiff ℝ ∞
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          trig (N * l * X s y + Analysis.slotPhase q)) (Icc t₁ t₂) t) :=
      fun i ↦ timeRows_mul_fun_aux_xsmooth hab _ hcs i t ht
    have hGs : ∀ m, ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin m (fun s ↦ P.g l q s y) (Icc t₁ t₂) t) :=
      fun m ↦ timeRows_mul_fun_aux_xsmooth hab _ hg m t ht
    have hHb : ∀ i ≤ j', ∀ m ≤ k, Analysis.cnormOn (Metric.ball (0 : R2) r) m
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          trig (N * l * X s y + Analysis.slotPhase q)) (Icc t₁ t₂) t) ≤
        ENNReal.ofReal ((2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * τ ^ i * σ ^ m) := by
      intro i hi m hm
      refine Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
      have key := timeRows_realPacket_aux_trig hab (Metric.ball (0 : R2) r) X hX (N * l)
          (Analysis.slotPhase q) ht hσ hτ
        D hD1 hDm jm (hT l hl' t ht) (hSx l hl' t ht) (i + m) i (hi.trans hj') w (by omega) y hy
      have hmono : ((2 : ℝ) ^ (i + m) * D (i + m)) ^ (i + m) * τ ^ i * σ ^ w.length ≤
          (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * τ ^ i * σ ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hKle _ _ (by omega)) (pow_nonneg hτ _))
          (pow_le_pow_right₀ hσ hw) (pow_nonneg hσ0 _) (by positivity)
      rcases htrig with rfl | rfl
      · exact key.1.trans hmono
      · exact key.2.trans hmono
    have hGb : ∀ i ≤ j', ∀ m ≤ k, Analysis.cnormOn (Metric.ball (0 : R2) r) m
        (fun y ↦ iteratedDerivWithin i (fun s ↦ P.g l q s y) (Icc t₁ t₂) t) ≤
          ENNReal.ofReal (A i t * σ ^ m) := by
      intro i hi m hm
      refine (Analysis.cnormOn_mono_set (subset_univ _) m _).trans ?_
      rw [Analysis.cnormOn_univ]
      refine (hPr i (hi.trans hj') m (hm.trans hk) t ht l hl' q).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hΛ1) hΛσ m) (hA0 i t)
    have hterm : ∀ i ∈ Finset.range (j' + 1), ∀ (w : List (Fin 2)), w.length ≤ k → ∀ x : R2,
        |iteratedPartialDeriv w (fun y ↦
          iteratedDerivWithin i (fun s ↦ trig (N * l * X s y + Analysis.slotPhase q))
            (Icc t₁ t₂) t *
            iteratedDerivWithin (j' - i) (fun s ↦ P.g l q s y) (Icc t₁ t₂) t) x| ≤
        2 ^ k * ((2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * τ ^ i) * A (j' - i) t * σ ^ k := by
      intro i hi w hw x
      have hi' : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hAi := hA0 (j' - i) t
      have hprod := cnormOn_mul_le_graded Metric.isOpen_ball (hHs i).contDiffOn
          (hGs (j' - i)).contDiffOn
        (by positivity) hAi hσ (fun m hm ↦ hHb i hi' m hm) (fun m hm ↦
          hGb (j' - i) (Nat.sub_le _ _) m hm)
      by_cases hx : x ∈ closure (Metric.ball (0 : R2) r)
      · exact timeRows_smulFun_aux_closure ((hHs i).mul (hGs (j' - i))) (by positivity)
            hprod w hw x hx
      · rw [timeRows_smulFun_aux_vanish (P.g l q) (fun s hs ↦ hsupp l q s hs) _
            (j' - i) ht w hx, abs_zero]
        positivity
    have hLeib :
        (fun x ↦ iteratedDerivWithin j' (fun s ↦
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q))
        (Icc t₁ t₂) t) = fun x ↦ ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) *
          (iteratedDerivWithin i (fun s ↦ trig (N * l * X s x + Analysis.slotPhase q))
            (Icc t₁ t₂) t *
            iteratedDerivWithin (j' - i) (fun s ↦ P.g l q s x) (Icc t₁ t₂) t) := by
      funext x
      have hcx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ trig (N * l * X s x + Analysis.slotPhase q))
          (Icc t₁ t₂) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hcs x) t ht).of_le (hle _)
      have hgx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ P.g l q s x) (Icc t₁ t₂) t :=
        ((timeRows_mul_fun_aux_tslice hab _ hg x) t ht).of_le (hle _)
      have hmul := iteratedDerivWithin_mul ht hU hcx hgx
      have hfg : (fun s ↦ P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) =
          (fun s ↦ trig (N * l * X s x + Analysis.slotPhase q)) * (fun s ↦ P.g l q s x) := by cas
      rw [hfg, hmul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hLeib, ← Analysis.cnormOn_univ]
    refine Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
    have hterm_s : ∀ i ∈ Finset.range (j' + 1), ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ trig (N * l * X s y + Analysis.slotPhase q)) (Icc t₁ t₂) t *
          iteratedDerivWithin (j' - i) (fun s ↦ P.g l q s y) (Icc t₁ t₂) t)) :=
      fun i _ ↦ contDiff_const.mul ((hHs i).mul (hGs (j' - i)))
    rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hAi := hA0 (j' - i) t
    calc (j'.choose i : ℝ) * |iteratedPartialDeriv w (fun y ↦
          iteratedDerivWithin i (fun s ↦ trig (N * l * X s y + Analysis.slotPhase q))
            (Icc t₁ t₂) t *
            iteratedDerivWithin (j' - i) (fun s ↦ P.g l q s y) (Icc t₁ t₂) t) x|
        ≤ (j'.choose i : ℝ) * (2 ^ k * ((2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * τ ^ i) *
          A (j' - i) t * σ ^ k) :=
          mul_le_mul_of_nonneg_left (hterm i hi w hw x) (Nat.cast_nonneg _)
      _ = ((j'.choose i : ℝ) * 2 ^ k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          (τ ^ i * A (j' - i) t) := by
          linarith
      _ ≤ (2 ^ j' * 2 ^ k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          (τ ^ i * A (j' - i) t) := by
          gcongr
          exact hch i hi
      _ ≤ 4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          (τ ^ i * A (j' - i) t) := by
          gcongr
  have hslot : ∀ (trig : ℝ → ℝ), (trig = Real.sin ∨ trig = Real.cos) →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
        ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (2 * 4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) *
          ((P.L : ℝ) + 1) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t) := by
    intro trig htrig
    have hEs : ∀ l ∈ Finset.range (P.L + 1), ∀ q : Fin 2,
        EnvSmooth (Icc t₁ t₂) (fun s x ↦
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) :=
      fun l hl q ↦ (hband l hl q trig htrig).1
    have hts : ∀ l ∈ Finset.range (P.L + 1), ∀ (q : Fin 2) (x : R2), ContDiffWithinAt ℝ (j' : ℕ)
        (fun s ↦ P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t :=
      fun l hl q x ↦ ((timeRows_mul_fun_aux_tslice hab _ (hEs l hl q) x) t ht).of_le (hle _)
    have hxs : ∀ l ∈ Finset.range (P.L + 1), ∀ (q : Fin 2), ContDiff ℝ ∞
        (fun x ↦ iteratedDerivWithin j' (fun s ↦
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t) :=
      fun l hl q ↦ timeRows_mul_fun_aux_xsmooth hab _ (hEs l hl q) j' t ht
    have hfun : (fun x ↦ iteratedDerivWithin j' (fun s ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t) =
        fun x ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          iteratedDerivWithin j' (fun s ↦ P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q))
            (Icc t₁ t₂) t := by
      funext x
      rw [iteratedDerivWithin_fun_sum (f := fun l s ↦
          ∑ q : Fin 2, P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q))
        ht hU (fun l hl ↦ ContDiffWithinAt.sum fun q _ ↦ hts l hl q x)]
      exact Finset.sum_congr rfl fun l hl ↦
        iteratedDerivWithin_fun_sum (f := fun q s ↦
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) ht hU
          (fun q _ ↦ hts l hl q x)
    rw [hfun, ← Analysis.cnormOn_univ]
    have hinner : ∀ l ∈ Finset.range (P.L + 1), Analysis.cnormOn univ k (fun x ↦ ∑ q : Fin 2,
        iteratedDerivWithin j' (fun s ↦ P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q))
          (Icc t₁ t₂) t) ≤
        ENNReal.ofReal (2 * (4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t)) := by
      intro l hl
      have h := Evolution.cnormOn_sum_le isOpen_univ (Finset.univ : Finset (Fin 2))
        (fun q x ↦ iteratedDerivWithin j' (fun s ↦
          P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t)
        (fun q _ ↦ (hxs l hl q).contDiffOn) (fun _ ↦
          4 ^ (j' + k) * (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k *
          ∑ i ∈ Finset.range (j' + 1), τ ^ i * A (j' - i) t) (fun _ _ ↦ hBnd0)
        (fun q _ ↦ by rw [Analysis.cnormOn_univ]; exact (hband l hl q trig htrig).2)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
      exact h
    have h := Evolution.cnormOn_sum_le isOpen_univ (Finset.range (P.L + 1))
      (fun l x ↦ ∑ q : Fin 2, iteratedDerivWithin j' (fun s ↦
        P.g l q s x * trig (N * l * X s x + Analysis.slotPhase q)) (Icc t₁ t₂) t)
      (fun l hl ↦ ContDiffOn.sum fun q _ ↦ (hxs l hl q).contDiffOn) (fun _ ↦ 2 * (4 ^ (j' + k) *
        (2 ^ (j' + k) * D (j' + k)) ^ (j' + k) * σ ^ k * ∑ i ∈ Finset.range (j' + 1),
          τ ^ i * A (j' - i) t))
      (fun _ _ ↦ by positivity) hinner
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast
    ring
  exact ⟨hslot Real.sin (Or.inl rfl), hslot Real.cos (Or.inr rfl)⟩

/-- Time rows of the realised temperature and vorticity of a presentation on the phase of a layer.
Above a threshold that depends on `β`, for a layer whose background has time data of order `j` with
rate `L` and whose phase polynomial is at most `MX`, take a presentation `P` with smooth
coefficients supported in the ball of radius `γ* ℓ`, whose `i` time derivatives (`i ≤ j + 1`) have
`C^m` norm at most `aθ i t Λ^m` and `aω i t Λ^m` with `1 ≤ Λ ≤ N`. Then `j' ≤ j + 1` time
derivatives of `realTh` have `C^k` norm at most
`C (j' + k) (L_θ + 1) (N (L_θ + 1) (MX + 1))^k ∑_a T^a aθ (j' - a) t` with
`T = N^(1 - 2β) (L_θ + 1) γ* (MX + 1) (L + P^2)`, where `L_θ` is the number of harmonics, and
`realOm` likewise. The constants `C n` are at least one and increase. -/
theorem timeRows_realPacket (β Cg : ℝ) :
    ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧ (∀ n n', n ≤ n' → C n ≤ C n') ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams),
      p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ∀ (P : Pres2) (kmax : ℕ) (Λ : ℝ) (aθ aω : ℕ → ℝ → ℝ), 1 ≤ Λ → Λ ≤ p.N →
      (∀ i t, 0 ≤ aθ i t) → (∀ i t, 0 ≤ aω i t) →
      (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
        EnvSmooth (Icc B.tIn B.τ) (P.om.g l q)) →
      (∀ i ≤ j + 1, ∀ m ≤ kmax, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
          iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (aθ i t * Λ ^ m)) ∧
        (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
          iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (aω i t * Λ ^ m))) →
      (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        tsupport (P.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧ tsupport (P.om.g l q t) ⊆
          Metric.ball 0 (p.gammaStar * p.ell)) →
      ∀ j' ≤ j + 1, ∀ k ≤ kmax, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          Pres2.realTh R.X p.N P s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (C (j' + k) * ((P.th.L : ℝ) + 1) *
            (p.N * ((P.th.L : ℝ) + 1) * (MX + 1)) ^ k *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P.th.L : ℝ) + 1) * p.gammaStar * (MX + 1) * (L + K.P ^ 2)) ^
                a * aθ (j' - a) t) ∧
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          Pres2.realOm R.X p.N P s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (C (j' + k) * ((P.om.L : ℝ) + 1) *
            (p.N * ((P.om.L : ℝ) + 1) * (MX + 1)) ^ k *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P.om.L : ℝ) + 1) * p.gammaStar * (MX + 1) * (L + K.P ^ 2)) ^
                a * aω (j' - a) t) := by
  obtain ⟨c, hc1, Nthr, hXN⟩ := timeRows_X_node β Cg
  obtain ⟨N₀, hN₀⟩ := polylog_absorb 1 Cg 1 one_pos
  have hrG1 : ∀ n, 1 ≤ rowG c n := fun n ↦ one_le_pow₀ hc1
  have hrGm : ∀ n n', n ≤ n' → rowG c n ≤ rowG c n' := fun n n' h ↦
    pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨hK1, -, hKle⟩ := timeRows_realPacket_aux_K (rowG c) hrG1 hrGm
  have hK0 : ∀ n : ℕ, (0 : ℝ) ≤ (2 ^ n * rowG c n) ^ n := fun n ↦ zero_le_one.trans (hK1 n)
  refine ⟨fun n ↦ 2 * 4 ^ n * (2 ^ n * rowG c n) ^ n, fun n ↦ ?_, fun n n' h ↦ ?_, max Nthr N₀, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) (hK1 n)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num))
        (hKle n n' h) (hK0 n)
      (by positivity)
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT MX hMX P kmax Λ aθ aω hΛ1 hΛN hAθ0 hAω0 hPs hPr
      hsupp j' hj' k hk t ht
  obtain ⟨hcoef, hnode⟩ := hXN p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hS hA j L hBT MX hMX
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hN1 : 1 ≤ p.N := by have := Real.add_one_le_exp (1 : ℝ); linarith [hG.N_ge]
  have hN0 : 0 < p.N := by linarith
  have hpsi := hG.psi0_pos
  have hγ1 : 1 ≤ p.gammaStar := by
    change (1 : ℝ) ≤ 10 / p.psi0
    rw [le_div_iff₀ hpsi]; linarith [hG.psi0_le]
  have hℓ0 : 0 < p.ell := Real.rpow_pos_of_pos hN0 _
  have hNℓ : p.N * p.ell = p.N ^ (1 - 2 * p.β) := by
    change p.N * p.N ^ (-(2 * p.β)) = _
    rw [show (1 : ℝ) - 2 * p.β = 1 + -(2 * p.β) by ring, Real.rpow_add hN0, Real.rpow_one]
  have he1 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_le])
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hPN : K.P ≤ p.N := by
    have h := hN₀ p.N ((le_max_right _ _).trans hpN)
    rw [one_mul, Real.rpow_one] at h
    exact hG.P.trans h
  have hL1 : 1 ≤ L + K.P ^ 2 := le_add_of_le_of_nonneg (K.P_one.trans hBT.P_le) (sq_nonneg _)
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX B.tIn ⟨le_rfl, hab.le⟩)
  have hSb1 : ∀ Lp : ℕ, (1 : ℝ) ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := fun Lp ↦
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hN1 (by linarith [Nat.cast_nonneg (α := ℝ) Lp]))
      (by linarith)
  have hΛS : ∀ Lp : ℕ, Λ ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := fun Lp ↦
    calc Λ ≤ p.N := hΛN
      _ ≤ p.N * ((Lp : ℝ) + 1) :=
        le_mul_of_one_le_right hN0.le (by linarith [Nat.cast_nonneg (α := ℝ) Lp])
      _ ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hTb0 : ∀ Lp : ℕ, (0 : ℝ) ≤ p.N ^ (1 - 2 * p.β) * ((Lp : ℝ) + 1) * p.gammaStar * (MX + 1) *
      (L + K.P ^ 2) := by
    intro Lp
    have := zero_le_one.trans hL1
    positivity
  have hbud := fun Lp : ℕ ↦
      timeRows_realPacket_aux_budget R.X c (L + K.P ^ 2) MX p.N p.gammaStar p.ell
    (p.N ^ (1 - 2 * p.β)) K.P (j + 1) hc1 hL1 hMX0 hN1 hγ1 hℓ0 he1 hNℓ hP0 hPN (fun a ha k' s hs ↦
      hcoef.2 a ha k' s hs)
    (fun a ha s hs y hy ↦ (hnode a ha s hs).2.2 y hy) Lp
  have hth := timeRows_realPacket_aux_slot hab (p.gammaStar * p.ell) R.X hcoef.1 p.N _ _
      (hTb0 P.th.L)
    (rowG c) hrG1 hrGm (j + 1) kmax Λ hΛ1 (hΛS P.th.L) P.th aθ hAθ0 (fun l q ↦ (hPs l q).1)
    (fun i hi m hm s hs l hl q ↦ (hPr i hi m hm s hs l q).1 hl) (fun l q s hs ↦ (hsupp l q s hs).1)
    (fun l hl s hs ↦ (hbud P.th.L l hl s hs).1) (fun l hl s hs ↦ (hbud P.th.L l hl s hs).2)
      j' hj' k hk t ht
  have hom := timeRows_realPacket_aux_slot hab (p.gammaStar * p.ell) R.X hcoef.1 p.N _ _
      (hTb0 P.om.L)
    (rowG c) hrG1 hrGm (j + 1) kmax Λ hΛ1 (hΛS P.om.L) P.om aω hAω0 (fun l q ↦ (hPs l q).2)
    (fun i hi m hm s hs l hl q ↦ (hPr i hi m hm s hs l q).2 hl) (fun l q s hs ↦ (hsupp l q s hs).2)
    (fun l hl s hs ↦ (hbud P.om.L l hl s hs).1) (fun l hl s hs ↦ (hbud P.om.L l hl s hs).2)
      j' hj' k hk t ht
  constructor
  · refine le_trans hth.1 (le_of_eq ?_)
    congr 1
  · refine le_trans hom.2 (le_of_eq ?_)
    congr 1

end Layer
end BoussinesqBlowup
