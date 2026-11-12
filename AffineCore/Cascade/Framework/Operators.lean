/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.CascadeOperators
import AffineCore.Cascade.Framework.Classes

/-!
# The operators of the level equations

The differential operators in which the equations for the levels of a layer are written, in the
cascade variables `(t, s, a)`. A layer is evaluated at `s = N ⟨ζ, x⟩` and `a = M⁻¹ x` (`natural`).
In these variables a spatial derivative becomes `Xi`, `N ζ_i ∂_s + Σ_k M⁻¹_{ki} ∂_{a_k}`, and the
material derivative becomes `X0`. The quadratic terms are the phase bracket `Js` and the slow
Poisson bracket `brA`. `D1` and `DeltaM` are the mixed and slow second-order parts of the Laplacian.

`Scales` extends a frame by the frequency `N`, the scale `σ`, the exponent `Q`, the amplitude `Y*`,
the unit direction `p` and their standing inequalities, with the level gain `δ = Π^5 N^(-7/8)`. The
rules give the class and amplitude of each operator applied to level functions (`YMem.Js`,
`YMem.brA`, `YMem.DeltaM`, `YMem.Xi`). `Scales` and the operators other than `Xi`, `X0` and `δ`
are defined in `AffineCore.Design.Statement.CascadeClasses` and
`AffineCore.Design.Statement.CascadeOperators`.

`OffTube ℓ φ` says that `φ` vanishes where `|a| > ℓ`, outside the tube, and `Early tin φ` that it
vanishes for `t ≤ tin`, before planting. Both pass through sums, products, derivatives, the phase
operators and the operators above.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

open AffineCore.CascadeClasses

namespace Scales

/-- The level gain `δ = Π^5 N^(-7/8)`. -/
@[expose] def delta (S : Scales) : ℝ := S.piL ^ 5 * S.N ^ (-(7 : ℝ) / 8)

/-- `N > 0`. -/
theorem N_pos (S : Scales) : 0 < S.N := one_pos.trans S.one_lt_N
/-- `σ > 0`. -/
theorem sigma_pos (S : Scales) : 0 < S.sigma := one_pos.trans_le S.one_le_sigma
/-- `δ > 0`. -/
theorem delta_pos (S : Scales) : 0 < S.delta :=
  mul_pos (pow_pos S.piL_pos 5) (Real.rpow_pos_of_pos S.N_pos _)
/-- `Q > 0`. -/
theorem Q_pos (S : Scales) : 0 < S.Q := by linarith [S.Q_ge]

/-- `|p_1| + |p_0| ≤ sqrt 2` for the unit vector `p`. -/
theorem abs_p_sum_le (S : Scales) : |S.p 1| + |S.p 0| ≤ Real.sqrt 2 := by
  have h : ‖S.p‖ ^ 2 = (S.p 0) ^ 2 + (S.p 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ by positivity)),
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [S.norm_p, one_pow] at h
  have h2 : (|S.p 1| + |S.p 0|) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (|S.p 1| - |S.p 0|), sq_abs (S.p 0), sq_abs (S.p 1)]
  calc |S.p 1| + |S.p 0| = Real.sqrt ((|S.p 1| + |S.p 0|) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h2

end Scales

/-- First coordinate of the quarter turn. -/
@[simp] theorem perp_apply_zero (p : R2) : Mat2.perp p 0 = -(p 1) := (Mat2.perp_coord p).1
/-- Second coordinate of the quarter turn. -/
@[simp] theorem perp_apply_one (p : R2) : Mat2.perp p 1 = p 0 := (Mat2.perp_coord p).2

section Ops

/-- The spatial derivative `∂_{x_i}` in cascade variables:
`N ζ_i ∂_s Φ + Σ_k M⁻¹_{ki} ∂_{a_k} Φ`. -/
@[expose]
def Xi (N : ℝ) (zeta : Fin 2 → ℝ → ℝ) (Minv : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (Φ : P3 → ℝ) :
    P3 → ℝ :=
  fun x ↦ N * zeta i x.1 * dd Ltr.s.vec Φ x + ∑ k : Fin 2, Minv k i x.1 * dd (Ltr.a k).vec Φ x

/-- The material time derivative in cascade variables: `∂_t Φ` minus the transport by `E a` of both
the phase and the slow variable. -/
@[expose] def X0 (N : ℝ) (p : R2) (Emat : Fin 2 → Fin 2 → ℝ → ℝ) (Φ : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ dd Ltr.t.vec Φ x
    - ∑ k : Fin 2, ∑ l : Fin 2,
      Emat k l x.1 * (x.2.2 l * (N * p k * dd Ltr.s.vec Φ x + dd (Ltr.a k).vec Φ x))

end Ops

section OpRules

/-- A slow derivative along `perp p` costs `(|p_1| + |p_0|) ℓ⁻¹`. -/
theorem YMem.dperp {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A (n + 1) φ) (p : R2) :
    YMem D ρ ((|p 1| + |p 0|) * D.ell⁻¹ * A) n (dperp p φ) := by
  have := h.dd_dirA (Mat2.perp p)
  simp only [perp_apply_zero, perp_apply_one, abs_neg] at this
  exact this

/-- A slow derivative along `perp p` of a zero-mean level function is a zero-mean level function,
at the cost `(|p_1| + |p_0|) ℓ⁻¹`. -/
theorem Y0Mem.dperp {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : Y0Mem D ρ A (n + 1) φ) (p : R2) :
    Y0Mem D ρ ((|p 1| + |p 0|) * D.ell⁻¹ * A) n (dperp p φ) := by
  refine ⟨h.toYMem.dperp p, fun x hx ↦ ?_⟩
  have hY := ((h.dd_a 0).const_mul ((Mat2.perp p) 0)).add ((h.dd_a 1).const_mul ((Mat2.perp p) 1))
  have hfun : CascadeClasses.dperp p φ
      = fun y ↦ Mat2.perp p 0 * dd (Ltr.a 0).vec φ y + Mat2.perp p 1 * dd (Ltr.a 1).vec φ y :=
    funext (fun y ↦ dd_dirA_eq (Mat2.perp p) φ y)
  rw [hfun]
  exact hY.mean_zero x hx

/-- Class of the phase bracket of two `wt`-weighted level functions of order `n + 1`. -/
theorem YMem.Js {D : Frame} {A B : ℝ} {n : ℕ} {Ψ Φ : P3 → ℝ} (hΨ : YMem D D.wt A (n + 1) Ψ)
    (hΦ : YMem D D.wt B (n + 1) Φ) (p : R2) :
    YMem D D.wt (2 ^ n * A * ((|p 1| + |p 0|) * D.ell⁻¹ * B)
      + 2 ^ n * B * ((|p 1| + |p 0|) * D.ell⁻¹ * A)) n (Js p Ψ Φ) :=
  (hΨ.dd_s.mul_wt (hΦ.dperp p)).sub (hΦ.dd_s.mul_wt (hΨ.dperp p))

/-- Class of the slow Poisson bracket of two `wt`-weighted level functions of order `n + 1`. -/
theorem YMem.brA {D : Frame} {A B : ℝ} {n : ℕ} {Ψ Φ : P3 → ℝ} (hΨ : YMem D D.wt A (n + 1) Ψ)
    (hΦ : YMem D D.wt B (n + 1) Φ) :
    YMem D D.wt (2 ^ n * (D.ell⁻¹ * A) * (D.ell⁻¹ * B) + 2 ^ n * (D.ell⁻¹ * A) * (D.ell⁻¹ * B)) n
      (brA Ψ Φ) :=
  ((hΨ.dd_a 1).mul_wt (hΦ.dd_a 0)).neg.add ((hΨ.dd_a 0).mul_wt (hΦ.dd_a 1))

/-- Class of the slow second-order operator with coefficients in `TMem`. -/
theorem YMem.DeltaM {D : Frame} {A Ac : ℝ} {n : ℕ} {Ψ : P3 → ℝ} {Cm : Fin 2 → Fin 2 → ℝ → ℝ}
    (hCm : ∀ k l, TMem D (fun _ ↦ 1) Ac n (Cm k l))
    (hAc : 0 ≤ Ac) (hΨ : YMem D D.wt A (n + 2) Ψ) :
    YMem D D.wt (∑ _ : Fin 2, ∑ _ : Fin 2, 2 ^ n * Ac * (D.ell⁻¹ * (D.ell⁻¹ * A))) n
      (DeltaM Cm Ψ) := by
  have hA0 : 0 ≤ A := hΨ.amp_nonneg D.weight_wt
  have hl0 := D.ell_pos
  refine YMem.sum Finset.univ _ _ (fun t ht ↦ D.wt_nonneg ht) (fun k _ ↦ Finset.sum_nonneg
    (fun l _ ↦ by positivity)) (fun k _ ↦ ?_)
  refine YMem.sum Finset.univ _ _ (fun t ht ↦ D.wt_nonneg ht)
      (fun l _ ↦ by positivity) (fun l _ ↦ ?_)
  exact (hCm k l).toYBnd (fun _ _ ↦ zero_le_one) hAc |>.sharp_mul_wt ((hΨ.dd_a l).dd_a k) hAc

/-- A continuous linear map has constant derivative along each letter. -/
theorem iter_clm_single (L : P3 →L[ℝ] ℝ) (m : Ltr) : iter [m] (L : P3 → ℝ) = fun _ ↦ L m.vec := by
  funext x; simp [dd, ContinuousLinearMap.fderiv]

/-- The slow coordinate `x ↦ a_l` as a continuous linear map. -/
@[expose] def coordL (l : Fin 2) : P3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj l).comp
    ((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2)))

/-- `coordL l` evaluates to the `l`-th slow coordinate. -/
@[simp] theorem coordL_apply (l : Fin 2) (x : P3) : coordL l x = x.2.2 l := by rfl

/-- Class of the spatial derivative `Xi` of a level function, for `ζ` and `M⁻¹` in `TMem`. -/
theorem YMem.Xi {D : Frame} {A : ℝ} {n : ℕ} {Φ : P3 → ℝ} {N Az Am : ℝ} {zeta : Fin 2 → ℝ → ℝ}
    {Minv : Fin 2 → Fin 2 → ℝ → ℝ}
    (hz : ∀ i, TMem D (fun _ ↦ 1) Az n (zeta i)) (hM : ∀ k i, TMem D (fun _ ↦ 1) Am n (Minv k i))
    (hAz : 0 ≤ Az) (hAm : 0 ≤ Am) (h : YMem D (fun _ ↦ 1) A (n + 1) Φ) (i : Fin 2) :
    YMem D (fun _ ↦ 1) (|N| * (2 ^ n * Az * A)
      + (2 ^ n * Am * (D.ell⁻¹ * A) + 2 ^ n * Am * (D.ell⁻¹ * A))) n (Xi N zeta Minv i Φ) := by
  have h1 := ((hz i).toYBnd (fun _ _ ↦ zero_le_one) hAz).sharp_mul_sharp h.dd_s hAz |>.const_mul N
  have h2 := ((hM 0 i).toYBnd (fun _ _ ↦ zero_le_one) hAm).sharp_mul_sharp (h.dd_a 0) hAm
  have h3 := ((hM 1 i).toYBnd (fun _ _ ↦ zero_le_one) hAm).sharp_mul_sharp (h.dd_a 1) hAm
  have := h1.add (h2.add h3)
  have hfun : CascadeClasses.Xi N zeta Minv i Φ = fun x ↦ N * (tlift (zeta i) x * dd Ltr.s.vec Φ x)
      + (tlift (Minv 0 i) x * dd (Ltr.a 0).vec Φ x + tlift (Minv 1 i) x *
        dd (Ltr.a 1).vec Φ x) := by
    funext x; simp only [CascadeClasses.Xi, tlift, Fin.sum_univ_two]; ring
  rw [hfun]
  exact this

/-- Retargeting the amplitude: from `A = T b` with `b ≤ 1` to amplitude `T`. -/
theorem YMem.retarget {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} {T b : ℝ}
    (h : YMem D ρ A n φ) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (heq : A = T * b)
    (hb : b ≤ 1) (hT : 0 ≤ T) : YMem D ρ T n φ :=
  h.mono hρ (by rw [heq]; nlinarith) le_rfl

/-- The slow second-order operator with the amplitude simplified to `4 · 2^n A_c ℓ^(-2) A`. -/
theorem YMem.DeltaM' {D : Frame} {A Ac : ℝ} {n : ℕ} {Ψ : P3 → ℝ} {Cm : Fin 2 → Fin 2 → ℝ → ℝ}
    (hCm : ∀ k l, TMem D (fun _ ↦ 1) Ac n (Cm k l))
    (hAc : 0 ≤ Ac) (hΨ : YMem D D.wt A (n + 2) Ψ) :
    YMem D D.wt (4 * 2 ^ n * Ac * D.ell⁻¹ ^ 2 * A) n (CascadeClasses.DeltaM Cm Ψ) := by
  refine (hΨ.DeltaM hCm hAc).mono (fun t ht ↦ D.wt_nonneg ht) (le_of_eq ?_) le_rfl
  simp only [Fin.sum_univ_two]; ring

/-- The slow Poisson bracket with the amplitude simplified to `2 · 2^n ℓ^(-2) A B`. -/
theorem YMem.brA' {D : Frame} {A B : ℝ} {n : ℕ} {Ψ Φ : P3 → ℝ} (hΨ : YMem D D.wt A (n + 1) Ψ)
    (hΦ : YMem D D.wt B (n + 1) Φ) :
    YMem D D.wt (2 * 2 ^ n * D.ell⁻¹ ^ 2 * A * B) n (CascadeClasses.brA Ψ Φ) := by
  refine (hΨ.brA hΦ).mono (fun t ht ↦ D.wt_nonneg ht) (le_of_eq ?_) le_rfl
  ring

/-- The phase bracket for a unit direction, with amplitude `2 sqrt 2 · 2^n ℓ⁻¹ A B`. -/
theorem YMem.Js_unit (S : Scales) {A B : ℝ} {n : ℕ} {Ψ Φ : P3 → ℝ}
    (hΨ : YMem S.toFrame S.wt A (n + 1) Ψ) (hΦ : YMem S.toFrame S.wt B (n + 1) Φ) :
    YMem S.toFrame S.wt (2 * Real.sqrt 2 * 2 ^ n * S.ell⁻¹ * A * B) n
      (CascadeClasses.Js S.p Ψ Φ) := by
  have hA := hΨ.amp_nonneg S.toFrame.weight_wt
  have hB := hΦ.amp_nonneg S.toFrame.weight_wt
  refine (hΨ.Js hΦ S.p).mono (fun t ht ↦ S.toFrame.wt_nonneg ht) ?_ le_rfl
  have hs := S.abs_p_sum_le
  have hl := S.ellInv_pos.le
  calc 2 ^ n * A * ((|S.p 1| + |S.p 0|) * S.ell⁻¹ * B) +
        2 ^ n * B * ((|S.p 1| + |S.p 0|) * S.ell⁻¹ * A)
      = 2 * (|S.p 1| + |S.p 0|) * (2 ^ n * S.ell⁻¹ * A * B) := by ring
    _ ≤ 2 * Real.sqrt 2 * (2 ^ n * S.ell⁻¹ * A * B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * Real.sqrt 2 * 2 ^ n * S.ell⁻¹ * A * B := by ring

end OpRules


section Support

/-- `φ` vanishes at every point with `|a| > ℓ`, outside the tube of radius `ℓ`. -/
@[expose]
def OffTube (ℓ : ℝ) {E : Type*} [Zero E] (φ : P3 → E) : Prop := ∀ x : P3, ℓ < ‖x.2.2‖ → φ x = 0

/-- The region `|a| > ℓ` outside the tube is open. -/
private theorem isOpen_offTube (ℓ : ℝ) : IsOpen {x : P3 | ℓ < ‖x.2.2‖} :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))

namespace OffTube

variable {ℓ : ℝ}

/-- Zero vanishes outside the tube. -/
theorem zero (ℓ : ℝ) : OffTube ℓ (fun _ ↦ (0 : ℝ)) := fun _ _ ↦ rfl

/-- Vanishing outside the tube is closed under sums. -/
theorem add {φ ψ : P3 → ℝ} (hφ : OffTube ℓ φ) (hψ : OffTube ℓ ψ) :
    OffTube ℓ (fun x ↦ φ x + ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, hψ x hx, add_zero]

/-- Vanishing outside the tube is closed under differences. -/
theorem sub {φ ψ : P3 → ℝ} (hφ : OffTube ℓ φ) (hψ : OffTube ℓ ψ) :
    OffTube ℓ (fun x ↦ φ x - ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, hψ x hx, sub_zero]

/-- Vanishing outside the tube is closed under negation. -/
theorem neg {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (fun x ↦ -φ x) :=
  fun x hx ↦ by simp only [hφ x hx, neg_zero]

/-- A product vanishes outside the tube when its left factor does. -/
theorem mul_left {φ : P3 → ℝ} (hφ : OffTube ℓ φ) (ψ : P3 → ℝ) : OffTube ℓ (fun x ↦ φ x * ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, zero_mul]

/-- A product vanishes outside the tube when its right factor does. -/
theorem mul_right {ψ : P3 → ℝ} (hψ : OffTube ℓ ψ) (φ : P3 → ℝ) : OffTube ℓ (fun x ↦ φ x * ψ x) :=
  fun x hx ↦ by simp only [hψ x hx, mul_zero]

/-- Vanishing outside the tube is closed under constant multiples. -/
theorem const_mul {φ : P3 → ℝ} (hφ : OffTube ℓ φ) (c : ℝ) : OffTube ℓ (fun x ↦ c * φ x) :=
  fun x hx ↦ by simp only [hφ x hx, mul_zero]

/-- Vanishing outside the tube survives a factor of time on the left. -/
theorem tcoef_mul (c : ℝ → ℝ) {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (fun x ↦ c x.1 * φ x) :=
  fun x hx ↦ by simp only [hφ x hx, mul_zero]

/-- Vanishing outside the tube survives a factor of time on the right. -/
theorem mul_tcoef (c : ℝ → ℝ) {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (fun x ↦ φ x * c x.1) :=
  fun x hx ↦ by simp only [hφ x hx, zero_mul]

/-- Vanishing outside the tube is closed under finite sums. -/
theorem fsum {ι : Type*} (s : Finset ι) {φ : ι → P3 → ℝ} (h : ∀ i ∈ s, OffTube ℓ (φ i)) :
    OffTube ℓ (fun x ↦ ∑ i ∈ s, φ i x) :=
  fun x hx ↦ Finset.sum_eq_zero (fun i hi ↦ h i hi x hx)

/-- Vanishing outside the tube passes to directional derivatives, the outside being open. -/
theorem dd {φ : P3 → ℝ} (hφ : OffTube ℓ φ) (v : P3) : OffTube ℓ (CascadeClasses.dd v φ) :=
  fun x hx ↦ by rw [dd_congr (isOpen_offTube ℓ) (fun y hy ↦ hφ y hy) v hx, dd_const]

/-- Vanishing outside the tube passes to the phase mean. -/
theorem smean {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (CascadeClasses.smean φ) :=
  fun _ hx ↦ smean_eq_zero_of (fun _ ↦ hφ _ hx)

/-- Vanishing outside the tube passes to the phase antiderivative. -/
theorem sAnti {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (CascadeClasses.sAnti φ) :=
  fun _ hx ↦ sAnti_eq_zero_of (fun _ ↦ hφ _ hx)

/-- Vanishing outside the tube passes to the part of zero phase mean. -/
theorem Pne {φ : P3 → ℝ} (hφ : OffTube ℓ φ) : OffTube ℓ (CascadeClasses.Pne φ) :=
  fun x hx ↦ by simp only [CascadeClasses.Pne, hφ x hx, hφ.smean x hx, sub_zero]

/-- The Jacobian of two functions that vanish outside the tube vanishes there. -/
theorem Js {Ψ Φ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) (hΦ : OffTube ℓ Φ) (p : R2) :
    OffTube ℓ (CascadeClasses.Js p Ψ Φ) :=
  ((hΨ.dd _).mul_left _).sub ((hΦ.dd _).mul_left _)

/-- The bracket with a first argument that vanishes outside the tube vanishes there. -/
theorem brA {Ψ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) (Φ : P3 → ℝ) : OffTube ℓ (CascadeClasses.brA Ψ Φ) :=
  ((hΨ.dd _).mul_left _).neg.add ((hΨ.dd _).mul_left _)

/-- `D1 cp` keeps vanishing outside the tube. -/
theorem D1 (cp : Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) :
    OffTube ℓ (CascadeClasses.D1 cp Ψ) :=
  ((tcoef_mul (cp 0) ((hΨ.dd _).dd _)).add (tcoef_mul (cp 1) ((hΨ.dd _).dd _))).const_mul 2

/-- `DeltaM Cm` keeps vanishing outside the tube. -/
theorem DeltaM (Cm : Fin 2 → Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ} (hΨ : OffTube ℓ Ψ) :
    OffTube ℓ (CascadeClasses.DeltaM Cm Ψ) :=
  fsum _ (fun k _ ↦ fsum _ (fun l _ ↦ tcoef_mul (Cm k l) ((hΨ.dd _).dd _)))

end OffTube


/-- `φ` vanishes at all times up to `tin`, before the planting time. -/
@[expose] def Early (tin : ℝ) (φ : P3 → ℝ) : Prop := ∀ x : P3, x.1 ≤ tin → φ x = 0

namespace Early

variable {tin : ℝ}

/-- Zero vanishes before planting. -/
theorem zero (tin : ℝ) : Early tin (fun _ ↦ (0 : ℝ)) := fun _ _ ↦ rfl

/-- Vanishing before planting is closed under sums. -/
theorem add {φ ψ : P3 → ℝ} (hφ : Early tin φ) (hψ : Early tin ψ) : Early tin (fun x ↦ φ x + ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, hψ x hx, add_zero]

/-- Vanishing before planting is closed under differences. -/
theorem sub {φ ψ : P3 → ℝ} (hφ : Early tin φ) (hψ : Early tin ψ) : Early tin (fun x ↦ φ x - ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, hψ x hx, sub_zero]

/-- Vanishing before planting is closed under negation. -/
theorem neg {φ : P3 → ℝ} (hφ : Early tin φ) : Early tin (fun x ↦ -φ x) :=
  fun x hx ↦ by simp only [hφ x hx, neg_zero]

/-- A product vanishes before planting when its left factor does. -/
theorem mul_left {φ : P3 → ℝ} (hφ : Early tin φ) (ψ : P3 → ℝ) : Early tin (fun x ↦ φ x * ψ x) :=
  fun x hx ↦ by simp only [hφ x hx, zero_mul]

/-- A product vanishes before planting when its right factor does. -/
theorem mul_right {ψ : P3 → ℝ} (hψ : Early tin ψ) (φ : P3 → ℝ) : Early tin (fun x ↦ φ x * ψ x) :=
  fun x hx ↦ by simp only [hψ x hx, mul_zero]

/-- Vanishing before planting is closed under finite sums. -/
theorem fsum {ι : Type*} (s : Finset ι) {φ : ι → P3 → ℝ} (h : ∀ i ∈ s, Early tin (φ i)) :
    Early tin (fun x ↦ ∑ i ∈ s, φ i x) :=
  fun x hx ↦ Finset.sum_eq_zero (fun i hi ↦ h i hi x hx)

/-- Vanishing before planting passes to directional derivatives. -/
theorem dd {φ : P3 → ℝ} (hφ : Early tin φ) (v : P3) : Early tin (CascadeClasses.dd v φ) := by
  intro x hx
  by_cases hd : DifferentiableAt ℝ φ x
  · simp [CascadeClasses.dd, fderiv_eq_zero_of_early hx hd hφ]
  · simp [CascadeClasses.dd, fderiv_zero_of_not_differentiableAt hd]

/-- Vanishing before planting passes to iterated derivatives along any word. -/
theorem iter {φ : P3 → ℝ} (hφ : Early tin φ) : ∀ w : List Ltr, Early tin (CascadeClasses.iter w φ)
  | [] => hφ
  | l :: w => (hφ.iter w).dd l.vec

/-- Vanishing before planting passes to the phase mean. -/
theorem smean {φ : P3 → ℝ} (hφ : Early tin φ) : Early tin (CascadeClasses.smean φ) :=
  fun _ hx ↦ smean_eq_zero_of (fun _ ↦ hφ _ hx)

/-- Vanishing before planting passes to the phase antiderivative. -/
theorem sAnti {φ : P3 → ℝ} (hφ : Early tin φ) : Early tin (CascadeClasses.sAnti φ) :=
  fun _ hx ↦ sAnti_eq_zero_of (fun _ ↦ hφ _ hx)

/-- Vanishing before planting passes to the part of zero phase mean. -/
theorem Pne {φ : P3 → ℝ} (hφ : Early tin φ) : Early tin (CascadeClasses.Pne φ) :=
  fun x hx ↦ by simp only [CascadeClasses.Pne, hφ x hx, hφ.smean x hx, sub_zero]

/-- The Jacobian of two functions that vanish before planting vanishes then. -/
theorem Js {Ψ Φ : P3 → ℝ} (hΨ : Early tin Ψ) (hΦ : Early tin Φ) (p : R2) :
    Early tin (CascadeClasses.Js p Ψ Φ) :=
  ((hΨ.dd _).mul_left _).sub ((hΦ.dd _).mul_left _)

/-- The bracket with a first argument that vanishes before planting vanishes then. -/
theorem brA {Ψ : P3 → ℝ} (hΨ : Early tin Ψ) (Φ : P3 → ℝ) : Early tin (CascadeClasses.brA Ψ Φ) :=
  ((hΨ.dd _).mul_left _).neg.add ((hΨ.dd _).mul_left _)

/-- `D1 cp` keeps vanishing before planting. -/
theorem D1 (cp : Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ} (hΨ : Early tin Ψ) :
    Early tin (CascadeClasses.D1 cp Ψ) :=
  ((((hΨ.dd _).dd _).mul_right _).add (((hΨ.dd _).dd _).mul_right _)).mul_right _

/-- `DeltaM Cm` keeps vanishing before planting. -/
theorem DeltaM (Cm : Fin 2 → Fin 2 → ℝ → ℝ) {Ψ : P3 → ℝ} (hΨ : Early tin Ψ) :
    Early tin (CascadeClasses.DeltaM Cm Ψ) :=
  fsum _ (fun _ _ ↦ fsum _ (fun _ _ ↦ ((hΨ.dd _).dd _).mul_right _))

end Early

end Support

end AffineCore.CascadeClasses
