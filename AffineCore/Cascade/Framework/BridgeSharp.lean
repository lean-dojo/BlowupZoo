/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients
import BoussinesqBlowup.Hypotheses

public import AffineCore.Cascade.Framework.Exit

/-!
# Bounds for the exit operators

Class bounds for the exit operators with weight `1`. Multiplying by a slow coordinate `a_l` costs
`(n + 1) ℓ` (`YMem.mul_coord_sharp`), so the transport term of `X0` and `X0` itself map level
functions of order `n + 1` to order `n` (`YMem.X0_sharp`). Each exit operator costs at most
`KXsh = max (KXi, KX0sh)` (`op_mem_sharp`), a word of `m` of them costs `KXsh^m`
(`iterX_mem_sharp`), and in physical variables `|Φ_γ(t, x)| ≤ KXsh^m A` for the iterated derivative
along `γ` (`natural_iterX_bound_sharp`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The derivative of the slow coordinate `a_l` along a letter is the letter's slow component. -/
private theorem dd_coord (l : Fin 2) (m : Ltr) (x : P3) :
    dd m.vec (fun y : P3 ↦ y.2.2 l) x = m.vec.2.2 l := by
  have hfun : (fun y : P3 ↦ y.2.2 l) = (coordL l : P3 → ℝ) :=
    funext (fun y ↦ (coordL_apply l y).symm)
  rw [hfun, ← iter_single, iter_clm_single]
  rfl

/-- The slow component of a letter is at most `ℓ` times its cost. -/
private theorem abs_vec_coord_le (D : Frame) (l : Fin 2) (m : Ltr) :
    |m.vec.2.2 l| ≤ D.ell * D.lcost m := by
  have hl0 := D.ell_pos
  have hp0 := D.piL_pos
  cases m with
  | t => simp only [Ltr.vec, PiLp.zero_apply, abs_zero, Frame.lcost_t, ge_iff_le]; positivity
  | s => simp only [Ltr.vec, PiLp.zero_apply, abs_zero, Frame.lcost_s, mul_one, ge_iff_le];
          exact D.ell_pos.le
  | a k =>
    simp only [Ltr.vec_a_snd_snd, BoussinesqBlowup.e, Frame.lcost_a]
    rw [mul_inv_cancel₀ D.ell_pos.ne']
    by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl]

/-- Slow coordinates are smooth. -/
private theorem contDiffOn_coord {U : Set P3} (l : Fin 2) :
    ContDiffOn ℝ ∞ (fun y : P3 ↦ y.2.2 l) U :=
  ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn

/-- Derivatives of `a_l ψ` along a word are bounded by `(|w| + 1) ℓ A ρ wcost w` on the tube, for
`ψ` bounded with amplitude `A`. -/
private theorem iter_coord_mul_le {D : Frame} {ρ : ℝ → ℝ} (l : Fin 2) :
    ∀ (w : List Ltr) {A : ℝ} {n : ℕ} {ψ : P3 → ℝ}, YBnd D ρ A n ψ → 0 ≤ A → w.length ≤ n →
      ∀ x : P3, x.1 ∈ D.I → ‖x.2.2‖ ≤ D.ell →
        |iter w (fun y : P3 ↦ y.2.2 l * ψ y) x|
          ≤ ((w.length : ℝ) + 1) * D.ell * A * ρ x.1 * D.wcost w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro A n ψ hψ _ _ x hx ha
    have h1 : |x.2.2 l| ≤ D.ell := (BoussinesqBlowup.abs_apply_le_norm x.2.2 l).trans ha
    have h2 := hψ.bound [] (by simp) x hx ha
    simp only [iter_nil, Frame.wcost_nil, mul_one] at h2
    simp only [iter_nil, List.length_nil, Nat.cast_zero, zero_add, one_mul, Frame.wcost_nil,
      mul_one, abs_mul]
    calc |x.2.2 l| * |ψ x| ≤ D.ell * (A * ρ x.1) := mul_le_mul h1 h2 (abs_nonneg _) D.ell_pos.le
      _ = D.ell * A * ρ x.1 := by ring
  | append_singleton w m ih =>
    intro A n ψ hψ hA hw x hx ha
    rw [List.length_append, List.length_singleton] at hw
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hψ' : YBnd D ρ (D.lcost m * A) n' (dd m.vec ψ) := hψ.ddl m
    have hU := D.isOpen_slab
    have hxU : x ∈ D.slab := D.mem_slab_of_I hx
    have hc : ContDiffOn ℝ ∞ (fun y : P3 ↦ y.2.2 l) D.slab := contDiffOn_coord l
    have hdψ : ContDiffOn ℝ ∞ (dd m.vec ψ) D.slab := contDiffOn_dd hU hψ.smooth _
    have hcψ : ContDiffOn ℝ ∞ (fun y : P3 ↦ y.2.2 l * dd m.vec ψ y) D.slab := hc.mul hdψ
    have hsψ : ContDiffOn ℝ ∞ (fun y : P3 ↦ m.vec.2.2 l • ψ y) D.slab :=
      hψ.smooth.const_smul (m.vec.2.2 l)
    have hsplit : EqOn (dd m.vec (fun y : P3 ↦ y.2.2 l * ψ y))
        ((fun y : P3 ↦ y.2.2 l * dd m.vec ψ y) + fun y : P3 ↦ m.vec.2.2 l • ψ y) D.slab := by
      intro y hy
      have e := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) (differentiableAt_of_contDiffOn hU hc hy)
        (differentiableAt_of_contDiffOn hU hψ.smooth hy) m.vec
      simp only [ContinuousLinearMap.mul_apply'] at e
      rw [e, dd_coord]
      simp only [Pi.add_apply, smul_eq_mul]
      ring
    rw [iter_append_single, iter_congr hU hsplit w hxU, iter_add hU hcψ hsψ w hxU, Pi.add_apply,
      iter_const_smul hU hψ.smooth _ w hxU]
    have b1 := ih hψ' (mul_nonneg (D.lcost_nonneg m) hA) (by omega) x hx ha
    have b2 := hψ.bound w (by omega) x hx ha
    have hv := abs_vec_coord_le D l m
    calc |iter w (fun y : P3 ↦ y.2.2 l * dd m.vec ψ y) x + m.vec.2.2 l • iter w ψ x|
        ≤ |iter w (fun y : P3 ↦ y.2.2 l * dd m.vec ψ y) x| + |m.vec.2.2 l| * |iter w ψ x| := by
          rw [smul_eq_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ((w.length : ℝ) + 1) * D.ell * (D.lcost m * A) * ρ x.1 * D.wcost w
            + D.ell * D.lcost m * (A * ρ x.1 * D.wcost w) :=
          add_le_add b1
            (mul_le_mul hv b2 (abs_nonneg _) (mul_nonneg D.ell_pos.le (D.lcost_nonneg m)))
      _ = (((w ++ [m]).length : ℝ) + 1) * D.ell * A * ρ x.1 * D.wcost (w ++ [m]) := by
          rw [D.wcost_append, List.length_append, List.length_singleton,
            show [m] = m :: [] from rfl, D.wcost_cons, D.wcost_nil]
          push_cast
          ring

/-- `a_l φ` is bounded with amplitude `(n + 1) ℓ A`. -/
private theorem YBnd.mul_coord_sharp {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YBnd D ρ A n φ) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : 0 ≤ A) (l : Fin 2) :
    YBnd D ρ (((n : ℝ) + 1) * D.ell * A) n (fun x : P3 ↦ x.2.2 l * φ x) where
  smooth := (contDiffOn_coord l).mul h.smooth
  periodic x := by
    change (x + sPer).2.2 l * φ (x + sPer) = x.2.2 l * φ x
    rw [h.periodic x]
    simp [sPer]
  bound w hw x hx ha := by
    refine (iter_coord_mul_le l w h hA hw x hx ha).trans ?_
    have hw' : (w.length : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hw
    have h0 : 0 ≤ D.ell * A * ρ x.1 * D.wcost w :=
      mul_nonneg (mul_nonneg (mul_nonneg D.ell_pos.le hA) (hρ _ hx)) (D.wcost_nonneg w)
    calc ((w.length : ℝ) + 1) * D.ell * A * ρ x.1 * D.wcost w
        = ((w.length : ℝ) + 1) * (D.ell * A * ρ x.1 * D.wcost w) := by ring
      _ ≤ ((n : ℝ) + 1) * (D.ell * A * ρ x.1 * D.wcost w) := mul_le_mul_of_nonneg_right hw' h0
      _ = ((n : ℝ) + 1) * D.ell * A * ρ x.1 * D.wcost w := by ring

/-- `a_l φ` is a level function with amplitude `(n + 1) ℓ A`. -/
private theorem YMem.mul_coord_sharp {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A n φ) (hρ : D.Weight ρ) (l : Fin 2) :
    YMem D ρ (((n : ℝ) + 1) * D.ell * A) n (fun x : P3 ↦ x.2.2 l * φ x) :=
  ⟨h.toYBnd.mul_coord_sharp (fun t ht ↦ hρ.nonneg ht) (h.amp_nonneg hρ) l,
    fun x hx ↦ by simp [h.suppA x hx], fun x hx ↦ by simp [h.vanish x hx]⟩

/-- The transport term `a_l (N p_k ∂_s Φ + ∂_{a_k} Φ)` of `X0` is a level function of order `n`. -/
private theorem YMem.transportTerm_sharp {D : Frame} {A : ℝ} {n : ℕ} {Φ : P3 → ℝ} {N : ℝ} (p : R2)
    (h : YMem D (fun _ ↦ 1) A (n + 1) Φ) (k l : Fin 2) :
    YMem D (fun _ ↦ 1) (((n : ℝ) + 1) * D.ell * (|N * p k| * A + D.ell⁻¹ * A)) n
      (fun x ↦ x.2.2 l * (N * p k * dd Ltr.s.vec Φ x + dd (Ltr.a k).vec Φ x)) :=
  ((h.dd_s.const_mul (N * p k)).add (h.dd_a k)).mul_coord_sharp D.weight_one l

/-- `X0` maps a level function of order `n + 1` to one of order `n` with explicit amplitude. -/
private theorem YMem.X0_sharp {D : Frame} {A : ℝ} {n : ℕ} {Φ : P3 → ℝ} {N Ae : ℝ} (p : R2)
    {Emat : Fin 2 → Fin 2 → ℝ → ℝ} (hE : ∀ k l, TMem D (fun _ ↦ 1) Ae n (Emat k l)) (hAe : 0 ≤ Ae)
    (h : YMem D (fun _ ↦ 1) A (n + 1) Φ) :
    YMem D (fun _ ↦ 1) (D.piL * A + ∑ k : Fin 2, ∑ _l : Fin 2,
      2 ^ n * Ae * (((n : ℝ) + 1) * D.ell * (|N * p k| * A + D.ell⁻¹ * A))) n
      (CascadeClasses.X0 N p Emat Φ) := by
  have hA := h.amp_nonneg D.weight_one
  have hl0 := D.ell_pos
  have hterm : ∀ k l, YMem D (fun _ ↦ 1)
      (2 ^ n * Ae * (((n : ℝ) + 1) * D.ell * (|N * p k| * A + D.ell⁻¹ * A))) n
      (fun x ↦ Emat k l x.1
        * (x.2.2 l * (N * p k * dd Ltr.s.vec Φ x + dd (Ltr.a k).vec Φ x))) := by
    intro k l
    exact ((hE k l).toYBnd (fun _ _ ↦ zero_le_one) hAe).sharp_mul_sharp
      (h.transportTerm_sharp p k l) hAe
  have hsum := YMem.sum Finset.univ _ _ (fun _ _ ↦ zero_le_one)
    (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ by positivity))
    (fun k _ ↦ YMem.sum Finset.univ _ _ (fun _ _ ↦ zero_le_one) (fun l _ ↦ by positivity)
      (fun l _ ↦ hterm k l))
  have := h.dd_t.sub hsum
  have hfun : CascadeClasses.X0 N p Emat Φ = fun x ↦ dd Ltr.t.vec Φ x
      - ∑ k : Fin 2, ∑ l : Fin 2,
          Emat k l x.1 * (x.2.2 l * (N * p k * dd Ltr.s.vec Φ x + dd (Ltr.a k).vec Φ x)) := rfl
  rw [hfun]
  exact this

end AffineCore.CascadeClasses

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace XData

/-- The amplitude factor of `X0` at the top order `nmax`. -/
@[expose]
def KX0sh {D : Frame} {nmax : ℕ} (X : XData D nmax) : ℝ := D.piL + ∑ k : Fin 2, ∑ _l : Fin 2,
  2 ^ (nmax - 1) * X.Ae * ((nmax : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))

/-- The amplitude factor of one exit operator: the larger of `KXi` and `KX0sh`. -/
@[expose] def KXsh {D : Frame} {nmax : ℕ} (X : XData D nmax) : ℝ := max X.KXi X.KX0sh

/-- `KXsh ≥ 0`. -/
theorem KXsh_nonneg {D : Frame} {nmax : ℕ} (X : XData D nmax) : 0 ≤ X.KXsh :=
  X.KXi_nonneg.trans (le_max_left _ _)

/-- Each exit operator maps level functions of order `m + 1 ≤ nmax` to order `m` at the cost
`KXsh`. -/
private theorem op_mem_sharp {D : Frame} {nmax : ℕ} (X : XData D nmax) {A : ℝ} {m : ℕ} {Φ : P3 → ℝ}
    (hm : m + 1 ≤ nmax) (h : YMem D (fun _ ↦ 1) A (m + 1) Φ) (l : XLtr) :
    YMem D (fun _ ↦ 1) (X.KXsh * A) m (X.op l Φ) := by
  have hA := h.amp_nonneg D.weight_one
  have hl0 := D.ell_pos
  cases l with
  | sp i =>
      have h2m : (2 : ℝ) ^ m ≤ 2 ^ nmax := pow_le_pow_right₀ (by norm_num) (by omega)
      have hz : ∀ i, TMem D (fun _ ↦ 1) X.Az m (X.zeta i) := fun i ↦
        (X.zeta_mem i).mono (fun _ _ ↦ zero_le_one) le_rfl (by omega)
      have hM : ∀ k i, TMem D (fun _ ↦ 1) X.Am m (X.Minv k i) := fun k i ↦
        (X.Minv_mem k i).mono (fun _ _ ↦ zero_le_one) le_rfl (by omega)
      have := YMem.Xi (N := X.N) hz hM X.Az_nonneg X.Am_nonneg h i
      refine this.mono (fun _ _ ↦ zero_le_one) ?_ le_rfl
      have hAz := X.Az_nonneg; have hAm := X.Am_nonneg
      calc |X.N| * (2 ^ m * X.Az * A)
            + (2 ^ m * X.Am * (D.ell⁻¹ * A) + 2 ^ m * X.Am * (D.ell⁻¹ * A))
          ≤ |X.N| * (2 ^ nmax * X.Az * A)
            + (2 ^ nmax * X.Am * (D.ell⁻¹ * A) + 2 ^ nmax * X.Am * (D.ell⁻¹ * A)) := by
            gcongr
        _ = X.KXi * A := by unfold KXi; ring
        _ ≤ X.KXsh * A := mul_le_mul_of_nonneg_right (le_max_left _ _) hA
  | zero =>
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ (nmax - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm1 : (m : ℝ) + 1 ≤ (nmax : ℝ) := by exact_mod_cast hm
    have hE : ∀ k l, TMem D (fun _ ↦ 1) X.Ae m (X.Emat k l) := fun k l ↦
      (X.Emat_mem k l).mono (fun _ _ ↦ zero_le_one) le_rfl (by omega)
    have := YMem.X0_sharp (N := X.N) X.p hE X.Ae_nonneg h
    refine this.mono (fun _ _ ↦ zero_le_one) ?_ le_rfl
    have hAe := X.Ae_nonneg
    calc D.piL * A + ∑ k : Fin 2, ∑ l : Fin 2,
          2 ^ m * X.Ae * (((m : ℝ) + 1) * D.ell * (|X.N * X.p k| * A + D.ell⁻¹ * A))
        ≤ D.piL * A + ∑ k : Fin 2, ∑ l : Fin 2,
          2 ^ (nmax - 1) * X.Ae * ((nmax : ℝ) * D.ell * (|X.N * X.p k| * A + D.ell⁻¹ * A)) := by
          gcongr
      _ = X.KX0sh * A := by
          unfold KX0sh
          rw [add_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro l _
          ring
      _ ≤ X.KXsh * A := mul_le_mul_of_nonneg_right (le_max_right _ _) hA

/-- A word of `|γ|` exit operators costs `KXsh^|γ|`. -/
theorem iterX_mem_sharp {D : Frame} {nmax : ℕ} (X : XData D nmax) {A : ℝ} {Φ : P3 → ℝ} :
    ∀ (γ : List XLtr) (m : ℕ), m + γ.length ≤ nmax → YMem D (fun _ ↦ 1) A (m + γ.length) Φ →
      YMem D (fun _ ↦ 1) (X.KXsh ^ γ.length * A) m (X.iterX γ Φ)
  | [], m, _, h => by simpa [iterX] using h
  | l :: γ, m, hm, h => by
    have hlen : (l :: γ).length = γ.length + 1 := rfl
    have h' : YMem D (fun _ ↦ 1) A ((m + 1) + γ.length) Φ := by grind
    have h1 : YMem D (fun _ ↦ 1) (X.KXsh ^ γ.length * A) (m + 1) (X.iterX γ Φ) :=
      iterX_mem_sharp X γ (m + 1) (by rw [hlen] at hm; omega) h'
    have h2 := X.op_mem_sharp (by rw [hlen] at hm; omega) h1 l
    rw [hlen, pow_succ]
    have : X.KXsh ^ γ.length * X.KXsh * A = X.KXsh * (X.KXsh ^ γ.length * A) := by ring
    rw [this]
    exact h2

/-- In physical variables the iterated exit derivative of a level function along a word of length
`m` is bounded by `KXsh^m A` on `[t_in, T_*) × R2`. -/
theorem natural_iterX_bound_sharp {D : Frame} {nmax : ℕ} (X : XData D nmax) {A : ℝ} {Φ : P3 → ℝ}
    {m k : ℕ} (hmk : k + m ≤ nmax) (h : YMem D (fun _ ↦ 1) A (k + m) Φ) (γ : List XLtr)
    (hγ : γ.length = m) (zeta' : ℝ → R2) (Minv' : ℝ → (R2 →L[ℝ] R2)) :
    ∀ t ∈ D.I, ∀ x : R2, |natural X.N zeta' Minv' (X.iterX γ Φ) (t, x)| ≤ X.KXsh ^ m * A := by
  intro t ht x
  subst hγ
  have hmem := X.iterX_mem_sharp γ k hmk h
  have := hmem.bound_all D.weight_one [] (Nat.zero_le _)
    ((t, X.N * inner ℝ (zeta' t) x, Minv' t x) : P3) ht
  simpa [natural, Frame.wcost] using this

end XData

end AffineCore.Framework.Cascade
