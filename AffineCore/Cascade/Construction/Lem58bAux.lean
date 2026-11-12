/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients
import Mathlib.Analysis.Calculus.Deriv.Prod

public import AffineCore.Cascade.Framework.BridgeSharpSIndep
public import AffineCore.Design.Statement.Planar
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The lift bound behind Lemma 5.8 (b)

A function `G` on the cascade variables lifts to space as
`liftF G (t, x) = G(t, N ⟨p, Minv x⟩, Minv x)`. Each space or time derivative of the lift is the
lift of an operator of the framework's `XData` applied to `G` (`pd_liftF`, `hasDerivAt_liftF`,
`iterPartial_liftF`, `iterate_pdt_liftF`), so a class bound `YMem` with amplitude `A` gives mixed
partial bounds `KXsh^k A`. With the time class bounds on `N ζ`, the entries of `Minv` and of
`Minv D M`, `KXsh ≤ 𝔛_n N Π²` (`KXsh_le_frakX`), which yields the bound `(𝔛_n N Π²)^n A` on the
space-time `C^n` norm of the lift (`bound_fw`, and `bound_st` with the lift written through
`CascadeClasses.natural`), and `(𝔛_n Π²)^n A` for `G` independent of `s`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.NaturalLiftBound

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Framework.Cascade.XData PDE

/-- The constant `𝔛_n = 1 + 2^(n+1) 3^n n C³` of the lift bound. -/
@[expose] def frakXc (C : ℝ) (n : ℕ) : ℝ := 1 + 2 ^ (n + 1) * 3 ^ n * n * C ^ 3

/-- The derivative cost `KXsh` of natural coordinate data with amplitudes `Az ≤ 2 C Π`, `Am ≤ C Π`
and `Ae ≤ 3^n C³ Π²` satisfies `max 1 KXsh ≤ 𝔛_n |N| Π²`. -/
private theorem KXsh_le_frakX {D : Frame} {nmax : ℕ} (X : XData D nmax) {C : ℝ} (hC1 : 1 ≤ C)
    (hn : 1 ≤ nmax)
    (hAz : X.Az ≤ 2 * C * D.piL) (hAm : X.Am ≤ C * D.piL)
    (hAe : X.Ae ≤ 3 ^ nmax * C ^ 3 * D.piL ^ 2) (hp : ∀ k, |X.p k| ≤ 1)
    (hN : D.ell * |X.N| + 1 ≤ |X.N|) :
    max 1 X.KXsh ≤ frakXc C nmax * |X.N| * D.piL ^ 2 := by
  have hP1 : 1 ≤ D.piL := D.one_le_piL
  have hPpos := D.piL_pos
  have hl0 := D.ell_pos
  have hlP : D.ell⁻¹ ≤ D.piL := D.ellInv_le_piL
  have hN0 : 0 ≤ |X.N| := abs_nonneg _
  have hN1 : 1 ≤ |X.N| := by nlinarith [mul_nonneg hl0.le hN0]
  have hAz0 := X.Az_nonneg; have hAm0 := X.Am_nonneg; have hAe0 := X.Ae_nonneg
  have hn1 : (1 : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hn
  have hNP : 1 ≤ |X.N| * D.piL ^ 2 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hP1)
  have hbig : 0 ≤ (2 : ℝ) ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3 := by positivity
  have hx1 : 1 ≤ frakXc C nmax := by cas
  refine max_le ?_ (max_le ?_ ?_)
  · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ frakXc C nmax * (|X.N| * D.piL ^ 2) :=
          mul_le_mul hx1 hNP zero_le_one (zero_le_one.trans hx1)
      _ = frakXc C nmax * |X.N| * D.piL ^ 2 := by ring
  · have e1 : X.KXi = 2 ^ nmax * (|X.N| * X.Az + 2 * X.Am * D.ell⁻¹) := by unfold KXi; ring
    rw [e1]
    have h2 : |X.N| * X.Az + 2 * X.Am * D.ell⁻¹ ≤ 4 * C * (|X.N| * D.piL ^ 2) := by
      have a1 : |X.N| * X.Az ≤ |X.N| * (2 * C * D.piL) := mul_le_mul_of_nonneg_left hAz hN0
      have a2 : 2 * X.Am * D.ell⁻¹ ≤ 2 * (C * D.piL) * D.piL :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAm (by norm_num)) hlP (inv_nonneg.2 hl0.le)
          (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.2 hN1)
          (mul_nonneg (zero_le_one.trans hC1) (pow_nonneg hPpos.le 2)),
        mul_nonneg (sub_nonneg.2 hP1)
          (mul_nonneg hN0 (mul_nonneg (zero_le_one.trans hC1) hPpos.le))]
    have h3 : (2 : ℝ) ^ nmax * (4 * C) ≤ 2 ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3 := by
      have h31 : (4 : ℝ) * C ≤ 2 * (3 ^ nmax * (nmax : ℝ) * C ^ 3) := by
        have h3n : (3 : ℝ) ≤ 3 ^ nmax := by
          calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
            _ ≤ 3 ^ nmax := pow_le_pow_right₀ (by norm_num) hn
        have hC0 : 0 ≤ C := zero_le_one.trans hC1
        have hC3 : C ≤ C ^ 3 := by
          calc C = C * 1 * 1 := by ring
            _ ≤ C * C * C := mul_le_mul (mul_le_mul_of_nonneg_left hC1 hC0) hC1 zero_le_one
                (mul_nonneg hC0 hC0)
            _ = C ^ 3 := by ring
        have h32 : 3 * 1 * C ≤ 3 ^ nmax * (nmax : ℝ) * C ^ 3 :=
          mul_le_mul (mul_le_mul h3n hn1 zero_le_one (by positivity)) hC3 hC0 (by positivity)
        linarith
      calc (2 : ℝ) ^ nmax * (4 * C) ≤ 2 ^ nmax * (2 * (3 ^ nmax * (nmax : ℝ) * C ^ 3)) :=
            mul_le_mul_of_nonneg_left h31 (by positivity)
        _ = 2 ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3 := by rw [pow_succ]; ring
    calc (2 : ℝ) ^ nmax * (|X.N| * X.Az + 2 * X.Am * D.ell⁻¹)
        ≤ 2 ^ nmax * (4 * C * (|X.N| * D.piL ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ nmax * (4 * C) * (|X.N| * D.piL ^ 2) := by ring
      _ ≤ (2 ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3) * (|X.N| * D.piL ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hNP)
      _ ≤ (1 + 2 ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3) * (|X.N| * D.piL ^ 2) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hNP)
      _ = frakXc C nmax * |X.N| * D.piL ^ 2 := by
          unfold frakXc; ring
  · obtain ⟨n', rfl⟩ : ∃ n', nmax = n' + 1 := ⟨nmax - 1, by omega⟩
    have hpair : ∀ k : Fin 2, D.ell * (|X.N * X.p k| + D.ell⁻¹) ≤ |X.N| := fun k ↦ by
      rw [abs_mul, mul_add, mul_inv_cancel₀ hl0.ne']
      have : D.ell * (|X.N| * |X.p k|) ≤ D.ell * |X.N| := by
        have := mul_le_of_le_one_right hN0 (hp k)
        exact mul_le_mul_of_nonneg_left this hl0.le
      linarith
    have hsum : ∑ k : Fin 2, ∑ _l : Fin 2,
        (2 : ℝ) ^ (n' + 1 - 1) * X.Ae * (((n' + 1 : ℕ) : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))
          ≤ 4 * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N|) := by
      have hterm : ∀ k : Fin 2,
          (2 : ℝ) ^ (n' + 1 - 1) * X.Ae * (((n' + 1 : ℕ) : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))
            ≤ 2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N| := fun k ↦ by
        rw [Nat.add_sub_cancel]
        calc (2 : ℝ) ^ n' * X.Ae * (((n' + 1 : ℕ) : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))
            = 2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * (D.ell * (|X.N * X.p k| + D.ell⁻¹)) := by ring
          _ ≤ 2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N| :=
              mul_le_mul_of_nonneg_left (hpair k) (by positivity)
      calc ∑ k : Fin 2, ∑ _l : Fin 2,
            (2 : ℝ) ^ (n' + 1 - 1) * X.Ae * (((n' + 1 : ℕ) : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))
          ≤ ∑ k : Fin 2, ∑ _l : Fin 2, 2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N| :=
            Finset.sum_le_sum (fun k _ ↦ Finset.sum_le_sum (fun _ _ ↦ hterm k))
        _ = 4 * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N|) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hAe' : (4 : ℝ) * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N|)
        ≤ 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * (|X.N| * D.piL ^ 2) := by
      calc (4 : ℝ) * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) * |X.N|)
          ≤ 4 * (2 ^ n' * (3 ^ (n' + 1) * C ^ 3 * D.piL ^ 2) * ((n' + 1 : ℕ) : ℝ) * |X.N|) := by
            gcongr
        _ = 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * (|X.N| * D.piL ^ 2) := by
            rw [pow_succ, pow_succ]; ring
    have hPi : D.piL ≤ |X.N| * D.piL ^ 2 := by nlinarith
    unfold KX0sh
    calc D.piL + ∑ k : Fin 2, ∑ _l : Fin 2,
          (2 : ℝ) ^ (n' + 1 - 1) * X.Ae * (((n' + 1 : ℕ) : ℝ) * D.ell * (|X.N * X.p k| + D.ell⁻¹))
        ≤ |X.N| * D.piL ^ 2
          + 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * (|X.N| * D.piL ^ 2) :=
          add_le_add hPi (hsum.trans hAe')
      _ = frakXc C (n' + 1) * |X.N| * D.piL ^ 2 := by
          unfold frakXc; ring

/-- Without the fast derivative (frequency 0), `max 1 KXsh ≤ 𝔛_n Π²`. -/
private theorem KXsh_withN0_le_frakX {D : Frame} {nmax : ℕ} (X : XData D nmax) {C : ℝ} (hC1 : 1 ≤ C)
    (hn : 1 ≤ nmax) (hAm : X.Am ≤ C * D.piL)
    (hAe : X.Ae ≤ 3 ^ nmax * C ^ 3 * D.piL ^ 2) :
    max 1 X.withN0.KXsh ≤ frakXc C nmax * D.piL ^ 2 := by
  have hP1 : 1 ≤ D.piL := D.one_le_piL
  have hl0 := D.ell_pos
  have hlP : D.ell⁻¹ ≤ D.piL := D.ellInv_le_piL
  have hAm0 := X.Am_nonneg; have hAe0 := X.Ae_nonneg
  have hn1 : (1 : ℝ) ≤ (nmax : ℝ) := by exact_mod_cast hn
  have hP2 : 1 ≤ D.piL ^ 2 := one_le_pow₀ hP1
  have hbig : 0 ≤ (2 : ℝ) ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3 := by positivity
  have hx1 : 1 ≤ frakXc C nmax := by
    unfold frakXc; linarith
  have h3 : (1 : ℝ) ≤ 3 ^ nmax := one_le_pow₀ (by norm_num)
  have hC3 : C ≤ C ^ 3 := by
    calc C = C * 1 * 1 := by ring
      _ ≤ C * C * C := by gcongr
      _ = C ^ 3 := by ring
  refine max_le ?_ (max_le ?_ ?_)
  · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ frakXc C nmax * D.piL ^ 2 :=
          mul_le_mul hx1 hP2 zero_le_one (zero_le_one.trans hx1)
  · have e1 : X.withN0.KXi = 2 ^ (nmax + 1) * (X.Am * D.ell⁻¹) := by
      unfold KXi; rw [withN0_N, withN0_Am, pow_succ]; simp; ring
    rw [e1]
    have h2 : X.Am * D.ell⁻¹ ≤ C * D.piL ^ 2 := by
      calc X.Am * D.ell⁻¹ ≤ (C * D.piL) * D.piL :=
            mul_le_mul hAm hlP (inv_nonneg.2 hl0.le) (by positivity)
        _ = C * D.piL ^ 2 := by ring
    calc (2 : ℝ) ^ (nmax + 1) * (X.Am * D.ell⁻¹) ≤ 2 ^ (nmax + 1) * (C * D.piL ^ 2) := by gcongr
      _ = (2 ^ (nmax + 1) * 1 * 1 * C) * D.piL ^ 2 := by ring
      _ ≤ (2 ^ (nmax + 1) * 3 ^ nmax * (nmax : ℝ) * C ^ 3) * D.piL ^ 2 := by gcongr
      _ ≤ frakXc C nmax * D.piL ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold frakXc; linarith
  · obtain ⟨n', rfl⟩ : ∃ n', nmax = n' + 1 := ⟨nmax - 1, by omega⟩
    have hsum : ∑ _k : Fin 2, ∑ _l : Fin 2,
        (2 : ℝ) ^ (n' + 1 - 1) * X.Ae
          * (((n' + 1 : ℕ) : ℝ) * D.ell * (|(0 : ℝ) * X.p _k| + D.ell⁻¹))
          = 4 * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ)) := by
      have hkl : ∀ k : Fin 2, (2 : ℝ) ^ (n' + 1 - 1) * X.Ae
          * (((n' + 1 : ℕ) : ℝ) * D.ell * (|(0 : ℝ) * X.p k| + D.ell⁻¹))
            = 2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ) := fun k ↦ by grind
      simp only [hkl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hAe' : (4 : ℝ) * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ))
        ≤ 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * D.piL ^ 2 := by
      calc (4 : ℝ) * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ))
          ≤ 4 * (2 ^ n' * (3 ^ (n' + 1) * C ^ 3 * D.piL ^ 2) * ((n' + 1 : ℕ) : ℝ)) := by gcongr
        _ = 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * D.piL ^ 2 := by
            rw [pow_succ, pow_succ]; ring
    have hPi : D.piL ≤ D.piL ^ 2 := by
      calc D.piL = D.piL * 1 := (mul_one _).symm
        _ ≤ D.piL * D.piL := by gcongr
        _ = D.piL ^ 2 := (sq _).symm
    unfold KX0sh
    rw [withN0_N, withN0_Ae, withN0_p, hsum]
    calc D.piL + 4 * (2 ^ n' * X.Ae * ((n' + 1 : ℕ) : ℝ))
        ≤ D.piL ^ 2 + 2 ^ (n' + 1 + 1) * 3 ^ (n' + 1) * ((n' + 1 : ℕ) : ℝ) * C ^ 3 * D.piL ^ 2 :=
          add_le_add hPi hAe'
      _ = frakXc C (n' + 1) * D.piL ^ 2 := by
          unfold frakXc; push_cast; ring

/-- The coordinates of the covector `Minvᵀ p` as functions of time. -/
@[expose] def zetaF (Minv : ℝ → (R2 →L[ℝ] R2)) (p : R2) : Fin 2 → ℝ → ℝ :=
  fun i t ↦ (TwoScale.covec (Minv t) p) i

/-- The entries of the inverse flow map as functions of time. -/
@[expose] def minvF (Minv : ℝ → (R2 →L[ℝ] R2)) : Fin 2 → Fin 2 → ℝ → ℝ :=
  fun k i t ↦ (Minv t (BoussinesqBlowup.e i)) k

/-- The entries of the strain `Minv D M` in slow coordinates as functions of time. -/
@[expose] def ematF (M Minv Dm : ℝ → (R2 →L[ℝ] R2)) : Fin 2 → Fin 2 → ℝ → ℝ :=
  fun k l t ↦ ((Minv t ∘L Dm t ∘L M t) (BoussinesqBlowup.e l)) k

/-- The lift `x ↦ G(t, N ⟨Minvᵀ p, x⟩, Minv x)` of a function on the cascade variables. -/
@[expose] def liftF (N : ℝ) (Minv : ℝ → (R2 →L[ℝ] R2)) (p : R2) (G : P3 → ℝ) : ℝ → R2 → ℝ :=
  fun t x ↦ CascadeClasses.natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x)

/-- `liftF` is `natural` with the covector `Minvᵀ p`. -/
private theorem liftF_eq_natural (N : ℝ) (Minv : ℝ → (R2 →L[ℝ] R2)) (p : R2) (G : P3 → ℝ) (t : ℝ)
    (x : R2) :
    liftF N Minv p G t x = natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x) :=
  rfl

/-- `liftF G (t, x) = G(t, N ⟨p, Minv x⟩, Minv x)`. -/
private theorem liftF_apply (N : ℝ) (Minv : ℝ → (R2 →L[ℝ] R2)) (p : R2) (G : P3 → ℝ) (t : ℝ)
    (x : R2) : liftF N Minv p G t x = G (t, N * inner ℝ p (Minv t x), Minv t x) := by
  simp [liftF, CascadeClasses.natural, TwoScale.covec, Mat2.transpose,
    ContinuousLinearMap.adjoint_inner_left]

/-- Natural coordinate data `XData` made from `N`, `p`, the flow maps and the strain, with time
class bounds on the covector, the inverse flow map and the strain matrix. -/
@[expose]
def mkX (D : Frame) (n : ℕ) (N : ℝ) (p : R2) (M Minv Dm : ℝ → (R2 →L[ℝ] R2)) {Az Am Ae : ℝ}
    (hAz : 0 ≤ Az) (hAm : 0 ≤ Am) (hAe : 0 ≤ Ae)
    (hz : ∀ i, TMem D (fun _ ↦ 1) Az n (zetaF Minv p i))
    (hM : ∀ k i, TMem D (fun _ ↦ 1) Am n (minvF Minv k i))
    (hE : ∀ k l, TMem D (fun _ ↦ 1) Ae n (ematF M Minv Dm k l)) : XData D n :=
  ⟨N, p, zetaF Minv p, minvF Minv, ematF M Minv Dm, Az, Am, Ae, hAz, hAm, hAe, hz, hM, hE⟩

/-- A plane vector is `v_0 e_0 + v_1 e_1`. -/
private theorem r2_decomp (v : R2) :
    v = v 0 • BoussinesqBlowup.e 0 + v 1 • BoussinesqBlowup.e 1 := by
  ext i; fin_cases i <;> simp [BoussinesqBlowup.e]

/-- A linear form on `P3` evaluated in the coordinates of the time, fast and slow directions. -/
private theorem clm_dir (L : P3 →L[ℝ] ℝ) (c₀ c₁ : ℝ) (v : R2) :
    L ((c₀, c₁, v) : P3)
      = c₀ * L Ltr.t.vec + c₁ * L Ltr.s.vec + (v 0 * L (Ltr.a 0).vec + v 1 * L (Ltr.a 1).vec) := by
  have h : ((c₀, c₁, v) : P3)
      = c₀ • Ltr.t.vec + c₁ • Ltr.s.vec + (v 0 • (Ltr.a 0).vec + v 1 • (Ltr.a 1).vec) := by
    rw [← dirA_decomp v]
    ext <;> simp [Ltr.vec]
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- A component of `A v` in terms of the matrix entries of `A`. -/
theorem apply_coord (A : R2 →L[ℝ] R2) (v : R2) (k : Fin 2) :
    (A v) k = (A (BoussinesqBlowup.e 0)) k * v 0 + (A (BoussinesqBlowup.e 1)) k * v 1 := by
  conv_lhs => rw [r2_decomp v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The `i`-th space derivative of the lift of a smooth `G` is the lift of the space operator
`X.op (sp i) G`. -/
private theorem pd_liftF {D : Frame} {n : ℕ} (X : XData D n)
    {Minv : ℝ → (R2 →L[ℝ] R2)} (hXz : X.zeta = zetaF Minv X.p) (hXM : X.Minv = minvF Minv)
    {Φ : P3 → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ D.slab) {t : ℝ} (ht : t ∈ D.cdom) (x : R2) (i : Fin 2) :
    BoussinesqBlowup.pd i (liftF X.N Minv X.p Φ t) x =
      liftF X.N Minv X.p (X.op (XLtr.sp i) Φ) t x := by
  set pt : P3 := (t, X.N * inner ℝ X.p (Minv t x), Minv t x) with hpt
  have hptU : pt ∈ D.slab := ht
  have hΦd : DifferentiableAt ℝ Φ pt := differentiableAt_of_contDiffOn D.isOpen_slab hΦ hptU
  have hfun : liftF X.N Minv X.p Φ t = fun y ↦ Φ (t, X.N * inner ℝ X.p (Minv t y), Minv t y) :=
    funext (fun y ↦ liftF_apply _ _ _ _ _ _)
  have h1 : HasFDerivAt (fun _ : R2 ↦ t) (0 : R2 →L[ℝ] ℝ) x := hasFDerivAt_const t x
  have h2 : HasFDerivAt (fun y : R2 ↦ X.N * inner ℝ X.p (Minv t y))
      (X.N • ((innerSL ℝ X.p).comp (Minv t))) x := by
    have := (((innerSL ℝ X.p).comp (Minv t)).hasFDerivAt (x := x)).const_mul X.N
    simpa using this
  have h3 : HasFDerivAt (fun y : R2 ↦ Minv t y) (Minv t) x := (Minv t).hasFDerivAt
  have hγ := h1.prodMk (h2.prodMk h3)
  have hcomp : HasFDerivAt (fun y : R2 ↦ Φ (t, X.N * inner ℝ X.p (Minv t y), Minv t y))
      ((fderiv ℝ Φ pt).comp
        ((0 : R2 →L[ℝ] ℝ).prod ((X.N • ((innerSL ℝ X.p).comp (Minv t))).prod (Minv t)))) x :=
    hΦd.hasFDerivAt.comp x hγ
  rw [hfun]
  unfold BoussinesqBlowup.pd
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [clm_dir]
  rw [liftF_apply, ← hpt]
  simp only [XData.op, Xi, hXz, hXM, zetaF, minvF, Fin.sum_univ_two, TwoScale.covec,
    Mat2.transpose, Mat2.adjoint_coord, BoussinesqBlowup.inner_coord, dd]
  ring

/-- The time derivative of the lift of a smooth `G` is the lift of the time operator `X.op zero G`,
when `Minv' = -Minv D` and `M Minv = 1`. -/
private theorem hasDerivAt_liftF {D : Frame} {n : ℕ} (X : XData D n) {M Minv Dm : ℝ → (R2 →L[ℝ] R2)}
    (hXE : X.Emat = ematF M Minv Dm) {Φ : P3 → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ D.slab) {t : ℝ}
    (ht : t ∈ D.cdom) (hder : HasDerivAt Minv (-(Minv t ∘L Dm t)) t) (hinv : M t ∘L Minv t = 1)
    (x : R2) :
    HasDerivAt (fun τ ↦ liftF X.N Minv X.p Φ τ x)
      (liftF X.N Minv X.p (X.op XLtr.zero Φ) t x) t := by
  set pt : P3 := (t, X.N * inner ℝ X.p (Minv t x), Minv t x) with hpt
  have hptU : pt ∈ D.slab := ht
  have hΦd : DifferentiableAt ℝ Φ pt := differentiableAt_of_contDiffOn D.isOpen_slab hΦ hptU
  have hfun : (fun τ ↦ liftF X.N Minv X.p Φ τ x)
      = fun τ ↦ Φ (τ, X.N * inner ℝ X.p (Minv τ x), Minv τ x) :=
    funext (fun τ ↦ liftF_apply _ _ _ _ _ _)
  have hm : HasDerivAt (fun τ ↦ Minv τ x) (-(Minv t ∘L Dm t) x) t := by
    have := hder.clm_apply (hasDerivAt_const t x)
    simpa using this
  have h2 : HasDerivAt (fun τ ↦ X.N * inner ℝ X.p (Minv τ x))
      (X.N * inner ℝ X.p (-(Minv t ∘L Dm t) x)) t := by
    have := ((innerSL ℝ X.p).hasFDerivAt.comp_hasDerivAt t hm).const_mul X.N
    simpa [innerSL_apply_apply] using this
  have hγ := (hasDerivAt_id t).prodMk (h2.prodMk hm)
  have hcomp : HasDerivAt (fun τ ↦ Φ (τ, X.N * inner ℝ X.p (Minv τ x), Minv τ x))
      ((fderiv ℝ Φ pt) ((1 : ℝ), X.N * inner ℝ X.p (-(Minv t ∘L Dm t) x), -(Minv t ∘L Dm t) x)) t :=
    hΦd.hasFDerivAt.comp_hasDerivAt t hγ
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hMM : M t (Minv t x) = x := by
    have := congrArg (fun f : R2 →L[ℝ] R2 ↦ f x) hinv
    simpa using this
  have hE : ∀ k, (Minv t (Dm t x)) k
      = ematF M Minv Dm k 0 t * (Minv t x) 0 + ematF M Minv Dm k 1 t * (Minv t x) 1 := by
    intro k
    have := apply_coord (Minv t ∘L Dm t ∘L M t) (Minv t x) k
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hMM] at this
    simpa [ematF] using this
  rw [clm_dir, liftF_apply, ← hpt]
  simp only [XData.op, X0, hXE, Fin.sum_univ_two, BoussinesqBlowup.inner_coord, dd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.neg_apply, one_mul]
  rw [hE 0, hE 1]
  have e3 : pt.2.2 = Minv t x := rfl
  have e1 : pt.1 = t := rfl
  simp only [e3, e1]
  ring

/-- Iterated space derivatives of the lift are lifts of iterated space operators. -/
private theorem iterPartial_liftF {D : Frame} {n : ℕ} (X : XData D n) {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hXz : X.zeta = zetaF Minv X.p) (hXM : X.Minv = minvF Minv) {Φ : P3 → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) {t : ℝ} (ht : t ∈ D.cdom) :
    ∀ (w : List (Fin 2)) (x : R2), iteratedPartialDeriv w (liftF X.N Minv X.p Φ t) x
      = liftF X.N Minv X.p (X.iterX (w.map XLtr.sp) Φ) t x
  | [], x => rfl
  | i :: w, x => by
    have ih : iteratedPartialDeriv w (liftF X.N Minv X.p Φ t)
        = liftF X.N Minv X.p (X.iterX (w.map XLtr.sp) Φ) t :=
      funext (iterPartial_liftF X hXz hXM hΦ ht w)
    rw [BoussinesqBlowup.iteratedPartialDeriv_word_pd.2, ih,
        pd_liftF X hXz hXM (X.iterX_smooth hΦ _) ht x i]
    rfl

/-- Iterated time derivatives of space derivatives of the lift are lifts of the iterated operators.
-/
private theorem iterate_pdt_liftF {D : Frame} {n : ℕ} (X : XData D n)
    {M Minv Dm : ℝ → (R2 →L[ℝ] R2)}
    (hXz : X.zeta = zetaF Minv X.p) (hXM : X.Minv = minvF Minv) (hXE : X.Emat = ematF M Minv Dm)
    (ht0 : 0 ≤ D.t0) (hder : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t)
    (hinv : ∀ t ∈ D.cdom, M t ∘L Minv t = 1) {G : P3 → ℝ} (hG : ContDiffOn ℝ ∞ G D.slab)
    (w : List (Fin 2)) :
    ∀ (a : ℕ), ∀ t ∈ D.cdom, ∀ x : R2,
      (BoussinesqBlowup.pdt^[a]) (fun τ y ↦ iteratedPartialDeriv w (liftF X.N Minv X.p G τ) y) t x
        = liftF X.N Minv X.p (X.iterX (List.replicate a XLtr.zero ++ w.map XLtr.sp) G) t x
  | 0, t, ht, x => by simpa using iterPartial_liftF X hXz hXM hG ht w x
  | a + 1, t, ht, x => by
    rw [Function.iterate_succ_apply']
    rw [show BoussinesqBlowup.pdt ((BoussinesqBlowup.pdt^[a])
        (fun τ y ↦ iteratedPartialDeriv w (liftF X.N Minv X.p G τ) y)) t x
        = derivWithin (fun τ ↦ (BoussinesqBlowup.pdt^[a])
            (fun τ y ↦ iteratedPartialDeriv w (liftF X.N Minv X.p G τ) y) τ x) (Ici 0) t
        from rfl]
    have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds htpos)]
    have hev : (fun τ ↦ (BoussinesqBlowup.pdt^[a])
          (fun τ y ↦ iteratedPartialDeriv w (liftF X.N Minv X.p G τ) y) τ x)
        =ᶠ[𝓝 t] fun τ ↦ liftF X.N Minv X.p
          (X.iterX (List.replicate a XLtr.zero ++ w.map XLtr.sp) G) τ x :=
      Filter.eventuallyEq_of_mem (D.isOpen_cdom.mem_nhds ht)
        (fun τ hτ ↦ iterate_pdt_liftF X hXz hXM hXE ht0 hder hinv hG w a τ hτ x)
    rw [hev.deriv_eq, (hasDerivAt_liftF X hXE (X.iterX_smooth hG _) ht (hder t ht) (hinv t ht)
      x).deriv]
    simp only [List.replicate_succ, List.cons_append, XData.iterX]

/-- For `G` in `YMem` with weight 1 and amplitude `A`, each mixed partial of order `a + |w| ≤ n` of
the lift is at most `KXsh^(a + |w|) A` on the window. -/
theorem mixedPartial_liftF_le {D : Frame} {n : ℕ} (X : XData D n)
    {M Minv Dm : ℝ → (R2 →L[ℝ] R2)} (hXz : X.zeta = zetaF Minv X.p) (hXM : X.Minv = minvF Minv)
    (hXE : X.Emat = ematF M Minv Dm) (ht0 : 0 ≤ D.t0)
    (hder : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t)
    (hinv : ∀ t ∈ D.cdom, M t ∘L Minv t = 1) {A : ℝ} {G : P3 → ℝ}
    (hG : YMem D (fun _ ↦ 1) A n G) {a : ℕ} {w : List (Fin 2)} (haw : a + w.length ≤ n) {t : ℝ}
    (ht : t ∈ D.I) (x : R2) :
    |Planar.mixedPartial a w (liftF X.N Minv X.p G) t x| ≤ X.KXsh ^ (a + w.length) * A := by
  unfold Planar.mixedPartial
  rw [iterate_pdt_liftF X hXz hXM hXE ht0 hder hinv hG.smooth w a t (D.I_subset_cdom ht) x,
    liftF_eq_natural]
  set γ := List.replicate a XLtr.zero ++ w.map XLtr.sp with hγ
  have hlen : γ.length = a + w.length := by simp [hγ]
  have h' : YMem D (fun _ ↦ 1) A ((n - γ.length) + γ.length) G := by grind
  have := X.natural_iterX_bound_sharp (k := n - γ.length) (m := γ.length) (by omega) h' γ rfl
    (fun τ ↦ TwoScale.covec (Minv τ) X.p) Minv t ht x
  rwa [hlen] at this

/-- The same bound with the cost of the data at frequency 0, for `G` independent of `s`. -/
private theorem mixedPartial_liftF_le_sIndep {D : Frame} {n : ℕ} (X : XData D n)
    {M Minv Dm : ℝ → (R2 →L[ℝ] R2)} (hXz : X.zeta = zetaF Minv X.p) (hXM : X.Minv = minvF Minv)
    (hXE : X.Emat = ematF M Minv Dm) (ht0 : 0 ≤ D.t0)
    (hder : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t)
    (hinv : ∀ t ∈ D.cdom, M t ∘L Minv t = 1) {A : ℝ} {G : P3 → ℝ}
    (hG : YMem D (fun _ ↦ 1) A n G) (hs : SIndep G) {a : ℕ} {w : List (Fin 2)}
    (haw : a + w.length ≤ n) {t : ℝ} (ht : t ∈ D.I) (x : R2) :
    |Planar.mixedPartial a w (liftF X.N Minv X.p G) t x|
      ≤ X.withN0.KXsh ^ (a + w.length) * A := by
  unfold Planar.mixedPartial
  rw [iterate_pdt_liftF X hXz hXM hXE ht0 hder hinv hG.smooth w a t (D.I_subset_cdom ht) x,
    liftF_eq_natural]
  set γ := List.replicate a XLtr.zero ++ w.map XLtr.sp with hγ
  have hlen : γ.length = a + w.length := by simp [hγ]
  have h' : YMem D (fun _ ↦ 1) A ((n - γ.length) + γ.length) G := by grind
  have := X.natural_iterX_bound_sIndep_sharp hs (k := n - γ.length) (m := γ.length) (by omega) h'
    γ rfl (fun τ ↦ TwoScale.covec (Minv τ) X.p) Minv t ht x
  rwa [hlen] at this

/-- A uniform bound on all mixed partials of order at most `k` bounds the space-time `C^k` norm. -/
theorem cnormST_le_of_forall_le {S : Set ℝ} {k : ℕ} {g : ℝ → R2 → ℝ} {r : ℝ}
    (h : ∀ (a : ℕ) (w : List (Fin 2)), a + w.length ≤ k → ∀ t ∈ S, ∀ x : R2,
      |Planar.mixedPartial a w g t x| ≤ r) :
    Planar.cnormST S k g ≤ ENNReal.ofReal r := by
  unfold Planar.cnormST
  refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun haw ↦ iSup_le fun t ↦ iSup_le fun ht ↦
    iSup_le fun x ↦ ?_
  calc (‖Planar.mixedPartial a w g t x‖₊ : ENNReal)
        = ENNReal.ofReal ‖Planar.mixedPartial a w g t x‖ :=
        (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal r :=
        ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (h a w haw t ht x))

/-- `K^m A ≤ B^n A` for `m ≤ n` when `max 1 K ≤ B` and `A ≥ 0`. -/
theorem pow_le_pow_of_le {K B A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {m n : ℕ} (hmn : m ≤ n)
    (hB : n ≠ 0 → max 1 K ≤ B) : K ^ m * A ≤ B ^ n * A := by
  refine mul_le_mul_of_nonneg_right ?_ hA
  have h1 : K ^ m ≤ max 1 K ^ n :=
    (pow_le_pow_left₀ hK (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hmn)
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (hB (by omega)) n

/-- The bound of Lemma 5.8: for `Π ≤ N`, `ℓ N + 1 ≤ N`, `C ≥ 1`,
`|p_k| ≤ 1` and time class bounds `2 C N Π`, `C Π`, `3^n C³ Π²` on `N ζ`, the entries of `Minv` and
those of `Minv D M`, the lift of `G` in `YMem` with amplitude `A` has space-time `C^n` norm at most
`(𝔛_n N Π²)^n A`, and `(𝔛_n Π²)^n A` when `G` does not depend on `s`. -/
private theorem bound_fw (D : Frame) (N : ℝ) (p : R2) (M Minv Dm : ℝ → (R2 →L[ℝ] R2)) (n : ℕ)
    (Cb : ℝ) (ht0 : 0 ≤ D.t0) (hPN : D.piL ≤ N) (hlN : D.ell * N + 1 ≤ N) (hCb : 1 ≤ Cb)
    (hp : ∀ k : Fin 2, |p k| ≤ 1) (hinv : ∀ t ∈ D.cdom, M t ∘L Minv t = 1)
    (hder : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t)
    (hz : ∀ i : Fin 2, TMem D (fun _ ↦ 1) (2 * Cb * N * D.piL) n
      (fun t ↦ N * (TwoScale.covec (Minv t) p) i))
    (hM : ∀ k i : Fin 2, TMem D (fun _ ↦ 1) (Cb * D.piL) n (fun t ↦
      (Minv t (BoussinesqBlowup.e i)) k))
    (hE : ∀ k l : Fin 2, TMem D (fun _ ↦ 1) (3 ^ n * Cb ^ 3 * D.piL ^ 2) n
      (fun t ↦ ((Minv t ∘L Dm t ∘L M t) (BoussinesqBlowup.e l)) k))
    {A : ℝ} {G : P3 → ℝ} (hA : 0 ≤ A) (hG : YMem D (fun _ ↦ 1) A n G) :
    Planar.cnormST D.I n (liftF N Minv p G)
        ≤ ENNReal.ofReal ((frakXc Cb n * N * D.piL ^ 2) ^ n * A) ∧
      (SIndep G → Planar.cnormST D.I n (liftF N Minv p G)
        ≤ ENNReal.ofReal ((frakXc Cb n * D.piL ^ 2) ^ n * A)) := by
  have hP1 := D.one_le_piL
  have hNpos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hP1) hPN
  have hNabs : |N| = N := abs_of_pos hNpos
  have hz' : ∀ i : Fin 2, TMem D (fun _ ↦ 1) (2 * Cb * D.piL) n (zetaF Minv p i) := by
    intro i
    have h := (hz i).const_mul N⁻¹
    have hfun : (fun t ↦ N⁻¹ * (N * (TwoScale.covec (Minv t) p) i)) = zetaF Minv p i := by cas
    rw [hfun] at h
    refine h.mono (fun _ _ ↦ zero_le_one) (le_of_eq ?_) le_rfl
    rw [abs_of_pos (inv_pos.2 hNpos)]
    field_simp
  set X : XData D n := mkX D n N p M Minv Dm (Az := 2 * Cb * D.piL) (Am := Cb * D.piL)
    (Ae := 3 ^ n * Cb ^ 3 * D.piL ^ 2) (by positivity) (by positivity) (by positivity) hz' hM hE
  have hXz : X.zeta = zetaF Minv X.p := rfl
  have hXM : X.Minv = minvF Minv := rfl
  have hXE : X.Emat = ematF M Minv Dm := rfl
  have hXN : X.N = N := rfl
  have hXp : X.p = p := rfl
  have hKX : n ≠ 0 → max 1 X.KXsh ≤ frakXc Cb n * N * D.piL ^ 2 := by
    intro hn
    have := KXsh_le_frakX X hCb (Nat.one_le_iff_ne_zero.2 hn) le_rfl le_rfl le_rfl
      (fun k ↦ by rw [hXp]; exact hp k) (by rw [hXN, hNabs]; exact hlN)
    rwa [hXN, hNabs] at this
  have hKX0 : n ≠ 0 → max 1 X.withN0.KXsh ≤ frakXc Cb n * D.piL ^ 2 :=
    fun hn ↦ KXsh_withN0_le_frakX X hCb (Nat.one_le_iff_ne_zero.2 hn) le_rfl le_rfl
  refine ⟨cnormST_le_of_forall_le (fun a w haw t ht x ↦ ?_),
    fun hs ↦ cnormST_le_of_forall_le (fun a w haw t ht x ↦ ?_)⟩
  · exact (mixedPartial_liftF_le X hXz hXM hXE ht0 hder hinv hG haw ht x).trans
      (pow_le_pow_of_le X.KXsh_nonneg hA haw hKX)
  · exact (mixedPartial_liftF_le_sIndep X hXz hXM hXE ht0 hder hinv hG hs haw ht x).trans
      (pow_le_pow_of_le X.withN0.KXsh_nonneg hA haw hKX0)

/-- `bound_fw` for `|p| = 1` and two-sided inverse flow maps, with the lift written through
`CascadeClasses.natural`. -/
theorem bound_st (D : AffineCore.CascadeClasses.Frame) (N : ℝ) (p : R2)
    (M Minv Dm : ℝ → (R2 →L[ℝ] R2)) (n : ℕ) (Cb : ℝ)
    (ht0 : 0 ≤ D.t0) (hPN : D.piL ≤ N) (hlN : D.ell * N + 1 ≤ N) (hCb : 1 ≤ Cb) (hp1 : ‖p‖ = 1)
    (hinv : ∀ t ∈ D.cdom, TwoScale.IsTwoSidedInv (M t) (Minv t))
    (hder : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t)
    (hz : ∀ i : Fin 2, AffineCore.CascadeClasses.TMem D (fun _ ↦ 1) (2 * Cb * N * D.piL) n
      (fun t ↦ N * (TwoScale.covec (Minv t) p) i))
    (hM : ∀ k i : Fin 2, AffineCore.CascadeClasses.TMem D (fun _ ↦ 1) (Cb * D.piL) n
      (fun t ↦ (Minv t (BoussinesqBlowup.e i)) k))
    (hE : ∀ k l : Fin 2, AffineCore.CascadeClasses.TMem D (fun _ ↦ 1)
      (3 ^ n * Cb ^ 3 * D.piL ^ 2) n (fun t ↦ ((Minv t ∘L Dm t ∘L M t) (BoussinesqBlowup.e l)) k))
    (A : ℝ) (G : P3 → ℝ) (hA : 0 ≤ A) (hG : AffineCore.CascadeClasses.YMem D (fun _ ↦ 1) A n G) :
    Planar.cnormST D.I n
        (fun t x ↦ CascadeClasses.natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x))
      ≤ ENNReal.ofReal ((frakXc Cb n * N * D.piL ^ 2) ^ n * A) ∧
    (AffineCore.CascadeClasses.SIndep G →
      Planar.cnormST D.I n
          (fun t x ↦ CascadeClasses.natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x))
        ≤ ENNReal.ofReal ((frakXc Cb n * D.piL ^ 2) ^ n * A)) :=
  bound_fw D N p M Minv Dm n Cb ht0 hPN hlN hCb
    (fun k ↦ (BoussinesqBlowup.abs_apply_le_norm p k).trans hp1.le) (fun t ht ↦ (hinv t ht).2) hder
    (fun i ↦ (hz i)) (fun k i ↦ (hM k i)) (fun k l ↦ (hE k l)) hA hG

end AffineCore.Construction.Cascade.NaturalLiftBound
