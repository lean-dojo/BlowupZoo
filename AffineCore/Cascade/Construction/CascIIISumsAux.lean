/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.CascadeExponents
import PDE.Analysis.Scalar.ElementaryBounds

public import AffineCore.Cascade.Construction.CascIIIHigherAux
import CAS.CEGA

/-!
# Sums of sources and their amplitudes

The rows of the forces are sums over levels of sources and of their `s` means. These sums lie in
`YMem` with the summed amplitudes `Ystar piL⁻² casc_iii_sfrakSum`, the sums of means do not depend
on `s`, and the summed amplitudes are bounded by powers of `N`: `N^(-27/8)` up to `piL^18` for the
vorticity means and `N^(-7/8) δ^(J+1)` for the remainders.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIIISumsAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
    AffineCore.Construction.Cascade.CascIIIHigherAux

/-- The source amplitude `sfrak n r Ystar δ^n piL⁻²` is nonnegative. -/
private theorem casc_iii_sc_rowAmp_nonneg (S : Scales) (K : CascadeCoeffs) (n r : ℕ) :
    0 ≤ K.sfrak n r * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹ :=
  mul_nonneg (mul_nonneg (mul_nonneg (K.sfrak_nonneg n r) S.Ystar_pos.le)
    (pow_nonneg S.delta_pos.le n)) (inv_nonneg.2 (pow_nonneg S.piL_pos.le _))

/-- A sum over levels in `[a, b)` of `s` means of sources in their classes lies in `YMem` with the
summed amplitude, and does not depend on `s`. -/
theorem casc_iii_sc_sumMean_mem (S : Scales) (K : CascadeCoeffs) {T : ℕ → P3 → ℝ} {s : Finset ℕ}
    {k a b : ℕ} (hs : s ⊆ Finset.Ico a b)
    (hmem : ∀ n ∈ s, YMem S.toFrame S.wt (K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹) k
      (T n)) :
    YMem S.toFrame S.wt (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k a b) k
        (fun x ↦ ∑ n ∈ s, smean (T n) x)
      ∧ SIndep (fun x : P3 ↦ ∑ n ∈ s, smean (T n) x) := by
  have hwt : ∀ t ∈ S.toFrame.I, 0 ≤ S.wt t := fun _ ht ↦ S.toFrame.wt_nonneg ht
  refine ⟨?_, fun x σ ↦ Finset.sum_congr rfl (fun n _ ↦ smean_sIndep _ x σ)⟩
  have h := YMem.sum s (fun n ↦ K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹)
    (fun n ↦ smean (T n)) hwt (fun n _ ↦ casc_iii_sc_rowAmp_nonneg S K n k)
    (fun n hn ↦ (hmem n hn).smean hwt (casc_iii_sc_rowAmp_nonneg S K n k))
  refine h.mono hwt ?_ le_rfl
  calc ∑ n ∈ s, K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Ico a b, K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ casc_iii_sc_rowAmp_nonneg S K n k)
    _ = S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k a b := by
        unfold casc_iii_sfrakSum
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n _ ↦ by ring)

/-- The same for a constant multiple of the sum of means. -/
theorem casc_iii_sc_sumMean_const_mem (S : Scales) (K : CascadeCoeffs) {T : ℕ → P3 → ℝ}
    {s : Finset ℕ} {k a b : ℕ} (hs : s ⊆ Finset.Ico a b) (c : ℝ)
    (hmem : ∀ n ∈ s, YMem S.toFrame S.wt (K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹) k
      (T n)) :
    YMem S.toFrame S.wt (|c| * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k a b)) k
        (fun x ↦ c * ∑ n ∈ s, smean (T n) x)
      ∧ SIndep (fun x : P3 ↦ c * ∑ n ∈ s, smean (T n) x) := by
  obtain ⟨h1, h2⟩ := casc_iii_sc_sumMean_mem S K hs hmem
  exact ⟨h1.const_mul c, fun x σ ↦ congrArg (fun v ↦ c * v) (h2 x σ)⟩

/-- A sum over levels in `[a, b)` of sources in their classes lies in `YMem` with the summed
amplitude. -/
theorem casc_iii_sc_sum_mem (S : Scales) (K : CascadeCoeffs) {T : ℕ → P3 → ℝ} {k a b : ℕ}
    (hmem : ∀ n ∈ Finset.Ico a b, YMem S.toFrame S.wt
      (K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹) k (T n)) :
    YMem S.toFrame S.wt (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k a b) k
      (fun x ↦ ∑ n ∈ Finset.Ico a b, T n x) := by
  have hwt : ∀ t ∈ S.toFrame.I, 0 ≤ S.wt t := fun _ ht ↦ S.toFrame.wt_nonneg ht
  have h := YMem.sum (Finset.Ico a b) (fun n ↦ K.sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹)
    T hwt (fun n _ ↦ casc_iii_sc_rowAmp_nonneg S K n k) hmem
  refine h.mono hwt (le_of_eq ?_) le_rfl
  unfold casc_iii_sfrakSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ ↦ by ring)

/-- `N / σ` times the summed amplitude of the vorticity means from level 4 is at most
`2 Ybr (Mcal k + 1) piL^18 N^(-27/8)`. -/
theorem casc_iii_sc_omega_amp_le (S : Scales) (K : CascadeCoeffs) {Ybr : ℝ}
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km b : ℕ} (hk : k ≤ km) (hb : b ≤ 4 * km + 21)
    (hM : K.Mcal km ≤ S.N ^ ((7 : ℝ) / 10)) :
    S.N / S.sigma * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 4 b)
      ≤ 2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 18 * S.N ^ (-(27 : ℝ) / 8)) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos
  have hY := S.Ystar_pos; have hM0 := K.Mcal_nonneg k; have hσ := S.sigma_pos
  have htail : S.delta ^ (4 * k + 17) * S.N ^ ((7 : ℝ) / 10) ≤ 1 := S.delta_pow_tail_le k
  have hsum := casc_iii_sfrakSum_le K hk (le_refl 4) hb hδ.le S.delta_le_half hM htail
  have hNs : S.N / S.sigma ≤ S.N := div_le_self hN.le S.one_le_sigma
  have e1 : (S.N ^ (-(7 : ℝ) / 8)) ^ 4 = S.N ^ (-(7 : ℝ) / 2) := by cas
  have e2 : S.N * (S.N ^ (-(7 : ℝ) / 8) * S.N ^ (-(7 : ℝ) / 2))
      = S.N ^ (-(27 : ℝ) / 8) := by
    have e := (Real.rpow_one S.N).symm
    conv_lhs => rw [e, Real.rpow_one, ← Real.rpow_add hN]
    rw [show S.N * S.N ^ (-(7 : ℝ) / 8 + -(7 : ℝ) / 2)
      = S.N ^ (1 : ℝ) * S.N ^ (-(7 : ℝ) / 8 + -(7 : ℝ) / 2) by rw [Real.rpow_one],
      ← Real.rpow_add hN]
    norm_num
  have key : S.N * (S.N ^ (-(7 : ℝ) / 8) * (S.piL ^ 2)⁻¹ * S.delta ^ 4)
      = S.piL ^ 18 * S.N ^ (-(27 : ℝ) / 8) := by
    unfold Scales.delta
    rw [mul_pow, e1, ← e2]
    field_simp
  calc S.N / S.sigma * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 4 b)
      ≤ S.N * (S.Ystar * (S.piL ^ 2)⁻¹ * (2 * S.delta ^ 4 * (K.Mcal k + 1))) :=
        mul_le_mul hNs (mul_le_mul_of_nonneg_left hsum (by positivity))
          (by have := casc_iii_sfrakSum_nonneg K hδ.le k 4 b; positivity) hN.le
    _ ≤ S.N * ((Ybr * S.N ^ (-(7 : ℝ) / 8)) * (S.piL ^ 2)⁻¹
          * (2 * S.delta ^ 4 * (K.Mcal k + 1))) := by
        have : 0 ≤ (S.piL ^ 2)⁻¹ * (2 * S.delta ^ 4 * (K.Mcal k + 1)) := by positivity
        have := mul_le_mul_of_nonneg_right hYs this
        have := mul_le_mul_of_nonneg_left this hN.le
        simpa only [mul_assoc] using this
    _ = 2 * Ybr * (K.Mcal k + 1)
          * (S.N * (S.N ^ (-(7 : ℝ) / 8) * (S.piL ^ 2)⁻¹ * S.delta ^ 4)) := by ring
    _ = 2 * Ybr * (K.Mcal k + 1) * (S.piL ^ 18 * S.N ^ (-(27 : ℝ) / 8)) := by rw [key]

/-- The sum of `sfrak g k δ^g` over `J < g < b` is at most `Mcal km · 2 δ^(J+1)`. -/
private theorem casc_iii_sc_rem_sum_le (S : Scales) (K : CascadeCoeffs) {k km J b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) :
    ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g
      ≤ K.Mcal km * (2 * S.delta ^ (J + 1)) := by
  have h0 := S.delta_pos.le
  calc ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g
      ≤ ∑ g ∈ Finset.Ico (J + 1) b, K.Mcal km * S.delta ^ g := by
        apply Finset.sum_le_sum
        intro g hg
        have hg' : g ≤ 4 * km + 20 := by have := (Finset.mem_Ico.1 hg).2; omega
        exact mul_le_mul_of_nonneg_right (K.sfrak_le_Mcal hg' hk) (pow_nonneg h0 g)
    _ = K.Mcal km * ∑ g ∈ Finset.Ico (J + 1) b, S.delta ^ g := by rw [Finset.mul_sum]
    _ ≤ K.Mcal km * (2 * S.delta ^ (J + 1)) :=
        mul_le_mul_of_nonneg_left
          (PDE.Analysis.geom_sum_Ico_le_two_mul h0 S.delta_le_half (J + 1) b) (K.Mcal_nonneg km)

/-- The summed amplitude of the temperature remainder is at most `2 Ybr Mcal N^(-7/8) δ^(J+1)`. -/
theorem casc_iii_sc_rem_theta_amp_le (S : Scales) (K : CascadeCoeffs) {Ybr : ℝ}
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km J b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) :
    S.Ystar * (S.piL ^ 2)⁻¹ * ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g
      ≤ 2 * Ybr * K.Mcal km * (S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (J + 1)) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos
  have hY := S.Ystar_pos; have hM0 := K.Mcal_nonneg km
  have hsum := casc_iii_sc_rem_sum_le S K hk hb (J := J)
  have hPi : (S.piL ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ S.one_le_piL)
  calc S.Ystar * (S.piL ^ 2)⁻¹ * ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g
      ≤ S.Ystar * 1 * (K.Mcal km * (2 * S.delta ^ (J + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPi hY.le) hsum
          (Finset.sum_nonneg (fun g _ ↦ mul_nonneg (K.sfrak_nonneg g k) (pow_nonneg hδ.le g)))
          (by positivity)
    _ ≤ (Ybr * S.N ^ (-(7 : ℝ) / 8)) * 1 * (K.Mcal km * (2 * S.delta ^ (J + 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYs zero_le_one)
          (by positivity)
    _ = 2 * Ybr * K.Mcal km * (S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (J + 1)) := by ring

/-- The summed amplitude of the vorticity remainder, with the factor `N / σ`, is at most
`2 Ybr Mcal N N^(-7/8) δ^(J+1)`. -/
theorem casc_iii_sc_rem_omega_amp_le (S : Scales) (K : CascadeCoeffs) {Ybr : ℝ}
    (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8)) {k km J b : ℕ} (hk : k ≤ km)
    (hb : b ≤ 4 * km + 21) :
    S.N / S.sigma * (S.Ystar * (S.piL ^ 2)⁻¹
        * ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g)
      ≤ 2 * Ybr * K.Mcal km * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (J + 1)) := by
  have hN := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos
  have hY := S.Ystar_pos; have hM0 := K.Mcal_nonneg km
  have hθ := casc_iii_sc_rem_theta_amp_le S K hYs hk hb (J := J)
  have hNs : S.N / S.sigma ≤ S.N := div_le_self hN.le S.one_le_sigma
  have h0 : 0 ≤ S.Ystar * (S.piL ^ 2)⁻¹
      * ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g := by
    have := Finset.sum_nonneg (fun g (_ : g ∈ Finset.Ico (J + 1) b) ↦
      mul_nonneg (K.sfrak_nonneg g k) (pow_nonneg hδ.le g))
    positivity
  calc S.N / S.sigma * (S.Ystar * (S.piL ^ 2)⁻¹
          * ∑ g ∈ Finset.Ico (J + 1) b, K.sfrak g k * S.delta ^ g)
      ≤ S.N * (2 * Ybr * K.Mcal km * (S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (J + 1))) :=
        mul_le_mul hNs hθ h0 hN.le
    _ = 2 * Ybr * K.Mcal km * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (J + 1)) := by
        ring

end AffineCore.Construction.Cascade.CascIIISumsAux
