/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.CascIIIRampAux

import AffineCore.Cascade.Construction.CascIIIWireAux
public import AffineCore.Cascade.Construction.CascIIISlotsAux

/-!
# The bound on the temperature force

`casc_iii_theta_bound` bounds the space-time `C^k` norm of a function `g` that equals the lift of a
temperature force row: a ramp part, the means of the levels below `2km + 9` and the high levels
`2km + 9 ≤ n < 4km + 21`. With class bounds on each part, the norm is at most
`masterK N^(-29/5) + masterK N^(-31/20) + N^(-53/10)`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascIIIThetaAux

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade AffineCore.CascadeClasses
  AffineCore.Construction.Cascade.SpaceTimeNormFacts AffineCore.Construction.Cascade.CascIIIWireAux
  AffineCore.Construction.Cascade.CascIIIHigherAux AffineCore.Construction.Cascade.CascIIISumsAux
  AffineCore.Construction.Cascade.CascIIITableAux AffineCore.Construction.Cascade.CascIIISlotsAux

/-- The space-time `C^k` norm of a lifted temperature force row is at most
`masterK k N^(-29/5) + masterK k N^(-31/20) + N^(-53/10)`, for `k ≤ km` with `120 km ≤ Q`, given
class bounds on the ramp part and the sources. -/
theorem casc_iii_theta_bound (S : Scales) (N : ℝ) {ζ : ℝ → R2}
    {Mi : ℝ → (R2 →L[ℝ] R2)} (hz : ContDiffOn ℝ ∞ ζ S.toFrame.cdom)
    (hM : ContDiffOn ℝ ∞ Mi S.toFrame.cdom)
    {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ} (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k)
    {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n) (LC : LevelTableCoeffs) (hLC : LC.CoeffsNonneg)
    {Ybr : ℝ} (hYbr : 0 ≤ Ybr) (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8))
    {k km : ℕ} (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q)
    (hxm : frakX Cbar k ≤ frakX Cbar km) (hrk : 2 * Ybr ≤ 1 + rfrak k)
    (hrkm : 2 * Ybr ≤ 1 + rfrak km)
    (hH0m : 3 * (1 + CRc km) * masterK K0 CRc Cbar rfrak LC km ≤ S.N ^ ((7 : ℝ) / 10))
    (hcomp : ∀ (A : ℝ) (G : P3 → ℝ), 0 ≤ A → YMem S.toFrame (fun _ ↦ 1) A k G →
      Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX Cbar k * S.N * S.piL ^ 2) ^ k * A) ∧
        (SIndep G → Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX Cbar k * S.piL ^ 2) ^ k * A)))
    {Pramp : P3 → ℝ} {Ar r₀ : ℝ} (h0 : 0 ≤ r₀) (hr₀ : r₀ ≤ 1 + rfrak k)
    (hAr : Ar ≤ r₀ * (S.N ^ (-(km : ℝ) - 6) * S.piL))
    (hramp : YMem S.toFrame (fun _ ↦ 1) Ar k Pramp)
    {T : ℕ → P3 → ℝ}
    (hT : ∀ n ∈ Finset.Ico 1 (4 * km + 21), YMem S.toFrame S.wt
      ((casc_iii_coeffsOf LC hLC).sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹) k (T n))
    {g : ℝ → R2 → ℝ}
    (hEq : ∀ t ∈ Ico 0 S.toFrame.Tstar, ∀ x : R2, g t x = natural N ζ Mi (fun z ↦
      Pramp z + (∑ n ∈ Finset.Ico 1 (2 * km + 9), smean (T n) z)
        + ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z) (t, x)) :
    Planar.cnormST (Ico 0 S.toFrame.Tstar) k g ≤ ENNReal.ofReal
      (masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(29 : ℝ) / 5)
        + masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) + S.N ^ (-(53 : ℝ) / 10)) := by
  set K := casc_iii_coeffsOf LC hLC with hK
  set 𝒦 := masterK K0 CRc Cbar rfrak LC k
  have hNpos := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos; have hY := S.Ystar_pos
  have hx1 := casc_iii_one_le_frakX hC k
  have h𝒦1 : 1 ≤ 𝒦 := casc_iii_one_le_masterK hK0 hCR hr Cbar LC hLC k
  have hMm : K.Mcal km ≤ S.N ^ ((7 : ℝ) / 10) := by
    rw [hK, ← casc_iii_calM_eq LC hLC]
    exact casc_iii_calM_le_of_H0 hK0 hCR hr Cbar LC hLC hH0m
  have hmean := casc_iii_sc_sumMean_mem S K (T := T) (s := Finset.Ico 1 (2 * km + 9)) (k := k)
    (a := 1) (b := 2 * km + 9) subset_rfl
    (fun n hn ↦ hT n (Finset.Ico_subset_Ico_right (by omega) hn))
  have hrem := casc_iii_sc_sum_mem S K (T := T) (k := k) (a := 2 * km + 9) (b := 4 * km + 21)
    (fun n hn ↦ hT n (Finset.Ico_subset_Ico_left (by omega) hn))
  set Am := S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 1 (2 * km + 9) with hAm
  set Arem := S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k (2 * km + 9) (4 * km + 21)
    with hArem
  have hAm0 : 0 ≤ Am := by
    rw [hAm]; have := casc_iii_sfrakSum_nonneg K hδ.le k 1 (2 * km + 9); positivity
  have hArem0 : 0 ≤ Arem := by
    rw [hArem]; have := casc_iii_sfrakSum_nonneg K hδ.le k (2 * km + 9) (4 * km + 21); positivity
  have hAr0 : 0 ≤ Ar := hramp.amp_nonneg S.toFrame.weight_one
  have cmean : Planar.cnormST S.toFrame.I k
      (fun t x ↦ natural N ζ Mi (fun z ↦ ∑ n ∈ Finset.Ico 1 (2 * km + 9), smean (T n) z) (t, x))
        ≤ ENNReal.ofReal (𝒦 * S.N ^ (-(31 : ℝ) / 20)) := by
    refine ((hcomp Am _ hAm0 hmean.1.toSharp).2 hmean.2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hAm]
    exact casc_iii_slot_mean_theta S hK0 hCR hr hC LC hLC hYbr hYs hk (by omega) hkm hMm hrk
  have crem : Planar.cnormST S.toFrame.I k
      (fun t x ↦ natural N ζ Mi (fun z ↦ ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z)
        (t, x)) ≤ ENNReal.ofReal (S.N ^ (-(53 : ℝ) / 10)) := by
    refine (hcomp Arem _ hArem0 hrem.toSharp).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Arem
        ≤ 2 * Ybr * K.Mcal km * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9)) := by
      rw [hArem]
      refine (casc_iii_sc_rem_theta_amp_le S K hYs hk (le_refl (4 * km + 21))
        (J := 2 * km + 8)).trans ?_
      have hM0 := K.Mcal_nonneg km
      have hN1 : (1 : ℝ) ≤ S.N := S.one_lt_N.le
      have : S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 8 + 1)
          ≤ S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9) := by
        rw [show 2 * km + 8 + 1 = 2 * km + 9 by ring]
        have h2 : 0 ≤ S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (casc_iii_slot_rem S hK0 hCR hr hC LC hLC hYbr hk hkm hxm hrkm hH0m)
  have cramp : Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi Pramp (t, x))
      ≤ ENNReal.ofReal (𝒦 * S.N ^ (-(29 : ℝ) / 5)) :=
    (hcomp Ar _ hAr0 hramp).1.trans (ENNReal.ofReal_le_ofReal
      (casc_iii_slot_ramp_le S hK0 hCR hr hC LC hLC h0 hr₀ hAr
        (CascIIIRampAux.casc_iii_ramp_theta_scale_le S k km hk hkm)))
  have hpieces := casc_iii_cnormST_pieces hz hM (Finset.univ : Finset (Fin 3))
    (P := ![Pramp, fun z ↦ ∑ n ∈ Finset.Ico 1 (2 * km + 9), smean (T n) z,
      fun z ↦ ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z])
    (c := ![𝒦 * S.N ^ (-(29 : ℝ) / 5), 𝒦 * S.N ^ (-(31 : ℝ) / 20), S.N ^ (-(53 : ℝ) / 10)])
    (n := k) (N := N)
    (fun i _ ↦ by
      fin_cases i
      · simpa using hramp.smooth
      · simpa using hmean.1.smooth
      · simpa using hrem.smooth)
    (fun i _ ↦ by
      fin_cases i
      · intro z hz'; simpa using hramp.vanish z hz'
      · intro z hz'; simpa using hmean.1.vanish z hz'
      · intro z hz'; simpa using hrem.vanish z hz')
    (fun i _ ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; positivity)
    (fun i _ ↦ by
      fin_cases i
      · simpa using cramp
      · simpa using cmean
      · simpa using crem)
  rw [lem_5_8_bound_cnormST_congr (fun t ht ↦ funext (fun x ↦ hEq t ht x))]
  have e : (fun t x ↦ natural N ζ Mi (fun z ↦ Pramp z
      + (∑ n ∈ Finset.Ico 1 (2 * km + 9), smean (T n) z)
      + ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z) (t, x))
      = fun t x ↦ natural N ζ Mi (fun z ↦ ∑ i : Fin 3, (![Pramp,
          fun z ↦ ∑ n ∈ Finset.Ico 1 (2 * km + 9), smean (T n) z,
          fun z ↦ ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z] : Fin 3 → P3 → ℝ) i z)
        (t, x) := by
    funext t x; simp [natural, Fin.sum_univ_three]
  rw [e]
  refine hpieces.trans (le_of_eq ?_)
  simp [Fin.sum_univ_three, add_assoc]

end AffineCore.Construction.Cascade.CascIIIThetaAux
