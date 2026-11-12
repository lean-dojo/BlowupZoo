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
# The bound on the vorticity residual

`casc_iii_omega_bound` bounds the space-time `C^k` norm of a function `g` that equals the lift of a
vorticity force row: a ramp part, the level two mean `Ptwo`, `N / σ` times the means of the levels
`4 ≤ n < 2km + 9` and `N / σ` times the high levels `2km + 9 ≤ n < 4km + 21`. With class bounds on
each part, the norm is at most `masterK N^(-24/5) + masterK N^(-31/20) + N^(-53/10)`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascIIIOmegaAux

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade AffineCore.CascadeClasses
  AffineCore.Construction.Cascade.SpaceTimeNormFacts AffineCore.Construction.Cascade.CascIIIWireAux
  AffineCore.Construction.Cascade.CascIIIHigherAux AffineCore.Construction.Cascade.CascIIISumsAux
  AffineCore.Construction.Cascade.CascIIITableAux AffineCore.Construction.Cascade.CascIIISlotsAux

/-- The space-time `C^k` norm of a lifted vorticity force row is at most
`masterK k N^(-24/5) + masterK k N^(-31/20) + N^(-53/10)`, for `k ≤ km` with `120 km ≤ Q`, given
class bounds on the ramp part, the level two mean and the sources. -/
theorem casc_iii_omega_bound (S : Scales) (N : ℝ) {ζ : ℝ → R2}
    {Mi : ℝ → (R2 →L[ℝ] R2)} (hz : ContDiffOn ℝ ∞ ζ S.toFrame.cdom)
    (hM : ContDiffOn ℝ ∞ Mi S.toFrame.cdom)
    {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ} (hCR : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k)
    {Cbar : ℕ → ℝ} (hC : ∀ n, 0 ≤ Cbar n) (LC : LevelTableCoeffs) (hLC : LC.CoeffsNonneg)
    {Ybr : ℝ} (hYbr : 1 ≤ Ybr) (hYs : S.Ystar ≤ Ybr * S.N ^ (-(7 : ℝ) / 8))
    {k km : ℕ} (hk : k ≤ km) (hkm : (km : ℝ) * 120 ≤ S.Q)
    (hxm : frakX Cbar k ≤ frakX Cbar km) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hrk : 2 * Ybr + M₂ * Ybr ^ 2 ≤ 1 + rfrak k) (hrkm : 2 * Ybr ≤ 1 + rfrak km)
    (hH0m : 3 * (1 + CRc km) * masterK K0 CRc Cbar rfrak LC km ≤ S.N ^ ((7 : ℝ) / 10))
    (hcomp : ∀ (A : ℝ) (G : P3 → ℝ), 0 ≤ A → YMem S.toFrame (fun _ ↦ 1) A k G →
      Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX Cbar k * S.N * S.piL ^ 2) ^ k * A) ∧
        (SIndep G → Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi G (t, x))
          ≤ ENNReal.ofReal ((frakX Cbar k * S.piL ^ 2) ^ k * A)))
    {Pramp : P3 → ℝ} {Ar r₀ : ℝ} (h0 : 0 ≤ r₀) (hr₀ : r₀ ≤ 1 + rfrak k)
    (hAr : Ar ≤ r₀ * (S.N ^ (-(km : ℝ) - 5) * S.piL))
    (hramp : YMem S.toFrame (fun _ ↦ 1) Ar k Pramp)
    {Ptwo : P3 → ℝ} {A₂ : ℝ}
    (hA₂ : A₂ ≤ M₂ * (S.Ystar ^ 2 * S.piL * S.ell⁻¹ ^ 2 * S.sigma⁻¹ ^ 2))
    (htwo : YMem S.toFrame (fun _ ↦ 1) A₂ k Ptwo) (htwoS : SIndep Ptwo)
    {T : ℕ → P3 → ℝ}
    (hT : ∀ n ∈ Finset.Ico 4 (4 * km + 21), YMem S.toFrame S.wt
      ((casc_iii_coeffsOf LC hLC).sfrak n k * S.Ystar * S.delta ^ n * (S.piL ^ 2)⁻¹) k (T n))
    {g : ℝ → R2 → ℝ}
    (hEq : ∀ t ∈ Ico 0 S.toFrame.Tstar, ∀ x : R2, g t x = natural N ζ Mi (fun z ↦
      Pramp z + Ptwo z + (S.N / S.sigma * ∑ n ∈ Finset.Ico 4 (2 * km + 9), smean (T n) z)
        + S.N / S.sigma * ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z) (t, x)) :
    Planar.cnormST (Ico 0 S.toFrame.Tstar) k g ≤ ENNReal.ofReal
      (masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(24 : ℝ) / 5)
        + masterK K0 CRc Cbar rfrak LC k * S.N ^ (-(31 : ℝ) / 20) + S.N ^ (-(53 : ℝ) / 10)) := by
  set K := casc_iii_coeffsOf LC hLC with hK
  set 𝒦 := masterK K0 CRc Cbar rfrak LC k
  have hNpos := S.N_pos; have hP := S.piL_pos; have hδ := S.delta_pos; have hY := S.Ystar_pos
  have hσ := S.sigma_pos
  have hYbr0 : 0 ≤ Ybr := zero_le_one.trans hYbr
  have hMm : K.Mcal km ≤ S.N ^ ((7 : ℝ) / 10) := by
    rw [hK, ← casc_iii_calM_eq LC hLC]
    exact casc_iii_calM_le_of_H0 hK0 hCR hr Cbar LC hLC hH0m
  have hmean := casc_iii_sc_sumMean_const_mem S K (T := T) (s := Finset.Ico 4 (2 * km + 9))
    (k := k) (a := 4) (b := 2 * km + 9) subset_rfl (S.N / S.sigma)
    (fun n hn ↦ hT n (Finset.Ico_subset_Ico_right (by omega) hn))
  have hrem' := casc_iii_sc_sum_mem S K (T := T) (k := k) (a := 2 * km + 9) (b := 4 * km + 21)
    (fun n hn ↦ hT n (Finset.Ico_subset_Ico_left (by omega) hn))
  have hrem := hrem'.const_mul (S.N / S.sigma)
  have hNs : 0 < S.N / S.sigma := div_pos hNpos hσ
  set Am := |S.N / S.sigma|
    * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 4 (2 * km + 9)) with hAm
  set Arem := |S.N / S.sigma| * (S.Ystar * (S.piL ^ 2)⁻¹
    * casc_iii_sfrakSum K S.delta k (2 * km + 9) (4 * km + 21)) with hArem
  have hAm0 : 0 ≤ Am := by
    rw [hAm]; have := casc_iii_sfrakSum_nonneg K hδ.le k 4 (2 * km + 9); positivity
  have hArem0 : 0 ≤ Arem := by
    rw [hArem]; have := casc_iii_sfrakSum_nonneg K hδ.le k (2 * km + 9) (4 * km + 21); positivity
  have hAr0 : 0 ≤ Ar := hramp.amp_nonneg S.toFrame.weight_one
  have hA₂0 : 0 ≤ A₂ := htwo.amp_nonneg S.toFrame.weight_one
  have hx1 := casc_iii_one_le_frakX hC k
  have cramp : Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi Pramp (t, x))
      ≤ ENNReal.ofReal (𝒦 * S.N ^ (-(24 : ℝ) / 5)) :=
    (hcomp Ar _ hAr0 hramp).1.trans (ENNReal.ofReal_le_ofReal
      (casc_iii_slot_ramp_le S hK0 hCR hr hC LC hLC h0 hr₀ hAr
        (CascIIIRampAux.casc_iii_ramp_omega_scale_le S k km hk hkm)))
  have ctwo : Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi Ptwo (t, x))
      ≤ ENNReal.ofReal ((frakX Cbar k * S.piL ^ 2) ^ k * A₂) := (hcomp A₂ _ hA₂0 htwo).2 htwoS
  have cmean : Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi
      (fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico 4 (2 * km + 9), smean (T n) z) (t, x))
        ≤ ENNReal.ofReal ((frakX Cbar k * S.piL ^ 2) ^ k * Am) :=
    (hcomp Am _ hAm0 hmean.1.toSharp).2 hmean.2
  have crem : Planar.cnormST S.toFrame.I k (fun t x ↦ natural N ζ Mi
      (fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z) (t, x))
        ≤ ENNReal.ofReal (S.N ^ (-(53 : ℝ) / 10)) := by
    refine (hcomp Arem _ hArem0 hrem.toSharp).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Arem
        ≤ 2 * Ybr * K.Mcal km * (S.N * S.N ^ (-(7 : ℝ) / 8) * S.delta ^ (2 * km + 9)) := by
      rw [hArem, abs_of_pos hNs]
      have := casc_iii_sc_rem_omega_amp_le S K hYs hk (le_refl (4 * km + 21))
        (J := 2 * km + 8)
      rwa [show 2 * km + 8 + 1 = 2 * km + 9 by ring] at this
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (casc_iii_slot_rem S hK0 hCR hr hC LC hLC hYbr0 hk hkm hxm hrkm hH0m)
  have hpieces := casc_iii_cnormST_pieces hz hM (Finset.univ : Finset (Fin 4))
    (P := ![Pramp, Ptwo, fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico 4 (2 * km + 9), smean (T n) z,
      fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z])
    (c := ![𝒦 * S.N ^ (-(24 : ℝ) / 5), (frakX Cbar k * S.piL ^ 2) ^ k * A₂,
      (frakX Cbar k * S.piL ^ 2) ^ k * Am, S.N ^ (-(53 : ℝ) / 10)])
    (n := k) (N := N)
    (fun i _ ↦ by
      fin_cases i
      · simpa using hramp.smooth
      · simpa using htwo.smooth
      · simpa using hmean.1.smooth
      · simpa using hrem.smooth)
    (fun i _ ↦ by
      fin_cases i
      · intro z hz'; simpa using hramp.vanish z hz'
      · intro z hz'; simpa using htwo.vanish z hz'
      · intro z hz'; simpa using hmean.1.vanish z hz'
      · intro z hz'; simpa using hrem.vanish z hz')
    (fun i _ ↦ by
      have h1 := casc_iii_one_le_masterK hK0 hCR hr Cbar LC hLC k
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ge_iff_le]; positivity
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, ge_iff_le]; positivity
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ge_iff_le]; positivity
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ge_iff_le]; positivity)
    (fun i _ ↦ by
      fin_cases i
      · simpa using cramp
      · simpa using ctwo
      · simpa using cmean
      · simpa using crem)
  rw [lem_5_8_bound_cnormST_congr (fun t ht ↦ funext (fun x ↦ hEq t ht x))]
  have e : (fun t x ↦ natural N ζ Mi (fun z ↦ Pramp z + Ptwo z
      + (S.N / S.sigma * ∑ n ∈ Finset.Ico 4 (2 * km + 9), smean (T n) z)
      + S.N / S.sigma * ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z) (t, x))
      = fun t x ↦ natural N ζ Mi (fun z ↦ ∑ i : Fin 4, (![Pramp, Ptwo,
          fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico 4 (2 * km + 9), smean (T n) z,
          fun z ↦ S.N / S.sigma * ∑ n ∈ Finset.Ico (2 * km + 9) (4 * km + 21), T n z]
            : Fin 4 → P3 → ℝ) i z) (t, x) := by
    funext t x; simp [natural, Fin.sum_univ_four, add_assoc]
  rw [e]
  refine hpieces.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmeans := casc_iii_slot_means_omega S hK0 hCR hr hC LC hLC hYbr hYs hk
    (show 2 * km + 9 ≤ 4 * km + 21 by omega) hkm hMm hM₂ hA₂ hrk
  have hAm' : Am = S.N / S.sigma
      * (S.Ystar * (S.piL ^ 2)⁻¹ * casc_iii_sfrakSum K S.delta k 4 (2 * km + 9)) := by
    rw [hAm, abs_of_pos hNs]
  rw [hAm']
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  linarith

end AffineCore.Construction.Cascade.CascIIIOmegaAux
