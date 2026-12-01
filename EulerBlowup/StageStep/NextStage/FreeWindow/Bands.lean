/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.StageStep.WindowKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.Drive

public import EulerBlowup.StageStep.NextStage.RecipeRow
import CAS.CEGA

/-!
# The sweep and coefficient bands of the free window

Before the manoeuvre the shear of the older layers sweeps the normalised tilt `childZ k` of the
child from `-1` to `1`, with derivative between `2.0987` and `2.6664` times `sigmaFlat (k - 1)`
(`childR_sweep_band`). The coefficients of the linear system by which the child grows stay within
1.5 percent of `sigmaFlat k` for every kinematic recipe of the child (`childR_coeff_band`), since
the swirl gradient of the child background stays near the parent gradient and the stretching over
the window is small. `windowR_exports` collects the free-window facts used by the chain step: the
parent tilt and shear vanish and the parent wave vector is vertical.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The sweep of the free window up to `τ ≤ min ts (manStart (k + 1))`: the child coordinate
`childZ k` has a derivative `ζ` bounded below by `0.99 |Omega (k - 1)|`, starts at `-1`, stays in
`[-1, 1]`, and `childZ k t + 1 ≤ 2.6664 sigmaFlat (k - 1) (t - t k)`. -/
private theorem childR_sweep_band_aux_sweep (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hts : ts ∈ Icc (T.pl.t k) t₁) (htklt : T.pl.t k < ts)
    (hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (hSC : ∀ u ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k u)
    (hSJ : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (τ : ℝ) (hτ : τ ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))))
    (hpos : ∀ t ∈ Icc (T.pl.t k) τ, 0 < T'.pl.xiN (k + 1) t 0) :
    ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) τ) ∧
    (∃ ζ : ℝ → ℝ, (∀ t ∈ Ioo (T.pl.t k) τ, HasDerivAt (T'.pl.childZ k) (ζ t) t) ∧
      (∀ t ∈ Ioo (T.pl.t k) τ, 2.0987 * T'.pl.sigmaFlat (k - 1) ≤ ζ t ∧
        ζ t ≤ 2.6664 * T'.pl.sigmaFlat (k - 1)) ∧
      (∀ t ∈ Ioo (T.pl.t k) τ, 0.99 * |T'.pl.Omega (k - 1) t| ≤ ζ t)) ∧
    T'.pl.childZ k (T.pl.t k) = -1 ∧
    (∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1) ∧
    (∀ t ∈ Icc (T.pl.t k) τ, T'.pl.childZ k t + 1 ≤
      2.6664 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k)) := by
  obtain ⟨_, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, _, _, _, hψ0, hσpos, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hrun' := hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hslope_out, -, -, -, -, -, -, -, -, -⟩ := hrun'
  set S := min ts (T'.pl.manStart (k + 1))
  have hSge : T.pl.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hSms : S ≤ T'.pl.manStart (k + 1) := min_le_right _ _
  have hSt1 : S ≤ t₁ := hSts.trans htst
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
      u hu (hSC u ⟨hu.1, hu.2.trans hSts⟩) (hτk0 u hu)
  obtain ⟨_, _, -, -, -, -, -, hz0, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hSge⟩
  have htIn1_lt : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htklt.trans_le htst
  have hξd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      (k + 1) (by omega) le_rfl htIn1_lt
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hSt1)
  have htInk_lt : T'.pl.tIn k < t₁ := by rw [htInk]; exact htkm1.trans_le (htks.trans htst)
  have hηd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      k hk (by omega) htInk_lt
  rw [htInk] at hηd
  set Dc : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.nbg (k + 1) t).D t
  set B0 : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.nbg k t).D t
  set ξ : ℝ → R2 := T'.pl.xiN (k + 1)
  set ζ : ℝ → ℝ := fun t ↦
    ((-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 1 * ξ t 0 -
      ξ t 1 * (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 0) /
      (ξ t 0) ^ 2
  have hξat : ∀ t ∈ Ioo (T.pl.t k) S,
      HasDerivAt ξ (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) t := by
    intro t ht
    have htlt : t < t₁ := lt_of_lt_of_le ht.2 hSt1
    have h := (hξd t ⟨ht.1.le, htlt.le⟩).hasDerivAt (Icc_mem_nhds ht.1 htlt)
    rw [chainR_drive_window_aux_nbgD T' (k + 1) t₁ t (by rw [htInk1]; exact ht.1.le) htlt.le] at h
    exact h
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun τ ↦ u τ i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hcore := fun t (ht : t ∈ Ioo (T.pl.t k) S) hξ0 Z hZ1 hzZ ↦
    chainR_drive_window_aux_core K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hreg hts hψk
      δE hδE hEsep hEk hSC hSJ hτk0 hΩk0 t ht hξ0 Z hZ1 hzZ
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hτS : τ ≤ S := hτ.2
  have hfτ := fun t (ht : t ∈ Icc (T.pl.t k) τ) ↦ hfacts t ⟨ht.1, ht.2.trans hτS⟩
  have hz : ∀ t ∈ Icc (T.pl.t k) τ, T'.pl.childZ k t =
      T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0 :=
    fun t ht ↦ (hfτ t ht).2.2.2.2.2.2.2.2 (hpos t ht)
  have hξcτ : ContinuousOn ξ (Icc (T.pl.t k) τ) := hξc.mono (Icc_subset_Icc le_rfl hτS)
  have hzc : ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) τ) := by
    refine ContinuousOn.congr (f := fun t ↦ T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0) ?_
        (fun t ht ↦ hz t ht)
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (hpos t ht).ne')
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn hξcτ
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξcτ
  have hζd : ∀ t ∈ Ioo (T.pl.t k) τ, HasDerivAt (T'.pl.childZ k) (ζ t) t := by
    intro t ht
    have ht' : t ∈ Ioo (T.pl.t k) S := ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩
    have h1 := hcoord (hξat t ht') 1
    have h0 := hcoord (hξat t ht') 0
    have hq := h1.div h0 (hpos t (Ioo_subset_Icc_self ht)).ne'
    have hev : T'.pl.childZ k =ᶠ[nhds t] ((fun τ ↦ ξ τ 1) / fun τ ↦ ξ τ 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change _ = ξ s 1 / ξ s 0
      exact hz s hs
    exact hq.congr_of_eventuallyEq hev
  have hzm1 : ∀ t ∈ Icc (T.pl.t k) τ, -1 - T'.pl.childZ k t ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux (P := fun s ↦ -1 - T'.pl.childZ k s)
      (P' := fun s ↦ -ζ s) (ε := 1) one_pos (continuousOn_const.sub hzc)
      (by show -1 - T'.pl.childZ k (T.pl.t k) ≤ 0; rw [hz0]; norm_num) ?_
    intro t ht hlo hhi
    refine ⟨(hζd t ht).const_sub (-1), ?_⟩
    have habs : |T'.pl.childZ k t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, hζeq, hbr1, -, hR, hAlo, _, hσ0, -⟩ :=
      hcore t ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩ (hpos t (Ioo_subset_Icc_self ht)) 2 (by norm_num) habs
    have hζt : ζ t = A * br + Rr := hζeq
    change -ζ t ≤ 0
    rw [hζt, neg_nonpos]
    norm_num at hbr1 hR
    exact chainR_drive_window_aux_arith2 _ A br Rr hσ0 hAlo (by linarith)
        (hR.trans (by nlinarith [hσ0]))
  have hzle1 : ∀ t ∈ Icc (T.pl.t k) τ, T'.pl.childZ k t ≤ 1 := by
    intro t ht
    rcases lt_or_ge t (T'.pl.manStart (k + 1)) with hlt | hge
    · exact ((hfτ t ht).2.2.2.2.2.2.1 hlt).le
    · have hteq : t = T'.pl.manStart (k + 1) := le_antisymm ((ht.2.trans hτS).trans hSms) hge
      have hms : T'.pl.manStart (k + 1) ≤ t₁ := by rw [← hteq]; exact (ht.2.trans hτS).trans hSt1
      have h := hslope_out hms
      rw [hX, one_mul] at h
      rw [hteq]; unfold Tower.TowerData.childZ; rw [h, div_self hψ0.ne']
  have hband : ∀ t ∈ Ioo (T.pl.t k) τ, 2.0987 * T'.pl.sigmaFlat (k - 1) ≤ ζ t ∧
      ζ t ≤ 2.6664 * T'.pl.sigmaFlat (k - 1) ∧
      0.99 * (T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t) ≤ ζ t := by
    intro t ht
    have habs : |T'.pl.childZ k t| ≤ 1 := by
      have h1 := hzle1 t (Ioo_subset_Icc_self ht)
      have h2 := hzm1 t (Ioo_subset_Icc_self ht)
      rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, hζeq, hbr1, hbr2, hR, hAlo, hAhi, hσ0, hAeq, -⟩ :=
      hcore t ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩ (hpos t (Ioo_subset_Icc_self ht)) 1 le_rfl habs
    have hζt : ζ t = A * br + Rr := hζeq
    rw [hζt, ← hAeq]
    norm_num at hbr1 hbr2 hR
    exact chainR_drive_window_aux_arith _ A br Rr hAlo hAhi (by linarith) (by linarith)
        (hR.trans (by nlinarith [hσ0]))
  have hlin : ∀ c s : ℝ, HasDerivAt (fun x : ℝ ↦ c * x) c s := fun c s ↦ by cas
  have hlow := fun t ht ↦ Tower.WindowKit.window_transport_estimates_aux_mono
    (fun s ↦ T'.pl.childZ k s - 2.0987 * T'.pl.sigmaFlat (k - 1) * s) (fun s ↦
      ζ s - 2.0987 * T'.pl.sigmaFlat (k - 1)) (T.pl.t k) τ
    (hzc.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hζd s hs).sub (hlin (2.0987 * T'.pl.sigmaFlat (k - 1)) s))
    (fun s hs ↦ by linarith [(hband s hs).1]) t ht
  have hzfacts : ∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1 ∧
      2.0987 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k) ≤ T'.pl.childZ k t + 1 := by
    intro t ht
    have h1 := hlow t ht
    simp only [hz0] at h1
    exact ⟨by linarith [hzm1 t ht], hzle1 t ht, by linarith⟩
  have hup := fun t ht ↦ Tower.WindowKit.window_transport_estimates_aux_mono
    (fun s ↦ 2.6664 * T'.pl.sigmaFlat (k - 1) * s - T'.pl.childZ k s) (fun s ↦
      2.6664 * T'.pl.sigmaFlat (k - 1) - ζ s) (T.pl.t k) τ
    ((continuousOn_const.mul continuousOn_id).sub hzc)
    (fun s hs ↦ (hlin (2.6664 * T'.pl.sigmaFlat (k - 1)) s).sub (hζd s hs))
    (fun s hs ↦ by linarith [(hband s hs).2.1]) t ht
  have hom : ∀ t ∈ Ioo (T.pl.t k) τ, 0.99 * |T'.pl.Omega (k - 1) t| ≤ ζ t := by
    intro t ht
    have habs : |T'.pl.childZ k t| ≤ 1 := by
      have h1 := hzle1 t (Ioo_subset_Icc_self ht)
      have h2 := hzm1 t (Ioo_subset_Icc_self ht)
      rw [abs_le]; constructor <;> linarith
    obtain ⟨A, br, Rr, hζeq, hbr1, _, hR, hAlo, _, hσ0, hAeq, -⟩ :=
      hcore t ⟨ht.1, lt_of_lt_of_le ht.2 hτS⟩ (hpos t (Ioo_subset_Icc_self ht)) 1 le_rfl habs
    have hζt : ζ t = A * br + Rr := hζeq
    have hSJt := hSJ t ⟨ht.1.le, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hτS) hSts⟩
    obtain ⟨c1, _⟩ := (hSJt (k - 1) (by omega)).conj
    have hexp2 : (0.9999999 : ℝ) ≤ Real.exp (-1e-7) := by cega
    have hc0 : 0 < T'.conjFactor (k - 1) t := lt_of_lt_of_le (by linarith) (hexp2.trans c1)
    have hA0 : 0 ≤ A := le_trans (by positivity) hAlo
    have hΩ0 : 0 ≤ T'.pl.Omega (k - 1) t := by
      have : 0 ≤ T'.conjFactor (k - 1) t * T'.pl.Omega (k - 1) t := by rw [← hAeq]; exact hA0
      exact (mul_nonneg_iff_of_pos_left hc0).1 this
    have hAΩlo : 0.9999999 * T'.pl.Omega (k - 1) t ≤ A := by
      rw [hAeq]; exact mul_le_mul_of_nonneg_right (hexp2.trans c1) hΩ0
    norm_num at hbr1 hR
    have hAbr : A * (77635979 / 78125000) ≤ A * br := mul_le_mul_of_nonneg_left hbr1 hA0
    have hR' := (abs_le.1 hR).1
    rw [abs_of_nonneg hΩ0, hζt]
    linarith [hAΩlo, hAbr, hR', hAlo, hσ0, hΩ0]
  refine ⟨hzc, ⟨ζ, hζd, fun t ht ↦ ⟨(hband t ht).1, (hband t ht).2.1⟩, hom⟩, hz0,
    fun t ht ↦ ⟨(hzfacts t ht).1, (hzfacts t ht).2.1⟩, fun t ht ↦ ?_⟩
  have h1 := hup t ht
  simp only [hz0] at h1
  linarith

/-- The sweep band of the free window `[t k, S]`: `childZ k` is continuous with derivative between
`2.0987` and `2.6664` times `sigmaFlat (k - 1)`, runs from `-1` through `[-1, 1]`, the manoeuvre
starts at least `0.7 / sigmaFlat (k - 1)` after `t k`, the amplitudes of the parent and grandparent
agree with the tower, and the child wave vector has positive first component. -/
theorem childR_sweep_band
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁)
    (S : ℝ) (hS : S ∈ Icc (T.pl.t k) t₁) (hSm : S ≤ T'.pl.manStart (k + 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s)
    (hjets : ∀ u ∈ Icc (T.pl.t k) S, StageJets Cε T' k u)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (htr : ∀ u ∈ Ioo (T.pl.t k) S, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
      |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.Omega k u = 0)
    (hσ : 1 ≤ k → 0 < T.pl.sigmaFlat (k - 1)) :
    ContinuousOn (T'.pl.childZ k) (Icc (T.pl.t k) S) ∧
    (∃ ζ : ℝ → ℝ, (∀ t ∈ Ioo (T.pl.t k) S, HasDerivAt (T'.pl.childZ k) (ζ t) t) ∧
      (∀ t ∈ Ioo (T.pl.t k) S,
        2.0987 * T.pl.sigmaFlat (k - 1) ≤ ζ t ∧ ζ t ≤ 2.6664 * T.pl.sigmaFlat (k - 1)) ∧
      (∀ t ∈ Ioo (T.pl.t k) S, 0.99 * |T'.pl.Omega (k - 1) t| ≤ ζ t)) ∧
    T'.pl.childZ k (T.pl.t k) = -1 ∧
    (∀ t ∈ Icc (T.pl.t k) S, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1) ∧
    (S = T'.pl.manStart (k + 1) → T.pl.t k + 0.7 / T.pl.sigmaFlat (k - 1) ≤
      T'.pl.manStart (k + 1)) ∧
    (T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k ∧
     T'.pl.Aflat (k - 1) = T.pl.Aflat (k - 1) ∧ T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1)) ∧
    (∀ t ∈ Icc (T.pl.t k) S, 0 < T'.pl.xiN (k + 1) t 0) := by
  obtain ⟨hκ, hk, _, ht0D, _, _, htInk1, htInk, htkm1, hlay, _, _, hψ0, _, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
  have hrun' := hrun
  obtain ⟨hag, -, -, -, -, -, -, -, -, -, hslope_out, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hσT : 0 < T.pl.sigmaFlat (k - 1) := hσ hk
  have hdict : T'.pl.Aflat k = T.pl.Aflat k ∧ T'.pl.sigmaFlat k = T.pl.sigmaFlat k ∧
      T'.pl.Aflat (k - 1) = T.pl.Aflat (k - 1) ∧ T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) :=
    ⟨(hlay k le_rfl).2.1, (hlay k le_rfl).2.2.2.1, (hlay (k - 1) (by omega)).2.1, hσeq⟩
  have hSS : min S (T'.pl.manStart (k + 1)) = S := min_eq_left hSm
  have hSC : ∀ u ∈ Icc (T.pl.t k) S, Tower.StageCond T.pl T'.pl k u := fun u hu ↦ (hcar u hu).1.1
  have hSJ : ∀ u ∈ Ico (T.pl.t k) S, StageJets Cε T' k u :=
    fun u hu ↦ hjets u (Ico_subset_Icc_self hu)
  have hτk0' : ∀ u ∈ Icc (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 :=
    fun u hu ↦ hτk0 u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have hΩk0' : ∀ u ∈ Ico (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 :=
    fun u hu ↦ hΩk0 u ⟨hu.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
      u ⟨hu.1, by rw [hSS]; exact hu.2⟩ (hSC u hu) (hτk0' u ⟨hu.1, by rw [hSS]; exact hu.2⟩)
  obtain ⟨hvert0, hy0, -, -, -, -, -, hz0, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hS.1⟩
  have hξ00 : T'.pl.xiN (k + 1) (T.pl.t k) 0 = 1 :=
    chainR_drive_window_aux_entry K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS hvert0 hy0
  rcases eq_or_lt_of_le hS.1 with hSeq | htklt
  · have hI : Icc (T.pl.t k) S = {T.pl.t k} := by rw [← hSeq, Icc_self]
    have hemp : ∀ t, t ∉ Ioo (T.pl.t k) S := fun t ht ↦ by
      rw [← hSeq] at ht; exact lt_irrefl _ (ht.1.trans ht.2)
    refine ⟨by rw [hI]; exact continuousOn_singleton _ _,
        ⟨fun _ ↦ 0, fun t ht ↦ absurd ht (hemp t), fun t ht ↦ absurd ht (hemp t),
      fun t ht ↦ absurd ht (hemp t)⟩, hz0, ?_, fun hSm' ↦ ?_, hdict, ?_⟩
    · intro t ht
      rw [hI] at ht
      rw [show t = T.pl.t k from ht, hz0]; norm_num
    · exfalso; rw [hSm'] at hSeq; linarith
    · intro t ht
      rw [hI] at ht
      rw [show t = T.pl.t k from ht, hξ00]; exact one_pos
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01 := by
    have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
      stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hag hD.state
    have h := (schedule_sizes_ring _ T' Cn k hS').1 k hk le_rfl
    exact ⟨h.1, h.2.1.trans (by norm_num)⟩
  have hSt1 : S ≤ t₁ := hS.2
  have htIn1_lt : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htklt.trans_le hSt1
  have hξd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      (k + 1) (by omega) le_rfl htIn1_lt
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hSt1)
  have htInk_lt : T'.pl.tIn k < t₁ := by rw [htInk]; exact htkm1.trans_le (hS.1.trans hSt1)
  have hηd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      k hk (by omega) htInk_lt
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.pl.xiN k s 1) (Icc (T.pl.t k) S) := by
    have h : ContinuousOn (T'.pl.xiN k) (Icc (T.pl.t k) S) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le hSt1)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  have hint : ∀ τ ∈ Icc (T.pl.t k) S, (∀ t ∈ Icc (T.pl.t k) τ, 0 < T'.pl.xiN (k + 1) t 0) →
      (∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1 ∧
        2.0987 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k) ≤ T'.pl.childZ k t + 1) ∧
      |Real.log ((T'.pl.xiN (k + 1) τ 0 * T'.pl.xiN k τ 1) /
          (T'.pl.xiN (k + 1) (T.pl.t k) 0 * T'.pl.xiN k (T.pl.t k) 1))| ≤ 1.4e-5 ∧
      (-(1.4e-5 : ℝ) ≤ Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
        Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634) := fun τ hτ hpos ↦
    chainR_drive_window_aux_interval K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
          aPrevNext c T' t₁ S hD hrun hreg hS
      htklt hψk δE hδE hEsep hEk hSC hSJ hτk0' hΩk0' htr τ ⟨hτ.1, by rw [hSS]; exact hτ.2⟩ hpos
  have hξc0 : ContinuousOn (fun t ↦ T'.pl.xiN (k + 1) t 0) (Icc (T.pl.t k) S) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξc
  have hposAll : ∀ t ∈ Icc (T.pl.t k) S, 0 < T'.pl.xiN (k + 1) t 0 :=
    Kit.pos_on_Icc_of_abs_log_le hξc0 hyc (by rw [hξ00]; exact one_pos)
      (fun t ht ↦ (hfacts t ht).2.1) (fun τ hτ hpos ↦ (hint τ hτ hpos).2.1)
  obtain ⟨hzc, ⟨ζ, hζd, hband, hom⟩, -, hzb, hup⟩ :=
    childR_sweep_band_aux_sweep K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hreg hS
      htklt hψk δE hδE hEsep hEk hSC hSJ hτk0' hΩk0' S ⟨hS.1, by rw [hSS]⟩ hposAll
  refine ⟨hzc, ⟨ζ, hζd, fun t ht ↦ by rw [← hσeq]; exact hband t ht, hom⟩, hz0, hzb,
      fun hSm' ↦ ?_, hdict, hposAll⟩
  have hms1 : T'.pl.manStart (k + 1) ≤ t₁ := by rw [← hSm']; exact hSt1
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hz1 : T'.pl.childZ k S = 1 := by
    have h := hslope_out hms1
    rw [hX, one_mul] at h
    rw [hSm']; unfold Tower.TowerData.childZ; rw [h, div_self hψ0.ne']
  have h2 := hup S ⟨hS.1, le_rfl⟩
  rw [hz1, hσeq] at h2
  rw [← hSm']
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hσT]
  linarith

/-- The free-window facts used by the chain step: on `[t k, S]` the parent tilt and shear vanish,
the parent wave vector is vertical with positive height, parent and child are transverse,
`childZ k ∈ [-1, 1]` and `khat k ∈ [0.993, 1.0001]`. -/
theorem windowR_exports
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁)
    (S : ℝ) (hS : S ∈ Icc (T.pl.t k) t₁) (hSm : S ≤ T'.pl.manStart (k + 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s)
    (hjets : ∀ u ∈ Icc (T.pl.t k) S, StageJets Cε T' k u)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (htr : ∀ u ∈ Ioo (T.pl.t k) S, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
      |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.Omega k u = 0)
    (hσ : 1 ≤ k → 0 < T.pl.sigmaFlat (k - 1)) :
    ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0 ∧ T'.pl.Omega k u = 0 ∧
    T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
      0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
      -1 ≤ T'.pl.childZ k u ∧
      T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001 := by
  obtain ⟨hκ, hk, _, _, _, _, _, _, _, _, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
  have hrun' := hrun
  obtain ⟨hag, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hSS : min S (T'.pl.manStart (k + 1)) = S := min_eq_left hSm
  have hSC : ∀ u ∈ Icc (T.pl.t k) S, Tower.StageCond T.pl T'.pl k u := fun u hu ↦ (hcar u hu).1.1
  have hSJ : ∀ u ∈ Ico (T.pl.t k) S, StageJets Cε T' k u :=
    fun u hu ↦ hjets u (Ico_subset_Icc_self hu)
  have hτk0' : ∀ u ∈ Icc (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 :=
    fun u hu ↦ hτk0 u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have hΩk0' : ∀ u ∈ Ico (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 :=
    fun u hu ↦ hΩk0 u ⟨hu.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
      u ⟨hu.1, by rw [hSS]; exact hu.2⟩ (hSC u hu) (hτk0' u ⟨hu.1, by rw [hSS]; exact hu.2⟩)
  obtain ⟨hvert0, hy0, -, -, -, -, -, _, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hS.1⟩
  have hξ00 : T'.pl.xiN (k + 1) (T.pl.t k) 0 = 1 :=
    chainR_drive_window_aux_entry K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS hvert0 hy0
  obtain ⟨-, -, -, hzb, -, -, hpos⟩ :=
    childR_sweep_band K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD c
        T' t₁ hrun hreg
    S hS hSm hcar hjets δE hδE hEsep hEk htr hτk0 hΩk0 hσ
  have hkhat : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.khat k u = T'.pl.xiN (k + 1) u 0 := by
    intro u hu
    obtain ⟨hvert, hy, -⟩ := hfacts u hu
    unfold Tower.TowerData.khat
    rw [hvert, norm_smul, Real.norm_eq_abs, abs_of_pos hy]
    have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [he1, mul_one, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
    exact (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) u)).1
  intro u hu
  obtain ⟨hvert, hy, -⟩ := hfacts u hu
  have hlev : 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) := by
    rw [hvert, inner_smul_right,
        (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) u)).1]
    exact mul_pos hy (hpos u hu)
  refine ⟨hτk0 u hu, hΩk0 u hu, hvert, hy, hlev, (hzb u hu).1, (hzb u hu).2, ?_⟩
  rcases eq_or_lt_of_le hS.1 with hSeq | htklt
  · have hu0 : u = T.pl.t k := le_antisymm (by rw [hSeq]; exact hu.2) hu.1
    rw [hkhat u hu, hu0, hξ00]; norm_num
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01 := by
    have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
      stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hag hD.state
    have h := (schedule_sizes_ring _ T' Cn k hS').1 k hk le_rfl
    exact ⟨h.1, h.2.1.trans (by norm_num)⟩
  obtain ⟨-, hprod, hylo, hyhi⟩ :=
    chainR_drive_window_aux_interval K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hreg hS
      htklt hψk δE hδE hEsep hEk hSC hSJ hτk0' hΩk0' htr u ⟨hu.1, by rw [hSS]; exact hu.2⟩
        (fun t ht ↦ hpos t ⟨ht.1, ht.2.trans hu.2⟩)
  rw [hξ00, one_mul] at hprod
  have hx0 : 0 < T'.pl.xiN (k + 1) u 0 := hpos u hu
  have hsplit : Real.log (T'.pl.xiN (k + 1) u 0) =
      Real.log (T'.pl.xiN (k + 1) u 0 * T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) -
        Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) := by
    rw [mul_div_assoc, Real.log_mul hx0.ne' (div_pos hy hy0).ne']; ring
  have h1 := (abs_le.1 hprod).1
  have h2 := (abs_le.1 hprod).2
  have hlo : -0.00636 ≤ Real.log (T'.pl.xiN (k + 1) u 0) := by rw [hsplit]; linarith
  have hhi : Real.log (T'.pl.xiN (k + 1) u 0) ≤ 2.8e-5 := by rw [hsplit]; linarith
  rw [hkhat u hu]
  constructor
  · have h := Real.add_one_le_exp (-0.00636 : ℝ)
    have h' : Real.exp (-0.00636) ≤ T'.pl.xiN (k + 1) u 0 := by
      rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 hlo
    linarith
  · have h' : T'.pl.xiN (k + 1) u 0 ≤ Real.exp 2.8e-5 := by
      rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 hhi
    have h'' : Real.exp (2.8e-5 : ℝ) ≤ 1.0001 := by cega
    linarith

/-- Arithmetic step of `childR_coeff_band`: with `P`, `fa`, `fb` near 1, the two coefficient
expressions lie in `[0.999, 1.015] σk` and `[0.992, 1.001] σk`. -/
private theorem childR_coeff_band_aux_arith (σk P Q ρ1 s fa fb : ℝ) (hσ : 0 < σk)
    (hP1 : 1 - 1.4e-5 ≤ P)
    (hP2 : P ≤ 1.00639)
    (hQ1 : 1 - 1.4e-5 ≤ Q) (hQ2 : Q ≤ 1.000015) (hρ1 : |ρ1| ≤ 8e-9) (hs1 : 1 - 5e-9 ≤ s)
    (hs2 : s ≤ 1 + 5e-9)
    (hfa1 : 1 - 2e-7 ≤ fa) (hfa2 : fa ≤ 1 + 2e-7) (hfb1 : 1 - 1e-6 ≤ fb) (hfb2 : fb ≤ 1 + 1e-6) :
    (1 - 1 / 1000) * σk ≤ σk * (P ^ 2 * (1 + ρ1) / (Q * s)) * fa ∧
    σk * (P ^ 2 * (1 + ρ1) / (Q * s)) * fa ≤ (1 + 3 / 200) * σk ∧
    (1 - 1 / 125) * σk ≤ σk * (s * Q / P) * fb ∧ σk * (s * Q / P) * fb ≤ (1 + 1 / 1000) * σk := by
  have hX1 : 0.9995 ≤ P ^ 2 * (1 + ρ1) / (Q * s) := by cega
  have hX2 : P ^ 2 * (1 + ρ1) / (Q * s) ≤ 1.0129 := by cega
  have hY1 : 0.9936 ≤ s * Q / P := by cega
  have hY2 : s * Q / P ≤ 1.00003 := by cega
  set X := P ^ 2 * (1 + ρ1) / (Q * s)
  set Y := s * Q / P
  have e1 : σk * (P ^ 2 * (1 + ρ1) / (Q * s)) * fa = σk * (X * fa) := by ring
  have e2 : σk * (s * Q / P) * fb = σk * (Y * fb) := by ring
  have l1 : (1 - 1 / 1000 : ℝ) ≤ X * fa := by cega
  have l2 : X * fa ≤ 1 + 3 / 200 := by cega
  have l3 : (1 - 1 / 125 : ℝ) ≤ Y * fb := by cega
  have l4 : Y * fb ≤ 1 + 1 / 1000 := by cega
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left l1 hσ.le; linarith
  · have := mul_le_mul_of_nonneg_left l2 hσ.le; linarith
  · have := mul_le_mul_of_nonneg_left l3 hσ.le; linarith
  · have := mul_le_mul_of_nonneg_left l4 hσ.le; linarith

/-- Size facts for `childR_coeff_band`: the log bounds on `P` and `Q` put them near 1, and the
normalisation and amplitude ratios are within `8·10⁻⁹` and `5·10⁻⁹` of 1. -/
private theorem childR_coeff_band_aux_sizes (A A0 ξ0 nrm Nn Af4 P Q : ℝ) (hA0 : 0 < A0)
    (hξ0 : 0 < ξ0) (hP : 0 < P)
    (hQ : 0 < Q) (hA1 : Real.exp (-(1e-6 : ℝ)) * A0 ≤ A) (hG1 : |Nn - A * ξ0| ≤ nrm * (5e-9 * A0))
    (hnrm : nrm ≤ 1.4143 * ξ0) (hG2 : |Af4 - A0| ≤ 5e-9 * A0)
    (hlo : -(1.4e-5 : ℝ) ≤ Real.log P) (hhi : Real.log P ≤ 0.00634) (hq : |Real.log Q| ≤ 1.4e-5) :
    1 - 1.4e-5 ≤ P ∧ P ≤ 1.00639 ∧ 1 - 1.4e-5 ≤ Q ∧ Q ≤ 1.000015 ∧
    |(Nn - A * ξ0) / (A * ξ0)| ≤ 8e-9 ∧
    1 - 5e-9 ≤ Real.sqrt (Af4 / A0) ∧ Real.sqrt (Af4 / A0) ≤ 1 + 5e-9 ∧ 0 < Af4 := by
  have hexp : Real.exp (-(1e-6 : ℝ)) ≥ 1 - 1e-6 := by
    have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  have hA : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA0) hA1
  have hAξ : 0 < A * ξ0 := mul_pos hA hξ0
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨hP1, hP2'⟩ := Tower.WindowKit.child_coeff_band_aux_expb P 1.4e-5 0.00634 hP hlo
      hhi (by norm_num)
  obtain ⟨hQ1, hQ2'⟩ := Tower.WindowKit.child_coeff_band_aux_expb Q 1.4e-5 1.4e-5 hQ hq1
      hq2 (by norm_num)
  obtain ⟨g1, g2⟩ := abs_le.1 hG2
  have hAf4 : 0 < Af4 := by linarith
  refine ⟨hP1, by nlinarith, hQ1, by nlinarith, ?_, ?_, ?_, hAf4⟩
  · rw [abs_div, abs_of_pos hAξ, div_le_iff₀ hAξ]
    refine hG1.trans ?_
    have h0 := mul_le_mul_of_nonneg_right hexp hA0.le
    have h2 : nrm * (5e-9 * A0) ≤ (1.4143 * ξ0) * (5e-9 * (1.0000011 * A)) :=
      mul_le_mul hnrm (by nlinarith) (by positivity) (by positivity)
    nlinarith
  · have hq' : (1 - 5e-9) ^ 2 ≤ Af4 / A0 := by rw [le_div_iff₀ hA0]; norm_num; linarith
    calc (1 - 5e-9 : ℝ) = Real.sqrt ((1 - 5e-9) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Af4 / A0) := Real.sqrt_le_sqrt hq'
  · have hq' : Af4 / A0 ≤ (1 + 5e-9) ^ 2 := by rw [div_le_iff₀ hA0]; norm_num; linarith
    calc Real.sqrt (Af4 / A0) ≤ Real.sqrt ((1 + 5e-9) ^ 2) := Real.sqrt_le_sqrt hq'
      _ = 1 + 5e-9 := Real.sqrt_sq (by norm_num)

/-- For `|x| ≤ 10⁻⁷`, `exp x ∈ [1 - 2·10⁻⁷, 1 + 2·10⁻⁷]`. -/
private theorem childR_coeff_band_aux_exp7 (x : ℝ) (hx : |x| ≤ 1e-7) : 1 - 2e-7 ≤ Real.exp x ∧
    Real.exp x ≤ 1 + 2e-7 := by
  cega

/-- The swirl gradient `G` of the node background is the gradient of `GamFlat m t` at the node, and
it is within `2 H ‖nodeRel m t‖` of the gradient at the centre when the Hessian is at most `H`. -/
private theorem childR_coeff_band_aux_nbgG (Tr : TowerData g κc Pr) (m : ℕ) (τ' t : ℝ)
    (hl : Tr.pl.tIn m ≤ t) (ht : t ≤ τ') (H : ℝ)
    (hC2 : ∀ x ∈ segment ℝ (0 : R2) (Tr.nodeRel m t),
      DifferentiableAt ℝ (Tr.GamFlat m t) x ∧ DifferentiableAt ℝ (fderiv ℝ (Tr.GamFlat m t)) x ∧
      ‖fderiv ℝ (fderiv ℝ (Tr.GamFlat m t)) x‖ ≤ H) :
    (Tr.nbg m τ').G t = (fderiv ℝ (Tr.GamFlat m t) (Tr.nodeRel m t) (e 0)) • e 0 +
      (fderiv ℝ (Tr.GamFlat m t) (Tr.nodeRel m t) (e 1)) • e 1 ∧
    ‖(Tr.nbg m τ').G t - ((pd 0 (Tr.GamFlat m t) 0) • e 0 + (pd 1 (Tr.GamFlat m t) 0) • e 1)‖ ≤
      2 * (H * ‖Tr.nodeRel m t‖) := by
  set p := Tr.nodeRel m t
  set F := Tr.GamFlat m t
  have hcl : max (min t τ') (Tr.pl.tIn m) = t := by rw [min_eq_left ht, max_eq_left hl]
  have hTh : (Tr.nbg m τ').Th t = fun x ↦ F (p + x) := by
    funext x
    change Tr.GamFlat m (min t τ') (Tr.nodeRel m (max (min t τ') (Tr.pl.tIn m)) + x) = F (p + x)
    rw [hcl, min_eq_left ht]
  have hpmem : p ∈ segment ℝ (0 : R2) p := right_mem_segment _ _ _
  have h0mem : (0 : R2) ∈ segment ℝ (0 : R2) p := left_mem_segment _ _ _
  have hdp : DifferentiableAt ℝ F p := (hC2 p hpmem).1
  have hsh : HasFDerivAt (fun x : R2 ↦ p + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    ((hasFDerivAt_const p 0).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
  have hcomp : HasFDerivAt (fun x ↦ F (p + x))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.id ℝ R2)) 0 := by
    have hg : HasFDerivAt F (fderiv ℝ F p) ((fun x : R2 ↦ p + x) 0) := by
      simp only [add_zero]; exact hdp.hasFDerivAt
    exact hg.comp 0 hsh
  have hpd : ∀ j : Fin 2, pd j ((Tr.nbg m τ').Th t) 0 = fderiv ℝ F p (e j) := by
    intro j; simp only [pd, hTh, hcomp.fderiv, ContinuousLinearMap.comp_id]
  have hG : (Tr.nbg m τ').G t = (fderiv ℝ F p (e 0)) • e 0 + (fderiv ℝ F p (e 1)) • e 1 := by
    change (pd 0 ((Tr.nbg m τ').Th t) 0) • e 0 + (pd 1 ((Tr.nbg m τ').Th t) 0) • e 1 = _
    rw [hpd 0, hpd 1]
  refine ⟨hG, ?_⟩
  have hMV : ‖fderiv ℝ F p - fderiv ℝ F 0‖ ≤ H * ‖p - 0‖ :=
    (convex_segment (0 : R2) p).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ ((hC2 x hx).2.1.hasFDerivAt).hasFDerivWithinAt)
        (fun x hx ↦ (hC2 x hx).2.2) h0mem hpmem
  rw [sub_zero] at hMV
  rw [hG]
  simp only [pd]
  have hc : ∀ j : Fin 2, |fderiv ℝ F p (e j) - fderiv ℝ F 0 (e j)| ≤ H * ‖p‖ := by
    intro j
    have h1 : |(fderiv ℝ F p - fderiv ℝ F 0) (e j)| ≤
        ‖fderiv ℝ F p - fderiv ℝ F 0‖ * ‖(e j : R2)‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    have he : ‖(e j : R2)‖ = 1 := by simp [e]
    rw [he, mul_one, sub_apply] at h1
    exact h1.trans hMV
  calc ‖fderiv ℝ F p (e 0) • (e 0 : R2) + fderiv ℝ F p (e 1) • (e 1 : R2) -
        (fderiv ℝ F 0 (e 0) • e 0 + fderiv ℝ F 0 (e 1) • e 1)‖
      = ‖(fderiv ℝ F p (e 0) - fderiv ℝ F 0 (e 0)) • (e 0 : R2) +
        (fderiv ℝ F p (e 1) - fderiv ℝ F 0 (e 1)) • (e 1 : R2)‖ := by
        congr 1; simp only [sub_smul]; abel
    _ ≤ ‖(fderiv ℝ F p (e 0) - fderiv ℝ F 0 (e 0)) • (e 0 : R2)‖ +
        ‖(fderiv ℝ F p (e 1) - fderiv ℝ F 0 (e 1)) • (e 1 : R2)‖ := norm_add_le _ _
    _ = |fderiv ℝ F p (e 0) - fderiv ℝ F 0 (e 0)| + |fderiv ℝ F p (e 1) - fderiv ℝ F 0 (e 1)| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; simp [e]
    _ ≤ H * ‖p‖ + H * ‖p‖ := add_le_add (hc 0) (hc 1)
    _ = 2 * (H * ‖p‖) := by ring

/-- The coefficients of a kinematic recipe written out: `R.xiN = xiN m`,
`bc = kappaC exp (-imu) / κc · xiN m 0` and `ac = -⟨perp xiN, G⟩ / (‖xiN‖² Aflat) · exp imu`. -/
theorem childR_coeff_band_aux_coef (Tr : TowerData g κc Pr) (hκ : 0 < κc) (m : ℕ) (τ' t : ℝ)
    (R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m τ')) (hK : Tr.IsKinOnRing m τ' R)
    (ht : t ∈ Icc (Tr.pl.tIn m) τ') :
    R.xiN t = Tr.pl.xiN m t ∧
    R.bc t = ((Tr.nbg m τ').kappaC t * Real.exp (-(Tr.nbg m τ').imu t) / κc) * (Tr.pl.xiN m t 0) ∧
    R.ac t = (-(inner ℝ (perp (Tr.pl.xiN m t)) ((Tr.nbg m τ').G t)) /
      (‖Tr.pl.xiN m t‖ ^ 2 * (Tr.nbg m τ').Aflat)) *
      Real.exp ((Tr.nbg m τ').imu t) := by
  have hx : R.xiN t = Tr.pl.xiN m t := (hK.xiN_eq t ht).symm
  obtain ⟨ha, hb⟩ := hK.exact t ht
  refine ⟨hx, ?_, ?_⟩
  · have hb' : R.b t = (Tr.nbg m τ').kappaC t * R.b0 t / κc := by grind
    change R.bd t * Real.exp (-(Tr.nbg m τ').imu t) = _
    have : R.bd t = R.b t := rfl
    rw [this, hb']
    have hb0 : R.b0 t = Tr.pl.xiN m t 0 := by change Layer.xiN R.Xt t 0 = _; rw [← hx]; rfl
    rw [hb0]; ring
  · change R.ad t * Real.exp ((Tr.nbg m τ').imu t) = _
    have : R.ad t = R.a t := rfl
    rw [this, ha]
    change Layer.aCoef (Tr.nbg m τ').toBackground R.Xt t * _ = _
    unfold Layer.aCoef
    have hxi : Layer.xiN R.Xt t = Tr.pl.xiN m t := by rw [← hx]; rfl
    rw [hxi]

/-- On the free window the parent amplitude `Theta k` is constant and negative, the parent wave
vector is vertical with positive height, and `Agrad k = -Theta k · N k · xiN k 1`. -/
private theorem childR_coeff_band_aux_Theta (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (S : ℝ) (hS : S ∈ Icc (T.pl.t k) t₁) (hSm : S ≤ T'.pl.manStart (k + 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.Omega k u = 0)
    (hPDEk : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k S) :
    ∀ t ∈ Icc (T.pl.t k) S,
      T'.pl.Theta k t = T'.pl.Theta k (T.pl.t k) ∧ T'.pl.Theta k (T.pl.t k) < 0 ∧ 0 < T'.pl.N k ∧
      T'.pl.xiN k t = (T'.pl.xiN k t 1) • e 1 ∧ 0 < T'.pl.xiN k t 1 ∧
      T'.pl.Agrad k t = -(T'.pl.Theta k (T.pl.t k)) * T'.pl.N k * (T'.pl.xiN k t) 1 := by
  obtain ⟨hκ, hk, _, _, _, _, _, htInk, htkm1, hlay, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
      u ⟨hu.1, by rw [min_eq_left hSm]; exact hu.2⟩ (hcar u hu).1.1 (hτk0 u hu)
  have hN : 0 < T'.pl.N k := by
    unfold Tower.TowerData.N; rw [ite_eq_right hk0]; exact Real.exp_pos _
  have htInle : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  obtain ⟨R, hKR, hAmp, Kc', hRH, -⟩ := hPDEk
  have hwf := hRH.wf
  have hμ := K2_amp_ode_ring_aux_mu_cont T' k S hwf
  have hprop := Layer.Rtil_prop R hμ
  have hJ : Icc (T'.nbg k S).tIn (T'.nbg k S).τ = Icc (T'.pl.tIn k) S := rfl
  have hsJ : T'.pl.tIn k ∈ Icc (T'.pl.tIn k) S := ⟨le_rfl, htInle.trans hS.1⟩
  have hReq : ∀ s ∈ Icc (T'.pl.tIn k) S, R.Rtil s (T'.pl.tIn k) = T'.pl.Rhat k s (T'.pl.tIn k) :=
    fun s hs ↦ hKR.Rtil_eq (T'.pl.tIn k) hsJ s hs
  have hode : ∀ t ∈ Icc (T'.pl.tIn k) S, HasDerivWithinAt (T'.pl.growth k)
      ((T'.nbg k S).sigma κc * R.ac t * T'.pl.whatD k t) (Icc (T'.pl.tIn k) S) t := by
    intro t ht
    have heqn := hprop.eqn (T'.pl.tIn k) (by rw [hJ]; exact hsJ) t (by rw [hJ]; exact ht)
    rw [hJ] at heqn
    have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k))
        ((((T'.nbg k S).sigma κc • ampGen (R.ac t) (R.bc t)).comp (T'.pl.Rhat k t (T'.pl.tIn k))))
          (Icc (T'.pl.tIn k) S) t := by
      rw [← hReq t ht]
      exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) ht
    have hvec : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k) (e 0))
        ((((T'.nbg k S).sigma κc • ampGen (R.ac t) (R.bc t)).comp
          (T'.pl.Rhat k t (T'.pl.tIn k))) (e 0))
        (Icc (T'.pl.tIn k) S) t := by
      simpa using h1.clm_apply (hasDerivWithinAt_const t _ (e 0))
    have h2 := Tower.hasDerivWithinAt_apply_coord hvec 0
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, mul_assoc]
    rfl
  have hNm : T'.pl.N (k - 1) = T.pl.N (k - 1) := by
    have hag := hrun.1.pl
    unfold Tower.TowerData.N
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0]; simp [hag.base]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), (hag.params (k - 1) (by omega)).1]
  have hNpos : 0 < T.pl.N (k - 1) := by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hramp : ∀ t, T.pl.t k ≤ t → T'.pl.ramp k t = 1 := by
    intro t ht
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end k hk le_rfl
    have hre' : (T.pl.N (k - 1))⁻¹ ≤ t - T'.pl.tIn k := by
      rw [htInk]; have : T.pl.tIn k = T.pl.t (k - 1) := rfl; rw [this] at hre; linarith
    rw [hNm]
    calc (1 : ℝ) = T.pl.N (k - 1) * (T.pl.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
      _ ≤ T.pl.N (k - 1) * (t - T'.pl.tIn k) := mul_le_mul_of_nonneg_left hre' hNpos.le
  have hA4pos : 0 < T'.pl.Aflat4 k := by
    obtain ⟨⟨hNp, hσeq, hinv⟩, -, -⟩ :=
      chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext
          aPrevNext c t₁ S k
      hD hrun hB' hS (hcar S ⟨hS.1, le_rfl⟩) hk le_rfl
    have h2 : 0 < 2 / (T'.nbg k S).sigma κc := lt_of_lt_of_le (inv_pos.mpr hNp) hinv
    have hσ' : 0 < (T'.nbg k S).sigma κc := by
      by_contra hle; push Not at hle
      have : 2 / (T'.nbg k S).sigma κc ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
      linarith
    rw [hσeq] at hσ'
    have h3 := Real.sqrt_pos.1 hσ'
    exact (mul_pos_iff_of_pos_left hκ).1 h3
  have hnu : T'.pl.nu k ≠ 0 := by
    unfold Tower.TowerData.nu
    exact mul_ne_zero hN.ne' (Real.sqrt_pos.2 (div_pos hκ hA4pos)).ne'
  have hseed : 0 < (T'.pl.P k).thetaSeed := (T'.pl.P k).thetaSeed_pos
  have hW0 : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.whatD k t = 0 := by
    intro t ht
    have h := hΩk0 t ht
    unfold Tower.TowerData.Omega at h
    rw [ite_eq_right hk0, hramp t ht.1, one_mul] at h
    have h' : T'.pl.nu k * ((T'.pl.P k).thetaSeed * T'.pl.whatD k t) = 0 := by
      unfold Tower.TowerData.sgnAmp at h
      rcases mul_eq_zero.1 h with h1 | h1
      · norm_num at h1
      · exact h1
    rcases mul_eq_zero.1 h' with h2 | h2
    · exact absurd h2 hnu
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hseed.ne'
    · exact h3
  have hGc : ContinuousOn (T'.pl.growth k) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hode t ⟨htInle.trans ht.1, ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_left htInle)
  have hG : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.growth k t = T'.pl.growth k (T.pl.t k) :=
    constant_of_has_deriv_right_zero hGc (fun x hx ↦ by
      have hd := hode x ⟨htInle.trans hx.1, hx.2.le⟩
      rw [hW0 x ⟨hx.1, hx.2.le⟩, mul_zero] at hd
      exact hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
        (Icc_subset_Icc_left (htInle.trans hx.1))))
  have hTheta_eq : ∀ t ∈ Icc (T.pl.t k) S, T'.pl.Theta k t = T'.pl.Theta k (T.pl.t k) := by
    intro t ht
    unfold Tower.TowerData.Theta
    rw [ite_eq_right hk0, ite_eq_right hk0, hramp t ht.1, hramp (T.pl.t k) le_rfl, hG t ht]
  have hSC0 : Tower.StageCond T.pl T'.pl k (T.pl.t k) := (hcar (T.pl.t k) ⟨le_rfl, hS.1⟩).1.1
  have hAk := (hSC0.2.2.2.2.1 (T.pl.t k) ⟨le_rfl, le_rfl⟩).1
  have hApos : 0 < T'.pl.Agrad k (T.pl.t k) := by
    have := (hlay k le_rfl).1
    rw [le_div_iff₀ this] at hAk
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) this) hAk
  have hgrowth_nn : 0 ≤ T'.pl.growth k (T.pl.t k) := by
    have h := (hAmp (T.pl.t k) (by rw [hJ]; exact ⟨htInle, hS.1⟩)).1
    rwa [R1primeRowRing_above_s_pot_0_aux_growth T' k S (T.pl.t k) R hKR ⟨htInle, hS.1⟩] at h
  have hTheta_neg : T'.pl.Theta k (T.pl.t k) < 0 := by
    have hne : T'.pl.Theta k (T.pl.t k) ≠ 0 := by
      intro h0
      unfold Tower.TowerData.Agrad at hApos
      rw [h0, abs_zero, zero_mul] at hApos
      exact lt_irrefl _ hApos
    unfold Tower.TowerData.Theta at hne ⊢
    rw [ite_eq_right hk0, hramp (T.pl.t k) le_rfl] at hne ⊢
    unfold Tower.TowerData.sgnAmp at hne ⊢
    have hg' : 0 < T'.pl.growth k (T.pl.t k) := by
      rcases eq_or_lt_of_le hgrowth_nn with h | h
      · exfalso; apply hne; rw [← h]; ring
      · exact h
    have : 0 < 1 * (T'.pl.P k).thetaSeed * T'.pl.growth k (T.pl.t k) := by positivity
    linarith
  intro t ht
  obtain ⟨hvert, hy, -⟩ := hfacts t ht
  refine ⟨hTheta_eq t ht, hTheta_neg, hN, hvert, hy, ?_⟩
  unfold Tower.TowerData.Agrad Tower.TowerData.xi
  rw [hTheta_eq t ht, abs_of_neg hTheta_neg, hvert, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hN hy)]
  simp [e]; ring

/-- The swirl gradient of the child background on the free window: within `4.2·10⁻⁹ Aflat k` of the
parent gradient `Theta k xi k`, whose cross component is `-Agrad k · xiN (k + 1) 0`, and
`Agrad k ∈ [exp (-10⁻⁶), exp 0.123] Aflat k`. -/
private theorem childR_coeff_band_aux_G (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (S : ℝ) (hS : S ∈ Icc (T.pl.t k) t₁) (hSm : S ≤ T'.pl.manStart (k + 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s)
    (hjets : ∀ u ∈ Icc (T.pl.t k) S, StageJets Cε T' k u)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.Omega k u = 0)
    (hPDEk : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k S) :
    ∀ t ∈ Icc (T.pl.t k) S,
      ‖((pd 0 (T'.GamFlat (k + 1) t) 0) • (e 0 : R2) + (pd 1 (T'.GamFlat (k + 1) t) 0) • e 1) -
        T'.pl.Theta k t • T'.pl.xi k t‖ ≤
        4.2e-9 * T'.pl.Aflat k ∧
      inner ℝ (perp (T'.pl.xiN (k + 1) t)) (T'.pl.Theta k t • T'.pl.xi k t) =
        -(T'.pl.Agrad k t * (T'.pl.xiN (k + 1) t) 0) ∧
      Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k ≤ T'.pl.Agrad k t ∧
      T'.pl.Agrad k t ≤ Real.exp 0.123 * T'.pl.Aflat k ∧
      0 < T'.pl.Aflat k ∧ T'.pl.Aflat k = T.pl.Aflat k := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, hlay, -, -, _, _, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
  have hSR := hD.state.1
  have hTh := childR_coeff_band_aux_Theta K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ hD hrun hB' S hS hSm
    hcar hτk0 hΩk0 hPDEk
  have hApos : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
  have hAeq : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
  have hexp : Real.exp 0.123 ≤ 1.141 := by cega
  obtain ⟨-, -, hflat⟩ := chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext
      Λnext aPrevNext c t₁ S k
    hD hrun hB' hS (hcar S ⟨hS.1, le_rfl⟩) hk le_rfl
  have hladder := Tower.WindowKit.geometric_ladder_sums (fun i ↦ T'.pl.Aflat i) k hk
      (fun i hi ↦ (hlay i hi).1)
    (fun i h1 h2 ↦ by
      have hρ := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.pl.Aflat (i - 1) ≤ T'.pl.Aflat i
      rw [(hlay i h2).2.1, (hlay (i - 1) (by omega)).2.1]
      unfold Tower.TowerData.rho at hρ
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ
      exact hρ)
  have hεk : T'.epsJRing Cε k ≤ 2.5e-9 := by
    have h1 := (hD.abs10.2 k le_rfl)
    have heq : T'.epsJRing Cε k = T.pl.epsJ Cε k := by
      rw [K0i_epsJRing_succ T' Cε k hk]
      unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
      rw [(hrun.1.pl.params k le_rfl).1, hrun.1.pl.base]
    rw [heq]
    refine h1.trans ?_
    have h2 : (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤
            (2 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 4 := by norm_num
    linarith
  intro t ht
  obtain ⟨hTeq, _, _, hvert, _, hA⟩ := hTh t ht
  have hSCt : Tower.StageCond T.pl T'.pl k t := (hcar t ht).1.1
  have hSJt : StageJets Cε T' k t := hjets t ht
  obtain ⟨hA1, hA2⟩ := hSCt.2.2.2.2.1 t ⟨ht.1, le_rfl⟩
  rw [le_div_iff₀ hApos] at hA1; rw [div_le_iff₀ hApos] at hA2
  have hdθ : ∀ i ∈ Finset.range (k + 1), DifferentiableAt ℝ (T'.pl.θL i t) 0 :=
    fun i hi ↦ (hSJt i (by have := Finset.mem_range.1 hi; omega)).diffθ
  have hGS : DifferentiableAt ℝ (T'.GamBarS t) 0 ∧ ∀ j : Fin 2, pd j (T'.GamBarS t) 0 = 0 := by
    have hcore :=
      hflat t
          ⟨by linarith [hSR.t_zero,
               hSR.t_mono.monotoneOn (show 0 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
               (Nat.zero_le k), ht.1], ht.2⟩
    have hcomp : T'.GamBarS t = T'.GamBar ∘ fun x ↦ T'.xc t + x := by rfl
    have hsh : HasFDerivAt (fun x : R2 ↦ T'.xc t + x) (ContinuousLinearMap.id ℝ R2) 0 :=
      ((hasFDerivAt_const (T'.xc t) 0).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
    have hg' : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) ((fun x : R2 ↦ T'.xc t + x) 0) := by
      simp only [add_zero]; exact hcore
    have hd : HasFDerivAt (T'.GamBarS t)
        ((0 : R2 →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ R2)) 0 := by
      rw [hcomp]; exact hg'.comp 0 hsh
    refine ⟨hd.differentiableAt, fun j ↦ ?_⟩
    simp only [pd, hd.fderiv, ContinuousLinearMap.zero_comp, zero_apply]
  have hGsum : ((pd 0 (T'.GamFlat (k + 1) t) 0) • (e 0 : R2) +
      (pd 1 (T'.GamFlat (k + 1) t) 0) • e 1) =
      ∑ i ∈ Finset.range (k + 1),
        ((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) := by
    have hF : T'.GamFlat (k + 1) t = fun x ↦ T'.GamBarS t x + ∑ i ∈ Finset.range (k + 1),
        T'.pl.θL i t x := by
      rfl
    have hpd : ∀ j : Fin 2, pd j (T'.GamFlat (k + 1) t) 0 = ∑ i ∈ Finset.range (k + 1),
        pd j (T'.pl.θL i t) 0 := by
      intro j
      simp only [pd, hF]
      rw [fderiv_fun_add hGS.1 (DifferentiableAt.fun_sum hdθ), fderiv_fun_sum hdθ, add_apply,
        sum_apply]
      have := hGS.2 j
      simp only [pd] at this
      rw [this, zero_add]
    rw [hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  have hAold : ∀ i' < k, T'.pl.Agrad i' t ≤ 8 * T'.pl.Aflat i' := by
    intro i' hi'
    rcases Nat.eq_zero_or_pos i' with h0 | hpos
    · subst h0
      have hf : ∀ s, ‖frameE2 (T'.pl.ψ s)‖ = 1 := fun s ↦ by
        have h5 := (Tower.WindowKit.child_sweep_band_aux_frame (frameE2 (T'.pl.ψ s))).2.2.2.2
        have h2 : ‖frameE2 (T'.pl.ψ s)‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
        nlinarith [norm_nonneg (frameE2 (T'.pl.ψ s))]
      have : T'.pl.Agrad 0 t = T'.pl.Aflat 0 := by
        change T'.pl.Agrad 0 t = T'.pl.Agrad 0 (T'.pl.t 0)
        unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.N
            Tower.TowerData.xiN
        simp [norm_smul, hf]
      rw [this]; linarith [(hlay 0 (by omega)).1]
    · have hIL := (hSCt.2.2.1 i' hpos (by omega)).1
      have hti : T'.pl.t i' ≤ t := by
        rw [(hlay i' (by omega)).2.2.1]
        exact le_trans (hSR.t_mono.monotoneOn (show i' ∈ {j : ℕ | j ≤ k} from show i' ≤ k by omega)
          (show k ∈ {j : ℕ | j ≤ k} from show k ≤ k from le_rfl) (by omega)) ht.1
      have htIn : T'.pl.tIn i' ≤ t := by
        change T'.pl.t (i' - 1) ≤ t
        rw [(hlay (i' - 1) (by omega)).2.2.1]
        exact le_trans (hSR.t_mono.monotoneOn (show i' - 1 ∈
            {j : ℕ | j ≤ k} from show i' - 1 ≤ k by omega)
          (show k ∈ {j : ℕ | j ≤ k} from show k ≤ k from le_rfl) (by omega)) ht.1
      exact (hIL.A_window t ⟨htIn, le_rfl⟩ hti).2
  have hjet : ∀ i ≤ k, ‖((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
      T'.pl.Theta i t • T'.pl.xi i t‖ ≤
      T'.epsJRing Cε i * T'.pl.Agrad i t := fun i hi ↦ (hSJt i hi).theta
  have hsplit : (∑ i ∈ Finset.range (k + 1),
      ((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1)) -
      T'.pl.Theta k t • T'.pl.xi k t
      = (∑ i ∈ Finset.range (k + 1),
        (((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
          T'.pl.Theta i t • T'.pl.xi i t))
        + ∑ i ∈ Finset.range k, T'.pl.Theta i t • T'.pl.xi i t := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ (fun i ↦ T'.pl.Theta i t • T'.pl.xi i t)]
    abel
  have hE1 : ‖∑ i ∈ Finset.range (k + 1),
      (((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
        T'.pl.Theta i t • T'.pl.xi i t)‖
      ≤ 3.1e-9 * T'.pl.Aflat k := by
    calc ‖∑ i ∈ Finset.range (k + 1),
          (((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
            T'.pl.Theta i t • T'.pl.xi i t)‖
        ≤ ∑ i ∈ Finset.range (k + 1),
          ‖((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
          T'.pl.Theta i t • T'.pl.xi i t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.Agrad i t :=
          Finset.sum_le_sum fun i hi ↦ hjet i (by have := Finset.mem_range.1 hi; omega)
      _ = (∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.Agrad i t) +
          T'.epsJRing Cε k * T'.pl.Agrad k t := Finset.sum_range_succ _ _
      _ ≤ 2.7e-8 * (8 * (1.1e-10 * T'.pl.Aflat k)) + 2.5e-9 * (Real.exp 0.123 * T'.pl.Aflat k) := by
          refine add_le_add ?_ ?_
          · calc ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.Agrad i t
                ≤ ∑ i ∈ Finset.range k, 2.7e-8 * (8 * T'.pl.Aflat i) :=
                  Finset.sum_le_sum fun i hi ↦ by
                    have hi' := Finset.mem_range.1 hi
                    have hAp : 0 ≤ T'.pl.Agrad i t := by unfold Tower.TowerData.Agrad; positivity
                    exact mul_le_mul (hεold i hi').2 (hAold i hi') hAp (by norm_num)
              _ = 2.7e-8 * (8 * ∑ i ∈ Finset.range k, T'.pl.Aflat i) := by
                rw [Finset.mul_sum, Finset.mul_sum]
              _ ≤ 2.7e-8 * (8 * (1.1e-10 * T'.pl.Aflat k)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hladder.1 (by norm_num)) (by norm_num)
          · exact mul_le_mul hεk hA2 (by unfold Tower.TowerData.Agrad; positivity) (by norm_num)
      _ ≤ 3.1e-9 * T'.pl.Aflat k := by nlinarith [hexp, hApos]
  have hE2 : ‖∑ i ∈ Finset.range k, T'.pl.Theta i t • T'.pl.xi i t‖ ≤
      8 * (1.1e-10 * T'.pl.Aflat k) := by
    calc ‖∑ i ∈ Finset.range k, T'.pl.Theta i t • T'.pl.xi i t‖
        ≤ ∑ i ∈ Finset.range k, ‖T'.pl.Theta i t • T'.pl.xi i t‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range k, T'.pl.Agrad i t := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ Finset.range k, 8 * T'.pl.Aflat i := Finset.sum_le_sum fun i hi ↦
          hAold i (Finset.mem_range.1 hi)
      _ = 8 * ∑ i ∈ Finset.range k, T'.pl.Aflat i := by rw [Finset.mul_sum]
      _ ≤ 8 * (1.1e-10 * T'.pl.Aflat k) := mul_le_mul_of_nonneg_left hladder.1 (by norm_num)
  refine ⟨?_, ?_, hA1, hA2, hApos, hAeq⟩
  · rw [hGsum, hsplit]
    calc ‖(∑ i ∈ Finset.range (k + 1),
        (((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
          T'.pl.Theta i t • T'.pl.xi i t))
          + ∑ i ∈ Finset.range k, T'.pl.Theta i t • T'.pl.xi i t‖
        ≤ ‖∑ i ∈ Finset.range (k + 1),
          (((pd 0 (T'.pl.θL i t) 0) • (e 0 : R2) + (pd 1 (T'.pl.θL i t) 0) • e 1) -
            T'.pl.Theta i t • T'.pl.xi i t)‖
          + ‖∑ i ∈ Finset.range k, T'.pl.Theta i t • T'.pl.xi i t‖ := norm_add_le _ _
      _ ≤ 3.1e-9 * T'.pl.Aflat k + 8 * (1.1e-10 * T'.pl.Aflat k) := add_le_add hE1 hE2
      _ ≤ 4.2e-9 * T'.pl.Aflat k := by nlinarith [hApos]
  · rw [hA, hTeq]
    unfold Tower.TowerData.xi
    rw [hvert]
    have h2 : ((T'.pl.xiN k t 1) • (e 1 : R2)) 1 = T'.pl.xiN k t 1 := by simp [e]
    simp only [smul_smul, real_inner_smul_right,
        (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) t)).1, h2]
    ring

/-- Under the stage hypotheses the parent flat amplitude is at least `1/100`. -/
private theorem childR_coeff_band_aux_AflatGe
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    (1 : ℝ) / 100 ≤ T.pl.Aflat k := by
  have hκ := hD.kpos
  have hk := hD.hk
  have hSR := hD.state.1
  have hlad := (rInputsRing_of_run_aux_aflat T Cn k hSR).1 0 k (Nat.zero_le _) le_rfl
  rw [Nat.sub_zero] at hlad
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have h5 : (1e5 : ℝ) ≤ κc * T.pl.base.A0 := hSR.S7_base
  have hκle : κc ≤ 1e14 := by
    have hlog : Real.log κc ≤ 30 := (abs_le.mp hD.klog).2
    have h1 : κc ≤ Real.exp 30 := by
      calc κc = Real.exp (Real.log κc) := (Real.exp_log hκ).symm
        _ ≤ Real.exp 30 := Real.exp_le_exp.2 hlog
    have h2 : Real.exp 30 ≤ 1e14 := by cega
    exact h1.trans h2
  have hA0pos : 0 < T.pl.Aflat 0 := hSR.Aflat_pos 0 (Nat.zero_le _)
  have hA0ge : (1e-9 : ℝ) ≤ T.pl.Aflat 0 := by nlinarith
  have hpow : (1e10 : ℝ) ≤ (1e10 : ℝ) ^ k := by
    calc (1e10 : ℝ) = (1e10 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (1e10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  nlinarith

/-- The Hessian budget of the child:
`gaugeL Cn (k + 1) · N (k + 1) ^ (-2 + 2 betaL (k + 1)) · gaugeL Cn (k + 1) ≤ 10⁻¹⁰ Aflat k`. -/
theorem childR_coeff_band_aux_Hbud
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr) (hlogN : 4 ≤ Real.log (T'.pl.N k)) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1)
    (hthrM' : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)) :
    T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ≤
      1e-10 * T.pl.Aflat k := by
  have hk := hD.hk
  have hAf := childR_coeff_band_aux_AflatGe K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  have hNk : T'.pl.N k = (T'.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hG0 : 0 ≤ T'.gaugeL Cn k := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNk]; exact Real.rpow_nonneg (by linarith) _
  have hN0 : 0 ≤ T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) :=
    Real.rpow_nonneg (le_of_lt
      (by unfold Tower.TowerData.N; split_ifs; exacts [T'.pl.base.N0_pos, Real.exp_pos _])) _
  have h1 : 0 ≤ T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) :=
    mul_nonneg hG0 (mul_nonneg hN0 hG0)
  have hβ : T'.betaL (k + 1) = (T'.pl.P (k + 1)).β := rfl
  rw [hβ]
  linarith

/-- The stretching bound `μB` integrated over the free window is at most `10⁻⁷`. -/
theorem childR_coeff_band_aux_muB {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hlogNk : 4 ≤ Real.log (T'.pl.N k)) (hlogNk1 : 4 ≤ Real.log (T'.pl.N (k + 1)))
    (hσ : 0 < T.pl.sigmaFlat (k - 1)) (μB : ℝ)
    (hthrE : 1 ≤ k → T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) + μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) :
    μB * (0.96 / T.pl.sigmaFlat (k - 1)) ≤ 1e-7 := by
  have h := hthrE hk
  have hG : ∀ j, 1 ≤ j → 4 ≤ Real.log (T'.pl.N j) →
      0 ≤ T'.gaugeL Cn j * (T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j) := by
    intro j hj hl
    have hNj : T'.pl.N j = (T'.pl.P j).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hG0 : 0 ≤ T'.gaugeL Cn j := by
      unfold TowerData.gaugeL LayerParams.gauge; rw [← hNj]; exact Real.rpow_nonneg (by linarith) _
    have hN0 : 0 ≤ T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) :=
      Real.rpow_nonneg (le_of_lt
        (by unfold Tower.TowerData.N; split_ifs; exacts [T'.pl.base.N0_pos, Real.exp_pos _])) _
    exact mul_nonneg hG0 (mul_nonneg hN0 hG0)
  have h1 := hG k hk hlogNk
  have h2 := hG (k + 1) (by omega) hlogNk1
  have hμ : μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1) := by linarith
  calc μB * (0.96 / T.pl.sigmaFlat (k - 1)) ≤
        1e-8 * T.pl.sigmaFlat (k - 1) * (0.96 / T.pl.sigmaFlat (k - 1)) :=
        mul_le_mul_of_nonneg_right hμ (div_nonneg (by norm_num) hσ.le)
    _ = 1e-8 * 0.96 := by field_simp
    _ ≤ 1e-7 := by norm_num

set_option maxHeartbeats 1600000 in
-- 1363954 heartbeats: 9 `linarith`, 2 `nlinarith`, 2 `simp`; 224-line proof, 41-line statement
/-- The coefficient band of the free window: for every kinematic recipe of the child, on the window
`σ ac (1 + childZ²)` lies in `[0.999, 1.015] sigmaFlat k` and `σ bc` in
`[0.992, 1.001] sigmaFlat k`. -/
theorem childR_coeff_band
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hB' : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (S : ℝ) (hS : S ∈ Icc (T.pl.t k) t₁) (hSm : S ≤ T'.pl.manStart (k + 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s)
    (hjets : ∀ u ∈ Icc (T.pl.t k) S, StageJets Cε T' k u)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (htr : ∀ u ∈ Ioo (T.pl.t k) S, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
      |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Icc (T.pl.t k) S, T'.pl.Omega k u = 0)
    (hσ : 1 ≤ k → 0 < T.pl.sigmaFlat (k - 1))
    (hPDEk : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k S)
    (τ' : ℝ) (hτ : τ' ∈ Icc S t₁)
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hKin : T'.IsKinOnRing (k + 1) τ' R)
    (hκC : ∀ t ∈ Icc (T.pl.t k) S,
      |(T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6)
    (hhessΓ : ∀ u ∈ Icc (T.pl.t k) S, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.GamFlat (k + 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1))
    (hHbud : T'.gaugeL Cn (k + 1) *
      (T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ≤ 1e-10 * T.pl.Aflat k)
    (μB : ℝ) (hmu : ∀ u ∈ Icc (T.pl.t k) S, |(T'.nbg (k + 1) τ').mu u| ≤ μB)
    (hμB : μB * (0.96 / T.pl.sigmaFlat (k - 1)) ≤ 1e-7) :
    0 < T'.pl.sigmaFlat k ∧
    ∀ t ∈ Ioo (T.pl.t k) S,
      (1 - 1 / 1000) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.ac t *
        (1 + T'.pl.childZ k t ^ 2) ∧
      (T'.nbg (k + 1) τ').sigma κc * R.ac t * (1 + T'.pl.childZ k t ^ 2) ≤
        (1 + 3 / 200) * T'.pl.sigmaFlat k ∧
      (1 - 1 / 125) * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) τ').sigma κc * R.bc t ∧
      (T'.nbg (k + 1) τ').sigma κc * R.bc t ≤ (1 + 1 / 1000) * T'.pl.sigmaFlat k := by
  obtain ⟨hκ, hk, htk, _, htks, htst, htInk1, _, _, hlay, -, -, _, _, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
  have hσk : 0 < T'.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  refine ⟨hσk, fun t ht ↦ ?_⟩
  have htI : t ∈ Icc (T.pl.t k) S := Ioo_subset_Icc_self ht
  have htS : T.pl.t k < S := ht.1.trans ht.2
  have hsw := childR_sweep_band K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun hreg S hS hSm
    hcar hjets δE hδE hEsep hEk htr hτk0 hΩk0 hσ
  have hpos : ∀ u ∈ Icc (T.pl.t k) S, 0 < T'.pl.xiN (k + 1) u 0 := hsw.2.2.2.2.2.2
  obtain ⟨hz1, hz2⟩ := hsw.2.2.2.1 t htI
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS
      u ⟨hu.1, by rw [min_eq_left hSm]; exact hu.2⟩ (hcar u hu).1.1 (hτk0 u hu)
  obtain ⟨hvert0, hy0, -, -, -, -, -, hz0, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hS.1⟩
  have hξ00 : T'.pl.xiN (k + 1) (T.pl.t k) 0 = 1 :=
    chainR_drive_window_aux_entry K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ S hD hrun hS hvert0 hy0
  have hξ0 : 0 < T'.pl.xiN (k + 1) t 0 := hpos t htI
  have hz : T'.pl.childZ k t = T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0 :=
    (hfacts t htI).2.2.2.2.2.2.2.2 hξ0
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01 := by
    have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
      stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hrun.1 hD.state
    have h := (schedule_sizes_ring _ T' Cn k hS').1 k hk le_rfl
    exact ⟨h.1, h.2.1.trans (by norm_num)⟩
  have hSC : ∀ u ∈ Icc (T.pl.t k) S, Tower.StageCond T.pl T'.pl k u := fun u hu ↦ (hcar u hu).1.1
  have hSJ : ∀ u ∈ Ico (T.pl.t k) S, StageJets Cε T' k u := fun u hu ↦ hjets u ⟨hu.1, hu.2.le⟩
  have hEsep' : ∀ u ∈ Ioo (T.pl.t k) S, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE := hEsep
  have hτk0' : ∀ u ∈ Icc (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 := by
    rw [min_eq_left hSm]; exact hτk0
  have hΩk0' : ∀ u ∈ Ico (T.pl.t k) (min S (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 := by
    rw [min_eq_left hSm]; exact fun u hu ↦ hΩk0 u ⟨hu.1, hu.2.le⟩
  have hlen96 : S - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1) := by
    have h := (chainR_drive_window (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hreg := hreg) (ts := S) (hts := hS) (hjets := hSJ)
      (hcar := fun s hs ↦ hcar s ⟨hs.1, hs.2.le⟩) (hcond := (hcar S ⟨hS.1, le_rfl⟩).1.1)
      (δE := δE) (hδE := hδE) (hEsep := hEsep) (hEk := hEk) (hτk0 := hτk0') (hΩk0 := hΩk0')
      (htr := htr)).1
    rwa [min_eq_left hSm] at h
  obtain ⟨-, hq, hlo, hhi⟩ :=
    chainR_drive_window_aux_interval K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext
    c T' t₁ S hD hrun hreg hS htS hψk δE hδE hEsep hEk hSC hSJ hτk0' hΩk0' htr t
    ⟨htI.1, by rw [min_eq_left hSm]; exact htI.2⟩ (fun u hu ↦ hpos u ⟨hu.1, hu.2.trans htI.2⟩)
  obtain ⟨hG1s, hG2inner, hA1, hA2, hA0pos, hAeq⟩ :=
    childR_coeff_band_aux_G K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext
    c T' t₁ hD hrun hB' S hS hSm hcar hjets hτk0 hΩk0 hPDEk t htI
  obtain ⟨hG1s0, -, -, -, -, -⟩ :=
    childR_coeff_band_aux_G K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext
    c T' t₁ hD hrun hB' S hS hSm hcar hjets hτk0 hΩk0 hPDEk (T.pl.t k) ⟨le_rfl, hS.1⟩
  obtain ⟨hTeq, hTneg, hN, hvert, hyt, hA⟩ :=
    childR_coeff_band_aux_Theta K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext
    c T' t₁ hD hrun hB' S hS hSm hcar hτk0 hΩk0 hPDEk t htI
  obtain ⟨-, -, -, -, -, hAt0⟩ :=
    childR_coeff_band_aux_Theta K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext
    c T' t₁ hD hrun hB' S hS hSm hcar hτk0 hΩk0 hPDEk (T.pl.t k) ⟨le_rfl, hS.1⟩
  have htIn1 : T'.pl.tIn (k + 1) ≤ t := by rw [htInk1]; exact htI.1
  have htτ : t ≤ τ' := htI.2.trans hτ.1
  obtain ⟨-, hGdiff⟩ := childR_coeff_band_aux_nbgG T' (k + 1) τ' t htIn1 htτ
      (T'.gaugeL Cn (k + 1)) (hhessΓ t htI)
  have hoff : ‖T'.nodeRel (k + 1) t‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
      T'.gaugeL Cn (k + 1) :=
    (hcar t htI).2.2.1 t ⟨htIn1, le_rfl⟩
  set Gn := (T'.nbg (k + 1) τ').G t with hGn
  set Gs := (pd 0 (T'.GamFlat (k + 1) t) 0) • (e 0 : R2) +
      (pd 1 (T'.GamFlat (k + 1) t) 0) • e 1 with hGs
  have hnode : ‖Gn - Gs‖ ≤ 2e-10 * T'.pl.Aflat k := by
    refine hGdiff.trans ?_
    have hH0 : 0 ≤ T'.gaugeL Cn (k + 1) :=
      le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) t)) 0))
        ((hhessΓ t htI) 0 (left_mem_segment _ _ _)).2.2
    have h1 : T'.gaugeL Cn (k + 1) * ‖T'.nodeRel (k + 1) t‖ ≤ 1e-10 * T.pl.Aflat k :=
      (mul_le_mul_of_nonneg_left hoff hH0).trans hHbud
    rw [hAeq]; linarith
  have hGerr : ‖Gn - T'.pl.Theta k t • T'.pl.xi k t‖ ≤ 4.4e-9 * T'.pl.Aflat k := by
    calc ‖Gn - T'.pl.Theta k t • T'.pl.xi k t‖ =
          ‖(Gn - Gs) + (Gs - T'.pl.Theta k t • T'.pl.xi k t)‖ := by congr 1; abel
      _ ≤ ‖Gn - Gs‖ + ‖Gs - T'.pl.Theta k t • T'.pl.xi k t‖ := norm_add_le _ _
      _ ≤ 2e-10 * T'.pl.Aflat k + 4.2e-9 * T'.pl.Aflat k := add_le_add hnode hG1s
      _ = 4.4e-9 * T'.pl.Aflat k := by ring
  have hperp : ‖perp (T'.pl.xiN (k + 1) t)‖ = ‖T'.pl.xiN (k + 1) t‖ := by
    have a := (Tower.WindowKit.child_sweep_band_aux_frame (perp (T'.pl.xiN (k + 1) t))).2.2.2.2
    have b := (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) t)).2.2.2.2
    have hp0 : (perp (T'.pl.xiN (k + 1) t)) 0 = -((T'.pl.xiN (k + 1) t) 1) := by simp [perp, e]
    have hp1 : (perp (T'.pl.xiN (k + 1) t)) 1 = (T'.pl.xiN (k + 1) t) 0 := by simp [perp, e]
    rw [hp0, hp1] at a
    have : ‖perp (T'.pl.xiN (k + 1) t)‖ ^ 2 = ‖T'.pl.xiN (k + 1) t‖ ^ 2 := by rw [a, b]; ring
    nlinarith [norm_nonneg (perp (T'.pl.xiN (k + 1) t)), norm_nonneg (T'.pl.xiN (k + 1) t)]
  have hG1 : |-(inner ℝ (perp (T'.pl.xiN (k + 1) t)) Gn) -
      T'.pl.Agrad k t * (T'.pl.xiN (k + 1) t) 0| ≤
      ‖T'.pl.xiN (k + 1) t‖ * (5e-9 * T'.pl.Aflat k) := by
    have hdec : -(inner ℝ (perp (T'.pl.xiN (k + 1) t)) Gn) -
        T'.pl.Agrad k t * (T'.pl.xiN (k + 1) t) 0 =
        -(inner ℝ (perp (T'.pl.xiN (k + 1) t)) (Gn - T'.pl.Theta k t • T'.pl.xi k t)) := by
      rw [inner_sub_right, hG2inner]; ring
    rw [hdec, abs_neg]
    calc |inner ℝ (perp (T'.pl.xiN (k + 1) t)) (Gn - T'.pl.Theta k t • T'.pl.xi k t)|
        ≤ ‖perp (T'.pl.xiN (k + 1) t)‖ * ‖Gn - T'.pl.Theta k t • T'.pl.xi k t‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖T'.pl.xiN (k + 1) t‖ * (4.4e-9 * T'.pl.Aflat k) := by
        rw [hperp]; exact mul_le_mul_of_nonneg_left hGerr (norm_nonneg _)
      _ ≤ ‖T'.pl.xiN (k + 1) t‖ * (5e-9 * T'.pl.Aflat k) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hins : T'.nodeRel (k + 1) (T.pl.t k) = 0 := by
    unfold TowerData.nodeRel
    rw [← htInk1, hNK.insert (k + 1) (by omega) le_rfl
        (by rw [htInk1]; exact htks.trans htst), sub_self]
  obtain ⟨hG0eq, hGdiff0⟩ :=
    childR_coeff_band_aux_nbgG T' (k + 1) τ' (T.pl.t k) (by rw [htInk1]) (hS.1.trans hτ.1)
    (T'.gaugeL Cn (k + 1)) (hhessΓ (T.pl.t k) ⟨le_rfl, hS.1⟩)
  have hAf4eq : (T'.nbg (k + 1) τ').Aflat = ‖(T'.nbg (k + 1) τ').G (T.pl.t k)‖ := by
    change ‖Layer.Background.G (T'.nbg (k + 1) τ').toBackground (T'.nbg (k + 1) τ').tIn‖ = _
    have : (T'.nbg (k + 1) τ').tIn = T.pl.t k := by rw [← htInk1]; rfl
    rw [this]
  have hG0s : (T'.nbg (k + 1) τ').G (T.pl.t k) =
      (pd 0 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • (e 0 : R2) +
        (pd 1 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • e 1 := by
    have h := hGdiff0
    rw [hins, norm_zero, mul_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hAflatk : T'.pl.Aflat k = ‖T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k)‖ := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad; rw [htk, norm_smul, Real.norm_eq_abs]
  have hG2 : |(T'.nbg (k + 1) τ').Aflat - T'.pl.Aflat k| ≤ 5e-9 * T'.pl.Aflat k := by
    rw [hAf4eq, hG0s]
    calc |‖(pd 0 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • (e 0 : R2) +
          (pd 1 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • e 1‖ - T'.pl.Aflat k|
        = |‖(pd 0 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • (e 0 : R2) +
          (pd 1 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • e 1‖ -
            ‖T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k)‖| := by rw [← hAflatk]
      _ ≤ ‖((pd 0 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • (e 0 : R2) +
          (pd 1 (T'.GamFlat (k + 1) (T.pl.t k)) 0) • e 1) -
            T'.pl.Theta k (T.pl.t k) • T'.pl.xi k (T.pl.t k)‖ := abs_norm_sub_norm_le _ _
      _ ≤ 4.2e-9 * T'.pl.Aflat k := hG1s0
      _ ≤ 5e-9 * T'.pl.Aflat k := by linarith
  obtain ⟨hxR, hbc, hac⟩ := childR_coeff_band_aux_coef T' hκ (k + 1) τ' t R hKin ⟨htIn1, htτ⟩
  have himu : |(T'.nbg (k + 1) τ').imu t| ≤ 1e-7 := by
    have hμ0 : 0 ≤ μB := (abs_nonneg _).trans (hmu t htI)
    have hI : (T'.nbg (k + 1) τ').imu t = ∫ s in (T.pl.t k)..t, (T'.nbg (k + 1) τ').mu s := by
      change ∫ s in (T'.nbg (k + 1) τ').tIn..t, (T'.nbg (k + 1) τ').mu s = _
      have : (T'.nbg (k + 1) τ').tIn = T.pl.t k := by rw [← htInk1]; rfl
      rw [this]
    rw [hI]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T.pl.t k) (b := t) (C := μB)
      (f := fun s ↦ (T'.nbg (k + 1) τ').mu s) (fun x hx ↦ by
        rw [uIoc_of_le htI.1] at hx
        rw [Real.norm_eq_abs]; exact hmu x ⟨hx.1.le, hx.2.trans htI.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [htI.1] : (0 : ℝ) ≤ t - T.pl.t k)] at hb
    refine hb.trans ?_
    calc μB * (t - T.pl.t k) ≤ μB * (0.96 / T.pl.sigmaFlat (k - 1)) := mul_le_mul_of_nonneg_left
          (by linarith [htI.2]) hμ0
      _ ≤ 1e-7 := hμB
  obtain ⟨hfa1, hfa2⟩ := childR_coeff_band_aux_exp7 _ himu
  have hfbeq : (T'.nbg (k + 1) τ').kappaC t * Real.exp (-(T'.nbg (k + 1) τ').imu t) / κc =
      (T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t) := by
    have hr1 := nbg_kappaC_close_ring_aux_read T' (k + 1) τ' t ⟨htIn1, htτ⟩
    have hr2 := nbg_kappaC_close_ring_aux_read T' (k + 1) t t ⟨htIn1, le_rfl⟩
    have hcj := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
        (k + 1) le_rfl τ'
      ⟨by rw [htInk1]; exact hS.1.trans hτ.1, hτ.2⟩ t ⟨htIn1, htτ⟩
    rw [hr1, ← hr2, hcj, Real.exp_neg]
    field_simp
  have hfb' := hκC t htI
  rw [← hfbeq] at hfb'
  have hfb := abs_le.1 hfb'
  have hAflat0 : T'.pl.Aflat k = -(T'.pl.Theta k (T.pl.t k)) * T'.pl.N k *
      T'.pl.xiN k (T.pl.t k) 1 := by
    unfold Tower.TowerData.Aflat; rw [htk]; exact hAt0
  have hΘN : 0 < -(T'.pl.Theta k (T.pl.t k)) * T'.pl.N k := mul_pos (neg_pos.2 hTneg) hN
  have hn := (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) t)).2.2.2.2
  have hξ1le : |T'.pl.xiN (k + 1) t 1| ≤ T'.pl.xiN (k + 1) t 0 := by
    rw [hz] at hz1 hz2
    rw [abs_le]; constructor
    · have := (le_div_iff₀ hξ0).1 hz1; linarith
    · have := (div_le_iff₀ hξ0).1 hz2; linarith
  have hnorm : ‖T'.pl.xiN (k + 1) t‖ ≤ 1.4143 * T'.pl.xiN (k + 1) t 0 := by
    have h1 : T'.pl.xiN (k + 1) t 1 ^ 2 ≤ T'.pl.xiN (k + 1) t 0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hξ1le 2; rwa [sq_abs] at this
    have hsq : ‖T'.pl.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.pl.xiN (k + 1) t 0) ^ 2 := by
      rw [hn, show (1.4143 * T'.pl.xiN (k + 1) t 0) ^ 2 =
          2.00024449 * T'.pl.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.pl.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  have hPpos : 0 < T'.pl.xiN k t 1 / T'.pl.xiN k (T.pl.t k) 1 := div_pos hyt hy0
  have hQpos : 0 < T'.pl.xiN (k + 1) t 0 * T'.pl.xiN k t 1 / T'.pl.xiN k (T.pl.t k) 1 :=
    div_pos (mul_pos hξ0 hyt) hy0
  rw [hξ00, one_mul] at hq
  rw [hA] at hA1 hG1
  obtain ⟨hP1, hP2, hQ1, hQ2, hρ1, hs1, hs2, hAf4pos⟩ :=
    childR_coeff_band_aux_sizes _ _ _ _ _ _ _ _ hA0pos hξ0
    hPpos hQpos hA1 hG1 hnorm hG2 hlo hhi hq
  obtain ⟨hid1, hid2⟩ := Tower.WindowKit.child_coeff_band_aux_ident κc (T'.pl.Aflat k)
      (-(T'.pl.Theta k (T.pl.t k)) * T'.pl.N k)
    (T'.pl.xiN k t 1) (T'.pl.xiN k (T.pl.t k) 1) (T'.pl.xiN (k + 1) t 0) (T'.pl.xiN (k + 1) t 1)
    (-(inner ℝ (perp (T'.pl.xiN (k + 1) t)) Gn)) ((T'.nbg (k + 1) τ').Aflat) hκ hΘN hyt hy0
      hξ0 hAf4pos hAflat0
  have hσeq : (T'.nbg (k + 1) τ').sigma κc = Real.sqrt (κc * (T'.nbg (k + 1) τ').Aflat) := rfl
  have hσkeq : T'.pl.sigmaFlat k = Real.sqrt (κc * T'.pl.Aflat k) := rfl
  rw [hσeq, hac, hbc, hn, hz, hσkeq]
  rw [show Real.sqrt (κc * (T'.nbg (k + 1) τ').Aflat) *
      (-(inner ℝ (perp (T'.pl.xiN (k + 1) t)) Gn) /
        ((T'.pl.xiN (k + 1) t 0 ^ 2 + T'.pl.xiN (k + 1) t 1 ^ 2) * (T'.nbg (k + 1) τ').Aflat) *
        Real.exp ((T'.nbg (k + 1) τ').imu t)) * (1 +
          (T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0) ^ 2)
      = (Real.sqrt (κc * (T'.nbg (k + 1) τ').Aflat) *
      ((-(inner ℝ (perp (T'.pl.xiN (k + 1) t)) Gn)) /
        ((T'.pl.xiN (k + 1) t 0 ^ 2 + T'.pl.xiN (k + 1) t 1 ^ 2) * (T'.nbg (k + 1) τ').Aflat)) *
        (1 + (T'.pl.xiN (k + 1) t 1 / T'.pl.xiN (k + 1) t 0) ^ 2)) *
          Real.exp ((T'.nbg (k + 1) τ').imu t) by ring, hid1]
  rw [show Real.sqrt (κc * (T'.nbg (k + 1) τ').Aflat) *
      ((T'.nbg (k + 1) τ').kappaC t * Real.exp (-(T'.nbg (k + 1) τ').imu t) / κc *
        T'.pl.xiN (k + 1) t 0)
      = (Real.sqrt (κc * (T'.nbg (k + 1) τ').Aflat) * T'.pl.xiN (k + 1) t 0) *
        ((T'.nbg (k + 1) τ').kappaC t * Real.exp (-(T'.nbg (k + 1) τ').imu t) / κc) by ring, hid2]
  exact childR_coeff_band_aux_arith (Real.sqrt (κc * T'.pl.Aflat k)) _ _ _ _ _ _
      (by rw [← hσkeq]; exact hσk)
    hP1 hP2 hQ1 hQ2 hρ1 hs1 hs2 hfa1 hfa2 (by linarith [hfb.1]) (by linarith [hfb.2])

end Chain
end Tower
end EulerBlowup.Ring
