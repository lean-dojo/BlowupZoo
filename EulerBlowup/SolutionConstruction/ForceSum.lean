/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows

public import EulerBlowup.SolutionConstruction.ForceSum.DesignedFields
public import BoussinesqBlowup.SolutionConstruction.ForceSum

/-!
# The force of the ring tower in `C^k`

`force_sum_ring_order` bounds the `j`-th time derivatives of the azimuthal force and of the
vorticity force in `C^k` at every time, by the steering, base and row bounds plus the tail sums.
The row bounds are bundled in `ForceSumRowsOrder`: a bound for each layer residual up to `nk` and a
summable tail, with smoothness in time and the vanishing of layers not yet inserted. The designed
fields, their residuals and the facts on the centre, the blowup time and the swirl are in
`EulerBlowup.SolutionConstruction.ForceSum.DesignedFields`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Row bounds for the `j`-th time derivative of the force in `C^k`: a bound for each layer
residual up to `nk` and a summable tail, with smoothness in time and the vanishing of layers not yet
inserted. -/
structure ForceSumRowsOrder (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (j k : ℕ) where
  /-- The number of layers estimated row by row. The later ones are tail layers. -/
  nk : ℕ
  /-- The constant of the layer and steering rows. -/
  Ck : ℝ
  /-- The row constant is nonnegative. -/
  Ck_nonneg : 0 ≤ Ck
  /-- The row bound of each layer residual. -/
  Phi : ℕ → ℝ
  /-- The bilinear part of the row bound of each layer residual. -/
  PhiBil : ℕ → ℝ
  /-- The tail bound of each swirl layer residual. -/
  tailGam : ℕ → ℝ
  /-- The tail bound of each vorticity layer residual. -/
  tailOm : ℕ → ℝ
  /-- The bound of the base layer residual. -/
  PhiBase : ℝ
  /-- The bound of the steering residuals. -/
  St : ℝ
  /-- The steering bound is nonnegative. -/
  St_nonneg : 0 ≤ St
  /-- The layer bounds are nonnegative. -/
  Phi_nonneg : ∀ m, 0 ≤ Phi m ∧ 0 ≤ PhiBil m ∧ 0 ≤ tailGam m ∧ 0 ≤ tailOm m
  /-- The base bound is nonnegative. -/
  PhiBase_nonneg : 0 ≤ PhiBase
  /-- The swirl tail bounds are summable. -/
  tailGam_summable : Summable tailGam
  /-- The vorticity tail bounds are summable. -/
  tailOm_summable : Summable tailOm
  /-- Every tail layer has enough orders `m0` for the estimated derivative. -/
  nk_spec : ∀ m, nk < m → ((j : ℝ) + (k : ℝ) + 1) ≤ (T.pl.P m).m0
  /-- The residual of each layer, swirl part divided by `r` in slot 0 and vorticity part in slot
  1. -/
  layerRes : ℕ → ℝ → Fin 2 → R2 → ℝ
  /-- The layer residuals are `fGamma / r` and `fOmega` of the ring tower. -/
  layerRes_def : ∀ m t y,
    layerRes m t 0 y = Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m
      t y / g.rad y ∧
    layerRes m t 1 y =
      Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) m t y
  /-- The `j`-th time derivative of each layer residual is smooth in space. -/
  smooth : ∀ m, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
    ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ i y) t)
  /-- The `j`-th time derivative of the steering residuals is smooth in space. -/
  steer_smooth : ∀ t ∈ Ico 0 T.pl.Tstar,
    ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (Designed.fSteerPhi T) t) ∧
    ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (Designed.rSt T) t)
  /-- The row bound `Ck (Phi m + PhiBil m)` in `C^k` of the `j`-th time derivative, for the layers
  up to `nk`. -/
  layer : ∀ m, 1 ≤ m → m ≤ nk → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
    cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ i y) t) ≤
      ENNReal.ofReal (Ck * (Phi m + PhiBil m))
  /-- The tail bounds in `C^k` of the `j`-th time derivative, for the layers beyond `nk`. -/
  tail : ∀ m, nk < m → ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 0 y) t) ≤
      ENNReal.ofReal (tailGam m) ∧
    cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 1 y) t) ≤
      ENNReal.ofReal (tailOm m)
  /-- The `C^k` bound `St` of the `j`-th time derivative of the steering residuals. -/
  steer : ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j (Designed.fSteerPhi T) t) ≤ ENNReal.ofReal St ∧
    cnorm k (SolutionConstruction.Designed.dtj j (Designed.rSt T) t) ≤ ENNReal.ofReal St
  /-- The `C^k` bound of the `j`-th time derivative of the base layer residual. -/
  base : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
    cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes 0 τ i y) t) ≤
      ENNReal.ofReal PhiBase
  /-- On stage `n` the force is the steering residual plus the residuals of layers
  `0, ..., n + 1`. -/
  total : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, ∀ n : ℕ, T.pl.t n ≤ t → t < T.pl.t (n + 1) →
    Designed.fphi T t y = Designed.fSteerPhi T t y + ∑ m ∈ Finset.range (n + 2), layerRes m t 0 y ∧
    Designed.Fom T t y = Designed.rSt T t y + ∑ m ∈ Finset.range (n + 2), layerRes m t 1 y
  /-- Each layer residual is smooth in time at each point. -/
  tsmooth : ∀ m, ∀ i : Fin 2, ∀ y : R2, ContDiffOn ℝ ∞ (fun τ ↦ layerRes m τ i y) (Ico 0 T.pl.Tstar)
  /-- The steering residuals are smooth in time at each point. -/
  steer_tsmooth : ∀ y : R2, ContDiffOn ℝ ∞ (fun τ ↦ Designed.fSteerPhi T τ y) (Ico 0 T.pl.Tstar) ∧
    ContDiffOn ℝ ∞ (fun τ ↦ Designed.rSt T τ y) (Ico 0 T.pl.Tstar)
  /-- Layers beyond `n + 1` have zero residual up to stage `n`. -/
  vanish : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ n : ℕ, T.pl.t n ≤ t → t < T.pl.t (n + 1) → ∀ m, n + 2 ≤ m →
    ∀ τ ≤ t, ∀ i y, layerRes m τ i y = 0

/-- A finite sum of row bounds is at most the base bound plus `Ck` times the row sum plus `D` times
the tail sum. -/
private theorem force_sum_ring_sum_aux (c : ℕ → ℝ) (nk L : ℕ) (PhiBase Ck D : ℝ) (PB tail : ℕ → ℝ)
    (hc0 : ∀ m, 0 ≤ c m) (h0 : c 0 ≤ PhiBase) (hmid : ∀ m, 1 ≤ m → m ≤ nk → c m ≤ Ck * PB m)
    (htail : ∀ m, nk < m → c m ≤ D * tail m) (hPB : ∀ m, 0 ≤ PB m) (hCk : 0 ≤ Ck) (hD : 0 ≤ D)
    (htail0 : ∀ m, nk < m → 0 ≤ tail m) (hsum : Summable (fun j ↦ tail (nk + 1 + j))) :
    ∑ m ∈ Finset.range L, c m ≤
      PhiBase + Ck * ∑ m ∈ Finset.range (nk + 1), PB m + D * ∑' j, tail (nk + 1 + j) := by
  have hsub : Finset.range L ⊆ Finset.range (max L (nk + 1)) := Finset.range_mono (le_max_left _ _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hc0 m).trans ?_
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive c (Nat.zero_le (nk + 1))
      (le_max_right L (nk + 1)),
    ← Finset.range_eq_Ico]
  have h1 : ∑ m ∈ Finset.range (nk + 1), c m ≤
      PhiBase + Ck * ∑ m ∈ Finset.range (nk + 1), PB m := by
    have hpt : ∀ m ∈ Finset.range (nk + 1), c m ≤ (if m = 0 then PhiBase else 0) + Ck * PB m := by
      intro m hm
      have hmk : m ≤ nk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp only [ite_true]; nlinarith [hPB 0]
      · rw [ite_eq_right (by omega)]; linarith [hmid m h hmk]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (nk + 1)) 0 (fun _ ↦ PhiBase),
      ite_eq_left (Finset.mem_range.2 (Nat.succ_pos nk)), ← Finset.mul_sum]
  have h2 : ∑ m ∈ Finset.Ico (nk + 1) (max L (nk + 1)), c m ≤ D * ∑' j, tail (nk + 1 + j) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h3 : ∑ j ∈ Finset.range (max L (nk + 1) - (nk + 1)), c (nk + 1 + j) ≤
        ∑ j ∈ Finset.range (max L (nk + 1) - (nk + 1)), D * tail (nk + 1 + j) :=
      Finset.sum_le_sum fun j _ ↦ htail _ (by omega)
    refine h3.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hD
    exact hsum.sum_le_tsum _ (fun j _ ↦ htail0 _ (by omega))
  linarith

/-- Summing bounds `F m ≤ ofReal (c m)` gives the bound for the sum. -/
private theorem force_sum_ring_ofReal_sum_aux (s : Finset ℕ) (F : ℕ → ℝ≥0∞) (c : ℕ → ℝ)
    (hc0 : ∀ m, 0 ≤ c m)
    (h : ∀ m ∈ s, F m ≤ ENNReal.ofReal (c m)) : ∑ m ∈ s, F m ≤ ENNReal.ofReal (∑ m ∈ s, c m) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hc0 m)]
  exact Finset.sum_le_sum h

/-- `C^k` bound for `f + ∑ G m` from bounds on each term. -/
private theorem force_sum_ring_assemble_aux (k : ℕ) (f : R2 → ℝ) (G : ℕ → R2 → ℝ) (s : Finset ℕ)
    (hf : ContDiff ℝ ∞ f)
    (hG : ∀ m ∈ s, ContDiff ℝ ∞ (G m)) {A S : ℝ} (hA : 0 ≤ A) (hS0 : 0 ≤ S) (c : ℕ → ℝ)
    (hc0 : ∀ m, 0 ≤ c m)
    (hfA : cnorm k f ≤ ENNReal.ofReal A) (hGc : ∀ m ∈ s, cnorm k (G m) ≤ ENNReal.ofReal (c m))
    (hsum : ∑ m ∈ s, c m ≤ S) :
    cnorm k (fun y ↦ f y + ∑ m ∈ s, G m y) ≤ ENNReal.ofReal (A + S) := by
  rw [cnorm_eq_cm24] at hfA ⊢
  have hGs : ContDiff ℝ ∞ (fun y ↦ ∑ m ∈ s, G m y) := ContDiff.sum fun m hm ↦ hG m hm
  refine (SolutionConstruction.designed_residual_rows_zero_aux_cnorm_add k f _ hf hGs).trans ?_
  rw [ENNReal.ofReal_add hA hS0]
  refine add_le_add hfA ?_
  refine (Analysis.cnorm_sum_le k s G fun m hm ↦
    (hG m hm).of_le (by exact_mod_cast le_top)).trans ?_
  have hGc' : ∀ m ∈ s, Analysis.cnorm k (G m) ≤ ENNReal.ofReal (c m) := fun m hm ↦ by
    rw [← cnorm_eq_cm24]; exact hGc m hm
  exact (force_sum_ring_ofReal_sum_aux s _ c hc0 hGc').trans (ENNReal.ofReal_le_ofReal hsum)

/-- The `j`-th time derivative of a finite sum of time-smooth terms is the sum of the
derivatives. -/
private theorem force_sum_ring_order_dtj_aux (j : ℕ) (Ts t t1 : ℝ)
    (ht : t ∈ Ico 0 Ts) (ht1 : t < t1)
    (F f : ℝ → R2 → ℝ) (G : ℕ → ℝ → R2 → ℝ) (s : Finset ℕ)
    (heq : ∀ τ, 0 ≤ τ → τ < t1 → ∀ y, F τ y = f τ y + ∑ m ∈ s, G m τ y)
    (hf : ∀ y, ContDiffOn ℝ ∞ (fun τ ↦ f τ y) (Ico 0 Ts))
    (hG : ∀ m ∈ s, ∀ y, ContDiffOn ℝ ∞ (fun τ ↦ G m τ y) (Ico 0 Ts)) :
    SolutionConstruction.Designed.dtj j F t = fun y ↦
      SolutionConstruction.Designed.dtj j f t y + ∑ m ∈ s,
      SolutionConstruction.Designed.dtj j (G m) t y := by
  funext y
  have hset : Ici (0 : ℝ) =ᶠ[𝓝 t] Ico 0 Ts := by
    filter_upwards [Iio_mem_nhds ht.2] with τ hτ
    simp only [eq_iff_iff, mem_Iio] at hτ ⊢
    exact ⟨fun h ↦ ⟨h, hτ⟩, fun h ↦ h.1⟩
  have hsw : ∀ φ : ℝ → ℝ, iteratedDerivWithin j φ (Ici 0) t =
      iteratedDerivWithin j φ (Ico 0 Ts) t := fun φ ↦ by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset]
  simp only [SolutionConstruction.Designed.dtj, hsw]
  have hU : UniqueDiffOn ℝ (Ico 0 Ts) := uniqueDiffOn_Ico 0 Ts
  have htS : t ∈ Ico 0 Ts := ht
  have hFeq : (fun τ ↦ F τ y) =ᶠ[𝓝[Ico 0 Ts] t] (fun τ ↦ f τ y + ∑ m ∈ s, G m τ y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht1),
        self_mem_nhdsWithin] with τ hτ1 hτS
    exact heq τ hτS.1 hτ1 y
  rw [hFeq.iteratedDerivWithin_eq (heq t ht.1 ht1 y)]
  have hfj : ContDiffWithinAt ℝ j (fun τ ↦ f τ y) (Ico 0 Ts) t :=
    ((hf y) t htS).of_le (by norm_cast; exact le_top)
  have hGj : ∀ m ∈ s, ContDiffWithinAt ℝ j (fun τ ↦ G m τ y) (Ico 0 Ts) t := fun m hm ↦
    ((hG m hm y) t htS).of_le (by norm_cast; exact le_top)
  rw [iteratedDerivWithin_fun_add htS hU hfj (ContDiffWithinAt.sum hGj),
    iteratedDerivWithin_fun_sum htS hU hGj]

/-- The `j`-th time derivatives of the azimuthal force and of the vorticity force are bounded in
`C^k` at every time, by the steering, base and row bounds plus the tail sums. -/
theorem force_sum_ring_order (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (j k : ℕ)
    (Rw : ForceSumRowsOrder Cg T j k) :
    let St : ℝ := Rw.St + Rw.PhiBase +
      Rw.Ck * (∑ m ∈ Finset.range (Rw.nk + 1), (Rw.Phi m + Rw.PhiBil m))
    let Φk : ℝ := St + ∑' m : ℕ, Rw.tailGam (Rw.nk + 1 + m)
    let Φkω : ℝ := St + ∑' m : ℕ, Rw.tailOm (Rw.nk + 1 + m)
    0 ≤ Φk ∧ 0 ≤ Φkω ∧
    ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.fphi T) t) ≤ ENNReal.ofReal Φk ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.Fom T) t) ≤ ENNReal.ofReal Φkω := by
  have hγsum : Summable (fun j ↦ Rw.tailGam (Rw.nk + 1 + j)) :=
    Rw.tailGam_summable.comp_injective fun a b h ↦ by simpa using h
  have hωsum : Summable (fun j ↦ Rw.tailOm (Rw.nk + 1 + j)) :=
    Rw.tailOm_summable.comp_injective fun a b h ↦ by simpa using h
  obtain ⟨-, htlt, -⟩ := Tstar_finite NStar Cr Cg T hT
  have hCk := Rw.Ck_nonneg
  have hPB : ∀ m, 0 ≤ Rw.Phi m + Rw.PhiBil m := fun m ↦ by
    linarith [(Rw.Phi_nonneg m).1, (Rw.Phi_nonneg m).2.1]
  have hA : 0 ≤ Rw.St := Rw.St_nonneg
  have hPBsum : 0 ≤ ∑ m ∈ Finset.range (Rw.nk + 1), (Rw.Phi m + Rw.PhiBil m) :=
    Finset.sum_nonneg fun m _ ↦ hPB m
  have hPhiBase := Rw.PhiBase_nonneg
  have htail_tsum : 0 ≤ ∑' j, Rw.tailGam (Rw.nk + 1 + j) := tsum_nonneg fun j ↦
      (Rw.Phi_nonneg _).2.2.1
  have hω_tsum : 0 ≤ ∑' j, Rw.tailOm (Rw.nk + 1 + j) := tsum_nonneg fun j ↦ (Rw.Phi_nonneg _).2.2.2
  have hSφ : 0 ≤ Rw.PhiBase + Rw.Ck * ∑ m ∈ Finset.range (Rw.nk + 1), (Rw.Phi m + Rw.PhiBil m) +
      1 * ∑' j, Rw.tailGam (Rw.nk + 1 + j) := by positivity
  have hSω : 0 ≤ Rw.PhiBase + Rw.Ck * ∑ m ∈ Finset.range (Rw.nk + 1), (Rw.Phi m + Rw.PhiBil m) +
      1 * ∑' j, Rw.tailOm (Rw.nk + 1 + j) := by positivity
  refine ⟨by positivity, by positivity, ?_⟩
  intro t ht
  obtain ⟨n, _, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hdec : ∀ τ, 0 ≤ τ → τ < T.pl.t (n + 1) → ∀ y,
      (Designed.fphi T τ y = Designed.fSteerPhi T τ y + ∑ m ∈ Finset.range (n + 2),
        (fun m τ y ↦ Rw.layerRes m τ 0 y) m τ y) ∧
      (Designed.Fom T τ y = Designed.rSt T τ y + ∑ m ∈ Finset.range (n + 2),
        (fun m τ y ↦ Rw.layerRes m τ 1 y) m τ y) := by
    intro τ hτ0 hτ1 y
    have hτT : τ ∈ Ico 0 T.pl.Tstar := ⟨hτ0, lt_of_lt_of_le hτ1 ((htlt (n + 1)).le)⟩
    obtain ⟨n', hn'I, hn'lt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT τ hτT
    have hn'n : n' ≤ n := by
      by_contra hc
      have hmono : T.pl.t (n + 1) ≤ T.pl.t n' :=
        (hT.state n' (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
      linarith [hn'I.1]
    obtain ⟨h1, h2⟩ := Rw.total τ hτT y n' hn'I.1 hn'lt
    have hz : ∀ m ∈ Finset.range (n + 2), m ∉ Finset.range (n' + 2) →
        ∀ i, Rw.layerRes m τ i y = 0 := by
      intro m hm hm' i
      simp only [Finset.mem_range, not_lt] at hm hm'
      exact Rw.vanish τ hτT n' hn'I.1 hn'lt m hm' τ le_rfl i y
    have hsub : Finset.range (n' + 2) ⊆ Finset.range (n + 2) :=
      Finset.range_subset_range.2 (by omega)
    constructor
    · rw [h1, ← Finset.sum_subset hsub (fun m hm hm' ↦ hz m hm hm' 0)]
    · rw [h2, ← Finset.sum_subset hsub (fun m hm hm' ↦ hz m hm hm' 1)]
  have hstφ : ∀ y, ContDiffOn ℝ ∞ (fun τ ↦ Designed.fSteerPhi T τ y) (Ico 0 T.pl.Tstar) :=
    fun y ↦ (Rw.steer_tsmooth y).1
  have hstR : ∀ y, ContDiffOn ℝ ∞ (fun τ ↦ Designed.rSt T τ y) (Ico 0 T.pl.Tstar) :=
    fun y ↦ (Rw.steer_tsmooth y).2
  have hfeq := force_sum_ring_order_dtj_aux j T.pl.Tstar t (T.pl.t (n + 1)) ht hnlt
      (Designed.fphi T) (Designed.fSteerPhi T)
    (fun m τ y ↦ Rw.layerRes m τ 0 y) (Finset.range (n + 2)) (fun τ h0 h1 y ↦ (hdec τ h0 h1 y).1)
    hstφ (fun m _ y ↦ Rw.tsmooth m 0 y)
  have hFeq := force_sum_ring_order_dtj_aux j T.pl.Tstar t (T.pl.t (n + 1)) ht hnlt (Designed.Fom T)
      (Designed.rSt T)
    (fun m τ y ↦ Rw.layerRes m τ 1 y) (Finset.range (n + 2)) (fun τ h0 h1 y ↦ (hdec τ h0 h1 y).2)
    hstR (fun m _ y ↦ Rw.tsmooth m 1 y)
  obtain ⟨hsmφ, hsmR⟩ := Rw.steer_smooth t ht
  set cφ : ℕ → ℝ := fun m ↦
      if m = 0 then Rw.PhiBase else if m ≤ Rw.nk then Rw.Ck * (Rw.Phi m + Rw.PhiBil m)
    else 1 * Rw.tailGam m with hcφ
  set cω : ℕ → ℝ := fun m ↦
      if m = 0 then Rw.PhiBase else if m ≤ Rw.nk then Rw.Ck * (Rw.Phi m + Rw.PhiBil m)
    else 1 * Rw.tailOm m with hcω
  have hcφ0 : ∀ m, 0 ≤ cφ m := by
    intro m; simp only [hcφ]
    split_ifs with h1 h2
    · exact Rw.PhiBase_nonneg
    · exact mul_nonneg hCk (hPB m)
    · rw [one_mul]; exact (Rw.Phi_nonneg m).2.2.1
  have hcω0 : ∀ m, 0 ≤ cω m := by
    intro m; simp only [hcω]
    split_ifs with h1 h2
    · exact Rw.PhiBase_nonneg
    · exact mul_nonneg hCk (hPB m)
    · rw [one_mul]; exact (Rw.Phi_nonneg m).2.2.2
  have hrowφ : ∀ m ∈ Finset.range (n + 2),
      cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ Rw.layerRes m τ 0 y) t) ≤
        ENNReal.ofReal (cφ m) := by
    intro m _
    simp only [hcφ]
    split_ifs with h1 h2
    · subst h1; exact Rw.base t ht 0
    · exact Rw.layer m (by omega) h2 t ht 0
    · rw [one_mul]; exact (Rw.tail m (not_le.1 h2) t ht).1
  have hrowω : ∀ m ∈ Finset.range (n + 2),
      cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ Rw.layerRes m τ 1 y) t) ≤
        ENNReal.ofReal (cω m) := by
    intro m _
    simp only [hcω]
    split_ifs with h1 h2
    · subst h1; exact Rw.base t ht 1
    · exact Rw.layer m (by omega) h2 t ht 1
    · rw [one_mul]; exact (Rw.tail m (not_le.1 h2) t ht).2
  have hsumφ := force_sum_ring_sum_aux cφ Rw.nk (n + 2) Rw.PhiBase Rw.Ck 1 (fun m ↦
      Rw.Phi m + Rw.PhiBil m)
    Rw.tailGam hcφ0 (by simp [hcφ]) (fun m h1 h2 ↦ by simp [hcφ, show m ≠ 0 by omega, h2])
    (fun m hm ↦ by simp [hcφ, show m ≠ 0 by omega, not_le.2 hm]) hPB hCk zero_le_one
    (fun m _ ↦ (Rw.Phi_nonneg m).2.2.1) hγsum
  have hsumω := force_sum_ring_sum_aux cω Rw.nk (n + 2) Rw.PhiBase Rw.Ck 1 (fun m ↦
      Rw.Phi m + Rw.PhiBil m)
    Rw.tailOm hcω0 (by simp [hcω]) (fun m h1 h2 ↦ by simp [hcω, show m ≠ 0 by omega, h2])
    (fun m hm ↦ by simp [hcω, show m ≠ 0 by omega, not_le.2 hm]) hPB hCk zero_le_one
    (fun m _ ↦ (Rw.Phi_nonneg m).2.2.2) hωsum
  have hφ :=
    force_sum_ring_assemble_aux k (SolutionConstruction.Designed.dtj j (Designed.fSteerPhi T) t)
    (fun m ↦ SolutionConstruction.Designed.dtj j (fun τ y ↦ Rw.layerRes m τ 0 y) t)
    (Finset.range (n + 2)) hsmφ (fun m _ ↦ Rw.smooth m t ht 0) hA hSφ cφ hcφ0
      (Rw.steer t ht).1 hrowφ hsumφ
  have hω := force_sum_ring_assemble_aux k (SolutionConstruction.Designed.dtj j (Designed.rSt T) t)
    (fun m ↦ SolutionConstruction.Designed.dtj j (fun τ y ↦ Rw.layerRes m τ 1 y) t)
    (Finset.range (n + 2)) hsmR (fun m _ ↦ Rw.smooth m t ht 1) hA hSω cω hcω0
      (Rw.steer t ht).2 hrowω hsumω
  rw [hfeq, hFeq]
  constructor
  · refine hφ.trans (le_of_eq ?_)
    congr 1; ring
  · refine hω.trans (le_of_eq ?_)
    congr 1; ring

end SolutionConstruction
end Ring
end EulerBlowup
