/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.StageStep.NextStage.ChildLayer
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Evolution.Tower.LayersReg.Fields

public import EulerBlowup.StageStep.NextStage.StateNext
import CAS.CEGA

/-!
# Node bounds of the growing layer

`pdeR_row13_growing` gives the node bounds of the growing layer: under the row context, the
background rows of the child and the bound on its next stretching rate, the child node satisfies
`LnodeGrow` with both letters `Cd` and `En` from its birth to `ts`. The helpers for the interval
forms of the rows read the explicit absorption condition as `log N ^ C ≤ N ^ (β / 4)` and
`N ^ (-2β) log N ^ C ≤ R₀ / 20`, keep the base shear below `3.3 √(κc A0)` along the stage
conditions, and restrict node kinematics to earlier times.
`pdeR_row12_Ljets_s_pr_1_aux_bridge_local` turns bounds on iterated partial derivatives on an open
set into bounds on Fréchet derivatives.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Rows

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- The explicit absorption condition `AbsExplicitRing β C N Kc` gives `log N ^ C ≤ N ^ (β / 4)`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_SL {β C N : ℝ} {Kc : ThrConsts} (hN : 0 < N)
    (h : AbsExplicitRing β C N Kc) :
    Real.log N ^ C ≤ N ^ (β / 4) := by
  have h1 := h.abs5R_drift.1
  unfold Tower.gaugeP at h1
  have hpos : 0 < N ^ (-2 + 2 * β) := Real.rpow_pos_of_pos hN _
  have h2 : Real.log N ^ C ≤ N ^ (-2 + 9 * β / 4) / N ^ (-2 + 2 * β) := by
    rw [le_div_iff₀ hpos, mul_comm]; exact h1
  have h3 : N ^ (-2 + 9 * β / 4) / N ^ (-2 + 2 * β) = N ^ (β / 4) := by cas
  rwa [h3] at h2

/-- For a layer `m ≠ 0` the gauge `gaugeL Cg m` is `log (N m) ^ Cg β`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_gaugeL {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr)
    (Cg : ℝ → ℝ) (m : ℕ) (hm : m ≠ 0) : T.gaugeL Cg m = Real.log (T.pl.N m) ^ Cg (T.pl.P m).β := by
  have hN : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, hm]
  rw [TowerData.gaugeL, Layer.LayerParams.gauge, hN]

/-- Gauges of a layer `m ≠ 0` are ordered like their exponents once `1 ≤ log N_m`. -/
theorem TowerData.gaugeL_le_gaugeL {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    {C C' : ℝ → ℝ} {m : ℕ} (hm : m ≠ 0) (hl1 : 1 ≤ Real.log (T.pl.N m))
    (h : C (T.pl.P m).β ≤ C' (T.pl.P m).β) : T.gaugeL C m ≤ T.gaugeL C' m := by
  rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T C m hm,
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T C' m hm]
  exact Real.rpow_le_rpow_of_exponent_le hl1 h

/-- Node kinematics up to `t₁` restrict to node kinematics up to any `ts ∈ [0, t₁]`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (k : ℕ)
    {t₁ ts : ℝ} (hK : T.NodeKinematics k t₁) (hts : ts ≤ t₁) (h0 : 0 ≤ ts) :
      T.NodeKinematics k ts := by
  have hsub : Icc (0 : ℝ) ts ⊆ Icc 0 t₁ := Icc_subset_Icc_right hts
  have hsubj : ∀ j, Icc (T.pl.tIn j) ts ⊆ Icc (T.pl.tIn j) t₁ := fun j ↦ Icc_subset_Icc_right hts
  refine ⟨fun t' ht' ↦ (hK.centre t' (hsub ht')).mono hsub, fun j hj t' ht' h0' ↦
      (hK.nodes j hj t' (hsubj j ht') h0').mono (hsubj j),
    fun j hj hjk htin ↦ hK.insert j hj hjk (htin.trans hts), hK.centre_cont.mono hsub, fun j hj ↦
      (hK.nodes_cont j hj).mono (hsubj j),
    fun j hj ↦ (hK.nodes_C1 j hj).mono (hsubj j), ?_, fun j hj hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hts with heq | hlt
    · rw [heq]; exact hK.centre_at
    · have h1 := hK.centre ts ⟨h0, hts⟩
      refine h1.mono_of_mem_nhdsWithin ?_
      have : Ici (0 : ℝ) ∩ Iio t₁ ∈ 𝓝[Ici 0] ts :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
      exact Filter.mem_of_superset this fun y hy ↦ ⟨hy.1, hy.2.le⟩
  · rcases eq_or_lt_of_le hts with heq | hlt'
    · rw [heq]; exact hK.nodes_at j hj (heq ▸ hlt)
    · have h1 := hK.nodes j hj ts ⟨hlt.le, hts⟩ h0
      refine h1.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (Ioo_mem_nhds hlt hlt') fun y hy ↦ ⟨hy.1.le, hy.2.le⟩)

/-- Along the stage conditions the base shear stays bounded: `|Om0 u| ≤ 3.3 √(κc A0)` on
`[t k, ts]`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_Om0 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (hA : T.pl.AgreesUpTo T'.pl k) (hSR : T.StateRed Cn k) {ts : ℝ}
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s) :
    ∀ u ∈ Icc (T.pl.t k) ts, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
  Tower.abs_Om0_le_of_stageCond T.pl T'.pl k hk hA hSR.toStateCore hcar

/-- The `C^n` norm bound `cnorm n φ ≤ b` survives translation of the argument. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_cnorm_translate' {φ : R2 → ℝ} {n : ℕ} {b : ℝ}
    (hφ : Analysis.cnorm n φ ≤ ENNReal.ofReal b) (c : R2) : Analysis.cnorm n (fun x ↦ φ (x + c)) ≤
      ENNReal.ofReal b := by
  by_cases hb : 0 ≤ b
  · exact Evolution.tower_layers_reg_aux_cnorm_translate hb hφ c
  · push Not at hb
    rw [ENNReal.ofReal_of_nonpos hb.le] at hφ ⊢
    rw [← ENNReal.ofReal_zero] at hφ ⊢
    exact Evolution.tower_layers_reg_aux_cnorm_translate le_rfl hφ c

/-- The flat amplitude of the node background of layer `i` does not depend on the end time of the
background. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_Aflat_horizon {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : TowerData g κc Pr)
    (i : ℕ) (u τ : ℝ) (hu : T.pl.tIn i ≤ u) (hτ : T.pl.tIn i ≤ τ) : (T.nbg i u).Aflat =
      (T.nbg i τ).Aflat := by
  unfold Layer.Background.Aflat Layer.Background.G
  have h1 : (T.nbg i u).tIn = T.pl.tIn i := rfl
  have h2 : (T.nbg i τ).tIn = T.pl.tIn i := rfl
  rw [h1, h2]
  have hTh : (T.nbg i u).Th (T.pl.tIn i) = (T.nbg i τ).Th (T.pl.tIn i) := by
    funext x
    simp only [TowerData.nbg, min_eq_left hu, min_eq_left hτ, max_self]
  rw [hTh]

/-- The explicit absorption condition gives `N ^ (-2β) log N ^ C ≤ R₀ / 20`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_abs0 {g : RingGeom} {Kc : ThrConsts}
    (hkg : Kc.R₀ = g.R₀) (β C N : ℝ)
    (hA : AbsExplicitRing β C N Kc) : N ^ (-(2 * β)) * Real.log N ^ C ≤ g.R₀ / 20 := by
  have h0 := hA.abs0R
  unfold Tower.gammaStarGauge Tower.gaugeP ell0Ring at h0
  rw [hkg] at h0
  have h1 : 10 * Real.log N ^ C * N ^ (-(2 * β)) ≤ g.R₀ / 2 := h0.trans (min_le_left _ _)
  linarith

/-- Reads off the node background of layer `l`: its swirl at the node is
`GamFlat l u (nodeRel l u)`, its radius is `r₀ + (node l u) 1`, and its effective buoyancy is
`kappaC = 2 GamC / rc³`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_kc_read (T : TowerData g κc Pr) (l : ℕ) (u : ℝ)
    (hl : T.pl.tIn l ≤ u) :
    (T.nbg l u).GamC u = T.GamFlat l u (T.nodeRel l u) ∧
    (T.nbg l u).rc u = g.r₀ + (T.node l u) 1 ∧
    (T.nbg l u).kappaC u = 2 * T.GamFlat l u (T.nodeRel l u) / (g.r₀ + (T.node l u) 1) ^ 3 := by
  have hcl : max (min u u) (T.pl.tIn l) = u := by rw [min_self, max_eq_left hl]
  have hG : (T.nbg l u).GamC u = T.GamFlat l u (T.nodeRel l u) := by
    change T.GamFlat l (min u u) (T.nodeRel l (max (min u u) (T.pl.tIn l)) + 0) = _
    rw [hcl, min_self, add_zero]
  have hxc : (T.nbg l u).xc u = T.node l u := by
    change T.node l (max (min u u) (T.pl.tIn l)) + (u - max (min u u) (T.pl.tIn l)) • _ = T.node l u
    rw [hcl, sub_self, zero_smul, add_zero]
  have hrc : (T.nbg l u).rc u = g.r₀ + (T.node l u) 1 := by
    change g.r₀ + ((T.nbg l u).xc u) 1 = _
    rw [hxc]
  refine ⟨hG, hrc, ?_⟩
  change 2 * (T.nbg l u).GamC u / (T.nbg l u).rc u ^ 3 = _
  rw [hG, hrc]

/-- On an open set, the `n`-th Fréchet derivative of a `C^n` function evaluated on basis vectors is
the corresponding iterated partial derivative. -/
private theorem pdeR_row12_Ljets_s_pr_1_aux_basis_local {S : Set R2} (hS : IsOpen S) {g : R2 → ℝ} :
    ∀ (n : ℕ), ContDiffOn ℝ n g S → ∀ (r : Fin n → Fin 2) (x : R2), x ∈ S →
      iteratedFDeriv ℝ n g x (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ)) =
        iteratedPartialDeriv (List.ofFn r) g x := by
  intro n
  induction n with
  | zero => intro _ r x _; simp [List.ofFn_zero, iteratedPartialDeriv_word]
  | succ n ih =>
    intro hg r x hx
    have hg' : ContDiffOn ℝ n g S := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) x :=
      (hg.contDiffAt (hS.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self n)
    rw [iteratedFDeriv_succ_apply_left]
    have htail : (Fin.tail fun l ↦ EuclideanSpace.single (r l) (1 : ℝ)) = fun l : Fin n ↦
        EuclideanSpace.single (r l.succ) (1 : ℝ) := rfl
    rw [htail]
    have hfun :
        (fun y ↦ iteratedFDeriv ℝ n g y (fun l : Fin n ↦
          EuclideanSpace.single (r l.succ) (1 : ℝ))) =ᶠ[𝓝 x]
        iteratedPartialDeriv (List.ofFn (fun l : Fin n ↦ r l.succ)) g :=
      Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ ih hg' _ y hy
    have heval : (fderiv ℝ (iteratedFDeriv ℝ n g) x (EuclideanSpace.single (r 0) (1 : ℝ)))
        (fun l : Fin n ↦ EuclideanSpace.single (r l.succ) (1 : ℝ)) =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n g y (fun l : Fin n ↦
          EuclideanSpace.single (r l.succ) (1 : ℝ))) x (EuclideanSpace.single (r 0) (1 : ℝ)) := by
      rw [fderiv_continuousMultilinear_apply_const_apply hdiff]
    rw [heval, hfun.fderiv_eq, List.ofFn_succ]
    rfl

/-- On an open set, a bound `cnormOn S n g ≤ M` on the iterated partial derivatives gives
`‖D^n g x‖ ≤ 2^n M` for the full `n`-th derivative. -/
theorem pdeR_row12_Ljets_s_pr_1_aux_bridge_local {S : Set R2} (hS : IsOpen S) (n : ℕ) {g : R2 → ℝ}
    (hg : ContDiffOn ℝ n g S) {M : ℝ} (hM : 0 ≤ M) (hb : Analysis.cnormOn S n g ≤ ENNReal.ofReal M)
    (x : R2) (hx : x ∈ S) : ‖iteratedFDeriv ℝ n g x‖ ≤ 2 ^ n * M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hbasis : ∀ r : Fin n → Fin 2,
      |iteratedFDeriv ℝ n g x (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))| ≤ M := by
    intro r
    rw [pdeR_row12_Ljets_s_pr_1_aux_basis_local hS n hg r x hx]
    exact Evolution.abs_iterPartial_le_of_cnormOn hM hb _ (by simp) x hx
  have hdec : ∀ w : R2, w = ∑ i : Fin 2, w i • EuclideanSpace.single i (1 : ℝ) := by
    intro w; ext j; fin_cases j <;> simp [Fin.sum_univ_two]
  have hv : v = fun l ↦ ∑ i : Fin 2, (fun l i ↦ v l i) l i • EuclideanSpace.single i (1 : ℝ) := by
    funext l; exact hdec (v l)
  have hexp : iteratedFDeriv ℝ n g x v =
      ∑ r : Fin n → Fin 2, iteratedFDeriv ℝ n g x (fun l ↦
        (fun l i ↦ v l i) l (r l) • EuclideanSpace.single (r l) (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin n → Fin 2,
      ‖iteratedFDeriv ℝ n g x (fun l ↦
        (fun l i ↦ v l i) l (r l) • EuclideanSpace.single (r l) (1 : ℝ))‖ ≤ M * ∏ l, ‖v l‖ := by
    intro r
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
        Finset.abs_prod, mul_comm]
    refine mul_le_mul (hbasis r) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun l _ ↦ ?_))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (v l) (r l)
  refine (Finset.sum_le_sum (fun r _ ↦ hterm r)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) = 2 ^ n := by norm_num
  exact le_of_eq (by rw [hcard]; ring)

set_option maxHeartbeats 1000000 in
-- 598927 heartbeats: 24 `linarith`, 10 `omega`, 6 `simp`; 243-line proof, 93-line statement
/-- Node bounds of the growing layer: under the row context, the background rows of the child and
the bound on its next stretching rate, the child node satisfies `LnodeGrow` with both letters `Cd`
and `En` from its birth to `ts`. -/
theorem pdeR_row13_growing
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts k)
    (hgrowAt : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k ts)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow) (hk : 1 ≤ k)
    (hlen : ts - T.pl.t k ≤ 2)
    (hsep : T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4))
    (hNe : Real.exp 1 ≤ (T'.pl.P (k + 1)).N)
    (hvlip : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
      T'.IsKinOnRing (k + 1) ts R →
      (∀ u ∈ Icc (T.pl.t k) ts, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) ts, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))))
    (εT εN LO LI : ℝ) (hεT0 : 0 ≤ εT) (hεN0 : 0 ≤ εN) (hLO0 : 0 ≤ LO) (hLI0 : 0 ≤ LI)
    (hxiT : ∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
              (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts) u)
    (hT12 : ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts,
              HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
              (Icc (T.pl.t k) ts) u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
              (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
              (Layer.perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖Ek u‖ * (ts - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
                (Layer.perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤ εT) ∧
      (∀ u ∈ Icc (T.pl.t k) ts,
              |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
              (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi k u))))
        (Layer.perp (Tower.unitVec (T'.pl.xi k u))))| ≤ εN) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, trk u = 0))
    (hSt : εT * (ts - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2)
    (hΩolder : ∀ u ∈ Icc (T.pl.t k) ts,
              (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T.pl.t k) ≤ LO)
    (hΛk : ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) ts) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt Λk |T'.conjFactor k u *
              T'.pl.Omega k u| (Icc (T.pl.t k) ts) u) ∧ Λk ts ≤ LI)
    (hLO : LO ≤ 4) (hLI : LI ≤ 12 / (T'.pl.P (k + 1)).psi0)
    (hSn : εN * (ts - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16)
    (hT3 : ∀ u ∈ Icc (T.pl.t k) ts, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (Layer.perp (Tower.unitVec (T'.pl.xi k u)))|) * (ts -
          T.pl.t k) ≤ 1 / 4)
    (hSW : ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
          ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0)
    (hψmono : (T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P k).psi0)
    (hσw : ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts)),
          T'.IsKinOnRing (k + 1) ts R →
      Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) ts ≤
          T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1))
    (hreg : T'.RunRegular k t₁) :
    T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
          T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) ts := by
  obtain ⟨hη, ρ, hρ, hf1, hrows, hκ', hCr', _, _, hCd13, hNCd, -⟩ := hNR
  have hspec := nodeRows13_spec g κc Pr K hK χ₀ hχ Cr Cd hCd13 T' Cn k ts
  have hrun := h.run
  have hag : T.AgreesUpTo T' k := hrun.1
  have hβ' : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
  have htkEq : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hk).1
  have hSR := h.hyps.state.1
  obtain ⟨hβk0, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) h.hyps.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    rcases h.hyps.beta with e | e <;> rw [e] <;> linarith
  have hβ : 0 < (T'.pl.P (k + 1)).β ∧ (T'.pl.P (k + 1)).β ≤ 1 / 80 := by
    rw [hβ']; exact ⟨hβn0, hβn80⟩
  have hthr : row13Thr g κc Pr K hK χ₀ hχ Cr Cd hCd13 (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) := by
    rw [← hNCd]; exact h.thrCd (k + 1) (by omega) le_rfl
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hNk1pos : 0 < T'.pl.N (k + 1) := by rw [hNk1]; exact Real.exp_pos _
  have hlam := h.lamAdm
  have hCr0 : 0 < Cr βnext := by
    have h1 := h.hyps.cg βnext hβn0 hβn80
    have : 0 < 8 / βnext := by positivity
    linarith
  have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (h.hyps.cn βnext)
  have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
    ((h.hyps.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlam.1)
  obtain ⟨-, hAbs⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
  have hSLk1 : T'.gaugeL Cn (k + 1) ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega), hβ']
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNk1pos hAbs
  obtain ⟨-, hAbs1, -⟩ := h.hyps.absRing 1 le_rfl hk
  have hN1eq : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [Tower.TowerData.N, one_ne_zero, ↓reduceIte]; exact Real.exp_pos _
  have hSL1 : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero, hN1eq, hP1]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hN1pos hAbs1
  have ht0 : 0 ≤ T'.pl.t k := by
    rw [htkEq, ← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
  have hts : T'.pl.t k ≤ ts := by rw [htkEq]; exact h.ts_mem.1
  have hlen' : ts - T'.pl.t k ≤ 2 := by rw [htkEq]; exact hlen
  have hgrow := hgrowAt
  obtain ⟨⟨R, hR, -, Kc', hRH, -, -⟩, hsizes⟩ := hgrow
  have hkin : T'.NodeKinematics k ts :=
    pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' k hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h.ts_mem.2 (ht0.trans hts)
  have hdT : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    intro u hu
    rcases le_or_gt (T'.pl.t k) u with hku | huk
    · exact (h.carried u ⟨htkEq ▸ hku, hu.2⟩).2.2.2.2.2.2.1
    · have hcar := (h.carried (T.pl.t k) ⟨le_rfl, h.ts_mem.1⟩).2.2.2.2.2.2.1
      refine le_trans ?_ hcar
      have hcont : ContinuousOn (fun x ↦ ‖T'.xcDot x‖) (Icc 0 ts) := hkin.centre_cont.norm
      have hint : IntervalIntegrable (fun x ↦ ‖T'.xcDot x‖) MeasureTheory.volume 0 (T.pl.t k) :=
        (hcont.mono (Icc_subset_Icc_right h.ts_mem.1)).intervalIntegrable_of_Icc (htkEq ▸ ht0)
      unfold TowerData.dTot
      exact intervalIntegral.integral_mono_interval le_rfl hu.1 (htkEq ▸ huk.le)
        (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) hint
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have hNk : T'.pl.N k = T.pl.N k := (hsc k le_rfl).2.2.2.1
  have hσk : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc k le_rfl).2.2.2.2.2.2.2.1
  have hL1 : 316 ≤ Real.log (T.pl.N 1) := by
    have h1 := h.hyps.basesmall.2.2.1
    have h2 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) :=
      Real.le_sqrt_of_sq_le (by linarith [hSR.S7_base])
    linarith
  have hlogmono : ∀ n : ℕ, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; exact le_rfl
      · have h1 := ih hpos (by omega)
        have h2 := (hSR.S7_gauge n hpos hnk).2.2.2
        linarith
  have hLk : 316 ≤ Real.log (T'.pl.N k) := by rw [hNk]; exact hL1.trans (hlogmono k hk le_rfl)
  have hLk1 : 632 ≤ Real.log (T'.pl.N (k + 1)) := by
    have h2 := hlam.2.1
    rw [← hNk1] at h2
    have : Real.log (T.pl.N k) = Real.log (T'.pl.N k) := by rw [hNk]
    rw [this] at h2
    linarith
  have hNkpos : 0 < T'.pl.N k := by
    rw [hNk]; simp only [Tower.TowerData.N, show k ≠ 0 by omega, ↓reduceIte]; exact Real.exp_pos _
  have hgauge : Real.exp 1 ≤ T'.pl.N (k + 1) ∧ 1 ≤ T'.gaugeL Cr (k + 1) ∧ 0 < T'.pl.sigmaFlat k ∧
      T'.pl.sigmaFlat k ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4) ∧
      T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hNk1]; exact hNe
    · rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr (k + 1) (by omega), hβ']
      exact Real.one_le_rpow (by linarith) hCr0.le
    · rw [hσk]; unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2
          (mul_pos h.hyps.kpos (hSR.Aflat_pos k le_rfl))
    · rw [hNk1]; exact hsep
    · have h2 := hlam.2.1
      rw [← hNk1] at h2
      have e1 : T'.pl.N k ^ 2 = Real.exp (2 * Real.log (T.pl.N k)) := by
        rw [← hNk, ← Real.log_rpow hNkpos, Real.exp_log (Real.rpow_pos_of_pos hNkpos _)]; norm_cast
      rw [e1, ← Real.exp_log hNk1pos]
      exact Real.exp_le_exp.2 h2
  have hlen2 : ts - T'.pl.t k ≤ 2 * T'.gaugeL Cr (k + 1) := hlen'.trans (by linarith [hgauge.2.1])
  have hLI13 : LI ≤ 13 / (T'.pl.P (k + 1)).psi0 :=
    hLI.trans (div_le_div_of_nonneg_right (by norm_num) hRH.gauge.psi0_pos.le)
  have hC2 : ∀ u ∈ Icc (T'.pl.t k) ts,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)),
      DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (T'.Vlt (k + 1) u) x‖ ≤ 4 * T'.gaugeL Cr (k + 1) ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ 8 * T'.gaugeL Cr (k + 1) ^ 3 := by
    have hdistk1 : ∀ u ∈ Icc (T'.pl.t k) ts, ‖T'.nodeRel (k + 1) u‖ ≤
        T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
      intro u hu
      have h1 := ((h.carried u ⟨htkEq ▸ hu.1, hu.2⟩).2.2.1) u ⟨hu.1, le_rfl⟩
      have hAbs5 := hAbs.abs5R_drift.1
      unfold Tower.gaugeP at hAbs5
      rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega), hβ'] at h1
      have hβL : T'.betaL (k + 1) = βnext := by unfold TowerData.betaL; exact hβ'
      rw [hβL] at h1; rw [hβ']
      calc ‖T'.nodeRel (k + 1) u‖ ≤
            T'.pl.N (k + 1) ^ (-2 + 2 * βnext) * Real.log (T'.pl.N (k + 1)) ^ Cn βnext := h1
        _ ≤ T'.pl.N (k + 1) ^ (-2 + 9 * βnext / 4) := hAbs5
        _ = T'.pl.N (k + 1) ^ (-2 + 9 / 4 * βnext) := by ring_nf
    have hsmall : T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ≤
        Real.exp 1 ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
      rw [hβ']
      exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1) hgauge.1 (by linarith)
    have hsmall' : Real.exp 1 ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ≤ 1 / 2 := by
      rw [hβ']
      have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h1 : Real.exp 1 ^ (-2 + 9 / 4 * βnext) ≤ Real.exp 1 ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le he1 (by linarith)
      have h2 : Real.exp 1 ^ (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.rpow_neg_one _
      have h3 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by cega
      linarith [h2 ▸ h1]
    have hLdef : Real.log (T'.pl.N (k + 1)) ≥ 632 := hLk1
    have hNinv : T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) <
        1 / (4 * Real.log (T'.pl.N (k + 1))) := by
      set L := Real.log (T'.pl.N (k + 1)) with hL
      have hN : T'.pl.N (k + 1) = Real.exp L := by rw [hL, Real.exp_log hNk1pos]
      have h1 : T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ≤
          T'.pl.N (k + 1) ^ (-1 : ℝ) := by
        rw [hβ']
        exact Real.rpow_le_rpow_of_exponent_le
            (by linarith [hgauge.1, Real.add_one_le_exp (1 : ℝ)]) (by linarith)
      have h2 : T'.pl.N (k + 1) ^ (-1 : ℝ) = (Real.exp L)⁻¹ := by rw [Real.rpow_neg_one, hN]
      have h3 : 4 * L < Real.exp L := by
        have h4 : Real.exp L = Real.exp (L / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        have h5 : 1 + L / 2 ≤ Real.exp (L / 2) := by have := Real.add_one_le_exp (L / 2); linarith
        have h6 : (1 + L / 2) ^ 2 ≤ Real.exp (L / 2) ^ 2 := by gcongr
        nlinarith
      have h7 : (Real.exp L)⁻¹ < 1 / (4 * L) := by
        rw [inv_lt_comm₀ (Real.exp_pos L) (by positivity), one_div, inv_inv]; exact h3
      linarith [h2 ▸ h1]
    have hr0L : 1 / Real.log (T'.pl.N (k + 1)) ≤ g.r₀ := by
      have h2 : g.r₀⁻¹ ≤ Real.log (T'.pl.N (k + 1)) :=
        le_trans (inv_le_one_of_one_le₀ (by linarith [g.four_le_r₀])) (by linarith [hLk1])
      rw [one_div, inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hLk1) g.r₀_pos]; exact h2
    have hr : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
        ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)),
        ‖x - T'.nodeRel (k + 1) u‖ < 2 ∧ x - T'.nodeRel (k + 1) u ∈
          Ring3D.halfPlane (3 * g.r₀ / 4) := by
      intro u hu x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 := hdistk1 u hu
      have hy : ‖x - T'.nodeRel (k + 1) u‖ ≤
          3 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
        calc ‖x - T'.nodeRel (k + 1) u‖ ≤ ‖x‖ + ‖T'.nodeRel (k + 1) u‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      have h4L : 3 * (1 / (4 * Real.log (T'.pl.N (k + 1)))) ≤ 3 * g.r₀ / 4 := by
        have : 1 / (4 * Real.log (T'.pl.N (k + 1))) = (1 / Real.log (T'.pl.N (k + 1))) / 4 := by
          ring
        rw [this]; linarith
      refine ⟨by linarith, ?_⟩
      change -(3 * g.r₀ / 4) < (x - T'.nodeRel (k + 1) u) 1
      have h5 : |(x - T'.nodeRel (k + 1) u) 1| ≤ ‖x - T'.nodeRel (k + 1) u‖ :=
        abs_apply_le_norm _ 1
      have h6 := (abs_le.mp h5).1
      nlinarith
    exact olderBackground_C2_near_site_aux_C2 T' (k + 1) ts hRH
        (P := T'.gaugeL Cr (k + 1)) hRH.gauge.P
      (by linarith [Kc'.P_one]) hr
  have htInle : ∀ m, m ≤ k → T'.pl.tIn m ≤ T'.pl.t k := by
    intro m hm
    have := hreg.tIn_mono m (k + 1) (by omega) le_rfl
    exact this
  have hvlip2 := hvlip
  rw [show T.pl.t k = T'.pl.t k from htkEq.symm] at hvlip2
  have hrunSteer : T'.SteerAlongRun η t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsteer : ∀ u ∈ Icc (0 : ℝ) t₁, T'.vSt u = ReducedSystem.vSt g η T'.xc T'.pl.ψ u :=
    fun u hu ↦ (hrunSteer.2 u hu).1
  have hxcR : ∀ u ∈ Icc (0 : ℝ) ts, ‖T'.xc u‖ ≤ g.r₀ / 2 := fun u hu ↦ by
    have := hreg.siteOK u ⟨hu.1, hu.2.trans h.ts_mem.2⟩; have := g.R₀_le; have := g.r₀_pos; linarith
  have hvSt0 : ∀ u ∈ Icc (T'.pl.t k) ts, T'.vSt u (T'.xc u) = 0 := by
    intro u hu
    have hu0 : 0 ≤ u := ht0.trans hu.1
    rw [hsteer u ⟨hu0, hu.2.trans h.ts_mem.2⟩]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ u (hxcR u ⟨hu0, hu.2⟩)).2.1
  have hSt' : εT * (ts - T'.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2 := by rw [htkEq]; exact hSt
  have hΩolder' : ∀ u ∈ Icc (T'.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T'.pl.t k) ≤ LO := by
    intro u hu; rw [htkEq]; exact hΩolder u (htkEq ▸ hu)
  have hΛk' := hΛk
  rw [← htkEq] at hΛk'
  have hSn' : εN * (ts - T'.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16 := by
    rw [htkEq]; exact hSn
  have hT12' := hT12
  have hT3' : ∀ u ∈ Icc (T'.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (ts -
            T'.pl.t k) ≤ 1 / 4 := by
    intro u hu; rw [htkEq]; exact hT3 u (htkEq ▸ hu)
  have hSW' : ∀ u ∈ Icc (T'.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
      ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0 :=
    fun u hu ↦ hSW u (htkEq ▸ hu)
  rw [← htkEq] at hT12'
  have hxiT' : ∀ u ∈ Icc (T'.pl.t k) ts, HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
        (T'.pl.xi (k + 1) u)) (Icc (T'.pl.t k) ts) u := by
    rw [htkEq]; exact hxiT
  have hmain := hspec hts hβ hthr h.hyps.cn hSLk1 hSL1 rfl ht0 hlen2 htInle R hR ⟨Kc', hRH⟩ hsizes
    (fun R' hR' ↦ ⟨(hvlip2 R' hR').1, (hvlip2 R' hR').2.1, (hvlip2 R' hR').2.2.1,
      (hvlip2 R' hR').2.2.2, hσw R' hR'⟩) hC2 hvSt0
    εT εN LO LI hεT0 hεN0 hLO0 hLI0 hxiT' hT12' hSt' hΩolder' hΛk' hLO hLI13 hSn' hT3' hSW' hkin
    (fun m hm hmk u hu ↦ h.cwtOld m hm hmk u (htkEq ▸ hu)) hψmono hdT hgauge
  have hcd := h.hyps.cd
  refine ⟨hmain, ?_⟩
  have hgmono : T'.gaugeL Cd (k + 1) ≤ T'.gaugeL En (k + 1) := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cd (k + 1) (by omega),
        pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' En (k + 1) (by omega), hβ']
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hcd βnext hβn0 hβn80).2
  have hN0 : 0 ≤ T'.pl.N (k + 1) := hNk1pos.le
  have hσ0 : 0 ≤ T'.pl.sigmaFlat (k + 1) := Real.sqrt_nonneg _
  have hpa : ∀ a : ℝ, 0 ≤ T'.pl.sigmaFlat (k + 1) * T'.pl.N (k + 1) ^ a :=
    fun a ↦ mul_nonneg hσ0 (Real.rpow_nonneg hN0 _)
  exact ⟨fun hL hp u hu ↦ (hmain.vel hL hp u hu).trans (mul_le_mul_of_nonneg_left hgmono (hpa _)),
    fun hL hp u hu ↦ (hmain.vel_normal hL hp u hu).trans (mul_le_mul_of_nonneg_left hgmono (hpa _)),
    fun hL hp u hu ↦ (hmain.vel_normal_fine hL hp u hu).trans
      (mul_le_mul_of_nonneg_left hgmono (hpa _)),
    fun u hu ↦ (hmain.dist u hu).trans (mul_le_mul_of_nonneg_left hgmono (Real.rpow_nonneg hN0 _)),
    fun hp u hu ↦ (hmain.phase hp u hu).trans
      (mul_le_mul_of_nonneg_left hgmono (Real.rpow_nonneg hN0 _))⟩

end Rows
end Tower
end EulerBlowup.Ring
