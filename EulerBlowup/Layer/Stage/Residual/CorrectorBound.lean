/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import EulerBlowup.Layer.Recipe.Tables.SourceBound
import EulerBlowup.Steering.TimeRows
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.QuantitativeCutoff

public import EulerBlowup.Layer.Stage.Residual.LayerSizes

/-!
# The corrector residual

The residual that the corrector leaves is small in the norm of the layer
(`corrector_residual_small_N`): for every `Kexp`, past a threshold in `N`, the `C^{m0}` norm of the
swirl residual plus the velocity-form norm of the vorticity residual is at most `N ^ (-Kexp)` at
every time of the stage. The proof translates the sources to admissible nodes and bounds the
velocity form of the translates (`corrector_residual_small_N_s_rd_1_aux_shift_adm`,
`corrector_residual_small_N_s_rd_1_aux_Kbound`). `siteGrad_main_piece_ring` shows that the gradient
of the realized swirl of the first piece at the node is `-Θ ξ`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The `C^j` norm of a translate on the translated set is at most the norm on the original set. -/
private theorem corrector_residual_small_N_s_rd_1_aux_cnormOn_shift (a : R2) (T : Set R2)
    (h : R2 → ℝ) (j : ℕ) :
    Analysis.cnormOn {x | a + x ∈ T} j (fun y ↦ h (a + y)) ≤ Analysis.cnormOn T j h := by
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [iteratedPartialDeriv_comp_const_add]
  exact le_iSup₂_of_le w hw (le_iSup₂_of_le (a + x) hx le_rfl)

/-- Translation does not increase the global `C^j` norm. -/
private theorem corrector_residual_small_N_s_rd_1_aux_cnorm_shift (a : R2) (h : R2 → ℝ) (j : ℕ) :
    Analysis.cnorm j (fun y ↦ h (y - a)) ≤ Analysis.cnorm j h := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  rw [SobolevSpace.Approximation.iteratedPartialDeriv_comp_sub]
  exact le_iSup₂_of_le w hw (le_iSup_of_le (x - a) le_rfl)

/-- The half-plane `r > 0` of offsets is the set of offsets whose point lies in the half-plane of
the ring. -/
private theorem corrector_residual_small_N_s_rd_1_aux_halfPlaneN_eq (g : RingGeom) (xc : R2) :
    halfPlaneN g xc = {x | xc + x ∈ Ring3D.halfPlane g.r₀} := by
  ext x
  simp only [halfPlaneN, RingGeom.radN, RingGeom.rad, Ring3D.rr, Ring3D.halfPlane, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- A point of the support of a translate comes from a point of the support. -/
private theorem corrector_residual_small_N_s_rd_1_aux_tsupport_shift {h : R2 → ℝ} (a : R2) {y : R2}
    (hy : y ∈ tsupport (fun z ↦ h (z - a))) :
    y - a ∈ tsupport h := by
  by_contra hc
  have hev : h =ᶠ[𝓝 (y - a)] 0 := notMem_tsupport_iff_eventuallyEq.1 hc
  have hcont : Filter.Tendsto (fun z : R2 ↦ z - a) (𝓝 y) (𝓝 (y - a)) :=
    (continuous_id.sub continuous_const).continuousAt
  have hev' : (fun z ↦ h (z - a)) =ᶠ[𝓝 y] 0 := hcont.eventually hev
  exact (notMem_tsupport_iff_eventuallyEq.2 hev') hy

/-- A smooth function supported in the closed ball of radius `ρ`, translated to an admissible node,
is smooth and supported in the ball of radius `Rb ≥ ρ + R₀ / 2` and is an admissible source when
`Rb < r₀`. -/
private theorem corrector_residual_small_N_s_rd_1_aux_shift_adm (g : RingGeom) {xc : R2}
    (hxc : g.NodeOK xc)
    {h : R2 → ℝ} (hh : ContDiff ℝ ∞ h)
    {ρ Rb : ℝ} (hsupp : tsupport h ⊆ Metric.closedBall (0 : R2) ρ) (hρ : ρ + g.R₀ / 2 ≤ Rb)
    (hRb : Rb < g.r₀) :
    IsSmoothSupportedIn (Metric.closedBall (0 : R2) Rb) (fun y ↦ h (y - xc)) ∧
      Ring3D.AdmSrc g.r₀ (fun y ↦ h (y - xc)) := by
  have hs : ContDiff ℝ ∞ (fun y ↦ h (y - xc)) := hh.comp (contDiff_id.sub contDiff_const)
  have hsub : tsupport (fun y ↦ h (y - xc)) ⊆ Metric.closedBall (0 : R2) Rb := by
    intro y hy
    have h1 := hsupp (corrector_residual_small_N_s_rd_1_aux_tsupport_shift xc hy)
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    have h2 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
      have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    linarith
  have hc : HasCompactSupport (fun y ↦ h (y - xc)) :=
    (isCompact_closedBall (0 : R2) Rb).of_isClosed_subset (isClosed_tsupport _) hsub
  have hhalf : tsupport (fun y ↦ h (y - xc)) ⊆ Ring3D.halfPlane g.r₀ := by
    intro y hy
    have h1 := hsub hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    simp only [Ring3D.halfPlane, mem_ofPred_eq]
    have := (abs_le.1 h2).1
    linarith
  exact ⟨⟨hs, hc, hsub⟩, hs, hc, hhalf⟩

/-- From a `C^j` bound of the velocity law on sources supported in a ball, the velocity form of a
translated source has ring velocity norm at most `CK b`. -/
private theorem corrector_residual_small_N_s_rd_1_aux_Kbound (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    {Rb : ℝ} {j : ℕ} {CK : ℝ≥0}
    (hCK : ∀ f : R2 → ℝ, IsSmoothSupportedIn (Metric.closedBall (0 : R2) Rb) f → ∀ i : Fin 2,
      Analysis.cnormOn (Ring3D.halfPlane g.r₀) j (fun x ↦ Kop f x i) ≤
        CK * BoussinesqBlowup.cnorm j f)
    (xc : R2) {h : R2 → ℝ}
    (hh : IsSmoothSupportedIn (Metric.closedBall (0 : R2) Rb) (fun y ↦ h (y - xc)))
    {b : ℝ} (hb : Analysis.cnorm j h ≤ ENNReal.ofReal b) (i : Fin 2) :
    Analysis.cnormOn (halfPlaneN g xc) j (fun x ↦ velFormRing Kop xc h x i) ≤
      ENNReal.ofReal (CK * b) := by
  have h1 := hCK _ hh i
  rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at h1
  have h2 : Analysis.cnorm j (fun y ↦ h (y - xc)) ≤ ENNReal.ofReal b :=
    (corrector_residual_small_N_s_rd_1_aux_cnorm_shift xc h j).trans hb
  have hfun : (fun x ↦ velFormRing Kop xc h x i)
      = fun x ↦ (fun y ↦ Kop (fun z ↦ h (z - xc)) y i) (xc + x) := by rfl
  rw [hfun, corrector_residual_small_N_s_rd_1_aux_halfPlaneN_eq g xc]
  have h3 := corrector_residual_small_N_s_rd_1_aux_cnormOn_shift xc (Ring3D.halfPlane g.r₀) (fun y ↦
      Kop (fun z ↦ h (z - xc)) y i) j
  have h4 : (CK : ℝ≥0∞) * Analysis.cnorm j (fun y ↦ h (y - xc)) ≤ ENNReal.ofReal (CK * b) := by
    rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    gcongr
  exact h3.trans (h1.trans h4)

/-- The velocity form of an admissible translated source is smooth on the half-plane `r > 0`. -/
theorem corrector_residual_small_N_s_rd_1_aux_Ksmooth (g : RingGeom) {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (xc : R2) {h : R2 → ℝ} (hh : Ring3D.AdmSrc g.r₀ (fun y ↦ h (y - xc))) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ velFormRing Kop xc h x i) (halfPlaneN g xc) := by
  have h1 : ContDiffOn ℝ ∞ (Kop (fun z ↦ h (z - xc))) (Ring3D.halfPlane g.r₀) := hK.smooth _ hh
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ Kop (fun z ↦ h (z - xc)) (xc + x)) (halfPlaneN g xc) := by
    refine h1.comp (contDiffOn_const.add contDiffOn_id) (fun x hx ↦ ?_)
    rw [corrector_residual_small_N_s_rd_1_aux_halfPlaneN_eq] at hx
    exact hx
  exact (contDiffOn_euclidean.1 h2) i

/-- Iterated partial derivatives of `(a + y 1)⁻¹` are `c (a + x 1)⁻¹ ^ (|w| + 1)` with `|c| ≤ |w|!`.
-/
private theorem corrector_residual_small_N_s_rd_1_aux_qiter (a : ℝ) :
    ∀ w : List (Fin 2), ∃ c : ℝ, |c| ≤
    (w.length.factorial : ℝ) ∧
    ∀ x : R2, 0 < a + x 1 →
      iteratedPartialDeriv w (fun y : R2 ↦ (a + y 1)⁻¹ ^ (0 + 1)) x =
        c * (a + x 1)⁻¹ ^ (w.length + 1)
  | [] => ⟨1, by simp, fun x _ ↦ by simp [iteratedPartialDeriv_word]⟩
  | i :: w => by
      obtain ⟨c, hc, hcw⟩ := corrector_residual_small_N_s_rd_1_aux_qiter a w
      have hS : IsOpen {x : R2 | 0 < a + x 1} := by
        have : Continuous fun x : R2 ↦ a + x 1 := by fun_prop
        exact isOpen_lt continuous_const this
      refine ⟨if i = 1 then c * (-((w.length : ℝ) + 1)) else 0, ?_, fun x hx ↦ ?_⟩
      · split_ifs
        · rw [abs_mul, abs_neg, List.length_cons, Nat.factorial_succ, Nat.cast_mul]
          have : |((w.length : ℝ) + 1)| = (w.length + 1 : ℕ) := by grind
          rw [this, mul_comm]
          gcongr
        · simp
      · change ∂[i] (iteratedPartialDeriv w (fun y : R2 ↦ (a + y 1)⁻¹ ^ (0 + 1))) x = _
        have hcg := BoussinesqBlowup.Layer.iteratedPartialDeriv_congr_of_eqOn hS
          (fun y hy ↦ hcw y hy) [i] x hx
        simp only [iteratedPartialDeriv_word] at hcg
        rw [hcg, Analysis.partialDeriv_const_mul]
        dsimp only
        rw [ReducedSystem.steer_timeRows_s_rd_1_aux_Lqpow_pd a _ i x hx]
        simp only [List.length_cons]
        split_ifs
        · rw [show w.length + 1 + 1 = w.length + 2 by ring]; ring
        · simp

/-- The realized swirl of a presentation with smooth compactly supported envelopes is smooth and
compactly supported. -/
private theorem corrector_residual_small_N_s_rd_1_aux_realTh {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (P : Layer.Pres2) (t : ℝ)
    (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) ∧ HasCompactSupport (P.th.g l q t)) :
    ContDiff ℝ ∞ (Layer.Pres2.realTh R.X N P t) ∧
    HasCompactSupport (Layer.Pres2.realTh R.X N P t) := by
  have hXs : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hfun : Layer.Pres2.realTh R.X N P t = fun x ↦
      ∑ lq ∈ Finset.range (P.th.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      P.th.g lq.1 lq.2 t x * Real.sin (Layer.Pres2.phase R.X N lq.1 lq.2 t x) := by
    funext x; unfold Layer.Pres2.realTh; rw [Finset.sum_product]
  rw [hfun]
  refine Layer.corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).1.mul ?_, (hg lq.1 lq.2).2.mul_right⟩
  unfold Layer.Pres2.phase
  exact Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const)

/-- The realized vorticity of a presentation with smooth compactly supported envelopes is smooth and
compactly supported. -/
private theorem corrector_residual_small_N_s_rd_1_aux_realOm {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (P : Layer.Pres2) (t : ℝ)
    (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧ HasCompactSupport (P.om.g l q t)) :
    ContDiff ℝ ∞ (Layer.Pres2.realOm R.X N P t) ∧
    HasCompactSupport (Layer.Pres2.realOm R.X N P t) := by
  have hXs : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hfun : Layer.Pres2.realOm R.X N P t = fun x ↦
      ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      P.om.g lq.1 lq.2 t x * Real.cos (Layer.Pres2.phase R.X N lq.1 lq.2 t x) := by
    funext x; unfold Layer.Pres2.realOm; rw [Finset.sum_product]
  rw [hfun]
  refine Layer.corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).1.mul ?_, (hg lq.1 lq.2).2.mul_right⟩
  unfold Layer.Pres2.phase
  exact Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const)

/-- A well-formed background whose swirl and vorticity are supported in the half-plane
`x 1 > -3 r₀ / 4` has smooth time slices there. -/
private theorem corrector_residual_small_N_s_rd_1_aux_bg {g : RingGeom}
    (B : NodeBackground g) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ,
    tsupport (B.Th t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) → tsupport (B.Om t) ⊆
      Ring3D.halfPlane (3 * g.r₀ / 4) →
    ContDiffOn ℝ ∞ (B.U t) (Ring3D.halfPlane (3 * g.r₀ / 4)) ∧ ContDiff ℝ ∞ (B.Th t) ∧
    ContDiff ℝ ∞ (B.Om t) := by
  intro t ht hThH hOmH
  have hH : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have hc : Continuous fun x : R2 ↦ x 1 := by fun_prop
    exact isOpen_lt continuous_const hc
  have hHsub : Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g (B.xc t) :=
    halfPlane_subset_halfPlaneN (hB.node_ok t ht)
  have hUt : ContDiffOn ℝ ∞ (B.U t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hB.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hHsub hy⟩)
  have hTht : ContDiffOn ℝ ∞ (B.Th t) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hB.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hHsub hy⟩)
  have hglob : ∀ f : R2 → ℝ, ContDiffOn ℝ ∞ f (Ring3D.halfPlane (3 * g.r₀ / 4)) →
      tsupport f ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) → ContDiff ℝ ∞ f := by
    intro f hf hsupp
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
    · exact (hf x hx).contDiffAt (hH.mem_nhds hx)
    · have hx' : x ∉ tsupport f := fun h ↦ hx (hsupp h)
      have h0 : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
        have hn : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hx'
        exact Filter.eventuallyEq_of_mem hn fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  have hUi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i)
      (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun i ↦
    (contDiffOn_euclidean.1 hUt) i
  have hpd : ∀ (j i : Fin 2),
      ContDiffOn ℝ ∞ (pd j (fun y ↦ B.U t y i)) (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun j i ↦
    ContDiffOn.partialDeriv (hUi i) j hH (by simp)
  have hcurl : ContDiffOn ℝ ∞ (curl2 (B.U t)) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    (hpd 0 1).sub (hpd 1 0)
  have hOmt : ContDiffOn ℝ ∞ (B.Om t) (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    hcurl.congr fun x hx ↦ by
      exact hB.Om_eq t ht x (hHsub hx)
  exact ⟨hUt, hglob _ hTht hThH, hglob _ hOmt hOmH⟩

/-- The velocity form is linear on admissible translated sources. -/
private theorem corrector_residual_small_N_s_rd_1_aux_Klin {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2)
    {h₁ h₂ : R2 → ℝ} (hh₁ : Ring3D.AdmSrc g.r₀ (fun y ↦ h₁ (y - xc)))
    (hh₂ : Ring3D.AdmSrc g.r₀ (fun y ↦ h₂ (y - xc)))
    (a b : ℝ) :
    velFormRing Kop xc (fun x ↦ a * h₁ x + b * h₂ x)
      = fun x ↦ a • velFormRing Kop xc h₁ x + b • velFormRing Kop xc h₂ x := by
  have hlin := hK.linear _ _ a b hh₁ hh₂
  have hfun : (fun y ↦ a * h₁ (y - xc) + b * h₂ (y - xc))
      = a • (fun y ↦ h₁ (y - xc)) + b • (fun y ↦ h₂ (y - xc)) := by rfl
  funext x
  simp only [velFormRing, KN]
  rw [hfun, hlin]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- Ring velocity norm of a linear combination `a K₁ + b K₂` from derivative bounds `A₁`, `A₂`. -/
private theorem corrector_residual_small_N_s_rd_1_aux_velCnorm_lin (g : RingGeom) (xc : R2) (m : ℕ)
    (K₁ K₂ : R2 → R2) (a b A₁ A₂ : ℝ)
    (h₁ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ K₁ x i) (halfPlaneN g xc) ∧
      ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ halfPlaneN g xc,
        |iteratedPartialDeriv v (fun x ↦ K₁ x i) x| ≤ A₁)
    (h₂ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ K₂ x i) (halfPlaneN g xc) ∧
      ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ halfPlaneN g xc,
        |iteratedPartialDeriv v (fun x ↦ K₂ x i) x| ≤ A₂) :
    velCnormRing g xc m (fun x ↦ a • K₁ x + b • K₂ x) ≤ ENNReal.ofReal (|a| * A₁ + |b| * A₂) := by
  have hS := velCnormRing_add_s_pot_9_aux_open g xc
  have hcomp : ∀ i : Fin 2, Analysis.cnormOn (halfPlaneN g xc) m (fun x ↦ (a • K₁ x + b • K₂ x) i)
      ≤ ENNReal.ofReal (|a| * A₁ + |b| * A₂) := by
    intro i
    have hfun : (fun x ↦ (a • K₁ x + b • K₂ x) i) = fun x ↦
        (fun y ↦ a * K₁ y i) x + (fun y ↦ b * K₂ y i) x := by
      rfl
    rw [hfun]
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    rw [corrector_residual_small_N_s_rd_1_aux_iter_add hS ((contDiffOn_const.mul (h₁ i).1))
        ((contDiffOn_const.mul (h₂ i).1)) w x hx,
      Analysis.iterPartial_const_mul, Analysis.iterPartial_const_mul]
    calc |a * iteratedPartialDeriv w (fun y ↦ K₁ y i) x +
          b * iteratedPartialDeriv w (fun y ↦ K₂ y i) x|
        ≤ |a * iteratedPartialDeriv w (fun y ↦ K₁ y i) x| +
          |b * iteratedPartialDeriv w (fun y ↦ K₂ y i) x| := abs_add_le _ _
      _ = |a| * |iteratedPartialDeriv w (fun y ↦ K₁ y i) x| +
          |b| * |iteratedPartialDeriv w (fun y ↦ K₂ y i) x| := by
          norm_num
      _ ≤ |a| * A₁ + |b| * A₂ := by
          gcongr
          · exact (h₁ i).2 w hw x hx
          · exact (h₂ i).2 w hw x hx
  unfold velCnormRing cnormVOn
  exact max_le (hcomp 0) (hcomp 1)

/-- Bound on the corrector vorticity residual pattern
`W · ∇χ + V · ∇OP - ((W_r + n) / r) χ - (V_r / r) OP`: smooth, supported in the union of the
supports, with `C^m` norm at most `8 4 ^ m (AW + |n| + AV + 1)(Ar + 1)(Bχ + BOP)`. -/
private theorem corrector_residual_small_N_s_for_2_aux_Gbound {S : Set R2} (hS : IsOpen S) (m : ℕ)
    (W V : R2 → R2) (rinv χ OP : R2 → ℝ) (nv AW AV Ar Bχ BOP : ℝ)
    (hAW0 : 0 ≤ AW) (hAV0 : 0 ≤ AV) (hAr0 : 0 ≤ Ar) (hBχ0 : 0 ≤ Bχ) (hBOP0 : 0 ≤ BOP)
    (hWs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ W x i) S)
    (hVs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ V x i) S)
    (hWb : ∀ i : Fin 2, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x ∈ S, |iteratedPartialDeriv w (fun x ↦ W x i) x| ≤ AW)
    (hVb : ∀ i : Fin 2, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x ∈ S, |iteratedPartialDeriv w (fun x ↦ V x i) x| ≤ AV)
    (hrs : ContDiffOn ℝ ∞ rinv S) (hrb : ∀ w : List (Fin 2), w.length ≤ m →
      ∀ x ∈ S, |iteratedPartialDeriv w rinv x| ≤ Ar)
    (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχS : tsupport χ ⊆ S)
    (hχb : Analysis.cnorm (m + 1) χ ≤ ENNReal.ofReal Bχ)
    (hOs : ContDiff ℝ ∞ OP) (hOc : HasCompactSupport OP) (hOS : tsupport OP ⊆ S)
    (hOb : Analysis.cnorm (m + 1) OP ≤ ENNReal.ofReal BOP) :
    ContDiff ℝ ∞ (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) ∧
    HasCompactSupport (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) ∧
    tsupport (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) ⊆
      tsupport χ ∪ tsupport OP ∧
    Analysis.cnorm m (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) ≤
      ENNReal.ofReal (8 * 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP)) := by
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ), pd i f = iteratedPartialDeriv [i] f := fun i f ↦ rfl
  have hlow : ∀ {f : R2 → ℝ} {Bf : ℝ}, 0 ≤ Bf → Analysis.cnorm (m + 1) f ≤ ENNReal.ofReal Bf →
      Analysis.cnorm m f ≤ ENNReal.ofReal Bf := fun hB h ↦
    Analysis.cnorm_le_of_forall_le fun w hw x ↦
      Analysis.abs_iterPartial_le_of_cnorm_le hB h w (by omega) x
  have hpdfacts : ∀ {f : R2 → ℝ} {Bf : ℝ}, ContDiff ℝ ∞ f → 0 ≤ Bf → Analysis.cnorm (m + 1) f ≤
      ENNReal.ofReal Bf →
      ∀ i : Fin 2, ContDiff ℝ ∞ (pd i f) ∧ tsupport (pd i f) ⊆ tsupport f ∧
      Analysis.cnorm m (pd i f) ≤
        ENNReal.ofReal Bf := by
    intro f Bf hf hB h i
    refine ⟨?_, ?_, ?_⟩
    · rw [hpd]; exact contDiff_top_iteratedPartialDeriv (hf.of_le (by exact_mod_cast le_top)) [i]
    · rw [hpd]; exact PDE.tsupport_partialDeriv_subset i
    · refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
      rw [hpd, ← Analysis.iterPartial_append]
      exact Analysis.abs_iterPartial_le_of_cnorm_le hB h (w ++ [i]) (by simp; omega) x
  have hχm := hlow hBχ0 hχb
  have hOm := hlow hBOP0 hOb
  have hpχ := hpdfacts hχs hBχ0 hχb
  have hpO := hpdfacts hOs hBOP0 hOb
  obtain ⟨hrχs, hrχt, hrχb⟩ :=
    ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS hrs hχs hχS hAr0 hBχ0 hrb hχm
  obtain ⟨hrOs, hrOt, hrOb⟩ :=
    ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS hrs hOs hOS hAr0 hBOP0 hrb hOm
  have hT1 := fun i : Fin 2 ↦
      ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS (hWs i) (hpχ i).1
    ((hpχ i).2.1.trans hχS) hAW0 hBχ0 (hWb i) (hpχ i).2.2
  have hT2 := fun i : Fin 2 ↦
      ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS (hVs i) (hpO i).1
    ((hpO i).2.1.trans hOS) hAV0 hBOP0 (hVb i) (hpO i).2.2
  obtain ⟨h3s, _, h3b⟩ := ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS (hWs 1) hrχs
      (hrχt.trans hχS) hAW0
    (by positivity : (0 : ℝ) ≤ 2 ^ m * Ar * Bχ) (hWb 1) hrχb
  obtain ⟨h4s, _, h4b⟩ := ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hS (hVs 1) hrOs
      (hrOt.trans hOS) hAV0
    (by positivity : (0 : ℝ) ≤ 2 ^ m * Ar * BOP) (hVb 1) hrOb
  have hG : (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) =
      fun x ↦ W x 0 * pd 0 χ x + W x 1 * pd 1 χ x + V x 0 * pd 0 OP x + V x 1 * pd 1 OP x +
        (-1) * (W x 1 * (rinv x * χ x)) + (-nv) * (rinv x * χ x) +
          (-1) * (V x 1 * (rinv x * OP x)) := by
    funext x; simp only [advect]; ring
  have hsA : ContDiff ℝ ∞ (fun x ↦
      W x 0 * pd 0 χ x + W x 1 * pd 1 χ x + V x 0 * pd 0 OP x + V x 1 * pd 1 OP x) :=
    (((hT1 0).1.add (hT1 1).1).add (hT2 0).1).add (hT2 1).1
  have hs5 : ContDiff ℝ ∞ (fun x ↦ (-1 : ℝ) * (W x 1 * (rinv x * χ x))) := contDiff_const.mul h3s
  have hs6 : ContDiff ℝ ∞ (fun x ↦ (-nv) * (rinv x * χ x)) := contDiff_const.mul hrχs
  have hs7 : ContDiff ℝ ∞ (fun x ↦ (-1 : ℝ) * (V x 1 * (rinv x * OP x))) := contDiff_const.mul h4s
  have hsG : ContDiff ℝ ∞ (fun x ↦ W x 0 * pd 0 χ x + W x 1 * pd 1 χ x + V x 0 * pd 0 OP x +
      V x 1 * pd 1 OP x +
        (-1) * (W x 1 * (rinv x * χ x)) + (-nv) * (rinv x * χ x) +
          (-1) * (V x 1 * (rinv x * OP x))) :=
    ((hsA.add hs5).add hs6).add hs7
  have hsupp : tsupport (fun x ↦ advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x -
      (V x) 1 * rinv x * OP x) ⊆
      tsupport χ ∪ tsupport OP := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport χ).union (isClosed_tsupport OP))
    by_contra hx'
    rw [Set.mem_union, not_or] at hx'
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx'.1
    have hO0 : OP x = 0 := image_eq_zero_of_notMem_tsupport hx'.2
    have hpχ0 : ∀ i, pd i χ x = 0 :=
      fun i ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx'.1 ((hpχ i).2.1 h))
    have hpO0 : ∀ i, pd i OP x = 0 :=
      fun i ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx'.2 ((hpO i).2.1 h))
    apply hx
    simp [advect, hχ0, hO0, hpχ0, hpO0]
  have hcpt : HasCompactSupport (fun x ↦
      advect W χ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ x - (V x) 1 * rinv x * OP x) :=
    IsCompact.of_isClosed_subset (hχc.union hOc) (isClosed_tsupport _) hsupp
  refine ⟨by rw [hG]; exact hsG, hcpt, hsupp, ?_⟩
  rw [hG]
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hn : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (w.length : ℕ∞) f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_add (hn ((hsA.add hs5).add hs6)) (hn hs7) w le_rfl,
    Analysis.iterPartial_add (hn (hsA.add hs5)) (hn hs6) w le_rfl,
    Analysis.iterPartial_add (hn hsA) (hn hs5) w le_rfl,
    Analysis.iterPartial_add (hn (((hT1 0).1.add (hT1 1).1).add (hT2 0).1)) (hn (hT2 1).1) w le_rfl,
    Analysis.iterPartial_add (hn ((hT1 0).1.add (hT1 1).1)) (hn (hT2 0).1) w le_rfl,
    Analysis.iterPartial_add (hn (hT1 0).1) (hn (hT1 1).1) w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have b1 := fun i : Fin 2 ↦
      Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) (hT1 i).2.2 w hw x
  have b2 := fun i : Fin 2 ↦
      Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) (hT2 i).2.2 w hw x
  have b3 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) h3b w hw x
  have b6 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hrχb w hw x
  have b4 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) h4b w hw x
  have h24 : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h44 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have hS1W : AW ≤ AW + |nv| + AV + 1 := by have := abs_nonneg nv; linarith
  have hS1V : AV ≤ AW + |nv| + AV + 1 := by have := abs_nonneg nv; linarith
  have hS1n : |nv| ≤ AW + |nv| + AV + 1 := by linarith
  have hS2 : (1 : ℝ) ≤ Ar + 1 := by linarith
  have hS2' : Ar ≤ Ar + 1 := by linarith
  have hS3χ : Bχ ≤ Bχ + BOP := by linarith
  have hS3O : BOP ≤ Bχ + BOP := by linarith
  have hX1 : 2 ^ m * AW * Bχ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by
    calc 2 ^ m * AW * Bχ = 2 ^ m * AW * 1 * Bχ := by ring
      _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by gcongr
  have hX2 : 2 ^ m * AV * BOP ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by
    calc 2 ^ m * AV * BOP = 2 ^ m * AV * 1 * BOP := by ring
      _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by gcongr
  have hX3 : 2 ^ m * AW * (2 ^ m * Ar * Bχ) ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) *
      (Bχ + BOP) := by
    calc 2 ^ m * AW * (2 ^ m * Ar * Bχ) = 4 ^ m * AW * Ar * Bχ := by rw [← h44]; ring
      _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by gcongr
  have hX6 : |(-nv)| * (2 ^ m * Ar * Bχ) ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) *
      (Bχ + BOP) := by
    rw [abs_neg]
    calc |nv| * (2 ^ m * Ar * Bχ) = 2 ^ m * |nv| * Ar * Bχ := by ring
      _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by gcongr
  have hX4 : 2 ^ m * AV * (2 ^ m * Ar * BOP) ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) *
      (Bχ + BOP) := by
    calc 2 ^ m * AV * (2 ^ m * Ar * BOP) = 4 ^ m * AV * Ar * BOP := by rw [← h44]; ring
      _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by gcongr
  calc |iteratedPartialDeriv w (fun x ↦ W x 0 * pd 0 χ x) x +
        iteratedPartialDeriv w (fun x ↦ W x 1 * pd 1 χ x) x +
          iteratedPartialDeriv w (fun x ↦ V x 0 * pd 0 OP x) x +
            iteratedPartialDeriv w (fun x ↦ V x 1 * pd 1 OP x) x +
          -1 * iteratedPartialDeriv w (fun x ↦ W x 1 * (rinv x * χ x)) x +
          -nv * iteratedPartialDeriv w (fun x ↦ rinv x * χ x) x +
          -1 * iteratedPartialDeriv w (fun x ↦ V x 1 * (rinv x * OP x)) x|
      ≤ |iteratedPartialDeriv w (fun x ↦ W x 0 * pd 0 χ x) x| +
        |iteratedPartialDeriv w (fun x ↦ W x 1 * pd 1 χ x) x| +
          |iteratedPartialDeriv w (fun x ↦ V x 0 * pd 0 OP x) x| +
              |iteratedPartialDeriv w (fun x ↦ V x 1 * pd 1 OP x) x| +
          |iteratedPartialDeriv w (fun x ↦ W x 1 * (rinv x * χ x)) x| +
          |nv| * |iteratedPartialDeriv w (fun x ↦ rinv x * χ x) x| +
          |iteratedPartialDeriv w (fun x ↦ V x 1 * (rinv x * OP x)) x| := by
        have e5 : |-1 * iteratedPartialDeriv w (fun x ↦ W x 1 * (rinv x * χ x)) x| =
            |iteratedPartialDeriv w (fun x ↦ W x 1 * (rinv x * χ x)) x| := by rw [abs_mul]; norm_num
        have e6 : |-nv * iteratedPartialDeriv w (fun x ↦ rinv x * χ x) x| =
            |nv| * |iteratedPartialDeriv w (fun x ↦ rinv x * χ x) x| := by rw [abs_mul, abs_neg]
        have e7 : |-1 * iteratedPartialDeriv w (fun x ↦ V x 1 * (rinv x * OP x)) x| =
            |iteratedPartialDeriv w (fun x ↦ V x 1 * (rinv x * OP x)) x| := by
              rw [abs_mul]; norm_num
        rw [← e5, ← e6, ← e7]
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) + 4 ^ m * (AW + |nv| + AV + 1) *
        (Ar + 1) * (Bχ + BOP) +
          4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) + 4 ^ m * (AW + |nv| + AV + 1) *
            (Ar + 1) * (Bχ + BOP) +
          4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) + 4 ^ m * (AW + |nv| + AV + 1) *
            (Ar + 1) * (Bχ + BOP) +
          4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by
        have b6' : |nv| * |iteratedPartialDeriv w (fun x ↦ rinv x * χ x) x| ≤
            4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) :=
          (mul_le_mul_of_nonneg_left b6 (abs_nonneg _)).trans
            (by rw [abs_neg] at hX6; simpa using hX6)
        linarith [(b1 0).trans hX1, (b1 1).trans hX1, (b2 0).trans hX2, (b2 1).trans hX2,
            b3.trans hX3, b4.trans hX4, b6']
    _ ≤ 8 * 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by
        have : 0 ≤ 4 ^ m * (AW + |nv| + AV + 1) * (Ar + 1) * (Bχ + BOP) := by positivity
        linarith

set_option maxHeartbeats 800000 in
-- 238906 heartbeats: 44 `linarith`, 29 `simp`, 21 `positivity`; 721-line proof, 12-line statement
/-- The corrector residual is small on the ring: for every `Kexp`, past a threshold in `N`, the
swirl residual has `C^{m0}` norm plus the velocity-form norm of the vorticity residual at most
`N ^ (-Kexp)` at every time of the stage. -/
theorem corrector_residual_small_N (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Kexp : ℕ) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (corrResGam Kop Pr p R Nprev χ₀ t) +
            velCnormRing g (B.xc t) p.m0
              (velFormRing Kop (B.xc t) (corrResOm Kop Pr p R Nprev χ₀ t)) ≤
          ENNReal.ofReal (p.N ^ (-(Kexp : ℝ))) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m : ℕ := Nat.floor (1 / (8 * β)) - 10 with hmdef
  set K' : ℕ := Kexp + 2 * m + 20 with hK'
  obtain ⟨Nc, hc⟩ := corrector_small_N g Pr β Cg hCg K'
  obtain ⟨Nθ, hθ⟩ := cnorm_gamLayer_le g Pr β Cg hCg
  obtain ⟨Cθ, hCθ⟩ := hθ (m + 1)
  obtain ⟨Nω, hω⟩ := cnorm_omegaLayerR_le g Pr β Cg hCg χ₀ hχ
  obtain ⟨Cω0, hCω0⟩ := hω m
  obtain ⟨Cω1, hCω1⟩ := hω (m + 1)
  have h0 := piece_smooth_ring Pr β Cg
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  have hR₀le := g.R₀_le
  have hRb : 3 * g.R₀ < g.r₀ := by linarith
  obtain ⟨CK, hCK⟩ := hK.cbound (3 * g.R₀) hRb m
  have hχs : ContDiff ℝ ∞ χ₀ := hχ.smooth
  have hχsupp : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    hχ.supp.trans Metric.ball_subset_closedBall
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _) hχsupp
  set cχ0 : ℝ := Analysis.cn m χ₀ with hcχ0
  set cχ1 : ℝ := Analysis.cn (m + 1) χ₀ with hcχ1
  have hcχ00 : 0 ≤ cχ0 := Analysis.cn_nonneg _ _
  have hcχ10 : 0 ≤ cχ1 := Analysis.cn_nonneg _ _
  have hχfin0 : Analysis.cnorm m χ₀ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  have hχfin1 : Analysis.cnorm (m + 1) χ₀ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set Wc : ℝ := (m.factorial : ℝ) * (4 / g.r₀ + 1) ^ (m + 1) with hWc
  have hWc0 : 0 ≤ Wc := by positivity
  set Λ0 : ℝ := 2 ^ (m + 1) + cχ0 + cχ1 + |Cθ| + |Cω0| + |Cω1| + (CK : ℝ) + Wc + g.r₀ + 72 with hΛ0
  set emax : ℝ := |Cg| * (m + 2) + |Cθ| + |Cω0| + |Cω1| + 1 with hemax
  have hCK0 : (0 : ℝ) ≤ CK := CK.2
  have hΛ16 : 64 ≤ Λ0 := by
    have : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
    linarith [abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have hΛ2 : 2 ≤ Λ0 := by linarith only [hΛ16]
  have hemax0 : 0 ≤ emax := by positivity
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb (Λ0 ^ 40) (40 * emax) 5 (by norm_num)
  clear_value cχ0 cχ1 Λ0 emax Wc
  refine ⟨max (max (max Nc Nθ) Nω) (max NA 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNc, hNθ⟩, hNω⟩, hNA', -⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hm : p.m0 = m := by rw [hmdef, Layer.LayerParams.m0, hpβ]
  have hwf := hH.wf
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  set U : ℝ := Λ0 * Real.log p.N ^ emax with hU
  have hLe1 : 1 ≤ Real.log p.N ^ emax := Real.one_le_rpow hlog hemax0
  have hU2 : 2 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hU1 : 1 ≤ U := by linarith only [hU2]
  have hU0 : 0 ≤ U := by linarith only [hU2]
  have hΛU : Λ0 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hU16 : 64 ≤ U := hΛ16.trans hΛU
  have hLpow : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ Real.log p.N ^ emax := fun a ha ↦
    Real.rpow_le_rpow_of_exponent_le hlog ((le_abs_self a).trans ha)
  have hLU : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ U := fun a ha ↦ by
    rw [hU]; exact (hLpow a ha).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) (by linarith only [hΛ2]))
  have hU40 : U ^ 40 ≤ p.N ^ 5 := by
    have h := hNA p.N hNA'
    have h1 : U ^ 40 = Λ0 ^ 40 * Real.log p.N ^ (40 * emax) := by
      rw [hU, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ emax), ← Real.rpow_mul hlog0];
          push_cast; ring_nf
    rw [h1]
    have h2 : p.N ^ (5 : ℝ) = p.N ^ 5 := by exact_mod_cast Real.rpow_natCast p.N 5
    rw [← h2]; exact h
  clear_value U
  have hUp : ∀ k : ℕ, 0 ≤ U ^ k := fun k ↦ pow_nonneg hU0 k
  have hNp : ∀ k : ℕ, 0 ≤ p.N ^ k := fun k ↦ pow_nonneg hNpos.le k
  have hUN : ∀ j k : ℕ, 0 ≤ U ^ j * p.N ^ k := fun j k ↦ mul_nonneg (hUp j) (hNp k)
  have hUmono : ∀ j k : ℕ, j ≤ k → U ^ j ≤ U ^ k := fun j k h ↦ pow_le_pow_right₀ hU1 h
  have hNmono : ∀ j k : ℕ, j ≤ k → p.N ^ j ≤ p.N ^ k := fun j k h ↦ pow_le_pow_right₀ hN1 h
  have hP0 : 0 ≤ K.P := by linarith only [K.P_one]
  have hgauge1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hgaugeL : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ Real.log p.N ^ |Cg| := hG.P.trans hgaugeL
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have habsCg : |(|Cg|)| ≤ emax := by
    rw [abs_abs, hemax]
    have h1 : |Cg| ≤ |Cg| * (m + 2) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith only [h1, abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have hLCgU : Real.log p.N ^ |Cg| ≤ U := hLU _ habsCg
  have hPU : K.P ≤ U := hPL.trans hLCgU
  have hgaugeU : p.gauge Cg ≤ U := hgaugeL.trans hLCgU
  have hPpow : ∀ n : ℕ, n ≤ m + 2 → K.P ^ n ≤ U := by
    intro n hn
    have h1 : K.P ^ n ≤ (Real.log p.N ^ |Cg|) ^ n := pow_le_pow_left₀ (by linarith only [hP1]) hPL n
    have h2 : (Real.log p.N ^ |Cg|) ^ n = Real.log p.N ^ ((n : ℝ) * |Cg|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
    rw [h2] at h1
    refine h1.trans (hLU _ ?_)
    rw [abs_of_nonneg (by positivity), hemax]
    have : (n : ℝ) * |Cg| ≤ |Cg| * (m + 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (abs_nonneg _)
    linarith only [this, abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have h2m1 : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
  have h2m0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have habs3 : 0 ≤ |Cθ| + |Cω0| + |Cω1| := by positivity
  have hcχ0U : cχ0 ≤ U := by rw [hΛ0] at hΛU; linarith
  have hcχ1U : cχ1 ≤ U := by rw [hΛ0] at hΛU; linarith
  have hCKU : (CK : ℝ) ≤ U := by rw [hΛ0] at hΛU; linarith
  have hWcU : Wc ≤ U := by rw [hΛ0] at hΛU; linarith
  have h2mU : (2 : ℝ) ^ m ≤ U := by
    have : (2 : ℝ) ^ m ≤ Λ0 := by rw [hΛ0, pow_succ]; linarith
    exact this.trans hΛU
  have hCLU : ∀ C : ℝ, |C| ≤ |Cθ| + |Cω0| + |Cω1| → max (C * Real.log p.N ^ C) 0 ≤ U * U := by
    intro C hC
    refine max_le ?_ (by positivity)
    have hCe : |C| ≤ emax := by
      rw [hemax]; have : (0 : ℝ) ≤ |Cg| * (m + 2) := by positivity
      linarith only [hC, this]
    have hCΛ : |C| ≤ Λ0 := by rw [hΛ0]; linarith only [hC, h2m1, hcχ00, hcχ10, hCK0, hWc0, hr₀.le]
    have hCU : |C| ≤ U := hCΛ.trans hΛU
    calc C * Real.log p.N ^ C ≤ |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hlog0 _)
      _ ≤ U * U := mul_le_mul hCU (hLU C hCe) (Real.rpow_nonneg hlog0 _) hU0
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, hkle, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hνU : B.nu κ p.N ≤ U * p.N := by
    unfold Layer.Background.nu
    have h1 : Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) :=
      Real.sqrt_le_sqrt ((div_le_self hk0.le hA1).trans hkle)
    have h2 : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg :=
      calc Real.sqrt (p.gauge Cg) ≤
            Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hgauge1])
        _ = p.gauge Cg := Real.sqrt_sq (by linarith only [hgauge1])
    calc p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * U :=
          mul_le_mul_of_nonneg_left ((h1.trans h2).trans hgaugeU) hNpos.le
      _ = U * p.N := mul_comm _ _
  have hθp1 : p.thetaPark ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_le])
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hGT2 : GT ≤ 64 := by
    have := (hA t ht).2; rw [← hGT] at this; nlinarith only [this, hθp1, hθp0]
  have hνGT : B.nu κ p.N * GT ≤ U ^ 2 * p.N ^ 1 := by
    calc B.nu κ p.N * GT ≤ (U * p.N) * 64 := mul_le_mul hνU hGT2 hGT0 (mul_nonneg hU0 hNpos.le)
      _ ≤ (U * p.N) * U := mul_le_mul_of_nonneg_left hU16 (mul_nonneg hU0 hNpos.le)
      _ = U ^ 2 * p.N ^ 1 := by ring
  obtain ⟨hcc, hcc'⟩ := hc p hpβ hNc R K Nprev hH hA t ht
  rw [← hGT] at hcc hcc'
  set c : ℝ := corrCoeffN Pr p R Nprev t with hcdef
  set c' : ℝ := derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn t) t with hc'def
  have hNK' : p.N ^ (-(K' : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by simp)
  have hNK'0 : 0 ≤ p.N ^ (-(K' : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hcU : |c| ≤ U ^ 2 * p.N ^ 1 :=
    hcc.trans ((mul_le_of_le_one_right (mul_nonneg hnu hGT0) hNK').trans hνGT)
  clear_value GT
  have hsm := h0 p hpβ R K Nprev hH
  obtain ⟨hsupp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hγℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    ((hH.phase t ht).ℓ'_le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpieces : ∀ j, 1 ≤ j →
      (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)) ∧
      (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)) := fun j hj ↦
    ⟨corrector_residual_small_N_s_rd_1_aux_realTh R p.N _ t fun l q ↦ (hsm j hj t ht l q).1,
     corrector_residual_small_N_s_rd_1_aux_realOm R p.N _ t fun l q ↦ (hsm j hj t ht l q).2.1⟩
  have hpieces0 : ∀ j, ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
      Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t x = 0 ∧
      Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t x = 0 := by
    intro j x hx
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [piece, pieceFam, Layer.Pres2.realTh, Layer.Pres2.realOm,
          Layer.Pres2.zero, Analysis.Pres.zero]
    · have hz : ∀ (l : ℕ) (q : Fin 2), (piece Pr p R Nprev j).th.g l q t x = 0 ∧
          (piece Pr p R Nprev j).om.g l q t x = 0 := by
        intro l q
        obtain ⟨h1, h2, -, -⟩ := hsupp j hj l q
        exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx (hball (h1 h)),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hball (h2 h))⟩
      constructor
      · unfold Layer.Pres2.realTh
        exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [(hz l q).1, zero_mul]
      · unfold Layer.Pres2.realOm
        exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [(hz l q).2, zero_mul]
  have hγL : ContDiff ℝ ∞ (gamLayer Pr p R Nprev t) ∧
      HasCompactSupport (gamLayer Pr p R Nprev t) := by
    have hfun : gamLayer Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := by rfl
    rw [hfun]
    exact Layer.corrector_residual_small_sumreg_aux _ _ fun j _ ↦
        (hpieces (j + 1) (Nat.succ_pos j)).1
  have hΩL : ContDiff ℝ ∞ (omegaPiecesR Pr p R Nprev t) ∧
      HasCompactSupport (omegaPiecesR Pr p R Nprev t) := by
    have hfun : omegaPiecesR Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by rfl
    rw [hfun]
    exact Layer.corrector_residual_small_sumreg_aux _ _ fun j _ ↦
        (hpieces (j + 1) (Nat.succ_pos j)).2
  have hγL0 : ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), gamLayer Pr p R Nprev t x =
      0 := fun x hx ↦ by
    unfold gamLayer gamUpTo; exact Finset.sum_eq_zero fun j _ ↦ (hpieces0 (j + 1) x hx).1
  have hΩL0 : ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), omegaPiecesR Pr p R Nprev t x =
      0 := fun x hx ↦ by
    unfold omegaPiecesR omUpTo; exact Finset.sum_eq_zero fun j _ ↦ (hpieces0 (j + 1) x hx).2
  have htsupp_of_zero : ∀ (f : R2 → ℝ) (_ : ℝ),
      (∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), f x = 0) →
      tsupport f ⊆ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := fun f _ hf ↦
    closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx)
      (hf x fun h ↦ h' (Metric.ball_subset_closedBall h))) Metric.isClosed_closedBall
  have hγLsupp : tsupport (gamLayer Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    (htsupp_of_zero _ 0 hγL0).trans (Metric.closedBall_subset_closedBall hγℓ)
  have hΩLsupp : tsupport (omegaPiecesR Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    (htsupp_of_zero _ 0 hΩL0).trans (Metric.closedBall_subset_closedBall hγℓ)
  have hThc : HasCompactSupport (B.Th t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) _) (isClosed_tsupport _)
      (hGl.thSupp t ht)
  have hOmc : HasCompactSupport (B.Om t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) _) (isClosed_tsupport _)
      (hGl.omSupp t ht)
  have hHopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have hc : Continuous fun x : R2 ↦ x 1 := by fun_prop
    exact isOpen_lt continuous_const hc
  have hballH : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    simp only [Ring3D.halfPlane, mem_ofPred_eq]
    have := (abs_le.1 h1).1
    linarith
  set S : Set R2 := {x : R2 | g.r₀ / 4 < g.radN (B.xc t) x} ∩
      Ring3D.halfPlane (3 * g.r₀ / 4) with hSdef
  have hSopen : IsOpen S := by
    have hcS : Continuous fun x : R2 ↦ g.radN (B.xc t) x := by
      simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr]; fun_prop
    exact (isOpen_lt continuous_const hcS).inter hHopen
  have hxc1 : |(B.xc t) 1| ≤ g.R₀ / 2 := by
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have := PiLp.norm_apply_le (B.xc t) 1; rwa [Real.norm_eq_abs] at this
    exact h1.trans hxc
  have hradN : ∀ x : R2, g.radN (B.xc t) x = g.r₀ + (B.xc t) 1 + x 1 := fun x ↦ by
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; ring
  have hballS : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ S := by
    intro x hx
    refine ⟨?_, hballH hx⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    simp only [mem_ofPred_eq, hradN]
    have := (abs_le.1 hxc1).1; have := (abs_le.1 h1).1
    linarith
  have hSsub : S ⊆ halfPlaneN g (B.xc t) := fun x hx ↦ by
    have hx1 := hx.1
    simp only [mem_ofPred_eq] at hx1
    simp only [halfPlaneN, mem_ofPred_eq]; linarith
  have hThH : tsupport (B.Th t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := (hGl.thSupp t ht).trans hballH
  have hOmH : tsupport (B.Om t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := (hGl.omSupp t ht).trans hballH
  obtain ⟨hUs, hThs, hOms⟩ := corrector_residual_small_N_s_rd_1_aux_bg B hwf t ht hThH hOmH
  have hSH : S ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := Set.inter_subset_right
  have hχS : tsupport χ₀ ⊆ S :=
    hχsupp.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hballS)
  set xc : R2 := B.xc t with hxcdef
  have hχadm := corrector_residual_small_N_s_rd_1_aux_shift_adm g hxc hχs (ρ := g.R₀ / 2)
      (Rb := 3 * g.R₀) hχsupp (by linarith) hRb
  set V : R2 → R2 := corrVelR Kop B χ₀ t with hVdef
  have hVeq : V = velFormRing Kop xc χ₀ := rfl
  have hχcn0 : Analysis.cnorm m χ₀ ≤ ENNReal.ofReal cχ0 := by
    rw [hcχ0, Analysis.cn, ENNReal.ofReal_toReal hχfin0]
  have hχcn1 : Analysis.cnorm (m + 1) χ₀ ≤ ENNReal.ofReal cχ1 := by
    rw [hcχ1, Analysis.cn, ENNReal.ofReal_toReal hχfin1]
  have hVsm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ V x i) (halfPlaneN g xc) := fun i ↦
    hVeq ▸ corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc hχadm.2 i
  have hVpt : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ halfPlaneN g xc,
      |iteratedPartialDeriv v (fun x ↦ V x i) x| ≤ CK * cχ0 := fun i ↦
    Evolution.abs_iterPartial_le_of_cnormOn (mul_nonneg hCK0 hcχ00)
          (hVeq ▸ corrector_residual_small_N_s_rd_1_aux_Kbound g Kop hCK xc hχadm.1 hχcn0 i)
  have hAV : (CK : ℝ) * cχ0 ≤ U ^ 2 := by
    calc (CK : ℝ) * cχ0 ≤ U * U := mul_le_mul hCKU hcχ0U hcχ00 hU0
      _ = U ^ 2 := by ring
  set F : R2 → ℝ := fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y
  have hFs : ContDiff ℝ ∞ F := hThs.add hγL.1
  have hFc : HasCompactSupport F := hThc.add hγL.2
  have hFfin : Analysis.cnorm (m + 1) F ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hFs.of_le (by exact_mod_cast le_top)) hFc).ne
  have hmle : m + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm]; omega
  have hmle' : m ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm]; omega
  have hNnat : ∀ k : ℕ, p.N ^ ((k : ℕ) : ℝ) = p.N ^ k := fun k ↦ Real.rpow_natCast _ _
  have hmaxmul : ∀ C s Nk : ℝ, 0 ≤ s → 0 ≤ Nk → |C| ≤ |Cθ| + |Cω0| + |Cω1| →
      max (C * Real.log p.N ^ C * s * Nk) 0 ≤ U * U * s * Nk := by
    intro C s Nk hs hNk hC
    have h1 := hCLU C hC
    refine max_le ?_ (mul_nonneg (mul_nonneg (mul_nonneg hU0 hU0) hs) hNk)
    have : C * Real.log p.N ^ C ≤ U * U := (le_max_left _ _).trans h1
    calc C * Real.log p.N ^ C * s * Nk = (C * Real.log p.N ^ C) * (s * Nk) := by ring
      _ ≤ (U * U) * (s * Nk) := mul_le_mul_of_nonneg_right this (mul_nonneg hs hNk)
      _ = U * U * s * Nk := by ring
  have hThG : Analysis.cnorm (m + 1) (B.Th t) ≤ ENNReal.ofReal (K.P ^ (m + 1 + 1)) := by
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hThH]
    exact hGl.thGlobal t ht (m + 1) hmle
  obtain ⟨hThfin, hThb⟩ := Layer.corrector_residual_small_cnmax_aux hThG
  obtain ⟨hθfin, hθb⟩ := Layer.corrector_residual_small_cnmax_aux
      (hCθ p hpβ hNθ R K Nprev hH hA t ht)
  have hFb : Analysis.cn (m + 1) F ≤ U ^ 3 * p.N ^ (m + 1) := by
    have h1 := Analysis.cn_add_le (hThs.of_le (by exact_mod_cast le_top))
        (hγL.1.of_le (by exact_mod_cast le_top)) hThfin hθfin
    have hA' : Analysis.cn (m + 1) (B.Th t) ≤ U ^ 2 * p.N ^ (m + 1) := by
      refine hThb.trans ?_
      rw [max_eq_left (pow_nonneg hP0 _)]
      refine (hPpow (m + 1 + 1) (by omega)).trans ?_
      calc U = U ^ 1 * p.N ^ 0 := by ring
        _ ≤ U ^ 2 * p.N ^ (m + 1) :=
          mul_le_mul (hUmono 1 2 (by norm_num)) (hNmono 0 _ (by omega)) (hNp 0) (hUp 2)
    have hB' : Analysis.cn (m + 1) (gamLayer Pr p R Nprev t) ≤ U ^ 2 * p.N ^ (m + 1) := by
      refine hθb.trans ((hmaxmul Cθ p.thetaPark _ hθp0 (Real.rpow_nonneg hNpos.le _)
          (by linarith only [abs_nonneg Cω0, abs_nonneg Cω1])).trans ?_)
      rw [hNnat]
      calc U * U * p.thetaPark * p.N ^ (m + 1) ≤ U * U * 1 * p.N ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθp1 (mul_nonneg hU0 hU0)) (hNp _)
        _ = U ^ 2 * p.N ^ (m + 1) := by ring
    exact h1.trans (Layer.corrector_residual_small_Uadd_aux hU2 hN1 hA' hB')
  have hFsupp : tsupport F ⊆ S := by
    refine (tsupport_add _ _).trans (union_subset ?_ ?_)
    · exact (hGl.thSupp t ht).trans hballS
    · exact hγLsupp.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hballS)
  have hpdF : ∀ i : Fin 2, Analysis.cnorm m (pd i F) ≤
      ENNReal.ofReal (Analysis.cn (m + 1) F) := fun i ↦
    (Layer.corrector_residual_small_pd_aux hFfin i).1
  have hadvV : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ V x i * pd i F x) ∧
      Analysis.cnorm m (fun x ↦ V x i * pd i F x) ≤
        ENNReal.ofReal (2 ^ m * (CK * cχ0) * Analysis.cn (m + 1) F) := by
    intro i
    have hpds : ContDiff ℝ ∞ (pd i F) := contDiff_top_partialDeriv (i := i) hFs
    have hpdsupp : tsupport (pd i F) ⊆ S := (PDE.tsupport_partialDeriv_subset i).trans hFsupp
    obtain ⟨h1, -, h3⟩ := ReducedSystem.steer_timeRows_s_rd_1_aux_Lcnorm_mul hSopen
        ((hVsm i).mono hSsub) hpds
        hpdsupp (mul_nonneg hCK0 hcχ00)
      (Analysis.cn_nonneg _ _) (fun v hv x hx ↦ hVpt i v hv x (hSsub hx)) (hpdF i)
    exact ⟨h1, h3⟩
  have hadvfin : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ V x i * pd i F x) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hadvV i).2
  have hadvcn : ∀ i : Fin 2, Analysis.cn m (fun x ↦ V x i * pd i F x) ≤ U ^ 6 * p.N ^ (m + 1) := by
    intro i
    have h1 := (Analysis.cnorm_le_ofReal_iff (hadvfin i)
      (mul_nonneg (mul_nonneg h2m0 (mul_nonneg hCK0 hcχ00)) (Analysis.cn_nonneg _ _))).1 (hadvV i).2
    refine h1.trans ?_
    calc 2 ^ m * (CK * cχ0) * Analysis.cn (m + 1) F ≤ U * U ^ 2 * (U ^ 3 * p.N ^ (m + 1)) :=
          mul_le_mul (mul_le_mul h2mU hAV (mul_nonneg hCK0 hcχ00) hU0) hFb (Analysis.cn_nonneg _ _)
            (mul_nonneg hU0 (hUp 2))
      _ = U ^ 6 * p.N ^ (m + 1) := by ring
  have hΓcn : Analysis.cn m (advect V F) ≤ U ^ 7 * p.N ^ (m + 1) := by
    have hfun : advect V F = fun x ↦
        (fun y ↦ V y 0 * pd 0 F y) x + (fun y ↦ V y 1 * pd 1 F y) x := by
      rfl
    rw [hfun]
    have h1 := Analysis.cn_add_le ((hadvV 0).1.of_le (by exact_mod_cast le_top))
        ((hadvV 1).1.of_le (by exact_mod_cast le_top))
      (hadvfin 0) (hadvfin 1)
    exact h1.trans (Layer.corrector_residual_small_Uadd_aux hU2 hN1 (hadvcn 0) (hadvcn 1))
  have hΓfin : Analysis.cnorm m (advect V F) ≠ ⊤ := by
    have hfun : advect V F = fun x ↦
        (fun y ↦ V y 0 * pd 0 F y) x + (fun y ↦ V y 1 * pd 1 F y) x := by
      rfl
    rw [hfun]
    have hc0 : ContDiff ℝ m (fun y ↦ V y 0 * pd 0 F y) :=
      (hadvV 0).1.of_le (by exact_mod_cast le_top)
    have hc1 : ContDiff ℝ m (fun y ↦ V y 1 * pd 1 F y) :=
      (hadvV 1).1.of_le (by exact_mod_cast le_top)
    have h := Analysis.cnorm_finset_sum_le m (fun k ↦
        if k = 0 then fun y ↦ V y 0 * pd 0 F y else fun y ↦ V y 1 * pd 1 F y) 2
      (by intro k _; by_cases hk0 : k = 0 <;> simp [hk0, hc0, hc1])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    simp only [show (1 : ℕ) = 0 ↔ False from by decide, ite_true, ite_false] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hadvfin 0, hadvfin 1⟩) h
  have hθres : Analysis.cnorm p.m0 (corrResGam Kop Pr p R Nprev χ₀ t) ≤
      ENNReal.ofReal (|c| * (U ^ 7 * p.N ^ (m + 1))) := by
    have hfun : corrResGam Kop Pr p R Nprev χ₀ t = fun x ↦ c * advect V F x := by rfl
    rw [hm, hfun]
    refine (Layer.corrector_residual_small_cmul_aux hΓfin c).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hΓcn (abs_nonneg _)
  have hωfun : omegaLayerR Pr p R Nprev χ₀ t = fun y ↦
      omegaPiecesR Pr p R Nprev t y + c * χ₀ y := by
    rfl
  have hωs : ContDiff ℝ ∞ (omegaLayerR Pr p R Nprev χ₀ t) := by
    rw [hωfun]; exact hΩL.1.add (contDiff_const.mul hχs)
  have hωsupp : tsupport (omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    rw [hωfun]
    exact (tsupport_add _ _).trans (union_subset hΩLsupp ((tsupport_mul_subset_right).trans hχsupp))
  obtain ⟨hωfin0, hωb0⟩ :=
    Layer.corrector_residual_small_cnmax_aux (hCω0 p hpβ hNω R K Nprev hH hA t ht)
  obtain ⟨hωfin1, hωb1⟩ :=
    Layer.corrector_residual_small_cnmax_aux (hCω1 p hpβ hNω R K Nprev hH hA t ht)
  rw [mul_assoc (Cω0 * Real.log p.N ^ Cω0) (B.nu κ p.N) p.thetaPark] at hωb0
  rw [mul_assoc (Cω1 * Real.log p.N ^ Cω1) (B.nu κ p.N) p.thetaPark] at hωb1
  have hωL0 : Analysis.cn m (omegaLayerR Pr p R Nprev χ₀ t) ≤ U ^ 3 * p.N ^ (m + 1) := by
    refine hωb0.trans ((hmaxmul Cω0 (B.nu κ p.N * p.thetaPark) _ (mul_nonneg hnu hθp0)
        (Real.rpow_nonneg hNpos.le _)
      (by linarith only [abs_nonneg Cθ, abs_nonneg Cω1])).trans ?_)
    rw [hNnat]
    calc U * U * (B.nu κ p.N * p.thetaPark) * p.N ^ m ≤ U * U * (U * p.N * 1) * p.N ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hνU hθp1 hθp0 (mul_nonneg hU0 hNpos.le)) (mul_nonneg hU0 hU0)) (hNp _)
      _ = U ^ 3 * p.N ^ (m + 1) := by ring
  have hωL1 : Analysis.cn (m + 1) (omegaLayerR Pr p R Nprev χ₀ t) ≤ U ^ 3 * p.N ^ (m + 2) := by
    refine hωb1.trans ((hmaxmul Cω1 (B.nu κ p.N * p.thetaPark) _ (mul_nonneg hnu hθp0)
        (Real.rpow_nonneg hNpos.le _)
      (by linarith only [abs_nonneg Cθ, abs_nonneg Cω0])).trans ?_)
    rw [hNnat]
    calc U * U * (B.nu κ p.N * p.thetaPark) * p.N ^ (m + 1) ≤
          U * U * (U * p.N * 1) * p.N ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hνU hθp1 hθp0 (mul_nonneg hU0 hNpos.le)) (mul_nonneg hU0 hU0)) (hNp _)
      _ = U ^ 3 * p.N ^ (m + 2) := by ring
  set OP : R2 → ℝ := fun y ↦ B.Om t y + omegaPiecesR Pr p R Nprev t y with hOPdef
  have hOPs : ContDiff ℝ ∞ OP := hOms.add hΩL.1
  have hOPc : HasCompactSupport OP := hOmc.add hΩL.2
  have hOPfin : Analysis.cnorm (m + 1) OP ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hOPs.of_le (by exact_mod_cast le_top)) hOPc).ne
  have hOmG : Analysis.cnorm (m + 1) (B.Om t) ≤ ENNReal.ofReal (K.P ^ (m + 1 + 1)) := by
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hOmH]
    exact hGl.omGlobal t ht (m + 1) hmle
  obtain ⟨hOmfin, hOmb⟩ := Layer.corrector_residual_small_cnmax_aux hOmG
  have hΩpfun : omegaPiecesR Pr p R Nprev t = fun y ↦
      omegaLayerR Pr p R Nprev χ₀ t y + (-c) * χ₀ y := by
    cas
  have hΩfin : Analysis.cnorm (m + 1) (omegaPiecesR Pr p R Nprev t) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hΩL.1.of_le (by exact_mod_cast le_top)) hΩL.2).ne
  have hΩb : Analysis.cn (m + 1) (omegaPiecesR Pr p R Nprev t) ≤ U ^ 4 * p.N ^ (m + 2) := by
    rw [hΩpfun]
    have hcχfin : Analysis.cnorm (m + 1) (fun y ↦ (-c) * χ₀ y) ≠ ⊤ := by
      have := Layer.corrector_residual_small_cmul_aux hχfin1 (-c)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
    have h1 := Analysis.cn_add_le (hωs.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul hχs).of_le (by exact_mod_cast le_top)) hωfin1 hcχfin
    have h2 : Analysis.cn (m + 1) (fun y ↦ (-c) * χ₀ y) ≤ U ^ 3 * p.N ^ (m + 2) := by
      rw [Analysis.cn_smul, abs_neg, ← hcχ1]
      have h3 : cχ1 ≤ U ^ 1 * p.N ^ 0 := by simpa using hcχ1U
      have := Layer.corrector_residual_small_Umul_aux (abs_nonneg _) hcχ10 hcU h3
      exact Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) this
    exact h1.trans (Layer.corrector_residual_small_Uadd_aux hU2 hN1 hωL1 h2)
  have hOPb : Analysis.cn (m + 1) OP ≤ U ^ 5 * p.N ^ (m + 2) := by
    have h1 := Analysis.cn_add_le (hOms.of_le (by exact_mod_cast le_top))
        (hΩL.1.of_le (by exact_mod_cast le_top)) hOmfin hΩfin
    have hA' : Analysis.cn (m + 1) (B.Om t) ≤ U ^ 4 * p.N ^ (m + 2) := by
      refine hOmb.trans ?_
      rw [max_eq_left (pow_nonneg hP0 _)]
      refine (hPpow (m + 1 + 1) (by omega)).trans ?_
      calc U = U ^ 1 * p.N ^ 0 := by ring
        _ ≤ U ^ 4 * p.N ^ (m + 2) :=
          mul_le_mul (hUmono 1 4 (by norm_num)) (hNmono 0 _ (by omega)) (hNp 0) (hUp 4)
    exact h1.trans (Layer.corrector_residual_small_Uadd_aux hU2 hN1 hA' hΩb)
  have hOPcn : Analysis.cnorm (m + 1) OP ≤ ENNReal.ofReal (U ^ 5 * p.N ^ (m + 2)) :=
    (Analysis.cnorm_le_ofReal_iff hOPfin (hUN 5 (m + 2))).2 hOPb
  have hOPsupp : tsupport OP ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    (tsupport_add _ _).trans (union_subset (hGl.omSupp t ht)
      (hΩLsupp.trans (Metric.closedBall_subset_closedBall (by linarith))))
  have hOPS : tsupport OP ⊆ S := hOPsupp.trans hballS
  have hωadm := corrector_residual_small_N_s_rd_1_aux_shift_adm g hxc hωs (ρ := g.R₀ / 2)
      (Rb := 3 * g.R₀) hωsupp (by linarith) hRb
  have hωcn0 : Analysis.cnorm m (omegaLayerR Pr p R Nprev χ₀ t) ≤
      ENNReal.ofReal (U ^ 3 * p.N ^ (m + 1)) :=
    (Analysis.cnorm_le_ofReal_iff hωfin0 (hUN 3 (m + 1))).2 hωL0
  set W : R2 → R2 := fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y with hWdef
  have hvLeq : vLayer Kop Pr p R Nprev χ₀ t =
      velFormRing Kop xc (omegaLayerR Pr p R Nprev χ₀ t) := rfl
  have hvLsm : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ vLayer Kop Pr p R Nprev χ₀ t x i) (halfPlaneN g xc) := fun i ↦
    hvLeq ▸ corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc hωadm.2 i
  have hvLpt : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ halfPlaneN g xc,
      |iteratedPartialDeriv v (fun x ↦ vLayer Kop Pr p R Nprev χ₀ t x i) x| ≤
          CK * (U ^ 3 * p.N ^ (m + 1)) := fun i ↦
    Evolution.abs_iterPartial_le_of_cnormOn (mul_nonneg hCK0 (hUN 3 (m + 1)))
          (hvLeq ▸ corrector_residual_small_N_s_rd_1_aux_Kbound g Kop hCK xc hωadm.1 hωcn0 i)
  have hUis : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ B.U t x i)
      (Ring3D.halfPlane (3 * g.r₀ / 4)) := fun i ↦
    (contDiffOn_euclidean.1 hUs) i
  have hWsm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ W x i) S := by
    intro i
    have hfun : (fun x ↦ W x i) = fun x ↦ B.U t x i + vLayer Kop Pr p R Nprev χ₀ t x i := by rfl
    rw [hfun]; exact ((hUis i).mono hSH).add ((hvLsm i).mono hSsub)
  have hWpt : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ S,
      |iteratedPartialDeriv v (fun x ↦ W x i) x| ≤ U ^ 5 * p.N ^ (m + 1) := by
    intro i v hv x hx
    have hUb := hGl.uGlobal t ht i m hmle'
    have hfun : (fun x ↦ W x i) = fun x ↦
        (fun y ↦ B.U t y i) x + (fun y ↦ vLayer Kop Pr p R Nprev χ₀ t y i) x := by
      rfl
    rw [hfun, corrector_residual_small_N_s_rd_1_aux_iter_add hSopen ((hUis i).mono hSH)
        ((hvLsm i).mono hSsub) v x hx]
    have h1 : |iteratedPartialDeriv v (fun y ↦ B.U t y i) x| ≤ U :=
      (Evolution.abs_iterPartial_le_of_cnormOn (pow_nonneg hP0 _) hUb v hv x hx.2).trans
        (hPpow (m + 1) (by omega))
    have h2 := hvLpt i v hv x (hSsub hx)
    calc |iteratedPartialDeriv v (fun y ↦ B.U t y i) x + iteratedPartialDeriv v (fun y ↦
          vLayer Kop Pr p R Nprev χ₀ t y i) x|
        ≤ U + CK * (U ^ 3 * p.N ^ (m + 1)) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ U ^ 4 * p.N ^ (m + 1) + U ^ 4 * p.N ^ (m + 1) := by
          refine add_le_add ?_ ?_
          · calc U = U ^ 1 * p.N ^ 0 := by ring
              _ ≤ U ^ 4 * p.N ^ (m + 1) :=
                mul_le_mul (hUmono 1 4 (by norm_num)) (hNmono 0 _ (by omega)) (hNp 0) (hUp 4)
          · calc (CK : ℝ) * (U ^ 3 * p.N ^ (m + 1)) ≤
                  U * (U ^ 3 * p.N ^ (m + 1)) := mul_le_mul_of_nonneg_right hCKU (hUN 3 _)
              _ = U ^ 4 * p.N ^ (m + 1) := by ring
      _ ≤ U ^ 5 * p.N ^ (m + 1) :=
          Layer.corrector_residual_small_Uadd_aux hU2 hN1
            (le_refl (U ^ 4 * p.N ^ (m + 1))) (le_refl _)
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = g.r₀ + xc 1 := ⟨_, rfl⟩
  obtain ⟨rinv, hrinvdef⟩ : ∃ rinv : R2 → ℝ, rinv = fun x ↦ (g.radN xc x)⁻¹ := ⟨_, rfl⟩
  have hrfun : rinv = fun x ↦ (a0 + x 1)⁻¹ ^ (0 + 1) := by
    funext x; rw [hrinvdef, ha0]; simp only [zero_add, pow_one, hradN x]
  have hSa : S ⊆ {x : R2 | 0 < a0 + x 1} := fun x hx ↦ by
    have hx1 : g.r₀ / 4 < g.radN xc x := hx.1
    rw [hradN] at hx1; simp only [mem_ofPred_eq]; linarith
  have hrs : ContDiffOn ℝ ∞ rinv S := by
    rw [hrfun]; exact (ReducedSystem.steer_timeRows_s_rd_1_aux_Lqpow_smooth a0 0).mono hSa
  have hrb : ∀ w : List (Fin 2), w.length ≤ m → ∀ x ∈ S, |iteratedPartialDeriv w rinv x| ≤ Wc := by
    intro w hw x hx
    obtain ⟨cw, hcw, hcwx⟩ := corrector_residual_small_N_s_rd_1_aux_qiter a0 w
    have hpos : 0 < a0 + x 1 := hSa hx
    have hx4 : g.r₀ / 4 < a0 + x 1 := by
      have hx1 : g.r₀ / 4 < g.radN xc x := hx.1
      rw [hradN] at hx1; linarith
    rw [hrfun, hcwx x hpos, abs_mul]
    have hinv : (a0 + x 1)⁻¹ ≤ 4 / g.r₀ := by
      rw [inv_le_comm₀ hpos (by positivity)]
      rw [inv_div]; linarith
    have hinv0 : 0 ≤ (a0 + x 1)⁻¹ := inv_nonneg.2 hpos.le
    have hq : |(a0 + x 1)⁻¹ ^ (w.length + 1)| ≤ (4 / g.r₀ + 1) ^ (m + 1) := by
      rw [abs_of_nonneg (pow_nonneg hinv0 _)]
      calc (a0 + x 1)⁻¹ ^ (w.length + 1) ≤ (4 / g.r₀ + 1) ^ (w.length + 1) :=
            pow_le_pow_left₀ hinv0 (by linarith) _
        _ ≤ (4 / g.r₀ + 1) ^ (m + 1) := by
            apply pow_le_pow_right₀
            · have : 0 ≤ 4 / g.r₀ := by positivity
              linarith
            · exact Nat.succ_le_succ hw
    have hfac : |cw| ≤ (m.factorial : ℝ) := hcw.trans (by exact_mod_cast Nat.factorial_le hw)
    rw [hWc]
    exact mul_le_mul hfac hq (abs_nonneg _) (by positivity)
  obtain ⟨nv, hnvdef⟩ : ∃ nv : ℝ, nv = (nodeVel B.xc t) 1 := ⟨_, rfl⟩
  have hnv : |nv| ≤ U ^ 3 := by
    have hrc : g.rc B.xc t = a0 := by simp only [RingGeom.rc, RingGeom.rad, Ring3D.rr, ha0, hxcdef]
    have ha0pos : 0 < a0 := by have := (abs_le.1 hxc1).1; rw [ha0]; linarith
    have ha0le : a0 ≤ 2 * g.r₀ := by have := (abs_le.1 hxc1).2; rw [ha0]; linarith
    have hmu := hH.mu_gauge t ht
    have hmu' : B.mu t = nv / a0 := by
      rw [hnvdef, ← hrc]; rfl
    rw [hmu'] at hmu
    have h1 : |nv| ≤ p.gauge Cg * a0 := by
      rw [abs_div, abs_of_pos ha0pos, div_le_iff₀ ha0pos] at hmu; exact hmu
    calc |nv| ≤ p.gauge Cg * a0 := h1
      _ ≤ U * (2 * U) := mul_le_mul hgaugeU (ha0le.trans (by linarith)) ha0pos.le hU0
      _ = 2 * U ^ 2 := by ring
      _ ≤ U * U ^ 2 := mul_le_mul_of_nonneg_right hU2 (by positivity)
      _ = U ^ 3 := by ring
  have hχcnB : Analysis.cnorm (m + 1) χ₀ ≤ ENNReal.ofReal cχ1 := hχcn1
  obtain ⟨hGs, hGc, hGsupp, hGcn⟩ :=
    corrector_residual_small_N_s_for_2_aux_Gbound hSopen m W V rinv χ₀ OP nv
    (U ^ 5 * p.N ^ (m + 1)) (CK * cχ0) Wc cχ1 (U ^ 5 * p.N ^ (m + 2))
    (hUN 5 _) (mul_nonneg hCK0 hcχ00) hWc0 hcχ10 (hUN 5 _)
    hWsm (fun i ↦ (hVsm i).mono hSsub) hWpt (fun i v hv x hx ↦ hVpt i v hv x (hSsub hx)) hrs hrb
    hχs hχc hχS hχcnB hOPs hOPc hOPS hOPcn
  set G : R2 → ℝ := fun x ↦ advect W χ₀ x + advect V OP x - ((W x) 1 + nv) * rinv x * χ₀ x -
      (V x) 1 * rinv x * OP x with hGdef
  set BG : ℝ := 8 * 4 ^ m * (U ^ 5 * p.N ^ (m + 1) + |nv| + CK * cχ0 + 1) * (Wc + 1) *
      (cχ1 + U ^ 5 * p.N ^ (m + 2)) with hBG
  have hBG0 : 0 ≤ BG := by rw [hBG]; have := abs_nonneg nv; positivity
  have hBGU : BG ≤ U ^ 20 * p.N ^ (2 * m + 3) := by
    have e1 : (8 : ℝ) * 4 ^ m ≤ U ^ 5 := by
      have : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
      rw [this]
      have h8 : (8 : ℝ) ≤ U ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hU2 3
        norm_num at this; exact this
      calc (8 : ℝ) * (2 ^ m * 2 ^ m) ≤ U ^ 3 * (U * U) :=
            mul_le_mul h8 (mul_le_mul h2mU h2mU h2m0 hU0) (by positivity) (hUp 3)
        _ = U ^ 5 := by ring
    have e2 : U ^ 5 * p.N ^ (m + 1) + |nv| + CK * cχ0 + 1 ≤ U ^ 7 * p.N ^ (m + 1) := by
      have a1 : |nv| ≤ U ^ 5 * p.N ^ (m + 1) :=
        Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega)
        (show |nv| ≤ U ^ 3 * p.N ^ 0 by simpa using hnv)
      have a2 : (CK : ℝ) * cχ0 ≤ U ^ 5 * p.N ^ (m + 1) :=
        Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega)
        (show (CK : ℝ) * cχ0 ≤ U ^ 2 * p.N ^ 0 by simpa using hAV)
      have a3 : (1 : ℝ) ≤ U ^ 5 * p.N ^ (m + 1) :=
        Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega)
        (show (1 : ℝ) ≤ U ^ 0 * p.N ^ 0 by simp)
      have : U ^ 5 * p.N ^ (m + 1) + |nv| + CK * cχ0 + 1 ≤ 4 * (U ^ 5 * p.N ^ (m + 1)) := by
        linarith
      refine this.trans ?_
      have h4 : (4 : ℝ) ≤ U ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hU2 2
        norm_num at this; exact this
      calc 4 * (U ^ 5 * p.N ^ (m + 1)) ≤ U ^ 2 * (U ^ 5 * p.N ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right h4 (hUN 5 _)
        _ = U ^ 7 * p.N ^ (m + 1) := by ring
    have e3 : Wc + 1 ≤ U ^ 2 := by
      calc Wc + 1 ≤ U + U := add_le_add hWcU hU1
        _ = 2 * U := by ring
        _ ≤ U * U := mul_le_mul_of_nonneg_right hU2 hU0
        _ = U ^ 2 := by ring
    have e4 : cχ1 + U ^ 5 * p.N ^ (m + 2) ≤ U ^ 6 * p.N ^ (m + 2) := by
      have a1 : cχ1 ≤ U ^ 5 * p.N ^ (m + 2) :=
        Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega)
        (show cχ1 ≤ U ^ 1 * p.N ^ 0 by simpa using hcχ1U)
      exact Layer.corrector_residual_small_Uadd_aux hU2 hN1 a1 le_rfl
    have e12 := Layer.corrector_residual_small_Umul_aux (by positivity)
        (by have := abs_nonneg nv; positivity)
      (show (8 : ℝ) * 4 ^ m ≤ U ^ 5 * p.N ^ 0 by simpa using e1) e2
    have e123 := Layer.corrector_residual_small_Umul_aux (by have := abs_nonneg nv; positivity)
        (by positivity) e12
      (show Wc + 1 ≤ U ^ 2 * p.N ^ 0 by simpa using e3)
    have e1234 := Layer.corrector_residual_small_Umul_aux (by have := abs_nonneg nv; positivity)
        (by positivity) e123 e4
    rw [hBG]
    refine e1234.trans (le_of_eq ?_)
    ring_nf
  have hGcn' : Analysis.cnorm m G ≤ ENNReal.ofReal BG := hGcn
  have hGsuppR : tsupport G ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    hGsupp.trans (union_subset
      (hχsupp.trans (Metric.closedBall_subset_closedBall (by linarith))) hOPsupp)
  have hGadm := corrector_residual_small_N_s_rd_1_aux_shift_adm g hxc hGs (ρ := 2 * g.R₀)
      (Rb := 3 * g.R₀) hGsuppR (by linarith) hRb
  have hχd : Differentiable ℝ χ₀ := hχs.differentiable (by simp)
  have hident : corrResOm Kop Pr p R Nprev χ₀ t = fun x ↦ c' * χ₀ x + c * G x := by
    funext x
    have hadv : advect W (fun y ↦ c * χ₀ y) x = c * advect W χ₀ x := by
      unfold advect pd
      rw [fderiv_const_mul (hχd x) c]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hOPx : B.Om t x + omegaPiecesR Pr p R Nprev t x = OP x := rfl
    have hWx : B.U t x + vLayer Kop Pr p R Nprev χ₀ t x = W x := rfl
    simp only [corrResOm, stretchFrame, hGdef, ← hcdef, ← hc'def, ← hWdef, ← hVdef,
        ← hOPdef, ← hxcdef, ← hnvdef]
    rw [hadv, hOPx, hWx]
    simp only [hrinvdef, div_eq_mul_inv]
    ring
  have hvel : velFormRing Kop xc (corrResOm Kop Pr p R Nprev χ₀ t) = fun x ↦
      c' • V x + c • velFormRing Kop xc G x := by
    rw [hident]
    exact corrector_residual_small_N_s_rd_1_aux_Klin hK xc hχadm.2 hGadm.2 c' c
  have hKGsm : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ velFormRing Kop xc G x i) (halfPlaneN g xc) := fun i ↦
    corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc hGadm.2 i
  have hKGpt : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ m → ∀ x ∈ halfPlaneN g xc,
      |iteratedPartialDeriv v (fun x ↦ velFormRing Kop xc G x i) x| ≤ CK * BG := fun i ↦
    Evolution.abs_iterPartial_le_of_cnormOn (mul_nonneg hCK0 hBG0)
          (corrector_residual_small_N_s_rd_1_aux_Kbound g Kop hCK xc hGadm.1 hGcn' i)
  have hωres : velCnormRing g (B.xc t) p.m0
      (velFormRing Kop (B.xc t) (corrResOm Kop Pr p R Nprev χ₀ t)) ≤
      ENNReal.ofReal (|c'| * (CK * cχ0) + |c| * (CK * BG)) := by
    rw [hm, ← hxcdef, hvel]
    exact corrector_residual_small_N_s_rd_1_aux_velCnorm_lin g xc m V (velFormRing Kop xc G) c' c
        (CK * cχ0) (CK * BG)
      (fun i ↦ ⟨hVsm i, hVpt i⟩) (fun i ↦ ⟨hKGsm i, hKGpt i⟩)
  have hcb : |c| ≤ U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) :=
    hcc.trans (mul_le_mul_of_nonneg_right hνGT hNK'0)
  have hc'b : |c'| ≤ U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) :=
    hcc'.trans (mul_le_mul_of_nonneg_right hνGT hNK'0)
  have hT1 : U ^ 7 * p.N ^ (m + 1) ≤ U ^ 22 * p.N ^ (2 * m + 3) :=
    Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) le_rfl
  have hT2 : (CK : ℝ) * cχ0 ≤ U ^ 22 * p.N ^ (2 * m + 3) :=
    Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) (show (CK : ℝ) * cχ0 ≤
      U ^ 2 * p.N ^ 0 by simpa using hAV)
  have hT3 : (CK : ℝ) * BG ≤ U ^ 22 * p.N ^ (2 * m + 3) := by
    have := Layer.corrector_residual_small_Umul_aux hCK0 hBG0 (show (CK : ℝ) ≤
        U ^ 1 * p.N ^ 0 by simpa using hCKU) hBGU
    exact Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) this
  have hin : U ^ 7 * p.N ^ (m + 1) + (CK * cχ0 + CK * BG) ≤ U ^ 24 * p.N ^ (2 * m + 3) := by
    have a := Layer.corrector_residual_small_Uadd_aux hU2 hN1 hT2 hT3
    have b := Layer.corrector_residual_small_Uadd_aux hU2 hN1
        (Layer.corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) le_rfl hT1) a
    simpa using b
  have hS : |c| * (U ^ 7 * p.N ^ (m + 1)) + (|c'| * (CK * cχ0) + |c| * (CK * BG)) ≤
      p.N ^ (-(Kexp : ℝ)) := by
    set X : ℝ := U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) with hX
    have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (hUN 2 1) hNK'0
    have h1 : |c| * (U ^ 7 * p.N ^ (m + 1)) + (|c'| * (CK * cχ0) + |c| * (CK * BG))
        ≤ X * (U ^ 7 * p.N ^ (m + 1)) + (X * (CK * cχ0) + X * (CK * BG)) :=
      add_le_add (mul_le_mul_of_nonneg_right hcb (hUN 7 _))
        (add_le_add (mul_le_mul_of_nonneg_right hc'b (mul_nonneg hCK0 hcχ00))
          (mul_le_mul_of_nonneg_right hcb (mul_nonneg hCK0 hBG0)))
    have h2 : X * (U ^ 7 * p.N ^ (m + 1)) + (X * (CK * cχ0) + X * (CK * BG))
        = X * (U ^ 7 * p.N ^ (m + 1) + (CK * cχ0 + CK * BG)) := by ring
    have h3 : X * (U ^ 7 * p.N ^ (m + 1) + (CK * cχ0 + CK * BG)) ≤
        X * (U ^ 24 * p.N ^ (2 * m + 3)) :=
      mul_le_mul_of_nonneg_left hin hX0
    have h4 : X * (U ^ 24 * p.N ^ (2 * m + 3)) ≤ p.N ^ (-(Kexp : ℝ)) := by
      have e1 : X * (U ^ 24 * p.N ^ (2 * m + 3)) =
          U ^ 26 * (p.N ^ (2 * m + 4) * p.N ^ (-(K' : ℝ))) := by
        ring
      have hU26 : U ^ 26 ≤ p.N ^ 5 := (pow_le_pow_right₀ hU1 (by norm_num)).trans hU40
      have e2 : p.N ^ 5 * (p.N ^ (2 * m + 4) * p.N ^ (-(K' : ℝ))) = p.N ^ (-(Kexp : ℝ) - 11) := by
        rw [← mul_assoc, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hNpos]
        congr 1
        rw [hK']; push_cast; ring
      have e3 : p.N ^ (-(Kexp : ℝ) - 11) ≤ p.N ^ (-(Kexp : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      rw [e1]
      exact (mul_le_mul_of_nonneg_right hU26 (mul_nonneg (hNp _) hNK'0)).trans (e2 ▸ e3)
    linarith [h1, h2.le, h3, h4]
  calc Analysis.cnorm p.m0 (corrResGam Kop Pr p R Nprev χ₀ t) +
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (corrResOm Kop Pr p R Nprev χ₀ t))
      ≤ ENNReal.ofReal (|c| * (U ^ 7 * p.N ^ (m + 1))) +
        ENNReal.ofReal (|c'| * (CK * cχ0) + |c| * (CK * BG)) :=
        add_le_add hθres hωres
    _ = ENNReal.ofReal (|c| * (U ^ 7 * p.N ^ (m + 1)) + (|c'| * (CK * cχ0) + |c| * (CK * BG))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hUN 7 _))
          (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hCK0 hcχ00))
            (mul_nonneg (abs_nonneg _) (mul_nonneg hCK0 hBG0)))]
    _ ≤ ENNReal.ofReal (p.N ^ (-(Kexp : ℝ))) := ENNReal.ofReal_le_ofReal hS

/-- The swirl envelope of the first piece: a single mode `(1, 0)` equal to minus the ramp times
`θ_seed f(ℓ⁻¹ backLabel) growth`. -/
private theorem prop49_iv_grad_ring_s_asm_4_aux_mainCoef (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).th.g 1 0 t x =
        -(ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).th.g l q t x = 0) := by
  obtain ⟨h1, -, h3⟩ := base_ring_auxCoef Pr p R Nprev t x
  exact ⟨h1, fun l q hne ↦ (h3 l q hne).1⟩

/-- Partial derivative at the node of one mode `G sin(Φ)`:
`∂_i G(0) sin ϑ_q + G(0) cos ϑ_q N l ξ_N,i`. -/
theorem pd_mul_sin_phase_zero_ring (R : NodeRecipeKin κ M B) (N t : ℝ) (hX0 : R.X t 0 = 0)
    (l : ℕ) (q : Fin 2) {G : R2 → ℝ} (hG : DifferentiableAt ℝ G 0) (i : Fin 2) :
    pd i (fun y ↦ G y * Real.sin (Layer.Pres2.phase R.X N l q t y)) 0 =
      pd i G 0 * Real.sin (Analysis.slotPhase q) +
        G 0 * (Real.cos (Analysis.slotPhase q) * (N * l * R.xiN t i)) := by
  have hXd : DifferentiableAt ℝ (R.X t) 0 :=
    (src_rows_smooth_ring_aux_X R t).differentiable (by simp) 0
  have hxi : fderiv ℝ (R.X t) 0 (e i) = R.xiN t i := by
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases i
    · exact h.1
    · exact h.2
  have hph : HasFDerivAt (fun y ↦ Real.sin (Layer.Pres2.phase R.X N l q t y))
      (Real.cos (Layer.Pres2.phase R.X N l q t 0) • ((N * l) • fderiv ℝ (R.X t) 0)) 0 :=
    ((hXd.hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
  have hprod := hG.hasFDerivAt.fun_mul hph
  unfold pd
  rw [hprod.fderiv]
  simp only [Layer.Pres2.phase, hX0, mul_zero, zero_add, add_apply,
    smul_apply, smul_eq_mul, hxi]
  ring

/-- The realized swirl of the first piece is differentiable and its gradient at the node is `-Θ ξ`.
-/
theorem siteGrad_main_piece_ring (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev t : ℝ) (hX0 : R.X t 0 = 0) :
    Differentiable ℝ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t) ∧
    Layer.siteGrad (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t) =
      -(R.Theta (ramp Pr B Nprev) p.thetaSeed t) • R.xi p.N t := by
  have hL : (piece Pr p R Nprev 1).th.L = 1 := by rfl
  obtain ⟨G, hGdef⟩ : ∃ G : R2 → ℝ, G = fun y ↦
    -(ramp Pr B Nprev t * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y) * R.growth t)) :=
      ⟨_, rfl⟩
  have hg10 : (piece Pr p R Nprev 1).th.g 1 0 t = G :=
    funext fun y ↦ by
      rw [hGdef]; exact (prop49_iv_grad_ring_s_asm_4_aux_mainCoef Pr p R Nprev t y).1
  have hgz : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).th.g l q t = fun _ ↦ 0 :=
    fun l q h ↦ funext fun y ↦ (prop49_iv_grad_ring_s_asm_4_aux_mainCoef Pr p R Nprev t y).2 l q h
  have hreal : Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t =
      fun y ↦ G y * Real.sin (Layer.Pres2.phase R.X p.N 1 0 t y) := by
    funext y
    unfold Layer.Pres2.realTh
    rw [hL]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    rw [hgz 0 0 (by decide), hgz 0 1 (by decide), hgz 1 1 (by decide), hg10]
    simp
  have hf : Differentiable ℝ Pr.f := Pr.hf.smooth.smooth.differentiable (by simp)
  have hlin : Differentiable ℝ (fun y : R2 ↦ p.ell⁻¹ • R.backLabel t B.tIn y) := fun y ↦
    ((R.Phi B.tIn t).hasFDerivAt.const_smul p.ell⁻¹).differentiableAt
  have hGd : Differentiable ℝ G := by
    rw [hGdef]
    exact ((((hf.comp hlin).const_mul p.thetaSeed).mul_const (R.growth t)).const_mul
        (ramp Pr B Nprev t)).neg
  have hG0 : G 0 = -(ramp Pr B Nprev t * p.thetaSeed * R.growth t) := by
    have h0 : R.backLabel t B.tIn 0 = 0 := map_zero _
    rw [hGdef]
    simp only [h0, smul_zero, Pr.hf.eq_one 0 (by simp)]
    ring
  have hXd : Differentiable ℝ (R.X t) := (src_rows_smooth_ring_aux_X R t).differentiable (by simp)
  have hsd : Differentiable ℝ (fun y ↦ Real.sin (Layer.Pres2.phase R.X p.N 1 0 t y)) := by
    unfold Layer.Pres2.phase
    exact (((hXd.const_mul _).add_const _)).sin
  refine ⟨by rw [hreal]; exact hGd.mul hsd, ?_⟩
  rw [hreal]
  have hpd : ∀ i : Fin 2, pd i (fun y ↦ G y * Real.sin (Layer.Pres2.phase R.X p.N 1 0 t y)) 0 =
      G 0 * (p.N * R.xiN t i) := by
    intro i
    rw [pd_mul_sin_phase_zero_ring R p.N t hX0 1 0 (hGd 0) i]
    simp [Analysis.slotPhase]
  unfold Layer.siteGrad
  rw [hpd 0, hpd 1, hG0]
  ext j
  fin_cases j <;> simp [NodeRecipeKin.Theta, NodeRecipeKin.xi, e]

end EulerBlowup.Ring.Layer
