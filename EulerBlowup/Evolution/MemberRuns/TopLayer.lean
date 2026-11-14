/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.SiteIntegrals
import BoussinesqBlowup.Evolution.MemberRuns.SolvesStage
import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Evolution.MemberRuns.TopLayer.FlatPieces

/-!
# The flat top layer and joined windows

At its insertion time the top layer of the tower field vanishes to every order
(`top_layer_flat_ring`): along admissible paths its contribution `topVec` is at most `C (t - t₀)^N`
for every `N`. The field of the lower layers depends only on their own data (`G_lower_congr_free`),
stated with the agreement `LowerEq` on the lower rows and the merge `lowerMerge`, so two window
runs join into one (`window_join_flat`). The vanishing presentations and the flatness of the pieces
of the top layer are in `EulerBlowup.Evolution.MemberRuns.TopLayer.FlatPieces`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- A corrector bump is bounded. -/
private theorem top_layer_flat_ring_s_lit3_1_aux_chi {g : RingGeom} {χ : R2 → ℝ}
    (hχ : Layer.IsCorrectorBumpN g χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |χ x| ≤ K := by
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨K, hK⟩ := (hχ.smooth.continuous.norm).bddAbove_range_of_hasCompactSupport hc.norm
  refine ⟨max K 0, le_max_right _ _, fun x ↦ ?_⟩
  have h' : ‖χ x‖ ≤ K := hK ⟨x, rfl⟩
  rw [Real.norm_eq_abs] at h'
  exact h'.trans (le_max_left _ _)

/-- The corrected layer vorticity is `O((t - tIn)^N)` uniformly in `x`, for every `N`. -/
private theorem top_layer_flat_ring_s_lit3_1_aux_omFlat (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) (κc Nprev T R γ c r₀ : ℝ)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ t ∈ Icc B.tIn τ, ∀ x : R2,
        |Raw.omLayer Pr p χ₀ B κc D Nprev t x| ≤ C * (t - B.tIn) ^ N := by
  obtain ⟨C0, hC0, hS⟩ := top_layer_flat_ring_s_pot_6_aux_layerR_flat g Pr p κc Nprev T R γ c r₀ 0 N
  obtain ⟨K, hK, hχK⟩ := top_layer_flat_ring_s_lit3_1_aux_chi hχ
  set V : ℝ := (MeasureTheory.volume (Metric.closedBall (0 : R2) (γ * p.ell))).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C0 + V * C0 * K, add_nonneg hC0 (mul_nonneg (mul_nonneg hV0 hC0) hK), ?_⟩
  intro B D τ hT h t ht x
  obtain ⟨-, _, hsup⟩ := reg_layerR_pkg h Nprev
  have hpow : 0 ≤ C0 * (t - B.tIn) ^ N := mul_nonneg hC0 (pow_nonneg (by linarith [ht.1]) _)
  have hpt : ∀ y, |Raw.omPieces Pr p B κc D Nprev t y| ≤ C0 * (t - B.tIn) ^ N := fun y ↦
    Evolution.reg_corrCoeff_aux3 hpow (hS B D τ hT h t ht).2 y
  have hc : |Raw.corrCoeff Pr p B κc D Nprev t| ≤ V * (C0 * (t - B.tIn) ^ N) := by
    change |-(∫ y, Raw.omPieces Pr p B κc D Nprev t y)| ≤ _
    rw [abs_neg]
    exact Evolution.abs_integral_le_of_support _ _ _
        (Evolution.reg_corrCoeff_aux1 (hsup t ht).2) hpt
  change |Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x| ≤ _
  calc |Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x|
      ≤ |Raw.omPieces Pr p B κc D Nprev t x| + |Raw.corrCoeff Pr p B κc D Nprev t| * |χ₀ x| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    _ ≤ C0 * (t - B.tIn) ^ N + V * (C0 * (t - B.tIn) ^ N) * K :=
        add_le_add (hpt x) (mul_le_mul hc (hχK x) (abs_nonneg _) (mul_nonneg hV0 hpow))
    _ = (C0 + V * C0 * K) * (t - B.tIn) ^ N := by ring

/-- A state with only the centre and base phase rows `τ` and `a`, `|a| ≤ |τ|`, has norm at most
`|τ|`. -/
private theorem top_layer_flat_ring_s_lit3_1_aux_topNorm {g : RingGeom} (F : Frame g)
    (a : ℝ) (τ : R2)
    (ha : |a| ≤ ‖τ‖) :
    ‖(((0 : ℝ), (0 : ℝ), a, τ, (0 : Fin (F.k + 2) → R2),
      fun i : Fin (F.k + 1) ↦ ((0 : Analysis.Poly (F.P (i.val + 1)).M),
        (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2))) : E F)‖ ≤ ‖τ‖ := by
  have hz : (fun i : Fin (F.k + 1) ↦
      ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2))) = 0 := by
    rfl
  rw [hz]
  simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff]
  refine ⟨norm_nonneg _, norm_nonneg _, ha, le_rfl, norm_nonneg _, norm_nonneg _⟩

/-- The top layer is flat at its insertion time: along admissible paths its contribution `topVec` to
the tower field is at most `C (t - t₀)^N`, for every `N`. -/
theorem top_layer_flat_ring {g : RingGeom} {κc : ℝ} {Pr : Profiles} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (cw : ℕ → ℝ → ℝ)
    (hcw : CentreWeightOK cw) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ T' : ℝ) (h Y : ℝ → E F) (υh υ : ℝ → ℝ), t₀ = F.tIn (F.k + 1) →
    0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Y → ContinuousOn υ (Icc 0 T') →
      (∀ s ∈ Icc 0 t₀, υ s = υh s) →
      (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', ‖topVec F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) cw Y υ t‖ ≤
        C * (t - t₀) ^ N := by
  intro N
  have hk : F.k < F.k + 1 := Nat.lt_succ_self _
  set ik : Fin (F.k + 1) := ⟨F.k, hk⟩
  obtain ⟨Rb, _, hreg⟩ := tower_layers_reg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) hK T R γ c r₀ hF Mυ
  obtain ⟨CK, hCK0, hKop⟩ := cnorm_Kop_le Kop hK 0
  obtain ⟨Cω, hCω0, hω⟩ := top_layer_flat_ring_s_lit3_1_aux_omFlat g Pr (F.P (ik.val + 1)) κc
      (F.Nof F.k) T Rb (γL F r₀ ik ^ 2) c
    (r₀ ik) χ₀ hχ N
  refine ⟨2 * CK * Cω, by positivity, ?_⟩
  intro t₀ T' h Y υh υ ht₀ h0 hT' hT hh hhR hH hY hυ hυh hυM t ht
  have hR : RegDataR Pr (F.P (ik.val + 1)) κc
      (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (ik.val + 1)) (kinOf F Y ik) T' Rb
      (γL F r₀ ik ^ 2) c (r₀ ik) :=
    (hreg t₀ T' h Y υh υ h0 hT' hT hh hhR hH hY hυ hυh hυM).1 ik
  set B := bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (ik.val + 1)
  set D := kinOf F Y ik
  have hBt : B.tIn = t₀ := by rw [ht₀]; rfl
  have ht' : t ∈ Icc B.tIn T' := by rw [hBt]; exact ht
  set om : R2 → ℝ := Raw.omLayer Pr (F.P (ik.val + 1)) χ₀ B κc D (F.Nof F.k) t
  have hωb : ∀ x, |om x| ≤ Cω * (t - t₀) ^ N := by grind
  have hb0 : 0 ≤ Cω * (t - t₀) ^ N := mul_nonneg hCω0 (pow_nonneg (by linarith [ht.1]) _)
  have hxnB : B.xc t = nodeN F Y (F.k + 1) t := rfl
  have hxnOK : g.NodeOK (nodeN F Y (F.k + 1) t) := by rw [← hxnB]; exact hR.node_ok t ht'
  have hxsOK : g.NodeOK (xcOf F Y t) := (hY.mem t ht).2.2.2.1
  have hxsH : (xcOf F Y t) ∈ g.halfPlane := by
    change -g.r₀ < (xcOf F Y t) 1
    have h1 : |(xcOf F Y t) 1| ≤ ‖(xcOf F Y t)‖ := by
      have := PiLp.norm_apply_le (xcOf F Y t) 1
      simpa [Real.norm_eq_abs] using this
    have h2 : ‖(xcOf F Y t)‖ ≤ g.R₀ / 2 := hxsOK
    have := neg_abs_le ((xcOf F Y t) 1)
    linarith [g.R₀_le, g.r₀_pos]
  set f : R2 → ℝ := fun y ↦ om (y - (nodeN F Y (F.k + 1) t))
  obtain ⟨Cr, Lcr, -, -, hL1, -⟩ :=
    reg_omLayerR g Pr (F.P (ik.val + 1)) κc (F.Nof F.k) T Rb (γL F r₀ ik ^ 2) c (r₀ ik) 0 χ₀ hχ
  obtain ⟨hfam, hsuppAll⟩ := hL1 B D T' (by rw [hBt]; linarith) hR
  have hωs : ContDiff ℝ ∞ om := contDiffOn_univ.1 (hfam.smooth t ht')
  have hfs : ContDiff ℝ ∞ f := hωs.comp (contDiff_id.sub contDiff_const)
  have hγℓ : γL F r₀ ik ^ 2 * (F.P (ik.val + 1)).ell ≤ g.R₀ :=
    (le_of_lt hR.planar.radii).trans hR.r₀_le
  have hsuppω : tsupport om ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    refine (hsuppAll t ht').1.trans (union_subset ?_ ?_)
    · exact Metric.closedBall_subset_closedBall hγℓ
    · exact Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])
  have hsuppf : tsupport f ⊆ Metric.closedBall (nodeN F Y (F.k + 1) t) g.R₀ ∩
      {x | g.r₀ / 2 ≤ g.rad x} := by
    have hzero : ∀ y, y ∉ Metric.closedBall (nodeN F Y (F.k + 1) t) g.R₀ → f y = 0 := by
      intro y hy
      change om (y - (nodeN F Y (F.k + 1) t)) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have := hsuppω hmem
      rw [Metric.mem_closedBall, dist_zero_right] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact hy this
    have hsub1 : tsupport f ⊆ Metric.closedBall (nodeN F Y (F.k + 1) t) g.R₀ :=
      closure_minimal (fun y hy ↦ by
        by_contra hy'
        exact hy (hzero y hy')) Metric.isClosed_closedBall
    refine fun y hy ↦ ⟨hsub1 hy, ?_⟩
    obtain ⟨hdisc, -⟩ := cnorm_Kop_le_aux_disc g (nodeN F Y (F.k + 1) t) hxnOK
    have h3 := hdisc (hsub1 hy)
    rw [Metric.mem_closedBall, dist_zero_right] at h3
    change g.r₀ / 2 ≤ g.rad y
    have h1 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1
      simpa [Real.norm_eq_abs] using this
    have := neg_abs_le (y 1)
    unfold RingGeom.rad Ring3D.rr
    linarith [g.R₀_le, g.r₀_pos]
  have hcn : Analysis.cnorm 0 f ≤ ENNReal.ofReal (Cω * (t - t₀) ^ N) := by
    rw [← Analysis.cnormOn_univ]
    refine Analysis.cnormOn_le_of_forall fun w hw y _ ↦ ?_
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    rw [hw0]
    exact hωb (y - (nodeN F Y (F.k + 1) t))
  have hKb : ∀ i : Fin 2, |Kop f (xcOf F Y t) i| ≤ CK * (Cω * (t - t₀) ^ N) := by
    intro i
    have h1 := hKop (nodeN F Y (F.k + 1) t) hxnOK f _ hb0 hfs hsuppf hcn i
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [] (by simp) (xcOf F Y t) hxsH
  have hv : (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (F.k + 1)).v t
      ((xcOf F Y t) - (nodeN F Y (F.k + 1) t)) = Kop f (xcOf F Y t) := by
    have e1 : (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (F.k + 1)).v t
        ((xcOf F Y t) - (nodeN F Y (F.k + 1) t)) =
        KN Kop (nodeN F Y (F.k + 1) t) om ((xcOf F Y t) - (nodeN F Y (F.k + 1) t)) := by
      unfold fieldOf layerLF
      rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_left (by simp)]
      rfl
    rw [e1]
    change Kop (fun y ↦ om (y - (nodeN F Y (F.k + 1) t))) ((nodeN F Y (F.k + 1) t) +
        ((xcOf F Y t) - (nodeN F Y (F.k + 1) t))) = Kop f (xcOf F Y t)
    rw [add_sub_cancel]
  have hτ : ‖Kop f (xcOf F Y t)‖ ≤ 2 * CK * Cω * (t - t₀) ^ N := by
    have hn : ‖Kop f (xcOf F Y t)‖ ≤ |Kop f (xcOf F Y t) 0| + |Kop f (xcOf F Y t) 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg (Kop f (xcOf F Y t) 0), abs_nonneg (Kop f (xcOf F Y t) 1),
          sq_abs (Kop f (xcOf F Y t) 0), sq_abs (Kop f (xcOf F Y t) 1)]
    calc ‖Kop f (xcOf F Y t)‖ ≤ |Kop f (xcOf F Y t) 0| + |Kop f (xcOf F Y t) 1| := hn
      _ ≤ CK * (Cω * (t - t₀) ^ N) + CK * (Cω * (t - t₀) ^ N) := add_le_add (hKb 0) (hKb 1)
      _ = 2 * CK * Cω * (t - t₀) ^ N := by ring
  have hinner : ∀ v : R2, |inner ℝ (frameE2 (ψOf F Y t)) v| ≤ ‖v‖ := fun v ↦ by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul]
  have hcw1 : ‖cw (F.k + 1) t • Kop f (xcOf F Y t)‖ ≤ 2 * CK * Cω * (t - t₀) ^ N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcw.mem _ _).1]
    calc cw (F.k + 1) t * ‖Kop f (xcOf F Y t)‖ ≤ 1 * ‖Kop f (xcOf F Y t)‖ :=
          mul_le_mul_of_nonneg_right (hcw.mem _ _).2 (norm_nonneg _)
      _ ≤ 2 * CK * Cω * (t - t₀) ^ N := by rw [one_mul]; exact hτ
  change ‖(((0 : ℝ), (0 : ℝ), inner ℝ (frameE2 (ψOf F Y t))
      (cw (F.k + 1) t • (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (F.k + 1)).v t
        (xcOf F Y t - nodeN F Y (F.k + 1) t)),
      cw (F.k + 1) t • (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Y υ (F.k + 1)).v t
        (xcOf F Y t - nodeN F Y (F.k + 1) t),
      (0 : Fin (F.k + 2) → R2),
      fun i : Fin (F.k + 1) ↦ ((0 : Analysis.Poly (F.P (i.val + 1)).M),
        (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2))) : E F)‖ ≤ _
  rw [hv]
  exact (top_layer_flat_ring_s_lit3_1_aux_topNorm F _
      (cw (F.k + 1) t • Kop f (xcOf F Y t)) (hinner _)).trans hcw1

section Join
variable {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc)

/-- Two states agree on the rows of the lower layers: ψ, base data, centre, the first `k + 1` nodes
and the data of the first `k` layers. -/
@[expose] def LowerEq (z w : E F) : Prop :=
  z.1 = w.1 ∧ z.2.1 = w.2.1 ∧ z.2.2.1 = w.2.2.1 ∧ z.2.2.2.1 = w.2.2.2.1 ∧
    (∀ j : Fin (F.k + 2), j.val ≤ F.k → z.2.2.2.2.1 j = w.2.2.2.2.1 j) ∧
    ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → z.2.2.2.2.2 i = w.2.2.2.2.2 i

/-- The state with the lower rows of `w` and the top rows of `z`. -/
@[expose] def lowerMerge (w z : E F) : E F :=
  (w.1, w.2.1, w.2.2.1, w.2.2.2.1, fun j ↦ if j.val ≤ F.k then w.2.2.2.2.1 j else z.2.2.2.2.1 j,
    fun i ↦ if i.val + 1 ≤ F.k then w.2.2.2.2.2 i else z.2.2.2.2.2 i)

/-- Paths that agree on the lower rows have the same lower nodes. -/
private theorem G_lower_congr_aux_node (t : ℝ) (Z W : ℝ → E F)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s))
    (j : ℕ) (hj : j ≤ F.k) (s : ℝ) (hs : s ∈ Icc 0 t) : nodeN F Z j s = nodeN F W j s := by
  unfold nodeN nodeOf
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  exact (hZW s hs).2.2.2.2.1 ⟨j, by omega⟩ (by simpa using hj)

/-- Paths that agree on the lower rows have the same flow of the lower layers. -/
private theorem G_lower_congr_aux_Ult (t : ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) (m : ℕ) (hm : m ≤ F.k + 1)
    (ih : ∀ i, i < m → ∀ s ∈ Icc (F.tIn i) t,
      (fieldOf F Kop Pr κc ops Z υ i).v s = (fieldOf F Kop Pr κc ops W υ i).v s)
    (s : ℝ) (hs : s ∈ Icc (F.tIn m) t) (y : R2) :
    UltAt F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m) s y =
      UltAt F W υ m (fieldsUpTo F Kop Pr κc ops W υ m) s y := by
  have hs0 : s ∈ Icc 0 t := ⟨(htIn0 m hm).trans hs.1, hs.2⟩
  have hxc : xcOf F Z s = xcOf F W s := (hZW s hs0).2.2.2.1
  unfold UltAt vStAt
  rw [hxc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < m := i.isLt
  rw [fieldsUpTo_apply, fieldsUpTo_apply,
    ih i.val hi s ⟨(hmono i.val m hi.le).trans hs.1, hs.2⟩,
    G_lower_congr_aux_node F t Z W hZW i.val (by omega) s hs0]

/-- Paths that agree on the lower rows give the lower layers the same backgrounds and data. -/
private theorem G_lower_congr_aux_data (t : ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) (n : ℕ) (hn : n + 1 ≤ F.k)
    (ih : ∀ i, i ≤ n → ∀ s ∈ Icc (F.tIn i) t,
      (fieldOf F Kop Pr κc ops Z υ i).Gam s = (fieldOf F Kop Pr κc ops W υ i).Gam s ∧
      (fieldOf F Kop Pr κc ops Z υ i).om s = (fieldOf F Kop Pr κc ops W υ i).om s ∧
      (fieldOf F Kop Pr κc ops Z υ i).v s = (fieldOf F Kop Pr κc ops W υ i).v s)
    (s : ℝ) (hs : s ∈ Icc (F.tIn (n + 1)) t) :
    DataAgreeR (bg F Kop Pr κc ops Z υ (n + 1)) (bg F Kop Pr κc ops W υ (n + 1))
      (kinOf F Z ⟨n, by omega⟩) (kinOf F W ⟨n, by omega⟩) s := by
  have h0 : ∀ s' ∈ Icc (F.tIn (n + 1)) s, s' ∈ Icc 0 t := fun s' hs' ↦
    ⟨(htIn0 (n + 1) (by omega)).trans hs'.1, hs'.2.trans hs.2⟩
  have ht : ∀ s' ∈ Icc (F.tIn (n + 1)) s, s' ∈ Icc (F.tIn (n + 1)) t := fun s' hs' ↦
    ⟨hs'.1, hs'.2.trans hs.2⟩
  have hnd : ∀ s' ∈ Icc (F.tIn (n + 1)) s, nodeN F Z (n + 1) s' = nodeN F W (n + 1) s' :=
    fun s' hs' ↦
    G_lower_congr_aux_node F t Z W hZW (n + 1) hn s' (h0 s' hs')
  have hndi : ∀ i : Fin (n + 1), ∀ s' ∈ Icc (F.tIn (n + 1)) s, nodeN F Z i.val s' =
      nodeN F W i.val s' :=
    fun i s' hs' ↦ G_lower_congr_aux_node F t Z W hZW i.val (by omega) s' (h0 s' hs')
  have hU : ∀ s' ∈ Icc (F.tIn (n + 1)) s, ∀ y,
      UltAt F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s' y =
        UltAt F W υ (n + 1) (fieldsUpTo F Kop Pr κc ops W υ (n + 1)) s' y := fun s' hs' y ↦
    G_lower_congr_aux_Ult F Kop Pr κc ops t Z W υ htIn0 hmono hZW (n + 1) (by omega)
      (fun i hi s'' hs'' ↦ (ih i (by omega) s'' hs'').2.2) s' (ht s' hs') y
  have hvel : ∀ s' ∈ Icc (F.tIn (n + 1)) s,
      nodeVelOf F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s' =
        nodeVelOf F W υ (n + 1) (fieldsUpTo F Kop Pr κc ops W υ (n + 1)) s' := fun s' hs' ↦ by
    unfold nodeVelOf; rw [hnd s' hs', hU s' hs']
  have hfi : ∀ i : Fin (n + 1), ∀ s' ∈ Icc (F.tIn (n + 1)) s,
      (fieldOf F Kop Pr κc ops Z υ i.val).Gam s' = (fieldOf F Kop Pr κc ops W υ i.val).Gam s' ∧
      (fieldOf F Kop Pr κc ops Z υ i.val).om s' = (fieldOf F Kop Pr κc ops W υ i.val).om s' :=
        fun i s' hs' ↦ by
    have := ih i.val (by omega) s' ⟨(hmono i.val (n + 1) (by omega)).trans hs'.1, hs'.2.trans hs.2⟩
    exact ⟨this.1, this.2.1⟩
  have hcomp : ∀ s' ∈ Icc (F.tIn (n + 1)) s, (Z s').2.2.2.2.2 ⟨n, by omega⟩ =
      (W s').2.2.2.2.2 ⟨n, by omega⟩ :=
    fun s' hs' ↦ (hZW s' (h0 s' hs')).2.2.2.2.2 ⟨n, by omega⟩ (by simpa using hn)
  refine ⟨⟨rfl, rfl, rfl, fun s' hs' ↦ ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩⟩,
    ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ⟨?_, ?_⟩⟩, fun s' hs' ↦ ⟨hnd s' hs', hvel s' hs'⟩⟩
  · change F.rbase.GamBar (nodeN F Z (n + 1) s' + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).Gam s'
          (nodeN F Z (n + 1) s' + x - nodeN F Z i.val s') =
      F.rbase.GamBar (nodeN F W (n + 1) s' + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops W υ (n + 1) i).Gam s'
          (nodeN F W (n + 1) s' + x - nodeN F W i.val s')
    rw [hnd s' hs']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, fieldsUpTo_apply, (hfi i s' hs').1, hndi i s' hs']
  · change UltAt F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s'
        (nodeN F Z (n + 1) s' + x) -
        nodeVelOf F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s' =
      UltAt F W υ (n + 1) (fieldsUpTo F Kop Pr κc ops W υ (n + 1)) s' (nodeN F W (n + 1) s' + x) -
        nodeVelOf F W υ (n + 1) (fieldsUpTo F Kop Pr κc ops W υ (n + 1)) s'
    rw [hnd s' hs', hU s' hs', hvel s' hs']
  · change omStAt F Z υ s' (nodeN F Z (n + 1) s' + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).om s'
          (nodeN F Z (n + 1) s' + x - nodeN F Z i.val s') =
      omStAt F W υ s' (nodeN F W (n + 1) s' + x) +
        ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops W υ (n + 1) i).om s'
          (nodeN F W (n + 1) s' + x - nodeN F W i.val s')
    have hxc : xcOf F Z s' = xcOf F W s' := (hZW s' (h0 s' hs')).2.2.2.1
    unfold omStAt
    rw [hnd s' hs', hxc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, fieldsUpTo_apply, (hfi i s' hs').2, hndi i s' hs']
  · change XtOf F Z ⟨n, _⟩ s' = XtOf F W ⟨n, _⟩ s'
    simp only [XtOf, hcomp s' hs']
  · simp only [kinOf, YOf, hcomp s' hs', hcomp s'' hs'']
  · have hcf : ∀ u ∈ Icc (F.tIn (n + 1)) s, conjFactor F Z (n + 1) u =
        conjFactor F W (n + 1) u := fun u hu ↦ by
      unfold conjFactor
      rw [hnd u hu, hnd (F.tIn (n + 1)) ⟨le_rfl, hs.1⟩]
    simp only [kinOf, YROf, conjDiag, conjDiagInv, hcomp s' hs', hcomp s'' hs'',
        hcf s' hs', hcf s'' hs'']

/-- Paths that agree on the lower rows have the same lower layer fields. -/
private theorem G_lower_congr_aux_fields (t : ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    ∀ n, n ≤ F.k → ∀ s ∈ Icc (F.tIn n) t,
      (fieldOf F Kop Pr κc ops Z υ n).Gam s = (fieldOf F Kop Pr κc ops W υ n).Gam s ∧
      (fieldOf F Kop Pr κc ops Z υ n).om s = (fieldOf F Kop Pr κc ops W υ n).om s ∧
      (fieldOf F Kop Pr κc ops Z υ n).v s = (fieldOf F Kop Pr κc ops W υ n).v s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn s hs
  have hs0 : s ∈ Icc 0 t := ⟨(htIn0 n (by omega)).trans hs.1, hs.2⟩
  rcases n with _ | n
  · obtain ⟨h1, h2, hc, hx, h4, -⟩ := hZW s hs0
    have h3 : (Z s).2.2.2.2.1 ⟨0, by omega⟩ = (W s).2.2.2.2.1 ⟨0, by omega⟩ :=
      h4 ⟨0, by omega⟩ (Nat.zero_le _)
    rw [tower_layers_reg_aux_fieldOf_zero, tower_layers_reg_aux_fieldOf_zero]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [baseLF, ψOf, Om0Of, cOf, xcOf, nodeOf, h1, h2, hc, hx, h3]
  · have hn' : n < F.k + 1 := by omega
    have hdata := G_lower_congr_aux_data F Kop Pr κc ops t Z W υ htIn0 hmono hZW n hn
      (fun i hi s' hs' ↦ ih i (by omega) (by omega) s' hs') s hs
    have hcaus := ops.causal (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1))
        (bg F Kop Pr κc ops W υ (n + 1))
      (kinOf F Z ⟨n, hn'⟩) (kinOf F W ⟨n, hn'⟩) (F.Nof n) s rfl hs.1 hdata
    obtain ⟨hG, hO, -, -⟩ := hcaus
    have hnd : nodeN F Z (n + 1) s = nodeN F W (n + 1) s :=
      G_lower_congr_aux_node F t Z W hZW (n + 1) hn s hs0
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ n hn',
        tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops W υ n hn']
    exact ⟨hG, hO, by simp only [hnd, hO]⟩

/-- Paths that agree on the lower rows give the same lower node gradients and site gradients. -/
theorem G_lower_congr_aux_lawArgs (t : ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    parentXi F (Z t) = parentXi F (W t) ∧ steerS0 F (Z t) = steerS0 F (W t) ∧
    (∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → nodeGrads F Kop Pr κc ops Z υ t i =
      nodeGrads F Kop Pr κc ops W υ t i) ∧
    Dhat0 F (nodeGrads F Kop Pr κc ops Z υ t) = Dhat0 F (nodeGrads F Kop Pr κc ops W υ t) ∧
    siteGrads F Kop Pr κc ops Z υ t = siteGrads F Kop Pr κc ops W υ t := by
  have ht0 : 0 ≤ t := (htIn0 0 (Nat.zero_le _)).trans (hle 0 (Nat.zero_le _))
  have hf := G_lower_congr_aux_fields F Kop Pr κc ops t Z W υ htIn0 hmono hZW
  obtain ⟨hψt, -, -, hxct, hnt, hlt⟩ := hZW t ⟨ht0, le_rfl⟩
  have htt : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
  have hJ : siteGrads F Kop Pr κc ops Z υ t = siteGrads F Kop Pr κc ops W υ t := by
    funext i
    have hi : i.val < F.k + 1 := i.isLt
    change fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t) =
      fderiv ℝ ((fieldOf F Kop Pr κc ops W υ i.val).v t) (xcOf F W t - nodeN F W i.val t)
    rw [(hf i.val (by omega) t ⟨hle i.val (by omega), le_rfl⟩).2.2,
      G_lower_congr_aux_node F t Z W hZW i.val (by omega) t htt, show xcOf F Z t =
        xcOf F W t from hxct]
  have hxi : parentXi F (Z t) = parentXi F (W t) := by
    unfold parentXi
    split_ifs with hk
    · rw [hψt]
    · rw [hlt ⟨F.k - 1, by omega⟩ (by simp; omega)]
  have hNG : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → nodeGrads F Kop Pr κc ops Z υ t i =
      nodeGrads F Kop Pr κc ops W υ t i := by
    intro i hi
    unfold nodeGrads
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.val < i.val + 1 := m.isLt
    rw [(hf m.val (by omega) t ⟨hle m.val (by omega), le_rfl⟩).2.2,
      G_lower_congr_aux_node F t Z W hZW (i.val + 1) (by omega) t htt,
        G_lower_congr_aux_node F t Z W hZW m.val (by omega) t htt]
  have hD0 : Dhat0 F (nodeGrads F Kop Pr κc ops Z υ t) =
      Dhat0 F (nodeGrads F Kop Pr κc ops W υ t) := by
    unfold Dhat0
    split_ifs with h0
    · rfl
    · exact hNG ⟨F.k - 1, by omega⟩ (by simp; omega)
  have hS0 : steerS0 F (Z t) = steerS0 F (W t) := by
    unfold steerS0
    split_ifs with h0
    · rfl
    · rw [show (Z t).2.2.2.1 = (W t).2.2.2.1 from hxct, hnt ⟨F.k, by omega⟩ (by simp)]
  exact ⟨hxi, hS0, hNG, hD0, hJ⟩

/-- Paths that agree on the lower rows give the same site gradients and window law rate. -/
theorem G_lower_congr_aux_rate (RJ t : ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    siteGrads F Kop Pr κc ops Z υ t = siteGrads F Kop Pr κc ops W υ t ∧
    rateMap F Kop Pr κc ops (lawW F RJ) Z υ t = rateMap F Kop Pr κc ops (lawW F RJ) W υ t := by
  obtain ⟨hxi, hS0, -, hD0, hJ⟩ :=
    G_lower_congr_aux_lawArgs F Kop Pr κc ops t Z W υ htIn0 hmono hle hZW
  refine ⟨hJ, ?_⟩
  change lawW F RJ t (Z t) (siteGrads F Kop Pr κc ops Z υ t) (nodeGrads F Kop Pr κc ops Z υ t) =
    lawW F RJ t (W t) (siteGrads F Kop Pr κc ops W υ t) (nodeGrads F Kop Pr κc ops W υ t)
  simp only [lawW, aW, sigW, hxi, hD0, hS0]

/-- Merging a state with itself gives it back. -/
theorem window_join_aux_self (z : E F) : lowerMerge F z z = z := by
  unfold lowerMerge
  simp only [ite_self]

/-- The merge agrees with `w` on the lower rows. -/
theorem window_join_aux_lower (w z : E F) : LowerEq F w (lowerMerge F w z) :=
  ⟨rfl, rfl, rfl, rfl, fun j hj ↦ by
    change w.2.2.2.2.1 j = if j.val ≤ F.k then w.2.2.2.2.1 j else z.2.2.2.2.1 j
    rw [ite_eq_left hj],
   fun i hi ↦ by
    change w.2.2.2.2.2 i = if i.val + 1 ≤ F.k then w.2.2.2.2.2 i else z.2.2.2.2.2 i
    rw [ite_eq_left hi]⟩

/-- The merge only depends on the lower rows of its first argument. -/
theorem window_join_aux_congr {a b : E F} (h : LowerEq F a b) (c : E F) :
    lowerMerge F a c = lowerMerge F b c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold lowerMerge
  rw [h1, h2, h3, h4]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
  · funext j
    change (if j.val ≤ F.k then a.2.2.2.2.1 j else c.2.2.2.2.1 j) = if j.val ≤
        F.k then b.2.2.2.2.1 j else c.2.2.2.2.1 j
    split_ifs with hj
    · rw [h5 j hj]
    · rfl
  · funext i
    change (if i.val + 1 ≤ F.k then a.2.2.2.2.2 i else c.2.2.2.2.2 i) =
      if i.val + 1 ≤ F.k then b.2.2.2.2.2 i else c.2.2.2.2.2 i
    split_ifs with hi
    · rw [h6 i hi]
    · rfl

/-- The merge is 1-Lipschitz in its first argument. -/
private theorem window_join_aux_norm (a b c : E F) :
    ‖lowerMerge F a c - lowerMerge F b c‖ ≤ ‖a - b‖ := by
  have h1 : ‖(lowerMerge F a c - lowerMerge F b c).1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.fst_sub]
    exact norm_fst_le (a - b)
  have h2 : ‖(lowerMerge F a c - lowerMerge F b c).2.1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.snd_sub, Prod.fst_sub]
    exact (norm_fst_le (a - b).2).trans (norm_snd_le (a - b))
  have h3 : ‖(lowerMerge F a c - lowerMerge F b c).2.2.1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.snd_sub, Prod.fst_sub]
    exact ((norm_fst_le (a - b).2.2).trans (norm_snd_le (a - b).2)).trans (norm_snd_le (a - b))
  have h4 : ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.snd_sub, Prod.fst_sub]
    exact (((norm_fst_le (a - b).2.2.2).trans (norm_snd_le (a - b).2.2)).trans
        (norm_snd_le (a - b).2)).trans
      (norm_snd_le (a - b))
  have h5 : ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.2.1‖ ≤ ‖a - b‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
    simp only [lowerMerge, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
    split_ifs with hj
    · calc ‖a.2.2.2.2.1 j - b.2.2.2.2.1 j‖ = ‖(a - b).2.2.2.2.1 j‖ := by simp
        _ ≤ ‖(a - b).2.2.2.2.1‖ := norm_le_pi_norm _ j
        _ ≤ ‖(a - b).2.2.2.2‖ := norm_fst_le _
        _ ≤ ‖(a - b).2.2.2‖ := norm_snd_le _
        _ ≤ ‖(a - b).2.2‖ := norm_snd_le _
        _ ≤ ‖(a - b).2‖ := norm_snd_le _
        _ ≤ ‖a - b‖ := norm_snd_le _
    · simp
  have h6 : ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.2.2‖ ≤ ‖a - b‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    simp only [lowerMerge, Prod.snd_sub, Pi.sub_apply]
    split_ifs with hi
    · calc ‖a.2.2.2.2.2 i - b.2.2.2.2.2 i‖ = ‖(a - b).2.2.2.2.2 i‖ := by simp
        _ ≤ ‖(a - b).2.2.2.2.2‖ := norm_le_pi_norm _ i
        _ ≤ ‖(a - b).2.2.2.2‖ := norm_snd_le _
        _ ≤ ‖(a - b).2.2.2‖ := norm_snd_le _
        _ ≤ ‖(a - b).2.2‖ := norm_snd_le _
        _ ≤ ‖(a - b).2‖ := norm_snd_le _
        _ ≤ ‖a - b‖ := norm_snd_le _
    · simp
  calc ‖lowerMerge F a c - lowerMerge F b c‖
      = max ‖(lowerMerge F a c - lowerMerge F b c).1‖
        (max ‖(lowerMerge F a c - lowerMerge F b c).2.1‖
          (max ‖(lowerMerge F a c - lowerMerge F b c).2.2.1‖
            (max ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.1‖
            (max ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.2.1‖
              ‖(lowerMerge F a c - lowerMerge F b c).2.2.2.2.2‖)))) := by
        rfl
    _ ≤ ‖a - b‖ := max_le h1 (max_le h2 (max_le h3 (max_le h4 (max_le h5 h6))))

/-- The tower field with the window law, minus the top layer contribution, agrees on the lower rows
for paths that agree on the lower rows. So the lower rows of the field only depend on the lower
data. -/
private theorem G_lower_congr_free (RJ t : ℝ) (cw : ℕ → ℝ → ℝ) (Z W : ℝ → E F) (υ : ℝ → ℝ)
    (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    LowerEq F (G0 F Kop Pr κc ops (lawW F RJ) cw t Z υ - topVec F Kop Pr κc ops cw Z υ t)
      (G0 F Kop Pr κc ops (lawW F RJ) cw t W υ - topVec F Kop Pr κc ops cw W υ t) := by
  have ht0 : 0 ≤ t := (htIn0 0 (Nat.zero_le _)).trans (hle 0 (Nat.zero_le _))
  have hf := G_lower_congr_aux_fields F Kop Pr κc ops t Z W υ htIn0 hmono hZW
  obtain ⟨hψt, _, _, hxct, _, hlt⟩ := hZW t ⟨ht0, le_rfl⟩
  have htm : ∀ m, m ≤ F.k + 1 → t ∈ Icc (F.tIn m) t := fun m hm ↦ ⟨hle m hm, le_rfl⟩
  have htt : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
  have hrate := (G_lower_congr_aux_rate F Kop Pr κc ops RJ t Z W υ htIn0 hmono hle hZW).2
  have hD : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k →
      DataAgreeR (bg F Kop Pr κc ops Z υ (i.val + 1)) (bg F Kop Pr κc ops W υ (i.val + 1))
        (kinOf F Z ⟨i.val, i.isLt⟩) (kinOf F W ⟨i.val, i.isLt⟩) t := fun i hi ↦
    G_lower_congr_aux_data F Kop Pr κc ops t Z W υ htIn0 hmono hZW i.val hi
      (fun j hj s' hs' ↦ hf j (by omega) s' hs') t (htm (i.val + 1) (by omega))
  have eZ : UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) -
      cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Z υ (F.k + 1)).v t
      (xcOf F Z t - nodeN F Z (F.k + 1) t) =
      ∑ i : Fin (F.k + 1), cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t
        (xcOf F Z t - nodeN F Z i.val t) := by
    unfold UltAtW
    rw [vStAt_centre, zero_add, Fin.sum_univ_castSucc]
    simp only [fieldsUpTo_apply, Fin.val_last, Fin.val_castSucc, add_sub_cancel_right]
  have eW : UltAtW F cw W υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ (F.k + 2)) t (xcOf F W t) -
      cw (F.k + 1) t • (fieldOf F Kop Pr κc ops W υ (F.k + 1)).v t
      (xcOf F W t - nodeN F W (F.k + 1) t) =
      ∑ i : Fin (F.k + 1), cw i.val t • (fieldOf F Kop Pr κc ops W υ i.val).v t
        (xcOf F W t - nodeN F W i.val t) := by
    unfold UltAtW
    rw [vStAt_centre, zero_add, Fin.sum_univ_castSucc]
    simp only [fieldsUpTo_apply, Fin.val_last, Fin.val_castSucc, add_sub_cancel_right]
  have hxrow : UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) -
      cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Z υ (F.k + 1)).v t
      (xcOf F Z t - nodeN F Z (F.k + 1) t) =
      UltAtW F cw W υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ (F.k + 2)) t (xcOf F W t) -
      cw (F.k + 1) t • (fieldOf F Kop Pr κc ops W υ (F.k + 1)).v t
      (xcOf F W t - nodeN F W (F.k + 1) t) := by
    rw [eZ, eW]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < F.k + 1 := i.isLt
    rw [(hf i.val (by omega) t (htm i.val (by omega))).2.2,
      G_lower_congr_aux_node F t Z W hZW i.val (by omega) t htt, show xcOf F Z t =
        xcOf F W t from hxct]
  refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · change rateMap F Kop Pr κc ops (lawW F RJ) Z υ t - 0 =
        rateMap F Kop Pr κc ops (lawW F RJ) W υ t - 0
    rw [hrate]
  · change κc * F.base.A0 * Real.sin (ψOf F Z t) - 0 = κc * F.base.A0 * Real.sin (ψOf F W t) - 0
    simp only [ψOf, hψt]
  · change inner ℝ (frameE2 (ψOf F Z t))
        (UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) -
        inner ℝ (frameE2 (ψOf F Z t)) (cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Z υ (F.k + 1)).v t
          (xcOf F Z t - nodeN F Z (F.k + 1) t)) =
      inner ℝ (frameE2 (ψOf F W t))
        (UltAtW F cw W υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ (F.k + 2)) t (xcOf F W t)) -
        inner ℝ (frameE2 (ψOf F W t)) (cw (F.k + 1) t • (fieldOf F Kop Pr κc ops W υ (F.k + 1)).v t
          (xcOf F W t - nodeN F W (F.k + 1) t))
    rw [← inner_sub_right, ← inner_sub_right, hxrow]
    simp only [ψOf, hψt]
  · change UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) -
        cw (F.k + 1) t • (fieldOf F Kop Pr κc ops Z υ (F.k + 1)).v t
        (xcOf F Z t - nodeN F Z (F.k + 1) t) =
        UltAtW F cw W υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ (F.k + 2)) t (xcOf F W t) -
        cw (F.k + 1) t • (fieldOf F Kop Pr κc ops W υ (F.k + 1)).v t
        (xcOf F W t - nodeN F W (F.k + 1) t)
    exact hxrow
  · change nodeVelOf F Z υ j.val (fieldsUpTo F Kop Pr κc ops Z υ j.val) t - 0 =
      nodeVelOf F W υ j.val (fieldsUpTo F Kop Pr κc ops W υ j.val) t - 0
    rw [sub_zero, sub_zero]
    show nodeVelOf F Z υ j.val (fieldsUpTo F Kop Pr κc ops Z υ j.val) t =
      nodeVelOf F W υ j.val (fieldsUpTo F Kop Pr κc ops W υ j.val) t
    unfold nodeVelOf
    rw [G_lower_congr_aux_node F t Z W hZW j.val hj t htt]
    exact G_lower_congr_aux_Ult F Kop Pr κc ops t Z W υ htIn0 hmono hZW j.val (by omega)
      (fun i hi s' hs' ↦ (hf i (by omega) s' hs').2.2) t (htm j.val (by omega)) _
  · change (G0 F Kop Pr κc ops (lawW F RJ) cw t Z υ).2.2.2.2.2 i -
        ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2)) =
      (G0 F Kop Pr κc ops (lawW F RJ) cw t W υ).2.2.2.2.2 i -
        ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2))
    rw [show ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2)) =
      (0 : Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) from rfl,
        sub_zero, sub_zero]
    have hi' : i.val < F.k + 1 := i.isLt
    obtain ⟨hB, -, _⟩ := hD i hi
    obtain ⟨-, -, -, hBf⟩ := hB
    obtain ⟨_, hU, -⟩ := hBf t ⟨hle (i.val + 1) (by omega), le_rfl⟩
    have hcaus := ops.causal (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1))
        (bg F Kop Pr κc ops W υ (i.val + 1))
      (kinOf F Z ⟨i.val, hi'⟩) (kinOf F W ⟨i.val, hi'⟩) (F.Nof i.val) t rfl
        (hle (i.val + 1) (by omega)) (hD i hi)
    obtain ⟨-, -, had, hbd⟩ := hcaus
    have hcomp : (Z t).2.2.2.2.2 i = (W t).2.2.2.2.2 i := hlt i hi
    have hXt : XtOf F Z i t = XtOf F W i t := by simp only [XtOf, hcomp]
    have hY : YOf F Z i t = YOf F W i t := by simp only [YOf, hcomp]
    have hYR : YROf F Z i t = YROf F W i t := by simp only [YROf, hcomp]
    have hsig : (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc =
        (bg F Kop Pr κc ops W υ (i.val + 1)).toBackground.sigma κc := by
      unfold Layer.Background.sigma Layer.Background.Aflat Layer.Background.G
      have h0 := (hBf (F.tIn (i.val + 1)) ⟨le_rfl, hle (i.val + 1) (by omega)⟩).1
      change Real.sqrt
          (κc * ‖(pd 0 ((bg F Kop Pr κc ops Z υ (i.val + 1)).Th (F.tIn (i.val + 1))) 0) • e 0 +
          (pd 1 ((bg F Kop Pr κc ops Z υ (i.val + 1)).Th (F.tIn (i.val + 1))) 0) • e 1‖) = _
      rw [h0]; rfl
    have hcf : conjFactor F Z (i.val + 1) t = conjFactor F W (i.val + 1) t := by
      unfold conjFactor
      rw [G_lower_congr_aux_node F t Z W hZW (i.val + 1) hi t htt,
        G_lower_congr_aux_node F t Z W hZW (i.val + 1) hi (F.tIn (i.val + 1))
          ⟨htIn0 _ (by omega), hle _ (by omega)⟩]
    change (Analysis.truncField _ _ (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t),
        (fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp (YOf F Z i t),
        (Layer.ampGenRing _ _ _).comp (YROf F Z i t)) =
      (Analysis.truncField _ _ (bg F Kop Pr κc ops W υ (i.val + 1)).U t (XtOf F W i t),
        (fderiv ℝ ((bg F Kop Pr κc ops W υ (i.val + 1)).U t) 0).comp (YOf F W i t),
        (Layer.ampGenRing _ _ _).comp (YROf F W i t))
    rw [BoussinesqBlowup.Evolution.Tower.local_step_repack_core_aux_truncField _ _ _ _ t _ hU, hXt,
        hU, hY, hYR, hsig, hcf]
    have had' : ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops W υ (i.val + 1)) (kinOf F W i) t := had
    have hbd' : ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops W υ (i.val + 1)) (kinOf F W i) t := hbd
    rw [had', hbd']

/-- The derivative of the merged path is the merge of the derivatives. -/
private theorem window_join_flat_aux_hybrid (W Z : ℝ → E F) (w' z' : E F) (t : ℝ)
    (h1 : HasDerivAt (fun s ↦ (W s).1) w'.1 t) (h2 : HasDerivAt (fun s ↦ (W s).2.1) w'.2.1 t)
    (h3 : HasDerivAt (fun s ↦ (W s).2.2.1) w'.2.2.1 t)
    (h4 : HasDerivAt (fun s ↦ (W s).2.2.2.1) w'.2.2.2.1 t)
    (h5 : ∀ j : Fin (F.k + 2), j.val ≤ F.k →
      HasDerivAt (fun s ↦ (W s).2.2.2.2.1 j) (w'.2.2.2.2.1 j) t)
    (h6 : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k →
      HasDerivAt (fun s ↦ (W s).2.2.2.2.2 i) (w'.2.2.2.2.2 i) t)
    (hZ : HasDerivAt Z z' t) :
    HasDerivAt (fun s ↦ lowerMerge F (W s) (Z s)) (lowerMerge F w' z') t := by
  refine h1.prodMk (h2.prodMk
      (h3.prodMk (h4.prodMk ((hasDerivAt_pi.2 fun j ↦ ?_).prodMk (hasDerivAt_pi.2 fun i ↦ ?_)))))
  · by_cases hj : j.val ≤ F.k
    · simp only [hj, ite_true]
      exact h5 j hj
    · simp only [hj, ite_false]
      have e1 := (hZ.hasFDerivAt.snd.snd.snd.snd.fst).hasDerivAt
      have e2 := (hasDerivAt_pi.1 e1) j
      simpa using e2
  · by_cases hi : i.val + 1 ≤ F.k
    · simp only [hi, ite_true]
      exact h6 i hi
    · simp only [hi, ite_false]
      have e1 := (hZ.hasFDerivAt.snd.snd.snd.snd.snd).hasDerivAt
      have e2 := (hasDerivAt_pi.1 e1) i
      simpa using e2

/-- Merging commutes with subtracting a state that is zero on the top rows. -/
private theorem window_join_flat_aux_mergeSub (u v p z : E F) (h : LowerEq F u (v - p))
    (hp5 : ∀ j : Fin (F.k + 2), ¬ j.val ≤ F.k → p.2.2.2.2.1 j = 0)
    (hp6 : ∀ i : Fin (F.k + 1), ¬ i.val + 1 ≤ F.k → p.2.2.2.2.2 i = 0) :
    lowerMerge F u z = lowerMerge F v z - p := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  unfold lowerMerge
  refine Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 (Prod.ext ?_ ?_))))
  · funext j
    change (if j.val ≤ F.k then u.2.2.2.2.1 j else z.2.2.2.2.1 j) =
      (if j.val ≤ F.k then v.2.2.2.2.1 j else z.2.2.2.2.1 j) - p.2.2.2.2.1 j
    split_ifs with hj
    · rw [e5 j hj]; rfl
    · rw [hp5 j hj, sub_zero]
  · funext i
    change (if i.val + 1 ≤ F.k then u.2.2.2.2.2 i else z.2.2.2.2.2 i) =
      (if i.val + 1 ≤ F.k then v.2.2.2.2.2 i else z.2.2.2.2.2 i) - p.2.2.2.2.2 i
    split_ifs with hi
    · rw [e6 i hi]; rfl
    · rw [hp6 i hi, sub_zero]

/-- Joining two window runs: if the top layer contribution along the merged path is flat at `t₀`,
the new solution and the merge stay within `C (s - t₀)^(N + 1)` for every `N`. -/
theorem window_join_flat (hK : Ring3D.KaxiFacts g.r₀ Kop) (RJ T R γ c : ℝ) (hRJ : 0 ≤ RJ)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hυ : υh t₀ = rateMap F Kop Pr κc ops (lawW F RJ) h υh t₀)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hWz : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) (fun s ↦ lowerMerge F (W s) (Z s)))
    (hZ' : ∀ t ∈ Ioo t₀ T', HasDerivAt Z (G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t Z) t)
    (hWψ : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).1)
      (G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
        lowerMerge F (W s) (Z s)))).1 t)
    (hWΩ : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).2.1)
      (G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
        lowerMerge F (W s) (Z s)))).2.1 t)
    (hWc : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).2.2.1)
      ((G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
        lowerMerge F (W s) (Z s)))).2.2.1 -
        (topVec F Kop Pr κc ops cw W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
          lowerMerge F (W s) (Z s))) t).2.2.1) t)
    (hWx : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).2.2.2.1)
      ((G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
        lowerMerge F (W s) (Z s)))).2.2.2.1 -
        (topVec F Kop Pr κc ops cw W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
          lowerMerge F (W s) (Z s))) t).2.2.2.1) t)
    (hWn : ∀ j : Fin (F.k + 2), j.val ≤ F.k → ∀ t ∈ Ioo t₀ T',
      HasDerivAt (fun s ↦ (W s).2.2.2.2.1 j)
        ((G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
          lowerMerge F (W s) (Z s)))).2.2.2.2.1 j) t)
    (hWL : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → ∀ t ∈ Ioo t₀ T',
      HasDerivAt (fun s ↦ (W s).2.2.2.2.2 i)
        ((G0 F Kop Pr κc ops (lawW F RJ) cw t W (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦
          lowerMerge F (W s) (Z s)))).2.2.2.2.2 i) t)
    (hflat : ∀ N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc t₀ T',
      ‖topVec F Kop Pr κc ops cw (fun s ↦ lowerMerge F (W s) (Z s))
          (rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh (fun s ↦ lowerMerge F (W s) (Z s))) t‖ ≤
            C * (t - t₀) ^ N) :
    ∀ N : ℕ, ∃ C : ℝ, ∀ s ∈ Icc t₀ T', ‖Z s - lowerMerge F (W s) (Z s)‖ ≤
      C * (s - t₀) ^ (N + 1) := by
  intro N
  set Wz : ℝ → E F := fun s ↦ lowerMerge F (W s) (Z s)
  set υW : ℝ → ℝ := rateOf F Kop Pr κc ops (lawW F RJ) t₀ υh Wz
  set Rm : ℝ → E F := fun t ↦ topVec F Kop Pr κc ops cw Wz υW t
  set Gz : ℝ → (ℝ → E F) → E F := fun t f ↦
    lowerMerge F (G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t f)
      (G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t Z)
  set G₂ : ℝ → (ℝ → E F) → E F := fun t f ↦ Gz t f - Rm t
  obtain ⟨C, hC⟩ := hflat N
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hRm : ∀ t ∈ Icc t₀ T', ‖Rm t‖ ≤ C' * (t - t₀) ^ N := fun t ht ↦
    (hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (sub_nonneg.2 ht.1) _))
  obtain ⟨Lφ, Mφ, -, -, hlaw⟩ := lawW_reg F T R γ c r₀ hF.R_nonneg hF.c_pos hRJ
  obtain ⟨L, M, RJ', hL, -, -, hVF⟩ := tower_field F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hWz' : ∀ t ∈ Ioo t₀ T', HasDerivAt Wz (G₂ t Wz) t := by
    intro t ht
    have hd := window_join_flat_aux_hybrid F W Z
      (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW - topVec F Kop Pr κc ops cw W υW t)
        (G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t Z) t
      ((hWψ t ht).congr_deriv
        (by change _ = (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW).1 - 0; rw [sub_zero]))
      ((hWΩ t ht).congr_deriv
        (by change _ = (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW).2.1 - 0; rw [sub_zero]))
      (hWc t ht) (hWx t ht)
      (fun j hj ↦ (hWn j hj t ht).congr_deriv
        (by change _ = (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW).2.2.2.2.1 j - 0; rw [sub_zero]))
      (fun i hi ↦ (hWL i hi t ht).congr_deriv
        (by change _ = (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW).2.2.2.2.2 i -
              ((0 : Analysis.Poly (F.P (i.val + 1)).M), (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2))
            rw [show ((0 : Analysis.Poly (F.P (i.val + 1)).M),
                (0 : R2 →L[ℝ] R2), (0 : R2 →L[ℝ] R2)) =
              (0 : Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) from rfl,
                sub_zero]))
      (hZ' t ht)
    have hcg := G_lower_congr_free F Kop Pr κc ops RJ t cw W Wz υW htIn0 hF.tIn_mono
      (fun n hn ↦ (hH.tIn_le n hn).trans ht.1.le) (fun s _ ↦ window_join_aux_lower F (W s) (Z s))
    have e : lowerMerge F (G0 F Kop Pr κc ops (lawW F RJ) cw t W υW -
        topVec F Kop Pr κc ops cw W υW t)
        (G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t Z) = G₂ t Wz :=
      window_join_flat_aux_mergeSub F _ _ _ _ hcg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [← e]
    exact hd
  have hZz' : ∀ t ∈ Ioo t₀ T', HasDerivAt Z (Gz t Z) t := fun t ht ↦ by
    have e : Gz t Z = G F Kop Pr κc ops (lawW F RJ) cw t₀ υh t Z := window_join_aux_self F _
    rw [e]; exact hZ' t ht
  refine ⟨C' * Real.exp (L * (T' - t₀)), fun s hs ↦ ?_⟩
  have hsT : s ≤ T := hs.2.trans hT
  have hVs := (hVF (lawW F RJ) hlaw cw hcw t₀ s h υh ht₀ hs.1 hsT hh hhR hH hυ).1
  have hlip : ∀ f g : ℝ → E F, Kit.VolterraAdm 0 t₀ s h (Region F R γ c r₀) f →
      Kit.VolterraAdm 0 t₀ s h (Region F R γ c r₀) g → ∀ t ∈ Icc t₀ s, ∀ C : ℝ,
      (∀ s' ∈ Icc t₀ t, ‖f s' - g s'‖ ≤ C) → ‖Gz t f - Gz t g‖ ≤ L * C := fun f g hf hg t ht C hC ↦
    (window_join_aux_norm F _ _ _).trans (hVs.lipschitz f g hf hg t ht C hC)
  have hZs : Kit.VolterraAdm 0 t₀ s h (Region F R γ c r₀) Z :=
    ⟨hZ.hist, hZ.cont.mono (Icc_subset_Icc_right hs.2), fun u hu ↦ hZ.mem u ⟨hu.1, hu.2.trans hs.2⟩⟩
  have hWzs : Kit.VolterraAdm 0 t₀ s h (Region F R γ c r₀) Wz :=
    ⟨hWz.hist, hWz.cont.mono (Icc_subset_Icc_right hs.2), fun u hu ↦
      hWz.mem u ⟨hu.1, hu.2.trans hs.2⟩⟩
  have hclose : ∀ t ∈ Icc t₀ s, ‖Gz t Wz - G₂ t Wz‖ ≤ C' * (s - t₀) ^ N := fun t ht ↦ by
    change ‖Gz t Wz - (Gz t Wz - Rm t)‖ ≤ _
    rw [sub_sub_cancel]
    exact (hRm t ⟨ht.1, ht.2.trans hs.2⟩).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.2 ht.1) (sub_le_sub_right ht.2 _) N) hC'0)
  have hε : 0 ≤ C' * (s - t₀) ^ N := mul_nonneg hC'0 (pow_nonneg (sub_nonneg.2 hs.1) _)
  have hG := BoussinesqBlowup.Evolution.Tower.volterra_dist_le_of_Ioo (a := 0) ht₀ hL hε hlip
      hZs hWzs hclose
    (fun t ht ↦ hZz' t ⟨ht.1, ht.2.trans_le hs.2⟩) (fun t ht ↦ hWz' t ⟨ht.1, ht.2.trans_le hs.2⟩)
      s ⟨hs.1, le_rfl⟩
  calc ‖Z s - lowerMerge F (W s) (Z s)‖ = ‖Z s - Wz s‖ := rfl
    _ ≤ C' * (s - t₀) ^ N * (s - t₀) * Real.exp (L * (s - t₀)) := hG
    _ ≤ C' * (s - t₀) ^ N * (s - t₀) * Real.exp (L * (T' - t₀)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
        · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hL
        · exact mul_nonneg (mul_nonneg hC'0 (pow_nonneg (sub_nonneg.2 hs.1) _)) (sub_nonneg.2 hs.1)
    _ = C' * Real.exp (L * (T' - t₀)) * (s - t₀) ^ (N + 1) := by ring

end Join
end Evolution
end Ring
end EulerBlowup
