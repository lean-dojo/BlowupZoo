/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Recipe.NodeColumn.Skeleton
import EulerBlowup.Layer.TimeRates.NodePieces

public import EulerBlowup.Layer.TimeRates.NodeColumnA
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows
import EulerBlowup.Layer.TimeRates.PresRows.VelocityParts

/-!
# Node jets of the pieces

Helpers for `timeRows_nodeColumn_ring`. Node time rows pass from a phase to `cos Φ` and `sin Φ`
(`timeRows_nodeColumn_ring_s_unq_4_aux_nodeRows_trig`), and the perpendicular velocity parts of an
envelope family have a closed bound at the node
(`timeRows_nodeColumn_ring_s_asm_3_aux_F12closed`). The swirl envelopes of the pieces, their first
derivatives and their partial sums have jets at the node with time-derivative bounds
(`timeRows_nodeColumn_ring_s_unq_1_aux_pieceJets`,
`timeRows_nodeColumn_ring_s_unq_1_aux_sumToJets`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Partial derivatives of `cos D` and `sin D` on an open set. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_pd_trig {S : Set R2}
    (hS : IsOpen S) {D : R2 → ℝ}
    (hD : ContDiffOn ℝ ∞ D S) (i : Fin 2) :
    EqOn (∂[i] (fun x ↦ Real.cos (D x))) (fun x ↦ -(Real.sin (D x) * ∂[i] D x)) S ∧
    EqOn (∂[i] (fun x ↦ Real.sin (D x))) (fun x ↦ Real.cos (D x) * ∂[i] D x) S := by
  constructor
  · intro x hx
    have hd : DifferentiableAt ℝ D x :=
      ((hD.differentiableOn (by simp)) x hx).differentiableAt (hS.mem_nhds hx)
    have h := ((Real.hasDerivAt_cos (D x)).comp_hasFDerivAt x hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ Real.cos (D x)) x (EuclideanSpace.single i (1 : ℝ)) =
        -(Real.sin (D x) * fderiv ℝ D x (EuclideanSpace.single i (1 : ℝ)))
    rw [show (fun x ↦ Real.cos (D x)) = Real.cos ∘ D from rfl, h]
    simp [smul_eq_mul]
  · intro x hx
    have hd : DifferentiableAt ℝ D x :=
      ((hD.differentiableOn (by simp)) x hx).differentiableAt (hS.mem_nhds hx)
    have h := ((Real.hasDerivAt_sin (D x)).comp_hasFDerivAt x hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ Real.sin (D x)) x (EuclideanSpace.single i (1 : ℝ)) =
        Real.cos (D x) * fderiv ℝ D x (EuclideanSpace.single i (1 : ℝ))
    rw [show (fun x ↦ Real.sin (D x)) = Real.sin ∘ D from rfl, h]
    simp [smul_eq_mul]

/-- Node time rows of `cos Φ` and `sin Φ` from node time rows of `Φ`, given a recursive condition on
the target rows. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_nodeRows_trig {a b : ℝ} (hab : a < b) {Φ : ℝ → R2 → ℝ}
    {jm : ℕ} {A R : ℕ → ℕ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (hR0 : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ Real.cos (Φ s 0)) (Icc a b) t| ≤
      R j 0 t ∧
      |iteratedDerivWithin j (fun s ↦ Real.sin (Φ s 0)) (Icc a b) t| ≤ R j 0 t)
    (mt : ℕ) (hRm : ∀ m < mt, ∀ j ≤ jm, ∀ t ∈ Icc a b,
          Layer.nodeConv m R (fun j' k ↦ A j' (k + 1)) j t ≤ R j (m + 1) t) :
    Layer.NodeTimeRows (Icc a b) Φ jm mt A →
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.cos (Φ t x)) jm mt R ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.sin (Φ t x)) jm mt R := by
  have hO : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hsmc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Real.cos (Φ z.1 z.2)) (Icc a b ×ˢ Metric.ball 0 ρ) :=
    Real.contDiff_cos.comp_contDiffOn hsm
  have hsms : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Real.sin (Φ z.1 z.2)) (Icc a b ×ˢ Metric.ball 0 ρ) :=
    Real.contDiff_sin.comp_contDiffOn hsm
  suffices key : ∀ n ≤ mt, Layer.NodeTimeRows (Icc a b) Φ jm n A →
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.cos (Φ t x)) jm n R ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.sin (Φ t x)) jm n R from key mt le_rfl
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨⟨⟨ρ, hρ, hsmc⟩, fun w hw j' hj' t ht ↦ ?_⟩, ⟨⟨ρ, hρ, hsms⟩, fun w hw j' hj' t ht ↦ ?_⟩⟩
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hw0
      exact (hR0 j' hj' t ht).1
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hw0
      exact (hR0 j' hj' t ht).2
  | succ mt ih =>
    intro hle hD
    have hD' : Layer.NodeTimeRows (Icc a b) Φ jm mt A :=
      Layer.nodeRows_mono hD le_rfl (Nat.le_succ _) fun _ _ _ _ _ _ ↦ le_rfl
    obtain ⟨hc, hs⟩ := ih (Nat.le_of_succ_le hle) hD'
    have hsplit : ∀ w : List (Fin 2), w.length = mt + 1 → ∃ u i, w = u ++ [i] ∧ u.length = mt := by
      intro w hlen
      rcases List.eq_nil_or_concat w with h | ⟨u, i, h⟩
      · subst h; simp at hlen
      · refine ⟨u, i, by rw [h, List.concat_eq_append], ?_⟩
        rw [h, List.concat_eq_append, List.length_append, List.length_singleton] at hlen
        omega
    have hpdD : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd i (Φ t) x) jm mt
        (fun j k ↦ A j (k + 1)) :=
      fun i ↦ Layer.nodeRows_pd hab hD i
    refine ⟨⟨⟨ρ, hρ, hsmc⟩, fun w hw j' hj' t ht ↦ ?_⟩, ⟨⟨ρ, hρ, hsms⟩, fun w hw j' hj' t ht ↦ ?_⟩⟩
    · rcases Nat.lt_or_ge w.length (mt + 1) with hlt | hge
      · exact hc.2 w (Nat.lt_succ_iff.mp hlt) j' hj' t ht
      · obtain ⟨u, i, rfl, hlen⟩ := hsplit w (le_antisymm hw hge)
        have hF := Layer.nodeRows_sum_aux_neg hab (Layer.nodeRows_mul hab hs (hpdD i))
        have hEq : EqOn (fun s ↦ iteratedPartialDeriv (u ++ [i]) (fun x ↦ Real.cos (Φ s x)) 0)
            (fun s ↦ iteratedPartialDeriv u (fun x ↦ -(Real.sin (Φ s x) * pd i (Φ s) x)) 0)
              (Icc a b) := by
          intro s hs
          change iteratedPartialDeriv (u ++ [i]) (fun x ↦ Real.cos (Φ s x)) 0 = _
          rw [Analysis.iterPartial_append]
          exact Evolution.iterPartial_congr hO
              ((timeRows_nodeColumn_ring_s_unq_4_aux_pd_trig hO
                (Layer.nodeRows_smooth_aux_xslice hsm hs) i).1) u h0
        rw [iteratedDerivWithin_congr hEq ht]
        refine (hF.2 u hlen.le j' hj' t ht).trans ?_
        simp only [List.length_append, List.length_singleton, hlen]
        exact hRm mt hle j' hj' t ht
    · rcases Nat.lt_or_ge w.length (mt + 1) with hlt | hge
      · exact hs.2 w (Nat.lt_succ_iff.mp hlt) j' hj' t ht
      · obtain ⟨u, i, rfl, hlen⟩ := hsplit w (le_antisymm hw hge)
        have hF := Layer.nodeRows_mul hab hc (hpdD i)
        have hEq : EqOn (fun s ↦ iteratedPartialDeriv (u ++ [i]) (fun x ↦ Real.sin (Φ s x)) 0)
            (fun s ↦ iteratedPartialDeriv u (fun x ↦ Real.cos (Φ s x) * pd i (Φ s) x) 0)
              (Icc a b) := by
          intro s hs
          change iteratedPartialDeriv (u ++ [i]) (fun x ↦ Real.sin (Φ s x)) 0 = _
          rw [Analysis.iterPartial_append]
          exact Evolution.iterPartial_congr hO
              ((timeRows_nodeColumn_ring_s_unq_4_aux_pd_trig hO
                (Layer.nodeRows_smooth_aux_xslice hsm hs) i).2) u h0
        rw [iteratedDerivWithin_congr hEq ht]
        refine (hF.2 u hlen.le j' hj' t ht).trans ?_
        simp only [List.length_append, List.length_singleton, hlen]
        exact hRm mt hle j' hj' t ht

/-- Node time rows of the perpendicular velocity parts of an envelope family, from the rows of the
leading amplitude and of the tail. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_F12env (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Kd : ℕ) :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ (c : ℝ), c₀ ≤ c → ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      1 + 2 * Kd ≤ 2 * p.M + 3 →
      ∀ (gE : ℝ → R2 → ℝ), (∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (gE t)) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (k : Fin 2),
      ∀ (ag agR : ℝ → ℝ) (Λg Λr Rg : ℝ), (∀ t, 0 ≤ ag t) → (∀ t, 0 ≤ agR t) → 1 ≤ Λg →
      1 ≤ Λr → 0 ≤ Rg →
        Rg ≤ c * (L + bbar * B.sigma κ) →
        Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * Kd) (fun j m t ↦
          ag t * Λg ^ m * (Layer.rowG c j * Rg ^ j)) →
        Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1 (fun j m t ↦
          agR t * Λr ^ m * (Layer.rowG c j * Rg ^ j)) →
      ∀ (Λc Λc0 Rc : ℝ), Λc =
        (Λg * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) →
        Λc0 = (Λr * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) →
        Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) →
      ∀ (aφ ρr ρw ρrad A₀ A₀R Θ : ℝ → ℝ),
        aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖) →
        ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) →
        ρw = (fun _ ↦ (g.r₀ / 2)⁻¹) → ρrad = (fun _ ↦ 9 * g.r₀ / 8 + 1) →
        A₀ = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t)) →
        A₀R = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * agR t) * ρr t)) →
        Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
          (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)) →
      ∀ (Λ : ℝ), Λ = max (max (4 * 8 ^ Kd * Λc) (4 * Λc0)) (max (2 * (p.gauge Cg ^ 2) * K'.P)
          (max (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) 1)) →
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vParSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦
              (9 * c ^ 12 * |p.N * l| *
                ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
              (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vParCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦
              (9 * c ^ 12 * |p.N * l| *
                ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
              (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦ (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
                (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
                  (4 * 8 ^ Kd * Λc)))) *
              (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vPerpCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦ (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
                (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
                  (4 * 8 ^ Kd * Λc)))) *
              (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
  obtain ⟨c₀, hc₀, h⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_F12envW g Pr β Cg hCg Kd
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨Nthr, h⟩ := h c hc
  refine ⟨Nthr, ?_⟩
  intro p hp hN κ B R K' Nprev hR hA i L hBT hKL t₁ bbar ht₁ ht₁τ hamp hKd gE hgE l hl k
      ag agR Λg Λr Rg
    hag hagR hΛg hΛr hRg0 hRg hrows hrowsR Λc Λc0 Rc hΛc hΛc0 hRc aφ ρr ρw ρrad A₀ A₀R Θ haφ hρr hρw
      hρrad hA₀ hA₀R hΘ
    Λ hΛ
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    h p hp hN R K' Nprev hR hA i L hBT hKL t₁ bbar ht₁ ht₁τ hamp hKd gE hgE l hl k ag agR
    Λg Λr Rg hag hagR hΛg hΛr hRg0 hRg hrows hrowsR Λc Λc0 Rc hΛc hΛc0 hRc aφ ρr ρw ρrad A₀ A₀R Θ
      haφ hρr hρw hρrad
    hA₀ hA₀R hΘ Λ hΛ
  exact ⟨h1, h2, h3, h4⟩

/-- The spatial rate of the node rows is at most a constant times `(log N) ^ (c + 3 Cg) N ^ (2β)`.
-/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_LamcBound (g : RingGeom) (c Cg : ℝ)
    (hc : 2 ≤ c) (Kd : ℕ)
    (p : Layer.LayerParams) (hN : 0 ≤ p.N) (hlg : 1 ≤ Real.log p.N) (P : ℝ) (hP : P ≤ p.gauge Cg) :
    ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
      (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) ≤
      (c * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) *
        Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β) := by
  have hlam : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; norm_num
  rw [hlam]
  exact timeRows_nodeColumn_ring_s_asm_3_aux_LamcBoundQ g c Cg hc Kd p hlg P _ hP
      (Real.rpow_nonneg hN _)

set_option maxHeartbeats 800000 in
-- 201822 heartbeats: 38 `positivity`, 9 `norm_num`, 8 `linarith`; 289-line proof, 52-line statement
/-- Folding the constants of the packet velocity package into a single factor. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_vringPkgFold (g : RingGeom)
    (p : Layer.LayerParams)
    (K' : Layer.S4Const) (Cg c : ℝ) (hCg : 0 ≤ Cg) (hc : 2 ≤ c)
    (hlg : 1 ≤ Real.log p.N) (hP : K'.P ≤ p.gauge Cg) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (Kd l : ℕ) (hl : 1 ≤ l) (Cnt : ℝ) (hCnt : 0 ≤ Cnt)
    (Λc Λc0 Rc : ℝ) (hΛc : Λc =
      ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
        (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)))
    (hΛc0def : Λc0 =
      ((c * Real.log p.N ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)))
    (ag agR aφ ρr ρw ρrad A₀ A₀R Θ : ℝ → ℝ)
    (hag : ag =
      (fun t ↦ Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)))))
    (hagR : agR =
      (fun t ↦ Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)))))
    (haφ : aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖))
    (hρr : ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))
    (hρw : ρw = (fun _ ↦ (g.r₀ / 2)⁻¹)) (hρrad : ρrad = (fun _ ↦ 9 * g.r₀ / 8 + 1))
    (hA₀ : A₀ = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t)))
    (hA₀R : A₀R = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * agR t) * ρr t)))
    (hΘdef : Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)))
    (j : ℕ) (t : ℝ) (hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) (hE1 : 0 ≤ envScale p R 1 t)
    (hΘhalf : Θ t ≤ 1 / 2) (hRc0 : 0 ≤ Rc) (CΘ eΘ : ℝ)
    (hCΘ : 0 ≤ CΘ) (heΘ : 0 ≤ eΘ)
    (hΘΛ : Θ t * (4 * 8 ^ Kd * Λc) ≤ CΘ * Real.log p.N ^ eΘ) :
    (9 * c ^ 12 * |p.N * l| *
      ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
        (Layer.rowG c j * Rc ^ j) ≤
      (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2) c) *
        Real.log p.N ^
        (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2) c) *
        |B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹ * (Layer.rowG c j * Rc ^ j) ∧
    (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
            (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
              (4 * 8 ^ Kd * Λc)))) *
        (Layer.rowG c j * Rc ^ j) ≤
      (max (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        Real.log p.N ^ (max (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        |B.nu κ p.N| * (Cnt * envScale p R 1 t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
            (Layer.rowG c j * Rc ^ j) := by
  set lg : ℝ := Real.log p.N with hlgdef
  have hr₀ := g.r₀_pos
  have hNpos : 0 < p.N := p.N_pos
  have hlg0 : 0 ≤ lg := by linarith
  have hlgpos : 0 < lg := by linarith
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hξhalf : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le hξhalf hξ
  have hG : p.gauge Cg = lg ^ Cg := by unfold Layer.LayerParams.gauge; rw [hlgdef]
  have hG1 : 1 ≤ p.gauge Cg := by rw [hG]; exact Real.one_le_rpow hlg hCg
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hΛc0 : 0 ≤ Λc := by rw [hΛc]; positivity
  have hE : 0 ≤ Cnt * envScale p R 1 t := mul_nonneg hCnt hE1
  have hmaxE : max 0 (envScale p R 1 t) = envScale p R 1 t := max_eq_right hE1
  have hρrt : ρr t = (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := by rw [hρr]
  have hρr0 : 0 ≤ ρr t := by rw [hρrt]; positivity
  have haφt : aφ t = (l : ℝ) * ‖R.xiN t‖ := by rw [haφ]
  have hρwt : ρw t = (g.r₀ / 2)⁻¹ := by rw [hρw]
  have hΘ0 : 0 ≤ Θ t := by
    have e : Θ t = ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
        (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t) := by rw [hΘdef]
    rw [e, haφt, hρwt]
    have h1 : 0 ≤ 4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖) :=
      add_nonneg (mul_nonneg (by positivity) hΛc0) (by positivity)
    have h2 : 0 ≤ 6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * (g.r₀ / 2)⁻¹ :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hΛc0)) (by positivity)
    exact mul_nonneg (mul_nonneg hρr0 h1) h2
  have hA₀t : A₀ t = 9 * c ^ 13 * (9 * g.r₀ / 8 + 1) * (|B.nu κ p.N| * l) * lg ^ c *
      (Cnt * envScale p R 1 t) * ρr t := by
    have e : A₀ t = 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t) := by rw [hA₀]
    have e2 : ρrad t = 9 * g.r₀ / 8 + 1 := by rw [hρrad]
    have e3 : ag t = Cnt * (|B.nu κ p.N * l| * (c * lg ^ c * max 0 (envScale p R 1 t))) := by
      rw [hag]
    rw [e, e2, e3, hmaxE, abs_mul, show |(l : ℝ)| = l from abs_of_pos hl0]; ring
  have hA₀0 : 0 ≤ A₀ t := by rw [hA₀t]; positivity
  have hgeo : ∑ k' ∈ Finset.range (Kd + 1), Θ t ^ k' ≤ 2 := by
    have hgs : ∀ K : ℕ, ∑ k' ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k' =
        2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by
      intro K
      induction K with
      | zero => norm_num
      | succ K ih => rw [Finset.sum_range_succ, ih]; ring
    have hhalf : ∀ K : ℕ, ∑ k' ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k' ≤ 2 := fun K ↦ by
      rw [hgs]; have : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      linarith
    calc ∑ k' ∈ Finset.range (Kd + 1), Θ t ^ k' ≤ ∑ k' ∈ Finset.range (Kd + 1), (1 / 2 : ℝ) ^ k' :=
          Finset.sum_le_sum fun k' _ ↦ pow_le_pow_left₀ hΘ0 hΘhalf k'
      _ ≤ 2 := hhalf Kd
  have hsum : ∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k' ≤ 2 * A₀ t := by
    rw [← Finset.mul_sum]; nlinarith [hgeo, hA₀0]
  have hRR0 : 0 ≤ Layer.rowG c j * Rc ^ j := by unfold Layer.rowG; positivity
  have hA₀Rt : A₀R t = 9 * c ^ 13 * (9 * g.r₀ / 8 + 1) * (|B.nu κ p.N| * l) * lg ^ c *
      (Cnt * envScale p R 1 t) * ρr t := by
    grind
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 =
      9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨KH, hKH⟩ : ∃ KH : ℝ, KH =
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ, KT =
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨cΛ0, hcΛ0⟩ : ∃ cΛ0 : ℝ, cΛ0 = c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hKH0 : 0 ≤ KH := by rw [hKH]; positivity
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hcΛ00 : 0 ≤ cΛ0 := by rw [hcΛ0]; positivity
  rw [show (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 : ℝ) =
      K1 from hK1.symm,
    show (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
      (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ :
        ℝ) = KH * cΛ0 + KT * CΘ by rw [hKH, hKT, hcΛ0]]
  have hNl : |p.N * (l : ℝ)| = p.N * l := abs_of_pos (mul_pos hNpos hl0)
  have hpar_id : p.N * l * ((|B.nu κ p.N| * l) * ρr t * ‖R.xiN t‖) =
      |B.nu κ p.N| * (p.N * ‖R.xiN t‖)⁻¹ := by
    rw [hρrt]; field_simp
  have hξinv : (p.N * ‖R.xiN t‖)⁻¹ ≤ 2 * p.N⁻¹ := by
    rw [mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hNpos.le)
    rw [inv_le_comm₀ hξpos (by norm_num)]
    refine le_trans ?_ hξ
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hperp_id : (|B.nu κ p.N| * l) * ρr t = |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
      (‖R.xiN t‖ ^ 2)⁻¹ := by
    rw [hρrt, mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    have hll : (l : ℝ) * (l : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hlne
    calc |B.nu κ p.N| * (l : ℝ) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹ ^ 2 * (‖R.xiN t‖ ^ 2)⁻¹)
        = |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * (‖R.xiN t‖ ^ 2)⁻¹ *
          ((l : ℝ) * (l : ℝ)⁻¹) := by ring
      _ = _ := by rw [hll, mul_one]
  have hξ2 : (‖R.xiN t‖ ^ 2)⁻¹ ≤ 2 := by
    have h12 : (1 / 2 : ℝ) ≤ ‖R.xiN t‖ ^ 2 := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cas
        _ ≤ ‖R.xiN t‖ * ‖R.xiN t‖ := mul_le_mul hξ hξ hξhalf.le hξpos.le
        _ = ‖R.xiN t‖ ^ 2 := (sq _).symm
    have hsq0 : 0 < ‖R.xiN t‖ ^ 2 := by positivity
    rw [inv_le_comm₀ hsq0 (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      _ ≤ _ := h12
  have hlρ : (|B.nu κ p.N| * l) * ρr t ≤ |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2 := by
    rw [hperp_id]; exact mul_le_mul_of_nonneg_left hξ2 (by positivity)
  have hQ0 : 0 ≤ p.N⁻¹ ^ 2 * (l : ℝ)⁻¹ :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hNpos.le) _) (inv_nonneg.2 hl0.le)
  constructor
  · have hstep :
        (9 * c ^ 12 * |p.N * l| *
          ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) ≤
        K1 * lg ^ c * |B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹ := by
      rw [hNl]
      calc 9 * c ^ 12 * (p.N * l) * ((g.r₀ / 2)⁻¹ *
          (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)
          ≤ 9 * c ^ 12 * (p.N * l) * ((g.r₀ / 2)⁻¹ * (2 * A₀ t) * ‖R.xiN t‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum (by positivity)) hξpos.le
        _ = (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^ c *
            (Cnt * envScale p R 1 t) *
              (p.N * l * ((|B.nu κ p.N| * l) * ρr t * ‖R.xiN t‖)) := by rw [hA₀t]; ring
        _ = (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^ c *
            (Cnt * envScale p R 1 t) *
              (|B.nu κ p.N| * (p.N * ‖R.xiN t‖)⁻¹) := by rw [hpar_id]
        _ ≤ (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^ c *
            (Cnt * envScale p R 1 t) *
              (|B.nu κ p.N| * (2 * p.N⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξinv (abs_nonneg _))
              (by positivity)
        _ = K1 * lg ^ c * |B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹ := by rw [hK1]; ring
    have hK1le : K1 ≤ max K1 c := le_max_left _ _
    have hexp : lg ^ c ≤ lg ^ (max K1 c) := Real.rpow_le_rpow_of_exponent_le hlg (le_max_right _ _)
    have hmax0 : 0 ≤ max K1 c := hK10.trans hK1le
    have h0 : 0 ≤ |B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹ := by positivity
    calc _ ≤ (K1 * lg ^ c * |B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹) *
          (Layer.rowG c j * Rc ^ j) := mul_le_mul_of_nonneg_right hstep hRR0
      _ = (K1 * lg ^ c) * (|B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹) *
          (Layer.rowG c j * Rc ^ j) := by ring
      _ ≤ (max K1 c * lg ^ (max K1 c)) * (|B.nu κ p.N| * (Cnt * envScale p R 1 t) * p.N⁻¹) *
          (Layer.rowG c j * Rc ^ j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hK1le hexp (by positivity) hmax0) h0) hRR0
      _ = _ := by ring
  · have hG3 : p.gauge Cg ^ 2 * K'.P ≤ lg ^ (3 * Cg) := by
      have h1 : p.gauge Cg ^ 2 * K'.P ≤ p.gauge Cg ^ 2 * p.gauge Cg :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      have h2 : p.gauge Cg ^ 2 * p.gauge Cg = lg ^ (3 * Cg) := by
        rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hlg0, ← Real.rpow_add hlgpos]; ring_nf
      linarith
    have hΛc0le : Λc0 ≤ cΛ0 * lg ^ (c + 3 * Cg) := by
      rw [hΛc0def]
      calc (c * lg ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
            (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)
          = cΛ0 * (lg ^ c * (p.gauge Cg ^ 2 * K'.P)) := by rw [hcΛ0]; ring
        _ ≤ cΛ0 * (lg ^ c * lg ^ (3 * Cg)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG3 (by positivity)) hcΛ00
        _ = cΛ0 * lg ^ (c + 3 * Cg) := by rw [← Real.rpow_add hlgpos]
    have hhead : 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0))) ≤
        (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
        (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
      have hA₀R0 : 0 ≤ A₀R t := by rw [hA₀Rt]; positivity
      have e2c : lg ^ c * lg ^ (c + 3 * Cg) = lg ^ (2 * c + 3 * Cg) := by
        rw [← Real.rpow_add hlgpos]; ring_nf
      calc 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0)))
          ≤ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * (cΛ0 * lg ^ (c + 3 * Cg))))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛc0le (by norm_num)) hA₀R0)
                (by positivity)
        _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 *
            (lg ^ c * lg ^ (c + 3 * Cg)) * (Cnt * envScale p R 1 t) *
              ((|B.nu κ p.N| * l) * ρr t) := by rw [hA₀Rt]; ring
        _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 * lg ^
            (2 * c + 3 * Cg) * (Cnt * envScale p R 1 t) *
              ((|B.nu κ p.N| * l) * ρr t) := by rw [e2c]
        _ ≤ (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 * lg ^
            (2 * c + 3 * Cg) * (Cnt * envScale p R 1 t) *
              (|B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2) :=
            mul_le_mul_of_nonneg_left hlρ
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hcΛ00)
                (Real.rpow_nonneg hlg0 _)) hE)
        _ = (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
            (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by rw [hKH]; ring
    have hsum1 : ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' ≤ Θ t * (2 * A₀ t) := by
      have e : ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' =
          Θ t * ∑ k' ∈ Finset.range (Kd + 1 - 1), A₀ t * Θ t ^ k' := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 1 + k = k + 1 by omega, pow_succ]; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hΘ0
      have hK : ∑ k' ∈ Finset.range (Kd + 1 - 1), A₀ t * Θ t ^ k' ≤ ∑ k' ∈ Finset.range (Kd + 1),
          A₀ t * Θ t ^ k' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun k _ _ ↦
          mul_nonneg hA₀0 (pow_nonneg hΘ0 _)
      exact hK.trans hsum
    have htail :
        3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
          ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) ≤
        (KT * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
      have hΛcK0 : 0 ≤ 4 * 8 ^ Kd * Λc := by positivity
      calc 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
          ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc)))
          ≤ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * ((Θ t * (2 * A₀ t)) * (4 * 8 ^ Kd * Λc))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum1 hΛcK0) (by positivity)
        _ = 3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * A₀ t * (Θ t * (4 * 8 ^ Kd * Λc)) := by ring
        _ ≤ 3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * A₀ t * (CΘ * lg ^ eΘ) :=
          mul_le_mul_of_nonneg_left hΘΛ (by positivity)
        _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * CΘ *
            (lg ^ c * lg ^ eΘ) * (Cnt * envScale p R 1 t) *
              ((|B.nu κ p.N| * l) * ρr t) := by rw [hA₀t]; ring
        _ ≤ (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * CΘ *
            (lg ^ c * lg ^ eΘ) * (Cnt * envScale p R 1 t) *
              (|B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2) :=
            mul_le_mul_of_nonneg_left hlρ
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCΘ) (by positivity)) hE)
        _ = (KT * CΘ) * (lg ^ c * lg ^ eΘ) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
            (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by rw [hKT]; ring
        _ = _ := by rw [← Real.rpow_add hlgpos]
    set Cp : ℝ := max (KH * cΛ0 + KT * CΘ) (2 * c + 3 * Cg + eΘ) with hCp
    have hKHc : 0 ≤ KH * cΛ0 := mul_nonneg hKH0 hcΛ00
    have hKTC : 0 ≤ KT * CΘ := mul_nonneg hKT0 hCΘ
    have hlgCp : 0 ≤ lg ^ Cp := Real.rpow_nonneg hlg0 _
    have hexp1 : lg ^ (2 * c + 3 * Cg) ≤ lg ^ Cp :=
      Real.rpow_le_rpow_of_exponent_le hlg
          ((by linarith : 2 * c + 3 * Cg ≤ 2 * c + 3 * Cg + eΘ).trans (le_max_right _ _))
    have hexp2 : lg ^ (c + eΘ) ≤ lg ^ Cp :=
      Real.rpow_le_rpow_of_exponent_le hlg
          ((by linarith : c + eΘ ≤ 2 * c + 3 * Cg + eΘ).trans (le_max_right _ _))
    have hX0 : 0 ≤ |B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
      positivity
    have h1 : (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
        (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) ≤
        (KH * cΛ0) * lg ^ Cp * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by
      calc _ = ((KH * cΛ0) * lg ^ (2 * c + 3 * Cg)) *
            (|B.nu κ p.N| * (Cnt * envScale p R 1 t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
        _ ≤ ((KH * cΛ0) * lg ^ Cp) *
            (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hKHc)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hQ0) (by positivity)
                (by positivity)
        _ = _ := by ring
    have h2 : (KT * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * envScale p R 1 t) *
        (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) ≤
        (KT * CΘ) * lg ^ Cp * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by
      calc _ = ((KT * CΘ) * lg ^ (c + eΘ)) *
            (|B.nu κ p.N| * (Cnt * envScale p R 1 t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
        _ ≤ ((KT * CΘ) * lg ^ Cp) *
            (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp2 hKTC)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hQ0) (by positivity)
                (by positivity)
        _ = _ := by ring
    have h3 : (KH * cΛ0 + KT * CΘ) * lg ^ Cp ≤ Cp * lg ^ Cp :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlgCp
    have htot :
        3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
          (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
            (4 * 8 ^ Kd * Λc))) ≤
        Cp * lg ^ Cp * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by
      have esplit : 3 * c ^ 6 *
          ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0) +
            (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) =
          3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0))) +
          3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
            ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) := by ring
      rw [esplit]
      calc _ ≤ (KH * cΛ0) * lg ^ Cp *
            (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) +
            (KT * CΘ) * lg ^ Cp * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) *
              (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) :=
            add_le_add (hhead.trans h1) (htail.trans h2)
        _ = ((KH * cΛ0 + KT * CΘ) * lg ^ Cp) *
            (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
        _ ≤ (Cp * lg ^ Cp) * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) *
            (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_right h3 hX0
    calc _ ≤
          (Cp * lg ^ Cp * (|B.nu κ p.N| * ((Cnt * envScale p R 1 t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹))) *
          (Layer.rowG c j * Rc ^ j) :=
          mul_le_mul_of_nonneg_right htot hRR0
      _ = _ := by rw [hCp]; ring

/-- The ratio `Θ` of consecutive amplitude terms is at most `1/2` and at most
`CΘ (log N) ^ (2 eΛ) λ / (N l)`. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_ThetaHalf (g : RingGeom)
    (c CΛ eΛ β : ℝ) (hc : 2 ≤ c)
    (hCΛ : 0 ≤ CΛ) (heΛ : 0 ≤ eΛ) (hβ : 0 < β) (hβ' : β ≤ 1 / 80)
    (Kd : ℕ) :
    ∃ CΘ : ℝ, 0 ≤ CΘ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
    1 ≤ Real.log p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (l : ℕ), 1 ≤ l →
      ∀ (Λc : ℝ), 0 ≤ Λc → Λc ≤ CΛ * Real.log p.N ^ eΛ * p.N ^ (2 * p.β) →
      ∀ (aφ ρr ρw Θ : ℝ → ℝ), aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖) →
      ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) →
        ρw = (fun _ ↦ (g.r₀ / 2)⁻¹) →
        Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
          (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)) →
      ∀ (t : ℝ), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ →
        Θ t ≤ 1 / 2 ∧ Θ t ≤ CΘ * Real.log p.N ^ (2 * eΛ) * Layer.lamPow p 1 * p.N⁻¹ * (l : ℝ)⁻¹ ∧
        Θ t * (4 * 8 ^ Kd * Λc) ≤ CΘ * Real.log p.N ^ (3 * eΛ) := by
  obtain ⟨CΘ, hCΘ0, Nthr, h⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_ThetaGen g c CΛ eΛ β hc hCΛ heΛ hβ hβ' Kd
  refine ⟨CΘ, hCΘ0, max Nthr 1,
      fun p hpβ hpN hlg κ B R l hl Λc hΛc0 hΛcb aφ ρr ρw Θ haφ hρr hρw hΘ t hξ ↦ ?_⟩
  have hlam : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; norm_num
  rw [hlam]
  exact h p hpβ ((le_max_left _ _).trans hpN) hlg R l hl _
    (Real.one_le_rpow ((le_max_right _ _).trans hpN) (by linarith [p.β_pos])) le_rfl
    Λc hΛc0 hΛcb aφ ρr ρw Θ haφ hρr hρw hΘ t hξ

set_option maxHeartbeats 800000 in
-- 265367 heartbeats: 16 `positivity`, 4 `nlinarith`, 6 `simp`; 200-line proof, 43-line statement
/-- Closed bound for the perpendicular velocity parts of an envelope family at the node: their
`a`-th time derivatives are at most `|ν| Cv (log N) ^ Cv (L + b σ) ^ a envScale 1 / N²`. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_F12closed (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ (c : ℝ), c₀ ≤ c → ∃ Cv : ℝ, 1 ≤ Cv ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams),
      p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (gE : ℝ → R2 → ℝ), (∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (gE t)) → ∀ (l : ℕ), 1 ≤ l →
      ∀ (Cnt : ℝ), 0 ≤ Cnt → Cnt ≤ p.M + 1 →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * p.M)
        (fun j m t ↦ (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1
        (fun j m t ↦ (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
          (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) →
      ∀ (k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦ vPerpCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨2, le_rfl, fun c _ ↦ ⟨1, le_rfl, 0, ?_⟩⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨hβ0, hβ1⟩ := hβr
  obtain ⟨c₀, hc₀, hEnv⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_F12env g Pr β Cg hCg Mβ
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  have hc2 : 2 ≤ c := hc₀.trans hc
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨NthrE, hE⟩ := hEnv c hc
  set CΛ : ℝ := c * (432 * c ^ 18 * 4 ^ (1 + 2 * Mβ) * 2) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Mβ) * 1) with hCΛ
  have hr0 := g.r₀_pos
  have hCΛ0 : 0 ≤ CΛ := by positivity
  obtain ⟨CΘ, hCΘ0, NthrΘ, hΘ⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_ThetaHalf g c CΛ (c + 3 * Cg) β hc2 hCΛ0
        (by positivity) hβ0 hβ1 Mβ
  set Cpar : ℝ := max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2) c
  set Cperp : ℝ := max (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + 3 * (c + 3 * Cg))
  set cpow : ℝ := c ^ ((m0β + 3) ^ 2) with hcpow
  set κpow : ℝ := (max 1 (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))) ^ (m0β + 1) with hκpow
  set M1 : ℝ := (Mβ : ℝ) + 1 with hM1
  set Cv : ℝ := max (max (Cpar * cpow * κpow * M1) (Cperp * cpow * κpow * M1))
      (max (max Cpar Cperp) 1)
  have hCv1 : 1 ≤ Cv := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Cv, hCv1, max NthrE NthrΘ, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL hi t₁ bbar ht₁ ht₁τ hamp gE hgE l hl Cnt hCnt
      hCntM hGEN hREF k
  have hNE : NthrE ≤ p.N := (le_max_left _ _).trans hN
  have hNΘ : NthrΘ ≤ p.N := (le_max_right _ _).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hm0 : p.m0 = m0β := by rw [hm0β, Layer.LayerParams.m0, hpβ]
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hlogc : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg (by linarith) _
  have henv1 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  set Λg : ℝ := c * Real.log p.N ^ c * Layer.lamPow p 1 with hΛg
  set Λr : ℝ := c * Real.log p.N ^ c with hΛr
  set Rg : ℝ := c * (L + bbar * B.sigma κ) with hRg
  have hlgc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog hc0
  have hΛr1 : 1 ≤ Λr := by rw [hΛr]; nlinarith
  have hΛg1 : 1 ≤ Λg := by
    rw [hΛg]; have : 1 ≤ c * Real.log p.N ^ c := by nlinarith
    nlinarith
  have hRg0 : 0 ≤ Rg := by rw [hRg]; positivity
  set ag : ℝ → ℝ := fun t ↦
      Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t))) with hag
  have hag0 : ∀ t, 0 ≤ ag t := fun t ↦ by positivity
  have hmono : ∀ (Λx : ℝ) (_ : 0 ≤ Λx) (mt : ℕ), Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) mt
      (fun j m t ↦ (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
        Λx ^ m * (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) mt (fun j m t ↦
        ag t * Λx ^ m * (Layer.rowG c j * Rg ^ j)) := by
    intro Λx hΛx mt h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    rw [hag, hRg]
    have e1 : envScale p R 1 t ≤ max 0 (envScale p R 1 t) := le_max_right _ _
    have h0 : 0 ≤ Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c)) * Λx ^ m *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
      unfold Layer.rowG; positivity
    calc (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R 1 t))) * Λx ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)
        = (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c)) * Λx ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) * envScale p R 1 t := by ring
      _ ≤ (Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c)) * Λx ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) * max 0 (envScale p R 1 t) :=
          mul_le_mul_of_nonneg_left e1 h0
      _ = _ := by ring
  have hGEN' : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * Mβ) (fun j m t ↦
      ag t * Λg ^ m * (Layer.rowG c j * Rg ^ j)) := by
    have h := hmono Λg (by positivity) (1 + 2 * p.M) hGEN
    rw [hM] at h; exact h
  have hREF' : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1 (fun j m t ↦
      ag t * Λr ^ m * (Layer.rowG c j * Rg ^ j)) :=
    hmono Λr (by positivity) 1 hREF
  have hK : 1 + 2 * Mβ ≤ 2 * p.M + 3 := by rw [hM]; omega
  obtain ⟨h1, h2, h3, h4⟩ :=
    hE p hpβ hNE R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK gE hgE l hl k ag ag Λg Λr Rg
    hag0 hag0 hΛg1 hΛr1 hRg0 (by rw [hRg]) hGEN' hREF' _
    (((c * Real.log p.N ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P))) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1))
    _ rfl (by rw [hΛr]) rfl _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl _ rfl
  set Λc : ℝ := (Λg * (432 * c ^ 18 * 4 ^ (1 + 2 * Mβ) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
    (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Mβ) * 1)) with hΛc
  have hΛcb : Λc ≤ CΛ * Real.log p.N ^ (c + 3 * Cg) * p.N ^ (2 * p.β) := by
    rw [hΛc, hΛg, hCΛ]
    exact timeRows_nodeColumn_ring_s_asm_3_aux_LamcBound g c Cg hc2 Mβ p hNpos.le hlog K'.P hPg
  have hΛc0 : 0 ≤ Λc := by rw [hΛc]; have := g.r₀_pos; positivity
  have hΘt : ∀ t ∈ Icc t₁ B.τ,
      (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (4 * 8 ^ Mβ * Λc + 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖)) *
        (6 * c ^ 6 * (4 * 8 ^ Mβ * Λc) + 9 * c ^ 12 * (g.r₀ / 2)⁻¹)) t ≤ 1 / 2 ∧
      (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (4 * 8 ^ Mβ * Λc + 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖)) *
        (6 * c ^ 6 * (4 * 8 ^ Mβ * Λc) + 9 * c ^ 12 * (g.r₀ / 2)⁻¹)) t * (4 * 8 ^ Mβ * Λc) ≤
          CΘ * Real.log p.N ^ (3 * (c + 3 * Cg)) := by
    intro t ht
    have hξ := (hH.stretch t (hJsub ht)).1
    obtain ⟨hA, -, hB⟩ := hΘ p hpβ hNΘ hlog R l hl Λc hΛc0 hΛcb _ _ _ _ rfl rfl rfl rfl t hξ
    exact ⟨hA, hB⟩
  have hi1 : i + 1 ≤ m0β + 1 := by rw [← hm0]; omega
  have hMcast : (p.M : ℝ) = (Mβ : ℝ) := by rw [hM]
  have hCntM1 : Cnt ≤ M1 := by rw [hM1, ← hMcast]; exact hCntM
  have hrowG : ∀ a ≤ i + 1, Layer.rowG c a ≤ cpow := by
    intro a ha
    rw [hcpow]; unfold Layer.rowG
    exact pow_le_pow_right₀ (by linarith) (by nlinarith [ha, hi1])
  have hrowG0 : ∀ a, 0 ≤ Layer.rowG c a := fun a ↦ by unfold Layer.rowG; positivity
  have hRcPow : ∀ a ≤ i + 1,
      (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) ^ a ≤
      κpow * (L + bbar * B.sigma κ) ^ a := fun a ha ↦ by
    rw [hκpow]
    exact timeRows_nodeColumn_ring_s_unq_4_aux_RcPow g c L (bbar * B.sigma κ) _ hc0 hLb rfl m0β
     a (ha.trans hi1)
  have hRc0 : 0 ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) := by
    positivity
  have hcpow0 : 0 ≤ cpow := by rw [hcpow]; positivity
  have hCpar0 : 0 ≤ Cpar := le_trans hc0 (le_max_right _ _)
  have hCperp0 : 0 ≤ Cperp := le_trans (by positivity) (le_max_right _ _)
  have hKpar : Cpar * cpow * κpow * M1 ≤ Cv := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKperp : Cperp * cpow * κpow * M1 ≤ Cv := le_trans (le_max_right _ _) (le_max_left _ _)
  have hePar : Cpar ≤ Cv :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hePerp : Cperp ≤ Cv :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨hs1, hr1⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode h1
  obtain ⟨hs2, hr2⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode h2
  obtain ⟨hs3, hr3⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode h3
  obtain ⟨hs4, hr4⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode h4
  simp only [hM]
  refine ⟨hs1, hs2, hs3, hs4, fun a ha t ht ↦ ?_⟩
  have hξ := (hH.stretch t (hJsub ht)).1
  obtain ⟨hΘhalf, hΘΛ⟩ := hΘt t ht
  obtain ⟨hfoldPar, hfoldPerp⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_vringPkgFold g p K' Cg c hCg hc2 hlog hPg R
        Mβ l hl Cnt hCnt
    Λc _ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ))
      (by rw [hΛc]) rfl
    ag ag _ _ _ _ _ _ _ (by rw [hag]) (by rw [hag]) rfl rfl rfl rfl rfl rfl rfl a t hξ (henv1 t ht)
      hΘhalf hRc0 CΘ (3 * (c + 3 * Cg)) hCΘ0
    (by positivity) hΘΛ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlinv : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hlinv0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have closePar := timeRows_nodeColumn_ring_s_asm_3_aux_closeArith Cpar Cpar Cv cpow κpow M1 Cnt
      (Real.log p.N) (B.nu κ p.N)
    (envScale p R 1 t) p.N (L + bbar * B.sigma κ) (Layer.rowG c a) _ 1 1 a hCpar0 hKpar hePar hlog
      (henv1 t ht) hNpos hLb
    hcpow0 (hrowG0 a) (hrowG a ha) (pow_nonneg hRc0 a) (hRcPow a ha) hCnt hCntM1 zero_le_one le_rfl
  have closePerp := timeRows_nodeColumn_ring_s_asm_3_aux_closeArith Cperp Cperp Cv cpow κpow M1 Cnt
      (Real.log p.N) (B.nu κ p.N)
    (envScale p R 1 t) p.N (L + bbar * B.sigma κ) (Layer.rowG c a) _ ((l : ℝ)⁻¹) 2 a hCperp0 hKperp
      hePerp hlog (henv1 t ht)
    hNpos hLb hcpow0 (hrowG0 a) (hrowG a ha) (pow_nonneg hRc0 a) (hRcPow a ha) hCnt
      hCntM1 hlinv0 hlinv
  simp only [pow_one] at closePar
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hr1 a ha t ht).trans
        ((le_of_eq ?_).trans (hfoldPar.trans ((le_of_eq (by ring)).trans closePar)))
    simp only [pow_zero, mul_one]
  · refine (hr2 a ha t ht).trans
        ((le_of_eq ?_).trans (hfoldPar.trans ((le_of_eq (by ring)).trans closePar)))
    simp only [pow_zero, mul_one]
  · refine (hr3 a ha t ht).trans
        ((le_of_eq ?_).trans (hfoldPerp.trans ((le_of_eq (by ring)).trans closePerp)))
    simp only [pow_zero, mul_one]
  · refine (hr4 a ha t ht).trans
        ((le_of_eq ?_).trans (hfoldPerp.trans ((le_of_eq (by ring)).trans closePerp)))
    simp only [pow_zero, mul_one]

/-- Node time rows give smoothness and time-derivative bounds for the value and the first partial
derivatives at the node. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_jet01 {a b : ℝ} (hab : a < b) (g : ℝ → R2 → ℝ)
    (jm mt : ℕ) (hmt : 1 ≤ mt) (A : ℕ → ℕ → ℝ → ℝ)
    (h : Layer.NodeTimeRows (Icc a b) g jm mt A) (m : Fin 2) :
    ContDiffOn ℝ ∞ (fun s ↦ g s 0) (Icc a b) ∧ ContDiffOn ℝ ∞ (fun s ↦ pd m (g s) 0) (Icc a b) ∧
    ∀ j' ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j' (fun s ↦ g s 0) (Icc a b) t| ≤ A j' 0 t ∧
      |iteratedDerivWithin j' (fun s ↦ pd m (g s) 0) (Icc a b) t| ≤ A j' 1 t := by
  obtain ⟨⟨ρ, hρ, hsm⟩, hrows⟩ := h
  have hV : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hsl := fun L ↦ contDiffOn_iteratedPartialDeriv_jets g a b hab _ hV h0 hsm L
  refine ⟨?_, ?_, fun j' hj' t ht ↦ ⟨?_, ?_⟩⟩
  · have e : (fun s ↦ g s 0) = fun s ↦ Analysis.mixedPartial 0 0 (g s) 0 := by funext s; rfl
    rw [e]; exact (hsl []).2 0 0
  · fin_cases m
    · exact (hsl []).2 1 0
    · exact (hsl []).2 0 1
  · exact hrows [] (by simp) j' hj' t ht
  · have := hrows [m] (by simpa using hmt) j' hj' t ht
    simpa [timeRows_vring_s_pot_6_aux_pd] using this

/-- Folding the row constants into `c ^ ((m + 4)² + m + 5) lg ^ (...) R ^ j' E λ ^ mm`. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_fold (c lg E lam R : ℝ)
    (mβ j' mm : ℕ) (hc : 2 ≤ c)
    (hlg : 1 ≤ lg) (hE : 0 ≤ E) (hlam : 1 ≤ lam) (hR : 0 ≤ R)
    (hj : j' ≤ mβ + 2) (hmm : mm ≤ 1) :
    (c * lg ^ c * E) * (c * lg ^ c * lam) ^ mm * (Layer.rowG c j' * (c * R) ^ j') ≤
      c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * lg ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) * R ^ j' *
        E * lam ^ mm := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hlg0 : 0 ≤ lg := by linarith
  have hrow : Layer.rowG c j' ≤ c ^ ((mβ + 4) ^ 2) := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith [hj])
  have hcpow : c * c ^ mm * c ^ j' ≤ c ^ (mβ + 5) := by
    rw [← pow_succ', ← pow_add]; exact pow_le_pow_right₀ hc1 (by omega)
  have hC : c * c ^ mm * c ^ j' * Layer.rowG c j' ≤ c ^ ((mβ + 4) ^ 2 + (mβ + 5)) := by
    rw [pow_add, mul_comm (c ^ ((mβ + 4) ^ 2)) (c ^ (mβ + 5))]
    exact mul_le_mul hcpow hrow (by unfold Layer.rowG; positivity) (by positivity)
  have hlgpow : lg ^ c * (lg ^ c) ^ mm ≤ lg ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) := by
    have h1 : (lg ^ c) ^ mm ≤ lg ^ c := by
      interval_cases mm
      · simpa using Real.one_le_rpow hlg hc0
      · simp
    have h2 : lg ^ c * (lg ^ c) ^ mm ≤ lg ^ c * lg ^ c :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlg0 _)
    refine h2.trans ?_
    rw [← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlg
    have h3 : (2 : ℝ) * c ≤ c ^ 2 := by nlinarith
    have h4 : c ^ 2 ≤ c ^ ((mβ + 4) ^ 2 + (mβ + 5)) := pow_le_pow_right₀ hc1 (by nlinarith)
    linarith
  have e : (c * lg ^ c * E) * (c * lg ^ c * lam) ^ mm * (Layer.rowG c j' * (c * R) ^ j') =
      (c * c ^ mm * c ^ j' * Layer.rowG c j') * (lg ^ c * (lg ^ c) ^ mm) *
        (R ^ j' * E * lam ^ mm) := by
    ring
  rw [e]
  have hX : 0 ≤ R ^ j' * E * lam ^ mm := by positivity
  calc (c * c ^ mm * c ^ j' * Layer.rowG c j') * (lg ^ c * (lg ^ c) ^ mm) * (R ^ j' * E * lam ^ mm)
      ≤ c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * lg ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
        (R ^ j' * E * lam ^ mm) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul hC hlgpow (by positivity) (by positivity)
    _ = _ := by ring

/-- Jets of the pieces at the node: the `a`-th time derivatives of the swirl envelopes and of their
first derivatives at the node are at most `C (log N) ^ C (L + b σ) ^ a envScale 1`. -/
theorem timeRows_nodeColumn_ring_s_unq_1_aux_pieceJets (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l₂ : ℕ) (q' m : Fin 2),
        (ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev n).om.g l₂ q' s 0) (Icc t₁ B.τ) ∧
          ContDiffOn ℝ ∞ (fun s ↦ pd m ((piece Pr p R Nprev n).om.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
          ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
            |iteratedDerivWithin a (fun s ↦ (piece Pr p R Nprev n).om.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
                |B.nu κ p.N * l₂| * (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^
                    a * envScale p R 1 t) ∧
              |iteratedDerivWithin a (fun s ↦ pd m ((piece Pr p R Nprev n).om.g l₂ q' s) 0)
                  (Icc t₁ B.τ) t| ≤
                |B.nu κ p.N * l₂| * (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^
                    a * envScale p R 1 t)) ∧
        (ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev n).th.g l₂ q' s 0) (Icc t₁ B.τ) ∧
          ContDiffOn ℝ ∞ (fun s ↦ pd m ((piece Pr p R Nprev n).th.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
          ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
            |iteratedDerivWithin a (fun s ↦ (piece Pr p R Nprev n).th.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
                C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ∧
              |iteratedDerivWithin a (fun s ↦ pd m ((piece Pr p R Nprev n).th.g l₂ q' s) 0)
                  (Icc t₁ B.τ) t| ≤
                C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨c, hc2, Nc, _, hpc⟩ := nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by linarith
  refine ⟨c ^ ((mβ + 4) ^ 2 + (mβ + 5)), one_le_pow₀ hc1, max Nc (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi _ t₁ bbar ht₁ ht₁τ hamp n hn hnM l₂ q' m
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hm0 : p.m0 = mβ := by rw [(Layer.layerParams_orders p).1, hpβ, hmβ]
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  have hJ : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := fun s hs ↦ ⟨ht₁in.trans hs.1, hs.2⟩
  have hPL : K.P ≤ L := hBT.planar.P_le
  obtain ⟨hσ0, -⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    nlinarith [norm_nonneg (iteratedDerivWithin 0 (fun s ↦
        Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) t₁)]
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by nlinarith
  have hgr : ∀ t ∈ Icc t₁ B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t (hJ ht)).1
  have hE0 : ∀ n' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R n' t := fun n' t ht ↦ by
    unfold envScale; have := hgr t ht
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hEmono : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ B.τ, envScale p R n' t ≤ envScale p R 1 t := by
    intro n' hn' t ht
    unfold envScale
    have h1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [h1, mul_one]
    have h2 : p.N ^ (-(p.β * ((n' : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
      have : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
      have := p.β_pos; nlinarith
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    have h3 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hgr t ht) hθs.le
    nlinarith
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow
    exact Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
     (by have := p.β_pos; positivity)
  have hbud : 1 ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := by omega
  obtain ⟨⟨hth, hom⟩, href⟩ :=
    hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM l₂ q' 1 hbud
  have hfold : ∀ (E lam : ℝ) (a mm : ℕ), 0 ≤ E → 1 ≤ lam → a ≤ i + 1 → mm ≤ 1 →
      (c * Real.log p.N ^ c * E) * (c * Real.log p.N ^ c * lam) ^ mm *
        (Layer.rowG c a * (c * (L + bbar * B.sigma κ)) ^ a) ≤
        c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
          (L + bbar * B.sigma κ) ^ a * E * lam ^ mm :=
    fun E lam a mm hE hl ha hmm ↦
      timeRows_nodeColumn_ring_s_unq_1_aux_fold c _ E lam _ mβ a mm hc2 hlg hE hl hR0 (by omega) hmm
  have hRHS0 : ∀ (a : ℕ) t, t ∈ Icc t₁ B.τ →
      0 ≤ c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
        (L + bbar * B.sigma κ) ^ a *
        envScale p R 1 t := fun a t ht ↦ by have := hE0 1 t ht; positivity
  obtain ⟨hvO, hgO, hrO⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_jet01 ht₁τ _ _ 1 le_rfl _ hom m
  obtain ⟨hvT, hgT, hrT⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_jet01 ht₁τ _ _ 1 le_rfl _ hth m
  have hval : ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      (c * Real.log p.N ^ c * envScale p R n t) * (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ 0 *
          (Layer.rowG c a * (c * (L + bbar * B.sigma κ)) ^ a) ≤
        c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
          (L + bbar * B.sigma κ) ^ a *
          envScale p R 1 t := by
    intro a ha t ht
    refine (hfold _ _ a 0 (hE0 n t ht) hlam1 ha (by norm_num)).trans ?_
    rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (hEmono n hn t ht) (by positivity)
  by_cases hn1 : n = 1
  · subst hn1
    have hzO : (fun s ↦ pd m ((piece Pr p R Nprev 1).om.g l₂ q' s) 0) = fun _ ↦ (0 : ℝ) := by
      funext s; exact (node_column_ring_s_for_2_aux_flat1 Pr p R Nprev s l₂ q' m).2.1
    have hzT : (fun s ↦ pd m ((piece Pr p R Nprev 1).th.g l₂ q' s) 0) = fun _ ↦ (0 : ℝ) := by
      funext s; exact (node_column_ring_s_for_2_aux_flat1 Pr p R Nprev s l₂ q' m).1
    have hz0 : ∀ a t, |iteratedDerivWithin a (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t| = 0 := by
      norm_num
    refine ⟨⟨hvO, by rw [hzO]; exact contDiffOn_const, fun a ha t ht ↦ ⟨?_, ?_⟩⟩,
      ⟨hvT, by rw [hzT]; exact contDiffOn_const, fun a ha t ht ↦ ⟨?_, ?_⟩⟩⟩
    · exact ((hrO a ha t ht).1).trans (mul_le_mul_of_nonneg_left (hval a ha t ht) (abs_nonneg _))
    · rw [hzO, hz0]; exact mul_nonneg (abs_nonneg _) (hRHS0 a t ht)
    · exact ((hrT a ha t ht).1).trans (hval a ha t ht)
    · rw [hzT, hz0]; exact hRHS0 a t ht
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨hthR, homR⟩ := href hn2
    obtain ⟨-, -, hrOR⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_jet01 ht₁τ _ _ (min 1 1)
        (by norm_num) _ homR m
    obtain ⟨-, -, hrTR⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_jet01 ht₁τ _ _ (min 1 1)
        (by norm_num) _ hthR m
    have hcancel : p.N ^ (-(2 * p.β)) * Layer.lamPow p 1 ^ 1 = 1 := by
      unfold Layer.lamPow
      rw [pow_one, ← Real.rpow_add hNpos]; norm_num
    have hgrad : ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ 1 *
            (Layer.rowG c a * (c * (L + bbar * B.sigma κ)) ^ a) ≤
          c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
            (L + bbar * B.sigma κ) ^ a *
            envScale p R 1 t := by
      intro a ha t ht
      have hE' : 0 ≤ envScale p R (n - 1) t * p.N ^ (-(2 * p.β)) :=
        mul_nonneg (hE0 _ t ht) (Real.rpow_nonneg hNpos.le _)
      refine (hfold _ _ a 1 hE' hlam1 ha le_rfl).trans ?_
      have e : c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
          (L + bbar * B.sigma κ) ^ a *
          (envScale p R (n - 1) t * p.N ^ (-(2 * p.β))) * Layer.lamPow p 1 ^ 1 =
          c ^ ((mβ + 4) ^ 2 + (mβ + 5)) * Real.log p.N ^ (c ^ ((mβ + 4) ^ 2 + (mβ + 5))) *
            (L + bbar * B.sigma κ) ^ a *
          envScale p R (n - 1) t * (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1 ^ 1) := by ring
      rw [e, hcancel, mul_one]
      exact mul_le_mul_of_nonneg_left (hEmono (n - 1) (by omega) t ht) (by positivity)
    refine ⟨⟨hvO, hgO, fun a ha t ht ↦ ⟨?_, ?_⟩⟩, ⟨hvT, hgT, fun a ha t ht ↦ ⟨?_, ?_⟩⟩⟩
    · exact ((hrO a ha t ht).1).trans (mul_le_mul_of_nonneg_left (hval a ha t ht) (abs_nonneg _))
    · exact ((hrOR a ha t ht).2).trans (mul_le_mul_of_nonneg_left (hgrad a ha t ht) (abs_nonneg _))
    · exact ((hrT a ha t ht).1).trans (hval a ha t ht)
    · exact ((hrTR a ha t ht).2).trans (hgrad a ha t ht)

/-- Node time rows imply differentiability at the node at every time. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_sliceDiff0 {a b : ℝ} (hab : a < b)
    (g : ℝ → R2 → ℝ)
    (jm mt : ℕ) (A : ℕ → ℕ → ℝ → ℝ)
    (h : Layer.NodeTimeRows (Icc a b) g jm mt A) : ∀ s ∈ Icc a b, DifferentiableAt ℝ (g s) 0 := by
  obtain ⟨⟨ρ, hρ, hsm⟩, -⟩ := h
  intro s hs
  exact ((Kit.fderiv_slice_contDiffOn_open g a b hab _ Metric.isOpen_ball hsm).1 s hs 0
      (Metric.mem_ball_self hρ)).differentiableAt

/-- Time rows of a sum of `cnt` functions with a common bound: `cnt F`. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_sumRows {a b : ℝ} (hab : a < b) (cnt : ℕ)
    (f : ℕ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (jm : ℕ)
    (hC : ∀ i ∈ Finset.range cnt, ContDiffOn ℝ ∞ (f i) (Icc a b))
    (hr : ∀ i ∈ Finset.range cnt, ∀ a' ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin a' (f i) (Icc a b) t| ≤ F a' t) :
    ContDiffOn ℝ ∞ (fun s ↦ ∑ i ∈ Finset.range cnt, f i s) (Icc a b) ∧
      ∀ a' ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin a' (fun s ↦ ∑ i ∈ Finset.range cnt, f i s)
        (Icc a b) t| ≤ cnt * F a' t := by
  refine ⟨ContDiffOn.sum fun i hi ↦ hC i hi, fun a' ha' t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_sum (f := f) ht (uniqueDiffOn_Icc hab) (fun i hi ↦
      ((hC i hi) t ht).of_le (by exact_mod_cast le_top))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_sum fun i hi ↦ hr i hi a' ha' t ht
  refine this.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The same node jets for the sums of the pieces. -/
theorem timeRows_nodeColumn_ring_s_unq_1_aux_sumToJets (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ cnt ≤ j, ∀ (l₂ : ℕ) (q' m : Fin 2),
        (ContDiffOn ℝ ∞ (fun s ↦ (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s 0)
          (Icc t₁ B.τ) ∧
          ContDiffOn ℝ ∞ (fun s ↦
            pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
          ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
            |iteratedDerivWithin a (fun s ↦
                (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
                |B.nu κ p.N * l₂| * (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^
                    a * envScale p R 1 t) ∧
              |iteratedDerivWithin a (fun s ↦
                  pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s) 0)
                  (Icc t₁ B.τ) t| ≤
                |B.nu κ p.N * l₂| * (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^
                    a * envScale p R 1 t)) ∧
        (ContDiffOn ℝ ∞ (fun s ↦ (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s 0)
                    (Icc t₁ B.τ) ∧
          ContDiffOn ℝ ∞ (fun s ↦
                    pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s) 0)
                    (Icc t₁ B.τ) ∧
          ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
            |iteratedDerivWithin a (fun s ↦
                (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
                C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ∧
              |iteratedDerivWithin a (fun s ↦
                  pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s) 0)
                  (Icc t₁ B.τ) t| ≤
                C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨C1, hC1, N1, hP⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_pieceJets g Pr β Cg hCg
  obtain ⟨c, _, Nc, _, hpc⟩ := nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨((Mβ : ℝ) + 1) * C1, by nlinarith [(Nat.cast_nonneg Mβ : (0 : ℝ) ≤ Mβ)],
      max (max N1 Nc) (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j _ hjM cnt hcnt l₂ q' m
  have hN1 : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNc : Nc ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hM : p.M = Mβ := by rw [(Layer.layerParams_orders p).2.1, hpβ, hMβ]
  have hcntM : (cnt : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : cnt ≤ Mβ := by omega
    have : (cnt : ℝ) ≤ Mβ := by exact_mod_cast this
    linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hpiece := fun n (hn : 1 ≤ n) (hnM : n ≤ p.M) ↦
      hP p hpβ hN1 R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp n hn hnM l₂ q' m
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  set G : ℕ → ℝ → R2 → ℝ := fun n s x ↦
    if l₂ ≤ (piece Pr p R Nprev (n + 1)).om.L then
      (piece Pr p R Nprev (n + 1)).om.g l₂ q' s x else 0 with hG
  set GT : ℕ → ℝ → R2 → ℝ := fun n s x ↦
    if l₂ ≤ (piece Pr p R Nprev (n + 1)).th.L then
      (piece Pr p R Nprev (n + 1)).th.g l₂ q' s x else 0 with hGT
  have hsumO : ∀ s x, (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s x =
      ∑ n ∈ Finset.range cnt, G n s x := by
    intro s x
    have h :=
      (Layer.pres2_sum_coef (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) l₂ q' s x cnt).2
    rw [show sumTo (pieceFam Pr p R Nprev j) cnt =
        Layer.Pres2.sum (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) cnt from rfl, h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    rw [(hstab (n + 1)).1 hnj, hG]; rfl
  have hsumT : ∀ s x, (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s x =
      ∑ n ∈ Finset.range cnt, GT n s x := by
    intro s x
    have h :=
      (Layer.pres2_sum_coef (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) l₂ q' s x cnt).1
    rw [show sumTo (pieceFam Pr p R Nprev j) cnt =
        Layer.Pres2.sum (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) cnt from rfl, h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    rw [(hstab (n + 1)).1 hnj, hGT]; rfl
  have hlgC : Real.log p.N ^ C1 ≤ Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) :=
    Real.rpow_le_rpow_of_exponent_le hlg (by nlinarith [(Nat.cast_nonneg Mβ : (0 : ℝ) ≤ Mβ)])
  have hfin : ∀ X : ℝ, 0 ≤ X → (cnt : ℝ) * (C1 * Real.log p.N ^ C1 * X) ≤
      ((Mβ : ℝ) + 1) * C1 * Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) * X := by
    intro X hX
    have h1 : (cnt : ℝ) * (C1 * Real.log p.N ^ C1 * X) ≤
        ((Mβ : ℝ) + 1) * (C1 * Real.log p.N ^ C1 * X) :=
      mul_le_mul_of_nonneg_right hcntM
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hX)
    refine h1.trans ?_
    have hM0 : 0 ≤ ((Mβ : ℝ) + 1) * C1 * X :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hX
    have h2 := mul_le_mul_of_nonneg_left hlgC hM0
    nlinarith [h2]
  have hsum := fun n (hn : n ∈ Finset.range cnt) ↦ by
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    exact hpiece (n + 1) (by omega) (hnj.trans hjM)
  have hdiff := fun n (hn : n ∈ Finset.range cnt) ↦ by
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    have hbud : 1 ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) := by omega
    exact (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
        (hnj.trans hjM) l₂ q' 1 hbud).1
  have hGO : ∀ n ∈ Finset.range cnt,
      ContDiffOn ℝ ∞ (fun s ↦ G n s 0) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ pd m (G n s) 0) (Icc t₁ B.τ) ∧
      (∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ G n s 0) (Icc t₁ B.τ) t| ≤
            |B.nu κ p.N * l₂| * (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^
                a * envScale p R 1 t) ∧
          |iteratedDerivWithin a (fun s ↦ pd m (G n s) 0) (Icc t₁ B.τ) t| ≤
            |B.nu κ p.N * l₂| * (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^
                a * envScale p R 1 t)) ∧
      ∀ s ∈ Icc t₁ B.τ, DifferentiableAt ℝ (G n s) 0 := by
    intro n hn
    obtain ⟨⟨hvO, hgO, hrO⟩, -⟩ := hsum n hn
    by_cases hl : l₂ ≤ (piece Pr p R Nprev (n + 1)).om.L
    · have e : G n = fun s x ↦ (piece Pr p R Nprev (n + 1)).om.g l₂ q' s x := by
        funext s x; simp [hG, hl]
      rw [e]
      exact ⟨hvO, hgO, hrO, fun s hs ↦
          timeRows_nodeColumn_ring_s_unq_1_aux_sliceDiff0 ht₁τ _ _ _ _ (hdiff n hn).2 s hs⟩
    · have e : G n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hG, hl]
      rw [e]
      have hz : ∀ a t, |iteratedDerivWithin a (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t| = 0 := by
        norm_num
      have hpd0 : (fun _ : ℝ ↦ pd m (fun _ : R2 ↦ (0 : ℝ)) 0) = fun _ ↦ 0 := by funext _; simp [pd]
      refine ⟨contDiffOn_const, by rw [hpd0]; exact contDiffOn_const, fun a ha t ht ↦
          ⟨?_, ?_⟩, fun s _ ↦ differentiableAt_const _⟩
      · rw [hz]; exact (abs_nonneg _).trans (hrO a ha t ht).1
      · rw [hpd0, hz]; exact (abs_nonneg _).trans (hrO a ha t ht).1
  have hGTd : ∀ n ∈ Finset.range cnt,
      ContDiffOn ℝ ∞ (fun s ↦ GT n s 0) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ pd m (GT n s) 0) (Icc t₁ B.τ) ∧
      (∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ GT n s 0) (Icc t₁ B.τ) t| ≤
            C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ∧
          |iteratedDerivWithin a (fun s ↦ pd m (GT n s) 0) (Icc t₁ B.τ) t| ≤
            C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) ∧
      ∀ s ∈ Icc t₁ B.τ, DifferentiableAt ℝ (GT n s) 0 := by
    intro n hn
    obtain ⟨-, ⟨hvT, hgT, hrT⟩⟩ := hsum n hn
    by_cases hl : l₂ ≤ (piece Pr p R Nprev (n + 1)).th.L
    · have e : GT n = fun s x ↦ (piece Pr p R Nprev (n + 1)).th.g l₂ q' s x := by
        funext s x; simp [hGT, hl]
      rw [e]
      exact ⟨hvT, hgT, hrT, fun s hs ↦
          timeRows_nodeColumn_ring_s_unq_1_aux_sliceDiff0 ht₁τ _ _ _ _ (hdiff n hn).1 s hs⟩
    · have e : GT n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hGT, hl]
      rw [e]
      have hz : ∀ a t, |iteratedDerivWithin a (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t| = 0 := by
        norm_num
      have hpd0 : (fun _ : ℝ ↦ pd m (fun _ : R2 ↦ (0 : ℝ)) 0) = fun _ ↦ 0 := by funext _; simp [pd]
      refine ⟨contDiffOn_const, by rw [hpd0]; exact contDiffOn_const, fun a ha t ht ↦
          ⟨?_, ?_⟩, fun s _ ↦ differentiableAt_const _⟩
      · rw [hz]; exact (abs_nonneg _).trans (hrT a ha t ht).1
      · rw [hpd0, hz]; exact (abs_nonneg _).trans (hrT a ha t ht).1
  have hpdO : ∀ s ∈ Icc t₁ B.τ, pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s) 0 =
      ∑ n ∈ Finset.range cnt, pd m (G n s) 0 := by
    intro s hs
    have hfunO : (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s = fun x ↦
        ∑ n ∈ Finset.range cnt, G n s x :=
      funext (hsumO s)
    rw [hfunO]
    change fderiv ℝ (fun x ↦ ∑ n ∈ Finset.range cnt, G n s x) 0 (e m) = ∑ n ∈ Finset.range cnt,
        fderiv ℝ (G n s) 0 (e m)
    rw [fderiv_fun_sum fun n hn ↦ (hGO n hn).2.2.2 s hs, sum_apply]
  have hpdT : ∀ s ∈ Icc t₁ B.τ, pd m ((sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s) 0 =
      ∑ n ∈ Finset.range cnt, pd m (GT n s) 0 := by
    intro s hs
    have hfunT : (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s = fun x ↦
        ∑ n ∈ Finset.range cnt, GT n s x :=
      funext (hsumT s)
    rw [hfunT]
    change fderiv ℝ (fun x ↦ ∑ n ∈ Finset.range cnt, GT n s x) 0 (e m) = ∑ n ∈ Finset.range cnt,
        fderiv ℝ (GT n s) 0 (e m)
    rw [fderiv_fun_sum fun n hn ↦ (hGTd n hn).2.2.2 s hs, sum_apply]
  have hvalO : (fun s ↦ (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₂ q' s 0) = fun s ↦
      ∑ n ∈ Finset.range cnt, G n s 0 :=
    funext fun s ↦ hsumO s 0
  have hvalT : (fun s ↦ (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₂ q' s 0) = fun s ↦
      ∑ n ∈ Finset.range cnt, GT n s 0 :=
    funext fun s ↦ hsumT s 0
  obtain ⟨hcvO, hrvO⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumRows ht₁τ cnt (fun n s ↦ G n s 0) _
      (i + 1) (fun n hn ↦ (hGO n hn).1) (fun n hn a ha t ht ↦ ((hGO n hn).2.2.1 a ha t ht).1)
  obtain ⟨hcgO, hrgO⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumRows ht₁τ cnt
      (fun n s ↦ pd m (G n s) 0) _ (i + 1) (fun n hn ↦ (hGO n hn).2.1) (fun n hn a ha t ht ↦
        ((hGO n hn).2.2.1 a ha t ht).2)
  obtain ⟨hcvT, hrvT⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumRows ht₁τ cnt (fun n s ↦ GT n s 0)
      _ (i + 1) (fun n hn ↦ (hGTd n hn).1) (fun n hn a ha t ht ↦ ((hGTd n hn).2.2.1 a ha t ht).1)
  obtain ⟨hcgT, hrgT⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumRows ht₁τ cnt
      (fun n s ↦ pd m (GT n s) 0) _ (i + 1) (fun n hn ↦ (hGTd n hn).2.1) (fun n hn a ha t ht ↦
        ((hGTd n hn).2.2.1 a ha t ht).2)
  have hG' := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG'.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  obtain ⟨hσ0, -⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG'
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    nlinarith [norm_nonneg (iteratedDerivWithin 0 (fun s ↦
        Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) t₁)]
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by
    have : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hPL
    positivity
  have hX0 : ∀ (a : ℕ) t, t ∈ Icc t₁ B.τ → 0 ≤ (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
    intro a t ht
    have hgr : 0 ≤ R.growth t := (hA t ⟨ht₁in.trans ht.1, ht.2⟩).1
    have hE : 0 ≤ envScale p R 1 t := by
      unfold envScale
      have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
      positivity
    positivity
  have eO : ∀ (a : ℕ) t, |B.nu κ p.N * l₂| *
      (((Mβ : ℝ) + 1) * C1 * Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) * (L + bbar * B.sigma κ) ^
        a * envScale p R 1 t)
      = |B.nu κ p.N * l₂| * (((Mβ : ℝ) + 1) * C1 * Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) *
        ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t)) := by
    intro a t; ring
  have stepO : ∀ a t, t ∈ Icc t₁ B.τ →
      (cnt : ℝ) * (|B.nu κ p.N * l₂| *
        (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t)) ≤
        |B.nu κ p.N * l₂| * (((Mβ : ℝ) + 1) * C1 * Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) *
            (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by
    intro a t ht
    rw [eO]
    have h := hfin _ (hX0 a t ht)
    have e1 :
        (cnt : ℝ) * (|B.nu κ p.N * l₂| *
          (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t)) =
        |B.nu κ p.N * l₂| * ((cnt : ℝ) *
            (C1 * Real.log p.N ^ C1 * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t))) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have stepT : ∀ a t, t ∈ Icc t₁ B.τ →
      (cnt : ℝ) * (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) ≤
        ((Mβ : ℝ) + 1) * C1 * Real.log p.N ^ (((Mβ : ℝ) + 1) * C1) * (L + bbar * B.sigma κ) ^ a *
          envScale p R 1 t := by
    intro a t ht
    have h := hfin _ (hX0 a t ht)
    have e1 : (cnt : ℝ) * (C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t) =
        (cnt : ℝ) * (C1 * Real.log p.N ^ C1 * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t)) := by
          ring
    rw [e1]; refine h.trans (le_of_eq ?_); ring
  refine ⟨⟨by rw [hvalO]; exact hcvO, hcgO.congr (fun s hs ↦ hpdO s hs), fun a ha t ht ↦ ⟨?_, ?_⟩⟩,
    ⟨by rw [hvalT]; exact hcvT, hcgT.congr (fun s hs ↦ hpdT s hs), fun a ha t ht ↦ ⟨?_, ?_⟩⟩⟩
  · rw [hvalO]; exact (hrvO a ha t ht).trans (stepO a t ht)
  · rw [iteratedDerivWithin_congr (fun s hs ↦ hpdO s hs) ht]; exact (hrgO a ha t ht).trans
        (stepO a t ht)
  · rw [hvalT]; exact (hrvT a ha t ht).trans (stepT a t ht)
  · rw [iteratedDerivWithin_congr (fun s hs ↦ hpdT s hs) ht]; exact (hrgT a ha t ht).trans
        (stepT a t ht)

end Layer
end Ring
end EulerBlowup
