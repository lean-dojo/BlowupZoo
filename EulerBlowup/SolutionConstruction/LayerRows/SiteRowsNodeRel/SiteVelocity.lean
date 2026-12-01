/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates
import EulerBlowup.Steering.TimeRows
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsNodeRel.NodeODE

/-!
# Weighted bounds on the site velocity

Helpers for `siteRows_of_nodeRows_ring`. A sum of velocities has a weighted bound from the sums of
their rows (`siteRows_of_nodeRows_ring_s_unq_1_aux_siteVelBdd`). The layer and base velocities
have time rows near the centre on each stage (`siteRows_of_nodeRows_ring_s_tr_5_aux_layerRows`,
`siteRows_of_nodeRows_ring_s_tr_5_aux_baseRows`), the centre velocities of the younger layers have
weighted bounds (`siteRows_of_nodeRows_ring_s_tr_5_aux_velW`), and the velocity difference bound
needed by the bootstrap holds (`siteRows_of_nodeRows_ring_s_tr_5_aux_hDbridge`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The weighted bound of a sum of velocities from the sums of their rows. -/
private theorem siteRows_of_nodeRows_ring_s_unq_1_aux_siteVelBdd {a b Tstar : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a)
    (hbT : b ≤ Tstar) (n : ℕ) (I : Finset ℕ)
    (u : ℕ → ℝ → R2) (tIn : ℕ → ℝ) (htIn : ∀ i ∈ I, tIn i ≤ a) (Ls Lv : ℕ → ℝ)
    (hrows : ∀ i ∈ I, ∀ j' ≤ n, ∀ t ∈ Ico 0 Tstar, tIn i < t →
      ‖iteratedDerivWithin j' (u i) (Ici 0) t‖ ≤ Ls i ^ j' * Lv i)
    (hsm : ∀ i ∈ I, ContDiffOn ℝ ∞ (u i) (Icc a b)) (Vb : ℝ) (W : ℕ → ℝ)
    (hsum : ∀ l ≤ n, ∑ i ∈ I, Ls i ^ l * Lv i ≤ Vb * W l) :
    ∀ c : Fin 2, Kit.Weight.Bdd Vb W n (fun s ↦ ∑ i ∈ I, u i s c) (Icc a b) := by
  exact siteRows_of_nodeRows_ring_s_tr_5_aux_siteVelBddLoc hab ha0 n I u Ls Lv
    (fun i hi j' hj' t ht ↦ hrows i hi j' hj' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by linarith [htIn i hi, ht.1]))
    hsm Vb W hsum

/-- Weighted bounds restrict to a subinterval. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_bddRestrict {a₀ a b F : ℝ} {W : ℕ → ℝ} {n : ℕ}
    {f : ℝ → ℝ} (h₀ : a₀ ≤ a) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b)) (h : Kit.Weight.Bdd F W n f (Icc a₀ b)) :
      Kit.Weight.Bdd F W n f (Icc a b) := by
  intro m hm x hx
  rw [iteratedDerivWithin_Icc_subset hab h₀ le_rfl hf hx]
  exact h m hm x ⟨h₀.trans hx.1, hx.2⟩

/-- The velocity difference bound `A δ` required by
`siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelB`: the steering velocity and the older layer
velocities evaluated at the node minus their values at the centre have weighted bound `A δ` whenever
`nodeRel` has weighted bound `δ`. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_hDbridge (T : Tower.TowerData g κc Pr)
    (n d : ℕ) (hd : d ≤ 1)
    (aL : ℕ → ℕ → ℝ) (haL : ∀ k l, 1 ≤ k → l ≤ k + 1 → T.pl.t k ≤ aL k l ∧ aL k l < T.pl.t (k + 1))
    (W : ℕ → ℕ → ℕ → ℝ) (Kw : ℝ) (hKw : 1 ≤ Kw)
    (hW : ∀ k l, 1 ≤ k → l ≤ k + 1 → Kit.Weight.SubMult Kw (W l k))
    (hW1 : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m, 1 ≤ W l k m)
    (Wmax : ℕ → ℝ) (hWmax : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m ≤ n, W l k m ≤ Wmax l)
    (hstV : ∀ k, 1 ≤ k → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ univ))
    (AS : ℕ → ℕ → ℝ) (hAS0 : ∀ p kk, 0 ≤ AS p kk)
    (hAS : ∀ k, 1 ≤ k → ∀ c c' : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      Analysis.cnorm kk (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (AS p kk))
    (hxcC : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))))
    (Np : ℝ) (hNp0 : 0 ≤ Np)
    (hNp : ∀ k, 1 ≤ k → ∀ q, 1 ≤ q → q ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np)
    (hFsm : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)))
    (AF : ℕ → ℕ → ℕ → ℝ) (hAF0 : ∀ i p kk, 0 ≤ AF i p kk)
    (hAF : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ n + 2,
      ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk
        (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (AF i p kk))
    (Gb : ℕ → ℕ → ℝ)
    (hGb : ∀ k, 1 ≤ k → ∀ l ≤ k + d, ∀ i < l, ∀ c c' : Fin 2,
      Kit.Weight.Bdd (Gb i l) (W l k) n (fun s ↦ (SolutionConstruction.Reg.siteD T.pl i s) (e c') c)
        (Icc (aL k l) (T.pl.t (k + 1))))
    (hyC : ∀ k l, 1 ≤ k → l ≤ k + 1 →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.t k) (T.pl.t (k + 1))))
    (hysmall : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖T.nodeRel l s‖ ≤ g.r₀ / 20) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c : Fin 2, Kit.Weight.Bdd δ (W l k) j (fun s ↦ T.nodeRel l s c)
        (Icc (aL k l) (T.pl.t (k + 1)))) →
      ∀ c : Fin 2, Kit.Weight.Bdd
        ((Cr * (1 + Np + 2 * δ * Wmax l) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1), AS p q) +
          ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw *
            (Gb i l + Cr * (1 + 2 * δ * Wmax l) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
              ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)) * δ))) * δ)
        (W l k) j
        (fun s ↦ (T.vSt s (T.xc s + T.nodeRel l s) - T.vSt s (T.xc s)) c +
          ∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0) c) (Icc (aL k l)
            (T.pl.t (k + 1))) := by
  obtain ⟨Cr, hCr0, hcell⟩ := siteRows_of_nodeRows_ring_s_pot_12_aux_hDcell2 n
  refine ⟨Cr, hCr0, ?_⟩
  intro k hk l hld j hj δ hδ hyB c
  have hl : l ≤ k + 1 := hld.trans (by omega)
  obtain ⟨hta, hab⟩ := haL k l hk hl
  set a : ℝ := aL k l
  have hr := g.r₀_pos
  set ρ : ℝ := g.r₀ / 20 with hρ
  have hρ0 : 0 < ρ := by positivity
  set r0 : ℝ := 4 * g.r₀ / 5 with hr0
  have hr0pos : 0 < r0 := by positivity
  have h8ρ : 8 * (g.r₀ / 20) = r0 / 2 := by rw [hr0]; ring
  have hr016 : r0 / 16 = g.r₀ / 20 := by rw [hr0]; ring
  have hsub17 : Metric.ball (0 : R2) (r0 / 2) ⊆ Metric.ball (0 : R2) (17 * ρ / 2) :=
    Metric.ball_subset_ball (by rw [hr0, hρ]; linarith)
  have hBo : IsOpen (Metric.ball (0 : R2) (r0 / 2)) := Metric.isOpen_ball
  set S : Set ℝ := Icc a (T.pl.t (k + 1))
  have hSsub : S ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) := Icc_subset_Icc_left hta
  have hFsmS : ∀ i ≤ k, ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c)
        (S ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) :=
    fun i hik c ↦ (hFsm k hk i hik c).mono (prod_mono hSsub subset_rfl)
  have hsubD : ∀ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc (T.pl.t k) (T.pl.t (k + 1))) → ∀ p, ∀ t ∈ S,
      iteratedDerivWithin p f S t = iteratedDerivWithin p f (Icc (T.pl.t k) (T.pl.t (k + 1))) t :=
    fun f hf p t ht ↦ iteratedDerivWithin_Icc_subset hab hta le_rfl hf ht
  have hAFS : ∀ i ≤ k, ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ n + 2, ∀ t ∈ S,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c) S t) ≤ ENNReal.ofReal (AF i p kk) := by
    intro i hik c p hp kk hkk t ht
    have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c) S t)
        (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) := by
      intro x hx
      have hx' : x ∈ Metric.ball (0 : R2) (g.r₀ / 2) := Metric.ball_subset_ball (by linarith) hx
      exact hsubD _ ((hFsm k hk i hik c).comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, hx'⟩)) p t ht
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball heq kk]
    exact hAF k hk i hik c p hp kk hkk t (hSsub ht)
  have hstVS : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (S ×ˢ univ) :=
    fun c ↦ (hstV k hk c).mono (prod_mono hSsub le_rfl)
  have hASS : ∀ c c' : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ S,
      Analysis.cnorm kk (fun x ↦
        iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x) S t) ≤
        ENNReal.ofReal (AS p kk) := by
    intro c c' p hp kk hkk t ht
    have hpdS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (fun y ↦ T.vSt z.1 y c) z.2)
        (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ (univ : Set R2)) :=
      ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z ↦ T.vSt z.1 z.2 c) (hstV k hk c) c'
    have heq : (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x) S t) =
        (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) := by
      funext x
      exact hsubD _ (hpdS.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩)) p t ht
    rw [heq]; exact hAS k hk c c' p hp kk hkk t (hSsub ht)
  have hNpS : ∀ q, 1 ≤ q → q ≤ n → ∀ s ∈ S, ‖iteratedDerivWithin q T.xc S s‖ ≤ Np := by
    intro q hq1 hqn s hs
    have := iteratedDerivWithin_Icc_subset (f := T.xc)
        (i := q) hab hta le_rfl (hxcC k hk) hs
    rw [this]; exact hNp k hk q hq1 hqn s (hSsub hs)
  have hU : IsOpen (Metric.ball (0 : R2) (g.r₀ / 2)) := Metric.isOpen_ball
  have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ Metric.ball (0 : R2) (g.r₀ / 2) :=
    Metric.closedBall_subset_ball (by rw [hρ]; linarith)
  have hHad : ∀ (i : ℕ) (c : Fin 2), ∃ Ft : ℝ → R2 → ℝ, ∃ H : Fin 2 → ℝ → R2 → ℝ, i ≤ k →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (S ×ˢ univ) ∧
      (∀ s, ∀ x ∈ Metric.ball (0 : R2) (17 * ρ / 2), Ft s x = T.pl.uL i s x c) ∧
      (∀ c' s x, H c' s x = ∫ θ in (0 : ℝ)..1, ∂[c'] (Ft s) (θ • x)) ∧
      (∀ c', ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∂[c'] (Ft z.1) z.2) (S ×ˢ univ)) ∧
      (∀ c', ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H c' z.1 z.2) (S ×ˢ univ)) ∧
      (∀ s ∈ S, ∀ x ∈ Metric.ball (0 : R2) (8 * ρ), T.pl.uL i s x c - T.pl.uL i s 0 c =
        ∑ c' : Fin 2, x c' * H c' s x) ∧
      (∀ c', ∀ s ∈ S, H c' s 0 = ∂[c'] (fun x ↦ T.pl.uL i s x c) 0) := by
    intro i c
    by_cases hik : i ≤ k
    · obtain ⟨Ft, H, h1, h2, h3, h4, h5, h6, h7⟩ := siteRows_of_nodeRows_ring_s_asm_5_aux_hadamard
          hab _ hU ρ hρ0 hballU
        (fun s x ↦ T.pl.uL i s x c) (hFsmS i hik c)
      exact ⟨Ft, H, fun _ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun h ↦ absurd h hik⟩
  choose Ft H hHad' using hHad
  have hil : ∀ i ∈ Finset.range l, i ≤ k := fun i hi ↦ by have := Finset.mem_range.1 hi; omega
  have hgHsm : ∀ i ∈ Finset.range l, ∀ c' c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H i c c' z.1 z.2) (S ×ˢ Metric.ball (0 : R2) (r0 / 2)) :=
    fun i hi c' c ↦ ((hHad' i c (hil i hi)).2.2.2.2.1 c').mono (prod_mono le_rfl (subset_univ _))
  have hAH : ∀ i ∈ Finset.range l, ∀ c' c c'' : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ S,
      Analysis.cnormOn (Metric.ball (0 : R2) (r0 / 2)) kk
        (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c''] (H i c c' s) x) S t) ≤
          ENNReal.ofReal (AF i p (kk + 2)) := by
    intro i hi c' c c'' p hp kk hkk t ht
    obtain ⟨hFt, hagree, hHdef, hdFt, hHsm, -, -⟩ := hHad' i c (hil i hi)
    have e1 : (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c''] (H i c c' s) x) S t) =
        ∂[c''] (fun y ↦ iteratedDerivWithin p (fun s ↦ H i c c' s y) S t) := by
      funext x
      exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm _ _ hab (fun z ↦ H i c c' z.1 z.2)
          (hHsm c') c'' p t ht x
    rw [e1]
    refine (Evolution.cnormOn_partialDeriv_le kk _ c'').trans ?_
    have e2 : (fun y ↦ iteratedDerivWithin p (fun s ↦ H i c c' s y) S t) =
        fun y ↦ iteratedDerivWithin p (fun s ↦
          ∫ θ in (0 : ℝ)..1, ∂[c'] (Ft i c s) (θ • y)) S t := by
      cas
    rw [e2]
    refine ((siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows hab
        (fun s x ↦ ∂[c'] (Ft i c s) x) (hdFt c')).2
      (r0 / 2) (by positivity) p (kk + 1) t ht).trans ?_
    have e3 : (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (Ft i c s) x) S t) =
        ∂[c'] (fun y ↦ iteratedDerivWithin p (fun s ↦ Ft i c s y) S t) := by
      funext x
      exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm _ _ hab (fun z ↦ Ft i c z.1 z.2)
          hFt c' p t ht x
    rw [e3]
    refine (Evolution.cnormOn_partialDeriv_le (kk + 1) _ c').trans ?_
    have heq : EqOn (fun y ↦ iteratedDerivWithin p (fun s ↦ Ft i c s y) S t) (fun y ↦
        iteratedDerivWithin p (fun s ↦ T.pl.uL i s y c) S t)
        (Metric.ball (0 : R2) (r0 / 2)) := by
      intro y hy
      have hy' := hsub17 hy
      change iteratedDerivWithin p (fun s ↦ Ft i c s y) S t =
          iteratedDerivWithin p (fun s ↦ T.pl.uL i s y c) S t
      congr 1; funext s; exact hagree s y hy'
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hBo heq (kk + 1 + 1), ← h8ρ]
    exact hAFS i (hil i hi) c p hp (kk + 1 + 1) (by omega) t ht
  have hGb' : ∀ i ∈ Finset.range l, ∀ c' c : Fin 2,
      Kit.Weight.Bdd (Gb i l) (W l k) n (fun s ↦ H i c c' s 0) S := by
    intro i hi c' c
    obtain ⟨-, -, -, -, -, -, hH0⟩ := hHad' i c (hil i hi)
    refine fan_step_slow_aux_bdd_congr (hGb k hk l hld i (Finset.mem_range.1 hi) c c')
        (fun s hs ↦ ?_)
    rw [hH0 c' s hs]
    have hd : DifferentiableAt ℝ (T.pl.uL i s) 0 := by
      have hsl : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ T.pl.uL i s y q)
          (Metric.ball (0 : R2) (g.r₀ / 2)) := fun q ↦
        (hFsm k hk i (hil i hi) q).comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun y hy ↦ ⟨hSsub hs, hy⟩)
      rw [show T.pl.uL i s = fun y ↦ T.pl.uL i s y from rfl, differentiableAt_euclidean]
      exact fun q ↦ ((hsl q).differentiableOn (by simp)).differentiableAt
          (Metric.ball_mem_nhds _ (by positivity))
    have h1 : fderiv ℝ (fun y ↦ T.pl.uL i s y c) 0 =
        (EuclideanSpace.proj c).comp (fderiv ℝ (T.pl.uL i s) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt).fderiv
    change (SolutionConstruction.Reg.siteD T.pl i s) (e c') c =
        fderiv ℝ (fun y ↦ T.pl.uL i s y c) 0 (EuclideanSpace.single c' (1 : ℝ))
    rw [h1]; rfl
  have hmain := hcell hab (hW k l hk hl) hKw (hW1 k l hk hl) (Wmax l) (hWmax k l hk hl) r0 hr0pos
    (fun c s x ↦ T.vSt s x c) hstVS AS hAS0 hASS T.xc ((hxcC k hk).mono hSsub) Np hNp0 hNpS
    l (fun i c' c ↦ H i c c') hgHsm (fun i p kk ↦ AF i p (kk + 2)) (fun i p kk ↦ hAF0 i p _) hAH
      (fun i ↦ Gb i l) hGb'
    (T.nodeRel l) ((hyC k l hk hl).mono hSsub) (fun s hs ↦ by
      rw [hr016]; exact hysmall k l hk hl s (hSsub hs)) j hj δ hδ hyB c
  refine fan_step_slow_aux_bdd_congr hmain (fun s hs ↦ ?_)
  have hyball : T.nodeRel l s ∈ Metric.ball (0 : R2) (8 * ρ) := by
    rw [Metric.mem_ball, dist_zero_right]
    have := hysmall k l hk hl s (hSsub hs); rw [hρ]; linarith
  rw [PiLp.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [PiLp.sub_apply]
  exact ((hHad' i c (hil i hi)).2.2.2.2.2.1 s hs _ hyball).symm

/-- Time rows of the layer velocity `uL i` near the centre on each stage, from the layer time rows
and a uniform bound on the node rows. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_layerRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) :
    ∃ Crt : ℝ, 0 ≤ Crt ∧ ∀ (i : ℕ), 1 ≤ i → ∀ (L Ls Ls' Lv Lv' : ℝ), 0 ≤ L →
    LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n i L Ls Ls' Lv Lv' →
      ∀ (Nn : ℝ), 0 ≤ Nn →
      (∀ j', 1 ≤ j' → j' ≤ n → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn i < t →
        ‖iteratedDerivWithin j' (T.nodeRel i) (Ici (T.pl.tIn i)) t‖ ≤ Nn) →
      ∀ (k : ℕ), 1 ≤ k → i ≤ k → ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ n + 2,
        ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤
          ENNReal.ofReal (Crt * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
            CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
              (p' + (kk + q)) * L ^ p' *
              T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)) *
                (1 + Nn) ^ p) := by
  obtain ⟨Crt, hCrt0, hRT⟩ := rowTransportOn_ring n (n + 2)
  refine ⟨Crt, hCrt0, ?_⟩
  intro i hi1 L Ls Ls' Lv Lv' hL0 hrowsi Nn hNn hNrows k hk hik c p hp kk hkk t ht
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  set ρ : ℝ := g.r₀ / 20 with hρdef
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have htIn : T.pl.tIn i < a := hSF.t_strictMono (show i - 1 < k by omega)
  have htIn0 : 0 ≤ T.pl.tIn i := by
    rcases Nat.eq_or_lt_of_le hi1 with h | h
    · change 0 ≤ T.pl.t (i - 1); rw [← h]; simp [hSF.t_zero]
    · change 0 ≤ T.pl.t (i - 1); have := hSF.t_strictMono (show 0 < i - 1 by omega);
          rw [hSF.t_zero] at this; exact this.le
  have hb2 : bb < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  set V : Set R2 := Ring3D.halfPlane (g.r₀ / 2)
  set W : Set R2 := Metric.ball (0 : R2) (8 * ρ) with hWdef
  have hc1 : Continuous fun x : R2 ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hV : IsOpen V := isOpen_lt continuous_const hc1
  have hW : IsOpen W := Metric.isOpen_ball
  have hyC : ContDiffOn ℝ ∞ (T.nodeRel i) (Ici (T.pl.tIn i) ∩ Iio T.pl.Tstar) :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀ hχ T hΘ i htIn0
  have hyS : ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a bb) := hyC.mono fun s hs ↦
      ⟨htIn.le.trans hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hαS : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel i s) (Icc a bb) := hyS.neg
  obtain ⟨hd1, hd2⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_delta0 NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hysmall : ∀ s ∈ Icc a bb, ‖T.nodeRel i s‖ ≤ g.r₀ / 20 := by
    intro s hs
    have h1 := hd1 k hk i hi1 hik s ⟨htIn.le.trans hs.1, hs.2⟩
    have h2 := (le_min_iff.1 (hd2 i hi1).2.1).2
    have h3 := g.R₀_le
    linarith
  have hNa : ∀ l, 1 ≤ l → l ≤ n →
      ∀ t' ∈ Icc a bb, ‖iteratedDerivWithin l (fun s ↦ -T.nodeRel i s) (Icc a bb) t'‖ ≤ Nn := by
    intro l hl1 hln t' ht'
    rw [iteratedDerivWithin_fun_neg, norm_neg,
      timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.nodeRel i) htIn.le hab hbT hyC l t' ht']
    exact hNrows l hl1 hln t' ⟨ha0.le.trans ht'.1, lt_of_le_of_lt ht'.2 hbT⟩ (htIn.trans_le ht'.1)
  have hWV : ∀ s ∈ Icc a bb, ∀ x ∈ W, x + -T.nodeRel i s ∈ V := by
    intro s hs x hx
    change -(g.r₀ / 2) < (x + -T.nodeRel i s) 1
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ < 8 * ρ := by simpa [hWdef] using hx
    have h3 : |T.nodeRel i s 1| ≤ ‖T.nodeRel i s‖ := abs_apply_le_norm _ 1
    have h4 := hysmall s hs
    rw [PiLp.add_apply, PiLp.neg_apply]
    have := neg_abs_le (x 1); have := le_abs_self (T.nodeRel i s 1); rw [hρdef] at h2; linarith
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨-, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
    T hT hΘ i hi1 (k + 2) (by omega) (by omega)
  set f : ℝ → R2 → ℝ := fun s y ↦ T.pl.uL i s (T.nodeRel i s + y) c
  have hmapsV : ∀ s ∈ Icc a bb, ∀ y ∈ V, T.nodeRel i s + y ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro s hs y hy
    change -(3 * g.r₀ / 4) < (T.nodeRel i s + y) 1
    have hy' : -(g.r₀ / 2) < y 1 := hy
    have h3 : |T.nodeRel i s 1| ≤ ‖T.nodeRel i s‖ := abs_apply_le_norm _ 1
    have h4 := hysmall s hs
    rw [PiLp.add_apply]; have := neg_abs_le (T.nodeRel i s 1); linarith
  have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel i z.1 + z.2) : ℝ × R2))
      (Icc a bb ×ˢ V) :=
    contDiffOn_fst.prodMk
      ((hyS.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.1 hz).1)).add contDiffOn_snd)
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a bb ×ˢ V) := by
    have h := (hu c).comp hψ (fun z hz ↦
        ⟨((Set.mem_prod.1 hz).1.2.trans hb2.le : z.1 ≤ T.pl.t (k + 2)),
          hmapsV z.1 (Set.mem_prod.1 hz).1 z.2 (Set.mem_prod.1 hz).2⟩)
    refine h.congr ?_
    rintro ⟨s, y⟩ hz
    have hs : s ∈ Icc a bb := (Set.mem_prod.1 hz).1
    change f s y = (if T.pl.tIn i ≤ s then T.pl.uL i s (T.nodeRel i s + y) c else 0)
    rw [ite_eq_left (htIn.le.trans hs.1)]
  set A : ℕ → ℕ → ℝ := fun p' kk' ↦
      CfR Cr K hK χ₀ hχ T i (p' + kk') * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
      (p' + kk') * L ^ p' *
    T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) with hAdef
  have hCf0 : ∀ m', 0 ≤ CfR Cr K hK χ₀ hχ T i m' := fun m' ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β (max (Cr (T.pl.P i).β) 0)
          (le_max_right _ _) χ₀ hχ)).choose_spec.1 m').1
  have htI : a ∈ T.pl.I k := ⟨le_rfl, hab.le⟩
  obtain ⟨_, -, -, hAf4, -, -, -, hNe⟩ :=
    fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk i hi1 hik a htI
  have hN1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog0 : 0 ≤ Real.log (T.pl.N i) := Real.log_nonneg hN1
  have hν0 : 0 ≤ T.pl.nu i := by unfold TowerData.nu; have := hT.kpos; positivity
  have hθp : 0 ≤ (T.pl.P i).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
  have hA0 : ∀ p' kk', 0 ≤ A p' kk' := fun p' kk' ↦ by
    rw [hAdef]; simp only []
    have := hCf0 (p' + kk')
    have : 0 ≤ Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + kk') := Real.rpow_nonneg hlog0 _
    have : 0 ≤ T.pl.N i ^ ((p' + kk' : ℕ) : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hrowsV : ∀ p' ≤ n, ∀ kk' ≤ (n + 2) + n, ∀ t' ∈ Icc a bb,
      Analysis.cnormOn V kk' (fun y ↦ iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t') ≤
        ENNReal.ofReal (A p' kk') := by
    intro p' hp' kk' _ t' ht'
    have ht'0 : 0 < t' := ha0.trans_le ht'.1
    have ht'T : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 hbT
    have htIn' : T.pl.tIn i < t' := htIn.trans_le ht'.1
    have hEq : Set.EqOn (fun y ↦ iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t')
        (SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t') V := by
      intro y hy
      have hyAt : ContDiffAt ℝ ∞ (T.nodeRel i) t' :=
        hyC.contDiffAt (Filter.inter_mem (Ici_mem_nhds htIn') (Iio_mem_nhds ht'T))
      have hgAt : ContDiffAt ℝ ∞ (fun τ : ℝ ↦ ((τ, T.nodeRel i τ + y) : ℝ × R2)) t' :=
        contDiffAt_id.prodMk (hyAt.add contDiffAt_const)
      have huAt : ContDiffAt ℝ ∞ (fun z : ℝ × R2 ↦
          if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 z.2 c else 0) (t', T.nodeRel i t' + y) :=
        (hu c).contDiffAt (prod_mem_nhds (Iic_mem_nhds (ht'.2.trans_lt hb2))
          ((isOpen_lt continuous_const hc1).mem_nhds (hmapsV t' ht' y hy)))
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t' := by
        have h := huAt.comp t' hgAt
        simpa only [Function.comp_def] using h
      have hev : (fun τ ↦ if T.pl.tIn i ≤
          τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) =ᶠ[nhds t'] (fun s ↦ f s y) := by
        filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
        exact ite_eq_left (le_of_lt hτ)
      have hfAt : ContDiffAt ℝ ∞ (fun s ↦ f s y) t' := hcutAt.congr_of_eventuallyEq hev.symm
      have hfAtp : ContDiffAt ℝ (p' : ℕ∞) (fun s ↦ f s y) t' :=
        hfAt.of_le (by exact_mod_cast le_top)
      have hcAtp : ContDiffAt ℝ (p' : ℕ∞) (fun τ ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t' :=
        hcutAt.of_le (by exact_mod_cast le_top)
      have h1 : iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t' =
          iteratedDeriv p' (fun s ↦ f s y) t' := by
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfAtp ht']
      have h2 : SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t' y =
          iteratedDeriv p' (fun τ ↦
            if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) t' := by
        change iteratedDerivWithin p' (fun τ ↦
            if T.pl.tIn i ≤ τ then T.pl.uL i τ (T.nodeRel i τ + y) c else 0) (Ici 0) t' = _
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht'0.le)]
      change iteratedDerivWithin p' (fun s ↦ f s y) (Icc a bb) t' =
          SolutionConstruction.Designed.dtj p' _ t' y
      rw [h1, h2, hev.symm.iteratedDeriv_eq]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hV hEq kk']
    have hVsub : V ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y (hy : -(g.r₀ / 2) < y 1) ↦
        show -(3 * g.r₀ / 4) < y 1 by linarith
    refine (Analysis.cnormOn_mono_set hVsub kk' _).trans ?_
    have h := hrowsi.fieldV p' (by omega) kk' t' ⟨ht'0.le, ht'T⟩ htIn' c
    rw [hAdef]
    exact h
  have hmain := hRT hab f (fun s ↦ -T.nodeRel i s) V W hV hW hWV hF hαS A hA0 hrowsV Nn hNn hNa
      p hp kk hkk t ht
  have hfun : (fun x ↦ iteratedDerivWithin p (fun s ↦ f s (x + -T.nodeRel i s)) (Icc a bb) t) =
      fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c) (Icc a bb) t := by
    funext x
    have hfg : (fun s ↦ f s (x + -T.nodeRel i s)) = fun s ↦ T.pl.uL i s x c := by
      funext s
      change T.pl.uL i s (T.nodeRel i s + (x + -T.nodeRel i s)) c = T.pl.uL i s x c
      have : T.nodeRel i s + (x + -T.nodeRel i s) = x := by abel
      rw [this]
    rw [hfg]
  rw [hfun] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [hAdef]

/-- Time rows of the base layer velocity near the centre on each stage. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_baseRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hxc : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 4)
    (n : ℕ)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    :
    ∃ A : ℕ → ℕ → ℝ, (∀ p kk, 0 ≤ A p kk) ∧
      ∀ k, 1 ≤ k → ∀ c : Fin 2, ∀ p ≤ n, ∀ kk : ℕ, ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk
            (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL 0 s x c)
              (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (A p kk) := by
  choose Cb hCb0 hCb using hbase
  refine ⟨fun p kk ↦ if hp : p ≤ n then Cb p (hp.trans (Nat.le_succ n)) kk else 0, fun p kk ↦ by
    grind, ?_⟩
  intro k hk c p hp kk t ht
  set A : ℕ → ℕ → ℝ := fun p' kk' ↦
      if hp' : p' ≤ n then Cb p' (hp'.trans (Nat.le_succ n)) kk' else 0
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  set ρ : ℝ := g.r₀ / 20 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  set a : ℝ := T.pl.t k
  set bb : ℝ := T.pl.t (k + 1)
  have hab : a < bb := hSF.t_strictMono (Nat.lt_succ_self k)
  have ha0 : 0 < a := by have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hbT : bb < T.pl.Tstar := hSF.t_lt (k + 1)
  have htIn : T.pl.tIn 0 < a := by
    change T.pl.t (0 - 1) < a; rw [show (0 : ℕ) - 1 = 0 from rfl, hSF.t_zero]; exact ha0
  have hb2 : bb < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hb2T : T.pl.t (k + 2) < T.pl.Tstar := hSF.t_lt (k + 2)
  set U : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ U := by
    intro x hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ ≤ 9 * ρ := by simpa using hx
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1); rw [hρdef] at h2; linarith
  have hballN : ∀ t ∈ Ico 0 T.pl.Tstar, Metric.ball (0 : R2) (8 * ρ) ⊆ Layer.halfPlaneN g (T.xc t) ∩
      Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro t ht x hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
    have h2 : ‖x‖ < 8 * ρ := by simpa using hx
    have hx1 := neg_abs_le (x 1)
    have hc := hxc t ht
    have hc1' : |T.xc t 1| ≤ ‖T.xc t‖ := abs_apply_le_norm _ 1
    have hxc1 := neg_abs_le (T.xc t 1)
    refine ⟨?_, ?_⟩
    · change 0 < g.rad (T.xc t + x)
      change 0 < g.r₀ + (T.xc t + x) 1
      rw [PiLp.add_apply]; rw [hρdef] at h2; linarith
    · change -(3 * g.r₀ / 4) < x 1
      rw [hρdef] at h2; linarith
  obtain ⟨-, -, hu⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 2))
      (ha0.trans (hab.trans hb2)) hb2T
  have hballsub : Metric.ball (0 : R2) (8 * ρ) ⊆ U :=
    (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hballU
  have hrows : ∀ p' ≤ n, ∀ kk' : ℕ, ∀ t' ∈ Icc a bb,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) kk' (fun x ↦
        iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t') ≤
        ENNReal.ofReal (A p' kk') := by
    intro p' hp' kk' t' ht'
    have ht'0 : 0 < t' := ha0.trans_le ht'.1
    have ht'T : t' < T.pl.Tstar := lt_of_le_of_lt ht'.2 hbT
    have htIn' : T.pl.tIn 0 < t' := htIn.trans_le ht'.1
    have hEq : Set.EqOn (fun x ↦ iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t')
        (SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) t')
          (Metric.ball (0 : R2) (8 * ρ)) := by
      intro x hx
      have hxU : x ∈ U := hballsub hx
      have hfsl : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s x c) (Icc 0 (T.pl.t (k + 2))) :=
        (hu c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hxU⟩)
      have hfAt : ContDiffAt ℝ ∞ (fun s ↦ T.pl.uL 0 s x c) t' :=
        hfsl.contDiffAt (Icc_mem_nhds ht'0 (ht'.2.trans_lt hb2))
      have hev : (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) =ᶠ[nhds t']
          (fun s ↦ T.pl.uL 0 s x c) := by
        filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
        exact ite_eq_left (le_of_lt hτ)
      have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) t' :=
        hfAt.congr_of_eventuallyEq hev
      have hfAtp : ContDiffAt ℝ (p' : ℕ∞) (fun s ↦ T.pl.uL 0 s x c) t' :=
        hfAt.of_le (by exact_mod_cast le_top)
      have hcAtp : ContDiffAt ℝ (p' : ℕ∞) (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0)
          t' := hcutAt.of_le (by exact_mod_cast le_top)
      have h1 : iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t' =
          iteratedDeriv p' (fun s ↦ T.pl.uL 0 s x c) t' := by
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfAtp ht']
      have h2 : SolutionConstruction.Designed.dtj p' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) t' x =
          iteratedDeriv p' (fun τ ↦ if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) t' := by
        change iteratedDerivWithin p' (fun τ ↦
            if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ x c else 0) (Ici 0) t' = _
        unfold iteratedDerivWithin iteratedDeriv
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht'0.le)]
      change iteratedDerivWithin p' (fun s ↦ T.pl.uL 0 s x c) (Icc a bb) t' =
          SolutionConstruction.Designed.dtj p' _ t' x
      rw [h1, h2, hev.symm.iteratedDeriv_eq]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball hEq kk']
    refine (Analysis.cnormOn_mono_set (hballN t' ⟨ht'0.le, ht'T⟩) kk' _).trans ?_
    have h := (hCb p' (hp'.trans (Nat.le_succ n)) kk' t' ⟨ht'0.le, ht'T⟩).2.2 c
    have hA : A p' kk' = Cb p' (hp'.trans (Nat.le_succ n)) kk' := by grind
    rw [hA]; exact h
  exact hrows p hp kk t ht

/-- A weighted bound holding on every compact subinterval of `(A, B)` holds on `[A, B]` for a
function smooth on `[A, B]`. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_bddClosure {A B F : ℝ} {W : ℕ → ℝ} {n : ℕ}
    {f : ℝ → ℝ} (hAB : A < B)
    (hf : ContDiffOn ℝ ∞ f (Icc A B))
    (h : ∀ a' b', A < a' → a' < b' → b' < B → Kit.Weight.Bdd F W n f (Icc a' b')) :
    Kit.Weight.Bdd F W n f (Icc A B) := by
  intro m hm x hx
  have hgc : ContinuousOn (fun y ↦ iteratedDerivWithin m f (Icc A B) y) (Icc A B) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hAB)
  have hint : ∀ y ∈ Ioo A B, |iteratedDerivWithin m f (Icc A B) y| ≤ F * W m := by
    intro y hy
    obtain ⟨a', ha1, ha2⟩ := exists_between hy.1
    obtain ⟨b', hb1, hb2⟩ := exists_between hy.2
    have hB := h a' b' ha1 (ha2.trans hb1) hb2 m hm y ⟨ha2.le, hb1.le⟩
    have hfy : ContDiffAt ℝ (m : ℕ∞) f y :=
      (hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)).of_le (by exact_mod_cast le_top)
    have e1 : iteratedDerivWithin m f (Icc a' b') y = iteratedDeriv m f y := by
      unfold iteratedDerivWithin iteratedDeriv
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (ha2.trans hb1))
          hfy ⟨ha2.le, hb1.le⟩]
    have e2 : iteratedDerivWithin m f (Icc A B) y = iteratedDeriv m f y := by
      unfold iteratedDerivWithin iteratedDeriv
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hAB) hfy ⟨hy.1.le, hy.2.le⟩]
    rw [e2, ← e1]; exact hB
  have hcl : closure (Ioo A B) = Icc A B := closure_Ioo hAB.ne
  have hcont : ContinuousOn (fun y ↦ |iteratedDerivWithin m f (Icc A B) y|)
      (closure (Ioo A B)) := by
    rw [hcl]; exact continuous_abs.comp_continuousOn hgc
  exact le_on_closure (f := fun y ↦ |iteratedDerivWithin m f (Icc A B) y|)
      (g := fun _ ↦ F * W m) hint hcont continuousOn_const
    (by rw [hcl]; exact hx)

/-- Weighted bounds on the centre velocities of the younger layers, of size `σ_flat N^(-2+17β/8) P`
for `l ≤ k` and `σ_flat N^(-7/4) P` for the layer `k + 1`. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_velW (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X) :
    ∃ (Vb : ℕ → ℕ → ℝ) (CvU CvU3 : ℝ), 0 ≤ CvU ∧ 0 ≤ CvU3 ∧ (∀ l k, 0 ≤ Vb l k) ∧
      (∀ l k, l ≤ k → Vb l k ≤ CvU *
        (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1))) ∧
      (∀ l k, ¬ l ≤ k → Vb l k ≤
        CvU3 * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
          T.gaugeL Cg (max l 1))) ∧
      ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 →
      ∀ c : Fin 2, Kit.Weight.Bdd (Vb l k) (fun m ↦ T.pl.Ufan l (max l k) m) n
        (fun s ↦ ∑ i ∈ Finset.Ico l (k + 1),
          T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
  have hNreg := hΘ.nreg
  have hCrle := hΘ.crle
  have hCg := hΘ.cg
  have hFC := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨hTstar', hstair'⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT
  have hstair : ∀ k, 1 ≤ k → T.pl.t k < T.pl.t (k + 1) := fun k _ ↦ hstair' k
  have hTstar : ∀ k, 1 ≤ k → T.pl.t (k + 1) < T.pl.Tstar := fun k _ ↦ hTstar' k
  have htmono : Monotone T.pl.t := (strictMono_nat_of_lt_succ hstair').monotone
  have htIn : ∀ k l, 1 ≤ k → l ≤ k + 1 → T.pl.tIn l ≤ T.pl.t k := fun k l hk hl ↦ by
    change T.pl.t (l - 1) ≤ T.pl.t k; exact htmono (by omega)
  have ht0 : T.pl.t 0 = 0 := hT.base.t_zero
  have htk0 : ∀ k, 0 ≤ T.pl.t k := fun k ↦ by rw [← ht0]; exact htmono (Nat.zero_le _)
  obtain ⟨Kw, _, hFW⟩ := siteRows_of_nodeRows_ring_s_unq_2_aux_fanWeight NStar Cr Cg T hT
  have hxc16 := siteRows_of_nodeRows_ring_s_unq_2_aux_siteSmall NStar Cr Cg T hT hΘ
  have hxc4 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 4 :=
    fun t ht ↦ (hxc16 t ht).trans (by linarith [g.r₀_pos])
  obtain ⟨Kc, hKc1, hsitesm⟩ := hsites
  have hballe : Metric.ball (0 : R2) (8 * (g.r₀ / 16)) = Metric.ball (0 : R2) (g.r₀ / 2) := by
    congr 1; ring
  have hFsm : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) := by
    intro k hk i hik c
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have h := (siteRows_of_nodeRows_ring_s_for_2_aux_basePartialRows NStar Cr Cg K hK χ₀ hχ η T
          hT hxc4 n hbase k hk).1 c
      rw [hballe] at h; exact h
    · obtain ⟨thr4, Kc4, hKc4, hNring⟩ := hΘ.nring
      have hcut := (fanBridge_layer_cut NStar Cr Cg thr4 Kc4 hKc4 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ i hi1 (k + 1) (by omega) (by omega)).2.2 c
      have hballH : Metric.ball (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        intro x hx
        change -(3 * g.r₀ / 4) < x 1
        have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
        have h2 : ‖x‖ < g.r₀ / 2 := by simpa using hx
        have := neg_abs_le (x 1); have := g.r₀_pos; linarith
      refine (hcut.mono (Set.prod_mono (fun s hs ↦
          show s ∈ Iic (T.pl.t (k + 1)) from (And.right hs)) hballH)).congr fun z hz ↦ ?_
      have hs : T.pl.tIn i ≤ z.1 := (htIn k i hk (by omega)).trans (Set.mem_prod.1 hz).1.1
      simp only [ite_eq_left hs]
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have huCchild : ∀ k, 1 ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL (k + 1) s 0) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk
    obtain ⟨-, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ (k + 1) (by omega) (k + 2) (by omega) (by omega)
    have hsl : ∀ c, ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL (k + 1) s 0 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      intro c
      have h0U : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        change -(3 * g.r₀ / 4) < (0 : R2) 1; simp; linarith [g.r₀_pos]
      have h1 := (hu c).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun s (hs : s ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) ↦
          (⟨hs.2.trans (hstair (k + 1) (by omega)).le, h0U⟩ : (s, (0 : R2)) ∈
            Iic (T.pl.t (k + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
      refine h1.congr fun s hs ↦ ?_
      change T.pl.uL (k + 1) s 0 c = if T.pl.tIn (k + 1) ≤ s then T.pl.uL (k + 1) s 0 c else 0
      rw [ite_eq_left (show T.pl.tIn (k + 1) ≤
          s from by change T.pl.t (k + 1 - 1) ≤ s; rw [show k + 1 - 1 = k by omega]; exact hs.1)]
    rw [show (fun s ↦ T.pl.uL (k + 1) s 0) = fun s ↦ T.pl.uL (k + 1) s 0 from rfl,
        contDiffOn_euclidean]
    exact hsl
  have huC : ∀ k, 1 ≤ k → ∀ i ∈ Finset.range (k + 2),
      ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL i s 0) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk i hi
    have hi' := Finset.mem_range.1 hi
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · have hsl : ∀ c, ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL i s 0 c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun c ↦
        (hFsm k hk i (by omega) c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
          ⟨hs, Metric.mem_ball_self (by linarith [g.r₀_pos])⟩)
      rw [show (fun s ↦ T.pl.uL i s 0) = fun s ↦ T.pl.uL i s 0 from rfl, contDiffOn_euclidean]
      exact hsl
    · have : i = k + 1 := by omega
      subst this; exact huCchild k hk
  set W : ℕ → ℕ → ℕ → ℝ := fun l k m ↦ T.pl.Ufan l (max l k) m with hWdef
  choose Xr hXr using hxcRows
  obtain ⟨Cχ, _, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (n + 1)
  set Ls : ℕ → ℝ := fun m ↦
      if hm : 1 ≤ m then Classical.choose (Classical.choose_spec (hsitesm m hm)) else 0 with hLsdef
  set Ls' : ℕ → ℝ := fun m ↦
      if hm : 1 ≤
      m then
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (hsitesm m hm))) else 0 with hLs'def
  set Lv : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))) else 0 with hLvdef
  set Lv' : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm))))) else
        0 with hLv'def
  have hLsv : ∀ m (hm : 1 ≤ m), 0 ≤ Ls m ∧ 0 ≤ Lv m ∧ 0 ≤ Lv' m ∧
      Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Lv m ≤ Kc * LvPin Cg T m ∧ Lv' m ≤ Kc * LvGrow Cg T m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m (Classical.choose (hsitesm m hm)) (Ls m) (Ls' m)
        (Lv m) (Lv' m) ∧
      0 ≤ Ls' m ∧ Ls' m ≤ Kc * RndGrow Cg T n m := by
    intro m hm
    have hspec :=
      Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))))
    obtain ⟨-, hLs0, hLs'0, hLv0, hLv'0, -, hLs, hLs', hLv, hLv', hrows⟩ := hspec
    simp only [hLsdef, hLs'def, hLvdef, hLv'def, dite_eq_left hm]
    exact ⟨hLs0, hLv0, hLv'0, hLs, hLv, hLv', hrows, hLs'0, hLs'⟩
  have hpin74 : ∀ m, 1 ≤ m → 0 ≤ Lv m ∧
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) :=
    fun m hm ↦
      ⟨(hLsv m hm).2.1,
        by have h := (hLsv m hm).2.2.2.2.1; unfold LvPin TowerData.gaugeL at h; exact h⟩
  have hpinLsG : ∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
      Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)) :=
    fun m hm ↦ ⟨(hLsv m hm).2.2.2.2.2.2.2.1,
      by have h := (hLsv m hm).2.2.2.2.2.2.2.2; simp only [RndGrow, Rnd] at h; exact h⟩
  have hpinLvG : ∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
      Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β) ^ 2) :=
    fun m hm ↦ ⟨(hLsv m hm).2.2.1,
      by have h := (hLsv m hm).2.2.2.2.2.1; unfold LvGrow TowerData.gaugeL at h; exact h⟩
  set LvS : ℕ → ℝ := fun m ↦ Ls' m * Lv' m with hLvSdef
  have hLvS0 : ∀ m, 1 ≤ m → 0 ≤ LvS m := fun m hm ↦ mul_nonneg (hpinLsG m hm).1 (hpinLvG m hm).1
  have hvelP : ∀ m (hm : 1 ≤ m), n ≤ (T.pl.P m).m0 →
      ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t m ≤ t →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        Ls m ^ j' * Lv m := by
    intro m hm hcap j' hj' t ht htm
    have htIn : T.pl.tIn m < t := by
      have h1 : T.pl.t (m - 1) < T.pl.t m := by
        have := hstair' (m - 1); rwa [show m - 1 + 1 = m by omega] at this
      exact lt_of_lt_of_le h1 htm
    exact ((hLsv m hm).2.2.2.2.2.2.1.nodeVel hcap j' hj' t ht htIn).1 htm
  have hvelG : ∀ m (hm : 1 ≤ m), n ≤ (T.pl.P m).m0 → ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m < t → t < T.pl.t m →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        Ls' m ^ j' * LvS m := by
    intro m hm hcap j' hj' t ht htIn htm
    have h := ((hLsv m hm).2.2.2.2.2.2.1.nodeVel hcap j' hj' t ht htIn).2 htm
    rw [hLvSdef]; simp only []
    calc ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' m ^ (j' + 1) * Lv' m := h
      _ = Ls' m ^ j' * (Ls' m * Lv' m) := by ring
  have hvelX : ∀ m (hm : 1 ≤ m), ∃ Vx : ℝ, 0 ≤ Vx ∧ ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m < t →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
        (1 : ℝ) ^ j' * Vx := by
    intro m hm
    have hvc := (hLsv m hm).2.2.2.2.2.2.1.nodeVelCrude
    choose C hC using hvc
    refine ⟨∑ j' ∈ Finset.range (n + 2), (if h : j' ≤ n + 1 then |C j' h| else 0),
      Finset.sum_nonneg (fun j' _ ↦ by split_ifs; exacts [abs_nonneg _, le_rfl]), ?_⟩
    intro j' hj' t ht htIn
    rw [one_pow, one_mul]
    have h1 := hC j' hj' t ht htIn
    have h2 : C j' hj' ≤ ∑ j'' ∈ Finset.range (n + 2),
        (if h : j'' ≤ n + 1 then |C j'' h| else 0) := by
      have := Finset.single_le_sum (f := fun j'' ↦ if h : j'' ≤ n + 1 then |C j'' h| else 0)
        (fun j'' _ ↦ by split_ifs; exacts [abs_nonneg _, le_rfl])
          (Finset.mem_range.2 (show j' < n + 2 by omega))
      simp only [dite_eq_left hj'] at this
      exact (le_abs_self _).trans this
    exact h1.trans h2
  set Lf : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then Classical.choose (hsitesm m hm) else 0
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional n
  have hcapOf : ∀ i, l₀ ≤ i → n ≤ (T.pl.P i).m0 := fun i hi ↦ hl₀ i hi
  have hcwtSmAll : ∀ k, 1 ≤ k → ∀ i, 1 ≤ i →
      ContDiffOn ℝ ∞ (T.cwt i) (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun k hk i hi ↦
    (hcwt i hi).1.mono fun s hs ↦ ⟨(htk0 k).trans hs.1, lt_of_le_of_lt hs.2 (hTstar k hk)⟩
  have hwuC : ∀ k, 1 ≤ k → ∀ i ∈ Finset.range (k + 2), 1 ≤ i → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    fun_prop
  choose Vx hVx0 hVx using hvelX
  set SX : ℝ := ∑ i ∈ Finset.range l₀, (if hi : 1 ≤ i then Vx i hi else 0)
  have hSX0 : 0 ≤ SX := Finset.sum_nonneg fun i _ ↦ by
    split_ifs with hi; exacts [hVx0 i hi, le_rfl]
  set sc158 : ℕ → ℝ := fun l ↦ T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 15 / 8 * (T.pl.P l).β) *
      (T.pl.P l).gauge (Cg (T.pl.P l).β) with hsc158
  have hsc158pos : ∀ l, 1 ≤ l → 0 < sc158 l := by
    intro l hl
    obtain ⟨hNe, -, -, _⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl
    have hN : 0 < T.pl.N l := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hσ : 0 < T.pl.sigmaFlat l := by cas
    have hg1 : 1 ≤ T.gaugeL Cg l :=
      (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl).2.2.1
    rw [hsc158]; exact mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hN _))
        (by unfold TowerData.gaugeL at hg1; linarith)
  have h158le : ∀ l, 1 ≤ l → sc158 l ≤ T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) *
      T.gaugeL Cg l := by
    intro l hl
    obtain ⟨hNe, -, -, hg0⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hσ : 0 ≤ T.pl.sigmaFlat l := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    have hpow : T.pl.N l ^ (-2 + 15 / 8 * (T.pl.P l).β) ≤ T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (by change _ ≤ -2 + 17 / 8 * (T.pl.P l).β; have := (T.pl.P l).β_pos; linarith)
    rw [hsc158]; unfold TowerData.gaugeL
    unfold TowerData.gaugeL at hg0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hσ) hg0
  set CX : ℝ := ∑ l' ∈ Finset.range l₀, ∑ a ∈ Finset.range (n + 2),
      SX / (sc158 (max l' 1) * T.pl.varpiS (max l' 1) ^ a)
  have hterm0 : ∀ l' a, 0 ≤ SX / (sc158 (max l' 1) * T.pl.varpiS (max l' 1) ^ a) := fun l' a ↦
    div_nonneg hSX0 (mul_nonneg (hsc158pos (max l' 1) (le_max_right _ _)).le
      (pow_nonneg (hFC.2.2.1 (max l' 1)).2.1.le _))
  have hCX0 : 0 ≤ CX := Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun a _ ↦ hterm0 l' a
  have hCX : ∀ l, 1 ≤ l → l < l₀ → ∀ a ≤ n + 1, SX ≤ CX * sc158 l * T.pl.varpiS l ^ a := by
    intro l hl hll a ha
    have hden : 0 < sc158 l * T.pl.varpiS l ^ a :=
      mul_pos (hsc158pos l hl) (pow_pos (hFC.2.2.1 l).2.1 _)
    have hml : max l 1 = l := max_eq_left hl
    have h1 : SX / (sc158 l * T.pl.varpiS l ^ a) ≤ CX := by
      have hin := Finset.single_le_sum (f := fun a' ↦
          SX / (sc158 (max l 1) * T.pl.varpiS (max l 1) ^ a')) (fun a' _ ↦ hterm0 l a')
        (Finset.mem_range.2 (show a < n + 2 by omega))
      have hout := Finset.single_le_sum (f := fun l' ↦ ∑ a' ∈ Finset.range (n + 2),
          SX / (sc158 (max l' 1) * T.pl.varpiS (max l' 1) ^ a'))
        (fun l' _ ↦ Finset.sum_nonneg fun a' _ ↦ hterm0 l' a') (Finset.mem_range.2 hll)
      rw [hml] at hin hout
      exact hin.trans hout
    rw [div_le_iff₀ hden] at h1
    linarith [h1]
  obtain ⟨Cv, hCv0, hCv⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle
        hCg n Kc hKc1 Ls Lv Ls' Lv'
    (fun m hm ↦ ⟨(hLsv m hm).1, (hLsv m hm).2.2.2.1⟩) hpin74 hpinLsG hpinLvG
  obtain ⟨CcG, hCcG0, hCcG⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_childTermV2u NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle n Kc hKc1
  have hVreg : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ c : Fin 2,
      Kit.Weight.Bdd
        ((if l ≤
          k then
          Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) else
           CcG * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg l)))
        (W l k) n (fun s ↦ ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ l₀ ≤ i),
          (T.cwt i s • T.pl.uL i s 0) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk l hl1 hl c
    set LsK : ℕ → ℝ := fun i ↦ if i ≤ k then Ls i else Ls' i with hLsK
    set LvK : ℕ → ℝ := fun i ↦ if i ≤ k then Lv i else LvS i with hLvK
    have hIsub : ∀ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ l₀ ≤ i), l ≤ i ∧ i ≤ k + 1 ∧
        l₀ ≤ i := fun i hi ↦ by
      have h := Finset.mem_filter.1 hi; exact ⟨(Finset.mem_Icc.1 h.1).1,
          (Finset.mem_Icc.1 h.1).2, h.2⟩
    refine siteRows_of_nodeRows_ring_s_tr_5_aux_siteVelBddLoc (hstair k hk) (htk0 k) n _
      (fun i s ↦ T.cwt i s • T.pl.uL i s 0) LsK LvK (fun i hi j' hj' t ht ↦ ?_) (fun i hi ↦ ?_) _ _
        (fun a ha ↦ ?_) c
    · obtain ⟨hli, hik, hl0i⟩ := hIsub i hi
      have hi1 : 1 ≤ i := hl1.trans hli
      have ht0T : t ∈ Ico 0 T.pl.Tstar := ⟨(htk0 k).trans ht.1.le, ht.2.trans (hTstar k hk)⟩
      by_cases hik' : i ≤ k
      · simp only [hLsK, hLvK, ite_eq_left hik']
        exact hvelP i hi1 (hcapOf i hl0i) j' (by omega) t ht0T ((htmono hik').trans ht.1.le)
      · have ei : i = k + 1 := by omega
        simp only [hLsK, hLvK, ite_eq_right hik']
        refine hvelG i hi1 (hcapOf i hl0i) j' (by omega) t ht0T ?_ ?_
        · exact lt_of_le_of_lt (htIn k i hk (by omega)) ht.1
        · rw [ei]; exact ht.2
    · obtain ⟨hli, hik, -⟩ := hIsub i hi
      exact contDiffOn_euclidean.2 fun c' ↦
          hwuC k hk i (Finset.mem_range.2 (by omega)) (hl1.trans hli) c'
    · rcases Nat.lt_or_ge k l with hkl | hkl
      · have e : l = k + 1 := by omega
        subst e
        simp only [ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
        change ∑ i ∈ (Finset.Icc (k + 1) (k + 1)).filter (fun i ↦ l₀ ≤ i), LsK i ^ a * LvK i ≤
            _ * W (k + 1) k a
        rw [Finset.Icc_self]
        have hW1 : W (k + 1) k a = T.pl.varpiS (k + 1) ^ a := by
          simp only [hWdef, max_eq_left (Nat.le_succ k)]
          change (∑ m' ∈ Finset.Icc (k + 1) (k + 1), T.pl.psi0 (m' + 1) * T.pl.varpiS m' ^ a) /
              T.pl.psi0 (k + 1 + 1) = _
          rw [Finset.Icc_self, Finset.sum_singleton,
              mul_div_cancel_left₀ _ (ne_of_gt (hFC.2.2.1 (k + 1)).1)]
        rw [hW1]
        have hone := hCcG (k + 1) (by omega) a (by omega) (Ls' (k + 1)) (Lv' (k + 1))
            (hpinLsG (k + 1) (by omega)).1 (hpinLsG (k + 1) (by omega)).2
          (hpinLvG (k + 1) (by omega)).1 (hpinLvG (k + 1) (by omega)).2
        have hone' : LsK (k + 1) ^ a * LvK (k + 1) ≤
            CcG * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1)) *
            T.pl.varpiS (k + 1) ^ a := by
          simp only [hLsK, hLvK, hLvSdef, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
          calc Ls' (k + 1) ^ a * (Ls' (k + 1) * Lv' (k + 1)) =
                Ls' (k + 1) ^ (a + 1) * Lv' (k + 1) := by ring
            _ ≤ _ := hone
        by_cases hf : l₀ ≤ k + 1
        · rw [Finset.filter_singleton, ite_eq_left hf, Finset.sum_singleton]; exact hone'
        · rw [Finset.filter_singleton, ite_eq_right hf, Finset.sum_empty]
          refine le_trans ?_ hone'
          simp only [hLsK, hLvK, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
          exact mul_nonneg (pow_nonneg (hpinLsG (k + 1) (by omega)).1 _) (hLvS0 (k + 1) (by omega))
      · simp only [ite_eq_left hkl]
        show ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ l₀ ≤ i), LsK i ^ a * LvK i ≤
            Cv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l) * W l k a
        have hsplit : ∑ i ∈ Finset.Icc l (k + 1), LsK i ^ a * LvK i = ∑ i ∈ Finset.Icc l k,
            Ls i ^ a * Lv i + Ls' (k + 1) ^ (a + 1) * Lv' (k + 1) := by
          rw [show Finset.Icc l (k + 1) = insert (k + 1) (Finset.Icc l k) by
                ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp), add_comm]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by
             simp only [hLsK, hLvK, ite_eq_left (Finset.mem_Icc.1 hi).2]
          · simp only [hLsK, hLvK, hLvSdef, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]; ring
        have hnn : ∀ i ∈ Finset.Icc l (k + 1), 0 ≤ LsK i ^ a * LvK i := fun i hi ↦ by
          have hi1 : 1 ≤ i := hl1.trans (Finset.mem_Icc.1 hi).1
          simp only [hLsK, hLvK]; split_ifs
          · exact mul_nonneg (pow_nonneg (hLsv i hi1).1 _) (hLsv i hi1).2.1
          · exact mul_nonneg (pow_nonneg (hpinLsG i hi1).1 _) (hLvS0 i hi1)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i hi _ ↦ hnn i hi)).trans ?_
        rw [hsplit]
        refine (hCv k hk l hl1 hkl a (by omega)).trans (le_of_eq ?_)
        simp only [hWdef, max_eq_right hkl, TowerData.betaL]
  have hVexc : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ c : Fin 2,
      Kit.Weight.Bdd (CX * sc158 l) (W l k) n (fun s ↦
        ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i), (T.cwt i s • T.pl.uL i s 0) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk l hl1 _ c
    have hIsub : ∀ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i), l ≤ i ∧ i ≤ k + 1 ∧
        i < l₀ := fun i hi ↦ by
      have h := Finset.mem_filter.1 hi; exact ⟨(Finset.mem_Icc.1 h.1).1,
          (Finset.mem_Icc.1 h.1).2, by omega⟩
    refine siteRows_of_nodeRows_ring_s_unq_1_aux_siteVelBdd (hstair k hk) (htk0 k)
        (hTstar k hk).le n _
      (fun i s ↦ T.cwt i s • T.pl.uL i s 0) (fun i ↦ T.pl.tIn i) (fun i hi ↦
        htIn k i hk (hIsub i hi).2.1) (fun _ ↦ (1 : ℝ))
      (fun i ↦ if hi : 1 ≤ i then Vx i hi else 0) (fun i hi j' hj' t ht hti ↦ ?_) (fun i hi ↦ ?_) _
        _ (fun a ha ↦ ?_) c
    · have hi1 : 1 ≤ i := hl1.trans (hIsub i hi).1
      simp only [dite_eq_left hi1]; exact hVx i hi1 j' (by omega) t ht hti
    · obtain ⟨hli, hik, -⟩ := hIsub i hi
      exact contDiffOn_euclidean.2 fun c' ↦
          hwuC k hk i (Finset.mem_range.2 (by omega)) (hl1.trans hli) c'
    · by_cases hne : ((Finset.Icc l (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i)).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hll : l < l₀ := by have := hIsub i₀ hi₀; omega
        have h1 : ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i),
            (1 : ℝ) ^ a * (if hi : 1 ≤ i then Vx i hi else 0) ≤ SX := by
          simp only [one_pow, one_mul]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
              Finset.mem_range.2 (hIsub i hi).2.2) (fun i _ _ ↦ ?_))
          split_ifs with h; exacts [hVx0 i h, le_rfl]
        refine h1.trans ((hCX l hl1 hll a (by omega)).trans ?_)
        have hϖW : T.pl.varpiS l ^ a ≤ W l k a := by
          simp only [hWdef]; exact hFS.U_own l (max l k) a (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left hϖW (mul_nonneg hCX0 (hsc158pos l hl1).le)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg hCX0 (hsc158pos l hl1).le)
            (hFS.U_pos l (max l k) a (le_max_left _ _)).le
  set VbS : ℕ → ℕ → ℝ := fun l k ↦
      if l ≤ k then (Cv + CX) * (T.pl.sigmaFlat l * T.pl.N l ^
        (-2 + 17 / 8 * T.betaL l) * T.gaugeL Cg l)
    else (CcG + CX) * (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg l) with hVbS
  have h158le3 : ∀ l, 1 ≤ l →
      sc158 l ≤ (T.pl.sigmaFlat l * T.pl.N l ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg l) := by
    intro l hl
    obtain ⟨hNe, -, -, hg0⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hσ : 0 ≤ T.pl.sigmaFlat l := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    have hβ80 := (T.pl.P l).β_le
    have hpow : T.pl.N l ^ (-2 + 15 / 8 * (T.pl.P l).β) ≤ T.pl.N l ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by have := (T.pl.P l).β_pos; linarith)
    rw [hsc158]; unfold TowerData.gaugeL
    unfold TowerData.gaugeL at hg0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hσ) hg0
  have hVpos1 : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ c : Fin 2,
      Kit.Weight.Bdd (VbS l k) (W l k) n (fun s ↦ ∑ i ∈ Finset.Icc l (k + 1),
        (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk l hl1 hl c
    have hsmR : ContDiffOn ℝ (n : ℕ∞) (fun s ↦ ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ l₀ ≤ i),
        (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (ContDiffOn.sum fun i hi ↦
        hwuC k hk i (Finset.mem_range.2
          (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).2; omega))
        (hl1.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1) c).of_le
          (by exact_mod_cast le_top)
    have hsmX : ContDiffOn ℝ (n : ℕ∞) (fun s ↦
        ∑ i ∈ (Finset.Icc l (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i), (T.cwt i s • T.pl.uL i s 0) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (ContDiffOn.sum fun i hi ↦
        hwuC k hk i (Finset.mem_range.2
          (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).2; omega))
        (hl1.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1) c).of_le
          (by exact_mod_cast le_top)
    have hsum := Kit.Weight.Bdd.add (hstair k hk) hsmR hsmX (hVreg k hk l hl1 hl c)
        (hVexc k hk l hl1 hl c)
    refine fan_step_slow_aux_bdd_congr (hsum.mono le_rfl ?_ (hFW l (max l k) (le_max_left _ _)).1)
        (fun s _ ↦ ?_)
    · simp only [hVbS]
      split_ifs with hlk
      · rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h158le l hl1) hCX0)
      · rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h158le3 l hl1) hCX0)
    · exact (Finset.sum_filter_add_sum_filter_not _ _ _)
  obtain ⟨Cb1, hCb10, hCb1⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u_base NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg n Kc hKc1 Ls Lv Ls' Lv'
    (fun m hm ↦ ⟨(hLsv m hm).1, (hLsv m hm).2.2.2.1⟩) hpin74 hpinLsG hpinLvG
  obtain ⟨B0, hB00, hB0⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteVelRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ n
        ⟨Kc, hKc1, hsitesm⟩ hctrl hxc (fun j' hj' ↦ ⟨Xr j' hj', hXr j' hj'⟩)
    (fun k hk u hu ↦ siteRows_of_nodeRows_ring_s_cyl_6_aux_Om0_le NStar Cr Cg K hK
      χ₀ hχ η T hT k hk u hu)
    (fun Kc' hKc' Ls₁ Lv₁ Ls₂ Lv₂ hLs₁ hLv₁ hLs₂ hLv₂ ↦
      siteRows_of_nodeRows_ring_s_cyl_6_auxv_nodeVelSum17V2u_base NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle hCg n Kc' hKc' Ls₁ Lv₁ Ls₂ Lv₂ hLs₁
      (fun m hm ↦
        ⟨(hLv₁ m hm).1, by have h := (hLv₁ m hm).2; unfold TowerData.gaugeL at h; exact h⟩) hLs₂
      (fun m hm ↦
        ⟨(hLv₂ m hm).1, by have h := (hLv₂ m hm).2; unfold TowerData.gaugeL at h; exact h⟩))
  set sc17one : ℝ := T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * T.betaL 1) *
      T.gaugeL Cg 1 with hsc17one
  set CX0 : ℝ := ∑ a ∈ Finset.range (n + 2), SX / (sc158 1 * T.pl.varpiS 0 ^ a)
  have hCX00 : 0 ≤ CX0 := Finset.sum_nonneg fun a _ ↦
      div_nonneg hSX0 (mul_nonneg (hsc158pos 1 le_rfl).le (pow_nonneg (hFC.2.2.1 0).2.1.le _))
  have hCX0le : ∀ a ≤ n + 1, SX ≤ CX0 * sc158 1 * T.pl.varpiS 0 ^ a := by
    intro a ha
    have hden : 0 < sc158 1 * T.pl.varpiS 0 ^ a :=
      mul_pos (hsc158pos 1 le_rfl) (pow_pos (hFC.2.2.1 0).2.1 _)
    have h1 : SX / (sc158 1 * T.pl.varpiS 0 ^ a) ≤ CX0 :=
      Finset.single_le_sum (f := fun a' ↦ SX / (sc158 1 * T.pl.varpiS 0 ^ a'))
        (fun a' _ ↦
          div_nonneg hSX0 (mul_nonneg (hsc158pos 1 le_rfl).le (pow_nonneg (hFC.2.2.1 0).2.1.le _)))
          (Finset.mem_range.2 (show a < n + 2 by omega))
    rw [div_le_iff₀ hden] at h1; linarith [h1]
  have hVyoung : ∀ k, 1 ≤ k → ∀ c : Fin 2,
      Kit.Weight.Bdd ((Cb1 + CX0) * sc17one) (fun m ↦ T.pl.Ufan 0 k m) n
        (fun s ↦ ∑ i ∈ Finset.Icc 1 (k + 1), (T.cwt i s • T.pl.uL i s 0) c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk c
    set LsK : ℕ → ℝ := fun i ↦ if i ≤ k then Ls i else Ls' i with hLsK
    set LvK : ℕ → ℝ := fun i ↦ if i ≤ k then Lv i else LvS i with hLvK
    have hR : Kit.Weight.Bdd (Cb1 * sc17one) (fun m ↦ T.pl.Ufan 0 k m) n
        (fun s ↦ ∑ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ l₀ ≤ i),
          (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      have hIsub : ∀ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ l₀ ≤ i), 1 ≤ i ∧ i ≤ k + 1 ∧
          l₀ ≤ i := fun i hi ↦ by
        have h := Finset.mem_filter.1 hi; exact ⟨(Finset.mem_Icc.1 h.1).1,
            (Finset.mem_Icc.1 h.1).2, h.2⟩
      refine siteRows_of_nodeRows_ring_s_tr_5_aux_siteVelBddLoc (hstair k hk) (htk0 k) n _
        (fun i s ↦ T.cwt i s • T.pl.uL i s 0) LsK LvK (fun i hi j' hj' t ht ↦ ?_) (fun i hi ↦ ?_) _
          _ (fun a ha ↦ ?_) c
      · obtain ⟨hi1, hik, hl0i⟩ := hIsub i hi
        have ht0T : t ∈ Ico 0 T.pl.Tstar := ⟨(htk0 k).trans ht.1.le, ht.2.trans (hTstar k hk)⟩
        by_cases hik' : i ≤ k
        · simp only [hLsK, hLvK, ite_eq_left hik']
          exact hvelP i hi1 (hcapOf i hl0i) j' (by omega) t ht0T ((htmono hik').trans ht.1.le)
        · have ei : i = k + 1 := by omega
          simp only [hLsK, hLvK, ite_eq_right hik']
          refine hvelG i hi1 (hcapOf i hl0i) j' (by omega) t ht0T ?_ ?_
          · exact lt_of_le_of_lt (htIn k i hk (by omega)) ht.1
          · rw [ei]; exact ht.2
      · obtain ⟨hi1, hik, -⟩ := hIsub i hi
        exact contDiffOn_euclidean.2 fun c' ↦ hwuC k hk i (Finset.mem_range.2 (by omega)) hi1 c'
      · have hsplit : ∑ i ∈ Finset.Icc 1 (k + 1), LsK i ^ a * LvK i = ∑ i ∈ Finset.Icc 1 k,
            Ls i ^ a * Lv i + Ls' (k + 1) ^ (a + 1) * Lv' (k + 1) := by
          rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp), add_comm]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by
             simp only [hLsK, hLvK, ite_eq_left (Finset.mem_Icc.1 hi).2]
          · simp only [hLsK, hLvK, hLvSdef, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]; ring
        have hnn : ∀ i ∈ Finset.Icc 1 (k + 1), 0 ≤ LsK i ^ a * LvK i := fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
          simp only [hLsK, hLvK]; split_ifs
          · exact mul_nonneg (pow_nonneg (hLsv i hi1).1 _) (hLsv i hi1).2.1
          · exact mul_nonneg (pow_nonneg (hpinLsG i hi1).1 _) (hLvS0 i hi1)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i hi _ ↦ hnn i hi)).trans ?_
        rw [hsplit]
        refine (hCb1 k hk a (by omega)).trans (le_of_eq ?_)
        simp only [hsc17one, TowerData.betaL]
    have hX : Kit.Weight.Bdd (CX0 * sc17one) (fun m ↦ T.pl.Ufan 0 k m) n
        (fun s ↦ ∑ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i),
          (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      have hIsub : ∀ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i), 1 ≤ i ∧ i ≤ k + 1 ∧
          i < l₀ := fun i hi ↦ by
        have h := Finset.mem_filter.1 hi; exact ⟨(Finset.mem_Icc.1 h.1).1,
            (Finset.mem_Icc.1 h.1).2, by omega⟩
      refine siteRows_of_nodeRows_ring_s_unq_1_aux_siteVelBdd (hstair k hk) (htk0 k)
          (hTstar k hk).le n _
        (fun i s ↦ T.cwt i s • T.pl.uL i s 0) (fun i ↦ T.pl.tIn i) (fun i hi ↦
          htIn k i hk (hIsub i hi).2.1) (fun _ ↦ (1 : ℝ))
        (fun i ↦ if hi : 1 ≤ i then Vx i hi else 0) (fun i hi j' hj' t ht hti ↦ ?_) (fun i hi ↦ ?_)
          _ _ (fun a ha ↦ ?_) c
      · have hi1 := (hIsub i hi).1
        simp only [dite_eq_left hi1]; exact hVx i hi1 j' (by omega) t ht hti
      · obtain ⟨hi1, hik, -⟩ := hIsub i hi
        exact contDiffOn_euclidean.2 fun c' ↦ hwuC k hk i (Finset.mem_range.2 (by omega)) hi1 c'
      · have h1 : ∑ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i),
            (1 : ℝ) ^ a * (if hi : 1 ≤ i then Vx i hi else 0) ≤ SX := by
          simp only [one_pow, one_mul]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
              Finset.mem_range.2 (hIsub i hi).2.2) (fun i _ _ ↦ ?_))
          split_ifs with h; exacts [hVx0 i h, le_rfl]
        refine h1.trans ((hCX0le a (by omega)).trans ?_)
        have hϖW : T.pl.varpiS 0 ^ a ≤ T.pl.Ufan 0 k a := hFS.U_own 0 k a (Nat.zero_le _)
        have h17 : sc158 1 ≤ sc17one := by rw [hsc17one]; exact h158le 1 le_rfl
        calc CX0 * sc158 1 * T.pl.varpiS 0 ^ a ≤ CX0 * sc17one * T.pl.Ufan 0 k a :=
              mul_le_mul (mul_le_mul_of_nonneg_left h17 hCX00) hϖW
                (pow_nonneg (hFC.2.2.1 0).2.1.le _)
                (mul_nonneg hCX00
                  (by rw [hsc17one]; exact (hsc158pos 1 le_rfl).le.trans (h158le 1 le_rfl)))
          _ = _ := by ring
    have hsmR : ContDiffOn ℝ (n : ℕ∞) (fun s ↦ ∑ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ l₀ ≤ i),
        (T.cwt i s • T.pl.uL i s 0) c) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (ContDiffOn.sum fun i hi ↦
        hwuC k hk i (Finset.mem_range.2
          (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).2; omega))
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1 c).of_le (by exact_mod_cast le_top)
    have hsmX : ContDiffOn ℝ (n : ℕ∞) (fun s ↦
        ∑ i ∈ (Finset.Icc 1 (k + 1)).filter (fun i ↦ ¬ l₀ ≤ i), (T.cwt i s • T.pl.uL i s 0) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (ContDiffOn.sum fun i hi ↦
        hwuC k hk i (Finset.mem_range.2
          (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).2; omega))
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1 c).of_le (by exact_mod_cast le_top)
    have hsum := Kit.Weight.Bdd.add (hstair k hk) hsmR hsmX hR hX
    refine fan_step_slow_aux_bdd_congr
        (hsum.mono le_rfl (le_of_eq (by ring)) (hFW 0 k (Nat.zero_le _)).1) (fun s _ ↦
          Finset.sum_filter_add_sum_filter_not _ _ _)
  set Cb0 : ℝ := B0 + (Cb1 + CX0) with hCb0def
  have hCb00 : 0 ≤ Cb0 := add_nonneg hB00 (add_nonneg hCb10 hCX00)
  have hVbase : ∀ k, 1 ≤ k → ∀ c : Fin 2,
      Kit.Weight.Bdd (Cb0 * sc17one) (fun m ↦ T.pl.Ufan 0 k m) n
        (fun s ↦ T.pl.uL 0 s 0 c + ∑ i ∈ Finset.Icc 1 (k + 1), (T.cwt i s • T.pl.uL i s 0) c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk c
    have hsm0 : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0 c) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (huC k hk 0 (Finset.mem_range.2 (by omega)))
    have hsmY : ContDiffOn ℝ ∞ (fun s ↦ ∑ i ∈ Finset.Icc 1 (k + 1), (T.cwt i s • T.pl.uL i s 0) c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      ContDiffOn.sum fun i hi ↦
        hwuC k hk i (Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hi).2; omega))
        (Finset.mem_Icc.1 hi).1 c
    refine siteRows_of_nodeRows_ring_s_tr_5_aux_bddClosure (hstair k hk) (hsm0.add hsmY)
        fun a' b' ha' hab' hb' ↦ ?_
    have hsub : Icc a' b' ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) := Icc_subset_Icc ha'.le hb'.le
    have h1 := hB0 k hk a' b' ha' hab' hb' c
    have h2 : Kit.Weight.Bdd ((Cb1 + CX0) * sc17one) (fun m ↦ T.pl.Ufan 0 k m) n
        (fun s ↦ ∑ i ∈ Finset.Icc 1 (k + 1), (T.cwt i s • T.pl.uL i s 0) c) (Icc a' b') := by
      intro m hm x hx
      rw [iteratedDerivWithin_Icc_subset hab' ha'.le hb'.le hsmY hx]
      exact hVyoung k hk c m hm x (hsub hx)
    have hsum := Kit.Weight.Bdd.add hab' ((h1.1).of_le (by exact_mod_cast le_top))
        ((hsmY.mono hsub).of_le (by exact_mod_cast le_top)) h1.2 h2
    exact hsum.mono le_rfl (le_of_eq (by rw [hCb0def, hsc17one]; ring)) (hFW 0 k (Nat.zero_le _)).1
  set Vb : ℕ → ℕ → ℝ := fun l k ↦ if l = 0 then Cb0 * sc17one else VbS l k with hVbdef
  have hVb : ∀ l k, 0 ≤ Vb l k := by
    intro l k
    simp only [hVbdef]; split_ifs with hl
    · exact mul_nonneg hCb00
          (by rw [hsc17one]; exact (hsc158pos 1 le_rfl).le.trans (h158le 1 le_rfl))
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
      simp only [hVbS]; split_ifs
      · exact mul_nonneg (add_nonneg hCv0 hCX0) ((hsc158pos l hl1).le.trans (h158le l hl1))
      · exact mul_nonneg (add_nonneg hCcG0 hCX0) ((hsc158pos l hl1).le.trans (h158le3 l hl1))
  have hV : ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ c : Fin 2, Kit.Weight.Bdd (Vb l k) (W l k) n
      (fun s ↦ ∑ i ∈ Finset.Ico l (k + 1),
        T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk l hl c
    have hcw1 : ∀ i, 1 ≤ i → i ≤ k → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.cwt i s = 1 :=
      fun i hi hik s hs ↦
      cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT i hi s ((htmono hik).trans hs.1)
        (lt_of_le_of_lt hs.2 (hTstar k hk))
    have hident : ∀ l', 1 ≤ l' → l' ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        ∑ i ∈ Finset.Icc l' (k + 1), (T.cwt i s • T.pl.uL i s 0) c = ∑ i ∈ Finset.Ico l' (k + 1),
          T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c := by
      intro l' hl1 hl' s hs
      rw [show Finset.Icc l' (k + 1) = insert (k + 1) (Finset.Ico l' (k + 1)) by
            ext i; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), add_comm]
      have hS : ∑ i ∈ Finset.Ico l' (k + 1), (T.cwt i s • T.pl.uL i s 0) c =
          ∑ i ∈ Finset.Ico l' (k + 1), T.pl.uL i s 0 c :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' := Finset.mem_Ico.1 hi
          rw [PiLp.smul_apply, smul_eq_mul, hcw1 i (hl1.trans hi'.1) (by omega) s hs, one_mul]
      rw [hS, PiLp.smul_apply, smul_eq_mul]
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp only [hVbdef, ite_true]
      change Kit.Weight.Bdd _ (fun m ↦ T.pl.Ufan 0 (max 0 k) m) n _ _
      rw [Nat.zero_max]
      refine fan_step_slow_aux_bdd_congr (hVbase k hk c) (fun s hs ↦ ?_)
      rw [hident 1 le_rfl (by omega) s hs, show Finset.Ico 0 (k + 1) =
          insert 0 (Finset.Ico 1 (k + 1)) by
            ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
                Finset.sum_insert (by simp), add_assoc]
    · simp only [hVbdef, ite_eq_right (show l ≠ 0 by omega)]
      exact fan_step_slow_aux_bdd_congr (hVpos1 k hk l hl1 hl c) (fun s hs ↦ hident l hl1 hl s hs)
  have hscale17 : ∀ l, 0 ≤ T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^
      (-2 + 17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1) := by
    intro l
    obtain ⟨hNe, -, -, hg0⟩ :=
      Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg (max l 1) (le_max_right _ _)
    have hN : 0 < T.pl.N (max l 1) := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hσ : 0 ≤ T.pl.sigmaFlat (max l 1) := by
      unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hσ (Real.rpow_nonneg hN.le _)) hg0
  set CvU : ℝ := max (Cv + CX) Cb0
  have hCvU0 : 0 ≤ CvU := (add_nonneg hCv0 hCX0).trans (le_max_left _ _)
  set CvU3 : ℝ := CcG + CX
  have hCvU30 : 0 ≤ CvU3 := add_nonneg hCcG0 hCX0
  have hVbU17 : ∀ l k, l ≤ k →
      Vb l k ≤ CvU * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^
        (-2 + 17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) := by
    intro l k hlk
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp only [hVbdef, ite_true, Nat.zero_max, hsc17one]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by have := hscale17 0; rwa [Nat.zero_max] at this)
    · simp only [hVbdef, ite_eq_right (show l ≠ 0 by omega), hVbS, ite_eq_left hlk,
          max_eq_left (show 1 ≤ l from hl)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by have := hscale17 l; rwa [max_eq_left (show 1 ≤ l from hl)] at this)
  have hVbU3 : ∀ l k, ¬ l ≤ k →
      Vb l k ≤ CvU3 * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
        T.gaugeL Cg (max l 1)) := by
    intro l k hlk
    have hl : 1 ≤ l := by omega
    simp only [hVbdef, ite_eq_right (show l ≠ 0 by omega), hVbS, ite_eq_right hlk, max_eq_left hl]
    exact le_rfl
  refine ⟨Vb, CvU, CvU3, hCvU0, hCvU30, hVb, hVbU17, hVbU3, fun k hk l hl c ↦ ?_⟩
  have h := hV k hk l hl c
  simp only [hWdef] at h
  exact h

end SolutionConstruction
end Ring
end EulerBlowup
