/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.Tower.Prefixes

/-!
# Building the ring tower

The ring version of the tower construction. `tower_glue_ring` glues the prefixes into one tower,
`towerSpec_of_glue_ring` checks the specification `TowerSpecRing` for the glued tower, carrying
the node and jet bounds, the distance travelled by the centre and the junction times across, and
`towerExists_ring` puts the prefixes, the gluing and the check together. The specification and
the step theorem `HStepRing` are in `EulerBlowup.TowerData.Specification`, the prefixes
in `EulerBlowup.Tower.Prefixes`.

## How it works

As in the plane, we build the infinite ring tower as a limit of prefixes. `tower_prefixes_ring`
applies the step `HStepRing` once per stage, starting from a first stage with `BaseFactsRing`, with
`β` halved whenever the escalation condition `Escalation.Esc` of the plane holds for the halved
value, and gets a sequence of towers, each agreeing with the next through its stage.
`tower_glue_ring` builds the glued tower from the eventual values of the fields along the sequence
(`Tower.tower_glue_aux_ev`), so it agrees with every prefix, and `towerSpec_of_glue_ring` carries
the records of the prefixes over to it with transport lemmas such as `siteJetBoundsRing_transport`.
In `ringDesignExists` the first stage comes from `base_exists_ring` and the step from Theorem H on
the ring (`hStep_of_theoremH_ring`).

## The step: the base stage and the whole ring tower

The eighth step builds the first stage of the ring tower and then the whole tower, from the ring
step.

### Main results of the step

* `EulerBlowup.Ring.Tower.base_exists_ring`: for every `L`, there is a first stage with
  `BaseFactsRing`, `β₁ = 1/80` and `L ≤ log N₁`, with the amplitude, growth and length bounds of the
  base stage, given the velocity law, corrector, cutoff, landing windows and potential theory.
* `EulerBlowup.Ring.Tower.tower_prefixes_ring`: from `HStepRing` and a first stage with
  `BaseFactsRing` and `β₁ = 1/80`, a sequence of towers, each agreeing with the next through its
  stage, the `(n + 1)`-st satisfying `StageFactsRing` at stage `n`.
* `EulerBlowup.Ring.Tower.tower_glue_ring`: such a sequence has a limit tower that agrees with the
  `n`-th prefix through stage `n`.
* `EulerBlowup.Ring.Tower.towerSpec_of_glue_ring`: the glued tower satisfies `TowerSpecRing`.
* `EulerBlowup.Ring.Tower.towerExists_ring`: from `HStepRing` and a first stage with `BaseFactsRing`
  and `β₁ = 1/80`, there is a tower with `TowerSpecRing` and the same base.

### How the step works

`EulerBlowup/Tower/BaseRun/` runs the first stage as the planar base run on the ring: the family of
base runs, the selection of the landed member, its growth, nodes and site jets.
`EulerBlowup.Tower.Prefixes` applies the step once per stage, with `β` halved whenever the
escalation condition holds for the halved value, and `EulerBlowup.Tower.Gluing` glues the prefixes
into one tower and checks the specification, carrying the node and jet bounds, the distance
travelled by the centre and the junction times across.

### Earlier and later steps

Tower takes the base, the thresholds, the runs, the specification and the transport lemmas from
`EulerBlowup/TowerData/`, the local step, the initial run and the rows from
`EulerBlowup/Evolution/`, the polynomial jets and the time rates from `EulerBlowup/Layer/`, and from
`EulerBlowup/StageStep/` the growth tails, the node rows and backgrounds and the inputs of the stage
estimates, which the base stage shares with the later stages. `EulerBlowup/SolutionConstruction/`
uses `base_exists_ring` and `towerExists_ring`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Main step of the gluing: a tower `T` whose fields are taken from the eventual values of a
compatible sequence of prefixes, and which carries the base layer formulas after all stages,
satisfies the base conditions and agrees with the `n`-th prefix through stage `n`. -/
private theorem tower_glue_ring_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (seq : ℕ → Tower.TowerData g κc Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).pl.t n < (seq (n + 1)).pl.t (n + 1))
    (hB : ∀ n, 1 ≤ n → (seq n).BaseOKRing Cg b ∧ (seq n).Ineq911At Cg b)
    (ev : (α : Type) → (ℕ → α) → α)
    (hev1 : ∀ (α : Type) (f : ℕ → α) (J : ℕ), (∀ j, J ≤ j → f j = f J) → ev α f = f J)
    (hev2 : ∀ (α : Type) (f : ℕ → α), ∃ j, 1 ≤ j ∧ ev α f = f j)
    (T : Tower.TowerData g κc Pr)
    (hbase : T.pl.base = (seq 1).pl.base)
    (hP : ∀ m, T.pl.P m = ev _ (fun j ↦ (seq j).pl.P m))
    (ht : ∀ m, T.pl.t m = ev _ (fun j ↦ (seq j).pl.t m))
    (hms : ∀ m, T.pl.manStart m = ev _ (fun j ↦ (seq j).pl.manStart m))
    (hD : ∀ m, T.pl.Dsel m = ev _ (fun j ↦ (seq j).pl.Dsel m))
    (hψ : ∀ t', T.pl.ψ t' = ev _ (fun j ↦ (seq j).pl.ψ t'))
    (hX : ∀ m t', T.pl.X m t' = ev _ (fun j ↦ (seq j).pl.X m t'))
    (hθ : ∀ m t', ¬ (m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n)) →
      T.pl.θL m t' = ev _ (fun j ↦ (seq j).pl.θL m t'))
    (hom : ∀ m t', ¬ (m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n)) →
      T.pl.omL m t' = ev _ (fun j ↦ (seq j).pl.omL m t'))
    (hu : ∀ m t', ¬ (m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n)) →
      T.pl.uL m t' = ev _ (fun j ↦ (seq j).pl.uL m t'))
    (hPhi : ∀ m t' s, T.pl.Phi m t' s = ev _ (fun j ↦ (seq j).pl.Phi m t' s))
    (hRhat : ∀ m t' s, T.pl.Rhat m t' s = ev _ (fun j ↦ (seq j).pl.Rhat m t' s))
    (hG : T.GamBar = (seq 1).GamBar)
    (hv : ∀ t', T.vSt t' = ev _ (fun j ↦ (seq j).vSt t'))
    (ho : ∀ t', T.omSt t' = ev _ (fun j ↦ (seq j).omSt t'))
    (hxc : ∀ t', T.xc t' = ev _ (fun j ↦ (seq j).xc t'))
    (hnd : ∀ m t', T.node m t' = ev _ (fun j ↦ (seq j).node m t'))
    (hθ0 : ∀ t', 0 < t' → ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) → ∀ x, T.pl.θL 0 t' x
      = T.pl.base.Theta0 * Real.sin
        (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t') ((x + T.xc t') - T.xc t')
          + T.basePhaseOff t')) * Pr.f (b.ell0⁻¹ • (x + T.xc t')))
    (hu0 : ∀ t', 0 < t' → ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) → ∀ x, T.pl.uL 0 t' x
      = vOfPsi g (fun y ↦ T.pl.Om0 t' / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t') (y - T.xc t') + T.basePhaseOff t')) *
        Pr.f (b.ell0⁻¹ • y)) (x + T.xc t'))
    (hom0 : ∀ t', 0 < t' → ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) → ∀ x, T.pl.omL 0 t' x
      = -(g.rad (x + T.xc t'))⁻¹ * opL g (fun y ↦
        T.pl.Om0 t' / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t') (y - T.xc t') + T.basePhaseOff t')) *
        Pr.f (b.ell0⁻¹ • y)) (x + T.xc t')) :
    (T.BaseOKRing Cg b ∧ T.Ineq911At Cg b) ∧ ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n := by
  have hev : ∀ (α : Type) (f : ℕ → α) (J : ℕ), (∀ j, J ≤ j → f (j + 1) = f j) → ev α f = f J :=
    fun α f J h ↦ hev1 α f J (Tower.tower_glue_aux_stable f J h)
  have hd : ∀ i j : ℕ, 1 ≤ i → i ≤ j → (seq i).pl.t i ≤ (seq j).pl.t j :=
    Tower.tower_glue_aux_tmono (fun n ↦ (seq n).pl) (fun n hn ↦ (hagree n hn).pl) hmono
  have hb : ∀ j, 1 ≤ j → (seq j).pl.base = (seq 1).pl.base := fun j hj ↦
    Tower.tower_glue_aux_stable (fun j ↦ (seq j).pl.base) 1 (fun j hj ↦ (hagree j hj).pl.base) j hj
  have hGb : ∀ j, 1 ≤ j → (seq j).GamBar = (seq 1).GamBar := fun j hj ↦
    Tower.tower_glue_aux_stable (fun j ↦ (seq j).GamBar) 1 (fun j hj ↦ (hagree j hj).gamBar) j hj
  have hPn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.pl.P m = (seq n).pl.P m := by
    intro n hn m hm
    rw [hP]
    exact hev _ (fun j ↦ (seq j).pl.P m) n (fun j hj ↦
        ((hagree j (by omega)).pl.params m (by omega)).1)
  have htn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.pl.t m = (seq n).pl.t m := by
    intro n hn m hm
    rw [ht]
    exact hev _ (fun j ↦ (seq j).pl.t m) n (fun j hj ↦
        ((hagree j (by omega)).pl.times m (by omega)).1)
  have hmsn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.pl.manStart m = (seq n).pl.manStart m := by
    intro n hn m hm
    rw [hms]
    exact hev _ (fun j ↦ (seq j).pl.manStart m) n (fun j hj ↦
        ((hagree j (by omega)).pl.times m (by omega)).2)
  have hDn : ∀ n, 1 ≤ n → ∀ m, m < n → T.pl.Dsel m = (seq n).pl.Dsel m := by
    intro n _ m hm
    rw [hD]
    exact hev _ (fun j ↦ (seq j).pl.Dsel m) n
      (fun j hj ↦ ((hagree j (by omega)).pl.params m (by omega)).2 (by omega))
  have hψn : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).pl.t n → T.pl.ψ t' = (seq n).pl.ψ t' := by
    intro n hn t' ht'
    rw [hψ]
    exact hev _ (fun j ↦ (seq j).pl.ψ t') n
      (fun j hj ↦ (hagree j (by omega)).pl.control t' (ht'.trans (hd n j hn hj)))
  have hXn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.X m t' = (seq n).pl.X m t' := by
    intro n hn m hm t' ht'
    rw [hX]
    exact hev _ (fun j ↦ (seq j).pl.X m t') n
      (fun j hj ↦
        ((hagree j (by omega)).pl.fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.2.2)
  have hθn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.θL m t' = (seq n).pl.θL m t' := by
    intro n hn m hm t' ht'
    rw [hθ m t' (fun h ↦ h.2.2 ⟨n, hn, ht'⟩)]
    exact hev _ (fun j ↦ (seq j).pl.θL m t') n
      (fun j hj ↦ ((hagree j (by omega)).pl.fields m (by omega) t' (ht'.trans (hd n j hn hj))).1)
  have homn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.omL m t' = (seq n).pl.omL m t' := by
    intro n hn m hm t' ht'
    rw [hom m t' (fun h ↦ h.2.2 ⟨n, hn, ht'⟩)]
    exact hev _ (fun j ↦ (seq j).pl.omL m t') n
      (fun j hj ↦ ((hagree j (by omega)).pl.fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.1)
  have hun : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.uL m t' = (seq n).pl.uL m t' := by
    intro n hn m hm t' ht'
    rw [hu m t' (fun h ↦ h.2.2 ⟨n, hn, ht'⟩)]
    exact hev _ (fun j ↦ (seq j).pl.uL m t') n
      (fun j hj ↦
        ((hagree j (by omega)).pl.fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.2.1)
  have hPhin : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ s, s ≤ (seq n).pl.t n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.Phi m t' s = (seq n).pl.Phi m t' s := by
    intro n hn m hm s hs t' ht'
    rw [hPhi]
    exact hev _ (fun j ↦ (seq j).pl.Phi m t' s) n (fun j hj ↦
      ((hagree j (by omega)).pl.kin m (by omega) s (hs.trans (hd n j hn hj)) t'
        (ht'.trans (hd n j hn hj))).1)
  have hRhatn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ s, s ≤ (seq n).pl.t n → ∀ t', t' ≤ (seq n).pl.t n →
      T.pl.Rhat m t' s = (seq n).pl.Rhat m t' s := by
    intro n hn m hm s hs t' ht'
    rw [hRhat]
    exact hev _ (fun j ↦ (seq j).pl.Rhat m t' s) n (fun j hj ↦
      ((hagree j (by omega)).pl.kin m (by omega) s (hs.trans (hd n j hn hj)) t'
        (ht'.trans (hd n j hn hj))).2)
  have hvn : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).pl.t n → T.vSt t' = (seq n).vSt t' := by
    intro n hn t' ht'
    rw [hv]
    exact hev _ (fun j ↦ (seq j).vSt t') n
      (fun j hj ↦ ((hagree j (by omega)).steer t' (ht'.trans (hd n j hn hj))).1)
  have hon : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).pl.t n → T.omSt t' = (seq n).omSt t' := by
    intro n hn t' ht'
    rw [ho]
    exact hev _ (fun j ↦ (seq j).omSt t') n
      (fun j hj ↦ ((hagree j (by omega)).steer t' (ht'.trans (hd n j hn hj))).2)
  have hxcn : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).pl.t n → T.xc t' = (seq n).xc t' := by
    intro n hn t' ht'
    rw [hxc]
    exact hev _ (fun j ↦ (seq j).xc t') n
      (fun j hj ↦ (hagree j (by omega)).site t' (ht'.trans (hd n j hn hj)))
  have hndn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).pl.t n →
      T.node m t' = (seq n).node m t' := by
    intro n hn m hm t' ht'
    rw [hnd]
    exact hev _ (fun j ↦ (seq j).node m t') n
      (fun j hj ↦ (hagree j (by omega)).nodes m (by omega) t' (ht'.trans (hd n j hn hj)))
  refine ⟨⟨?_, ?_⟩, fun n hn ↦ ?_⟩
  · have hB1 := (hB 1 le_rfl).1
    have ht0 : T.pl.t 0 = 0 := by rw [htn 1 le_rfl 0 (Nat.zero_le _)]; exact hB1.t_zero
    have ht1 : T.pl.t 1 = (seq 1).pl.t 1 := htn 1 le_rfl 1 le_rfl
    have hP1 : T.pl.P 1 = (seq 1).pl.P 1 := hPn 1 le_rfl 1 le_rfl
    have hms1 : T.pl.manStart 1 = (seq 1).pl.manStart 1 := hmsn 1 le_rfl 1 le_rfl
    have hψ0 : T.pl.ψ 0 = 0 := by
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.ψ 0)
      rw [hψ, hjv]
      exact (hB j hj).1.rest.1
    have hxiNn : ∀ n, 1 ≤ n → ∀ s, s ≤ (seq n).pl.t n → T.pl.xiN 0 s = (seq n).pl.xiN 0 s := by
      intro n hn s hs
      unfold Tower.TowerData.xiN
      rw [ite_eq_left rfl, ite_eq_left rfl, hψn n hn s hs]
    have hxcDn : ∀ n, 1 ≤ n → ∀ s, s < (seq n).pl.t n → T.xcDot s = (seq n).xcDot s := by
      intro n hn s hs
      unfold TowerData.xcDot nodeVel
      apply Filter.EventuallyEq.derivWithin_eq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with u hu
        exact hxcn n hn u (le_of_lt hu)
      · exact hxcn n hn s hs.le
    have hOm0n : ∀ n, 1 ≤ n → ∀ t', 0 ≤ t' → t' ≤ (seq n).pl.t n →
        T.pl.Om0 t' = (seq n).pl.Om0 t' := by
      intro n hn t' h0 ht'
      unfold Tower.TowerData.Om0
      rw [hbase, hb n hn]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le h0] at hτ
      change Real.sin (T.pl.ψ τ) = Real.sin ((seq n).pl.ψ τ)
      rw [hψn n hn τ (hτ.2.trans ht')]
    have hoffn : ∀ n, 1 ≤ n → ∀ t', 0 ≤ t' → t' < (seq n).pl.t n →
        T.basePhaseOff t' = (seq n).basePhaseOff t' := by
      intro n hn t' h0 ht'
      unfold TowerData.basePhaseOff
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le h0] at hs
      change inner ℝ (T.pl.xiN 0 s) (T.xcDot s) = inner ℝ ((seq n).pl.xiN 0 s) ((seq n).xcDot s)
      rw [hxiNn n hn s (hs.2.trans ht'.le), hxcDn n hn s (lt_of_le_of_lt hs.2 ht')]
    have hL0 : ∀ t', 0 ≤ t' →
        let F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
        let X0 : R2 → ℝ := fun y ↦ inner ℝ (T.pl.xiN 0 t') (y - T.xc t') + T.basePhaseOff t'
        let Ψ0 : R2 → ℝ := fun y ↦
          T.pl.Om0 t' / T.pl.base.N0 ^ 2 * g.r₀ * Real.cos (T.pl.base.N0 * X0 y) * F0 y
        (∀ y, T.pl.θL 0 t' (y - T.xc t') =
          T.pl.base.Theta0 * Real.sin (T.pl.base.N0 * X0 y) * F0 y) ∧
        (∀ y, T.pl.uL 0 t' (y - T.xc t') = vOfPsi g Ψ0 y) ∧
        (∀ y, T.pl.omL 0 t' (y - T.xc t') = -(g.rad y)⁻¹ * opL g Ψ0 y) := by
      intro t' ht'0
      by_cases hS : (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n)
      · obtain ⟨n, hn, ht'n⟩ := hS
        have hlt : (seq n).pl.t n < (seq (n + 1)).pl.t (n + 1) := by grind
        have hm : 1 ≤ n + 1 := by omega
        have ht'm : t' ≤ (seq (n + 1)).pl.t (n + 1) := ht'n.trans hlt.le
        have key := (hB (n + 1) hm).1.layer0 t' ht'0
        dsimp only at key ⊢
        rw [hb (n + 1) hm] at key
        rw [hθn (n + 1) hm 0 (Nat.zero_le _) t' ht'm, hun (n + 1) hm 0 (Nat.zero_le _) t' ht'm,
          homn (n + 1) hm 0 (Nat.zero_le _) t' ht'm, hxcn (n + 1) hm t' ht'm,
            hxiNn (n + 1) hm t' ht'm,
          hoffn (n + 1) hm t' ht'0 (lt_of_le_of_lt ht'n hlt), hOm0n (n + 1) hm t' ht'0 ht'm, hbase]
        exact key
      · rcases eq_or_lt_of_le ht'0 with h0 | hpos
        · subst h0
          have hB1 := (hB 1 le_rfl).1
          have hθ00 : T.pl.θL 0 0 = (seq 1).pl.θL 0 0 := by
            obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.θL 0 0)
            rw [hθ 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv]
            funext x
            rw [(hB j hj).1.gam0_init x, hB1.gam0_init x, hb j hj]
          have hu00 : T.pl.uL 0 0 = (seq 1).pl.uL 0 0 := by
            obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.uL 0 0)
            rw [hu 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv]
            funext x
            rw [(hB j hj).1.v0_init x, hB1.v0_init x]
          have hom00 : T.pl.omL 0 0 = (seq 1).pl.omL 0 0 := by
            obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.omL 0 0)
            rw [hom 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv]
            funext x
            rw [(hB j hj).1.om0_init x, hB1.om0_init x]
          have hxc0 : T.xc 0 = (seq 1).xc 0 := by
            obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).xc 0)
            rw [hxc, hjv, (hB j hj).1.xc_zero, hB1.xc_zero]
          have hψ00 : T.pl.ψ 0 = (seq 1).pl.ψ 0 := by rw [hψ0, hB1.rest.1]
          have hxiN0 : T.pl.xiN 0 0 = (seq 1).pl.xiN 0 0 := by
            unfold Tower.TowerData.xiN
            rw [ite_eq_left rfl, ite_eq_left rfl, hψ00]
          have hoff0 : T.basePhaseOff 0 = (seq 1).basePhaseOff 0 := by
            simp only [TowerData.basePhaseOff, intervalIntegral.integral_same]
          have hOm00 : T.pl.Om0 0 = (seq 1).pl.Om0 0 := by
            simp only [Tower.TowerData.Om0, intervalIntegral.integral_same, hbase]
          have key := hB1.layer0 0 le_rfl
          dsimp only at key ⊢
          rw [hθ00, hu00, hom00, hxc0, hxiN0, hoff0, hOm00, hbase]
          exact key
        · dsimp only
          refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
          · rw [hθ0 t' hpos hS]; simp only [sub_add_cancel]
          · rw [hu0 t' hpos hS]; simp only [sub_add_cancel]
          · rw [hom0 t' hpos hS]; simp only [sub_add_cancel]
    refine ⟨ht0, ⟨hψ0, ?_⟩, ?_, hB1.kapC_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hL0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1]
      have h1 : derivWithin T.pl.ψ (Icc 0 ((seq 1).pl.t 1)) 0
          = derivWithin (seq 1).pl.ψ (Icc 0 ((seq 1).pl.t 1)) 0 := by
        apply derivWithin_congr
        · intro s hs
          exact hψn 1 le_rfl s hs.2
        · rw [hψ0, hB1.rest.1]
      rw [h1]
      exact hB1.rest.2
    · intro t' ht'
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.ψ t')
      rw [hψ, hjv]
      refine (hB j hj).1.free_window t' ?_
      rw [hb j hj, ← hbase]
      exact ht'
    · rw [hbase]; exact hB1.normalisation
    · rw [hbase]; exact hB1.N0_ge
    · rw [hbase]; exact hB1.N0r0
    · rw [hG]; exact hB1.GamBar_eq
    · obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).xc 0)
      rw [hxc, hjv]
      exact (hB j hj).1.xc_zero
    · obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).node 0 0)
      rw [hnd, hjv]
      exact (hB j hj).1.node_zero
    · intro x
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.θL 0 0)
      rw [hθ 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv, hbase, ← hb j hj]
      exact (hB j hj).1.gam0_init x
    · intro x
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.omL 0 0)
      rw [hom 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv]
      exact (hB j hj).1.om0_init x
    · intro x
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.uL 0 0)
      rw [hu 0 0 (fun h ↦ lt_irrefl _ h.2.1), hjv]
      exact (hB j hj).1.v0_init x
    · rw [hP1]; exact hB1.beta1
    · rw [hP1]; exact hB1.steer1
    · rw [hP1, hbase]; exact hB1.units1
    · rw [hms1, hbase]; exact hB1.manStart1
    · intro t' ht'
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).pl.Rhat 1 t' 0)
      have hmsj : (seq j).pl.manStart 1 = T.pl.manStart 1 := by grind
      have key := (hB j hj).1.free_growth t' (by rw [hmsj]; exact ht')
      have hTin : T.pl.tIn 1 = 0 := by simp only [Tower.TowerData.tIn]; exact ht0
      have hjin : (seq j).pl.tIn 1 = 0 := by
        simp only [Tower.TowerData.tIn]; exact (hB j hj).1.t_zero
      simp only [Tower.TowerData.growth, Tower.TowerData.whatD] at key ⊢
      rw [hTin, hRhat, hjv, hbase, ← hb j hj]
      rw [hjin] at key
      exact key
  · have hP1 : T.pl.P 1 = (seq 1).pl.P 1 := hPn 1 le_rfl 1 le_rfl
    have hN1 : T.pl.N 1 = (seq 1).pl.N 1 := by unfold Tower.TowerData.N; rw [hP1, hbase]
    have hgL : T.gaugeL Cg 1 = (seq 1).gaugeL Cg 1 := by unfold TowerData.gaugeL; rw [hP1]
    have h := (hB 1 le_rfl).2
    unfold TowerData.Ineq911At at h ⊢
    rw [hbase, hP1, hN1, hgL]
    exact h
  · have hlt : (seq n).pl.t n < (seq (n + 1)).pl.t (n + 1) := by grind
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbase, hb n hn]
    · intro m hm
      exact ⟨hPn n hn m hm, fun hm' ↦ hDn n hn m hm'⟩
    · intro m hm
      exact ⟨htn n hn m hm, hmsn n hn m hm⟩
    · exact hψn n hn
    · have h2 : deriv T.pl.ψ ((seq n).pl.t n) = deriv (seq (n + 1)).pl.ψ ((seq n).pl.t n) := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Iio_mem_nhds hlt] with u hu
        exact hψn (n + 1) (by omega) u (le_of_lt hu)
      rw [h2]
      exact (hagree n hn).pl.control_deriv
    · intro m hm t' ht'
      exact ⟨hθn n hn m hm t' ht', homn n hn m hm t' ht', hun n hn m hm t' ht',
          hXn n hn m hm t' ht'⟩
    · intro m hm s hs t' ht'
      exact ⟨hPhin n hn m hm s hs t' ht', hRhatn n hn m hm s hs t' ht'⟩
    · rw [hG, hGb n hn]
    · intro t' ht'
      exact ⟨hvn n hn t' ht', hon n hn t' ht'⟩
    · exact hxcn n hn
    · have h2 : nodeVel T.xc ((seq n).pl.t n) = nodeVel (seq (n + 1)).xc ((seq n).pl.t n) := by
        unfold nodeVel
        apply Filter.EventuallyEq.derivWithin_eq
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with u hu
          exact hxcn (n + 1) (by omega) u (le_of_lt hu)
        · exact hxcn (n + 1) (by omega) _ hlt.le
      rw [h2]
      exact (hagree n hn).site_deriv
    · intro m hm t' ht'
      exact hndn n hn m hm t' ht'
    · intro m hm
      have h2 : nodeVel (T.node m) ((seq n).pl.t n) =
          nodeVel ((seq (n + 1)).node m) ((seq n).pl.t n) := by
        unfold nodeVel
        apply Filter.EventuallyEq.derivWithin_eq
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with u hu
          exact hndn (n + 1) (by omega) m (by omega) u (le_of_lt hu)
        · exact hndn (n + 1) (by omega) m (by omega) _ hlt.le
      rw [h2]
      exact (hagree n hn).nodes_deriv m hm
    · rw [hnd]
      refine hev _ (fun j ↦ (seq j).node (n + 1) ((seq n).pl.t n)) n (fun j hj ↦ ?_)
      rcases Nat.eq_or_lt_of_le hj with h | h
      · subst h
        exact (hagree n hn).node_succ
      · exact (hagree j (by omega)).nodes (n + 1) (by omega) _ (hd n j hn hj)

/-- Gluing compatible prefixes: a sequence of towers, each agreeing with the next through its stage,
with increasing stage times and the base conditions, has a limit tower that satisfies the base
conditions and agrees with the `n`-th prefix through stage `n`. -/
theorem tower_glue_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (seq : ℕ → Tower.TowerData g κc Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).pl.t n < (seq (n + 1)).pl.t (n + 1))
    (hB : ∀ n, 1 ≤ n → (seq n).BaseOKRing Cg b ∧ (seq n).Ineq911At Cg b) :
    ∃ T : Tower.TowerData g κc Pr, (T.BaseOKRing Cg b ∧ T.Ineq911At Cg b) ∧ ∀ n, 1 ≤ n →
    (seq n).AgreesUpTo T n := by
  classical
  obtain ⟨ev, hev1, hev2⟩ := Tower.tower_glue_aux_ev
  let Tpl : BoussinesqBlowup.Tower.TowerData κc Pr :=
    { base := (seq 1).pl.base
      P := fun m ↦ ev _ (fun j ↦ (seq j).pl.P m)
      t := fun m ↦ ev _ (fun j ↦ (seq j).pl.t m)
      manStart := fun m ↦ ev _ (fun j ↦ (seq j).pl.manStart m)
      ψ := fun t' ↦ ev _ (fun j ↦ (seq j).pl.ψ t')
      Dsel := fun m ↦ ev _ (fun j ↦ (seq j).pl.Dsel m)
      θL := fun m t' ↦ ev _ (fun j ↦ (seq j).pl.θL m t')
      omL := fun m t' ↦ ev _ (fun j ↦ (seq j).pl.omL m t')
      uL := fun m t' ↦ ev _ (fun j ↦ (seq j).pl.uL m t')
      X := fun m t' ↦ ev _ (fun j ↦ (seq j).pl.X m t')
      Phi := fun m t' s ↦ ev _ (fun j ↦ (seq j).pl.Phi m t' s)
      Rhat := fun m t' s ↦ ev _ (fun j ↦ (seq j).pl.Rhat m t' s) }
  let T₀ : Tower.TowerData g κc Pr :=
    { pl := Tpl
      GamBar := (seq 1).GamBar
      vSt := fun t' ↦ ev _ (fun j ↦ (seq j).vSt t')
      omSt := fun t' ↦ ev _ (fun j ↦ (seq j).omSt t')
      xc := fun t' ↦ ev _ (fun j ↦ (seq j).xc t')
      node := fun m t' ↦ ev _ (fun j ↦ (seq j).node m t') }
  let T : Tower.TowerData g κc Pr :=
    { T₀ with
      pl :=
        { Tpl with
          θL := fun m t' ↦ if m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then
              fun x ↦ T₀.pl.base.Theta0 *
                  Real.sin (T₀.pl.base.N0 * (inner ℝ (T₀.pl.xiN 0 t') ((x + T₀.xc t') - T₀.xc t')
                + T₀.basePhaseOff t')) * Pr.f (b.ell0⁻¹ • (x + T₀.xc t'))
            else ev _ (fun j ↦ (seq j).pl.θL m t')
          uL := fun m t' ↦ if m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then
              fun x ↦ vOfPsi g (fun y ↦
                  T₀.pl.Om0 t' / T₀.pl.base.N0 ^ 2 * g.r₀ *
                  Real.cos (T₀.pl.base.N0 *
                    (inner ℝ (T₀.pl.xiN 0 t') (y - T₀.xc t') + T₀.basePhaseOff t')) *
                  Pr.f (b.ell0⁻¹ • y)) (x + T₀.xc t')
            else ev _ (fun j ↦ (seq j).pl.uL m t')
          omL := fun m t' ↦ if m = 0 ∧ 0 < t' ∧ ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then
              fun x ↦ -(g.rad (x + T₀.xc t'))⁻¹ * opL g (fun y ↦
                  T₀.pl.Om0 t' / T₀.pl.base.N0 ^ 2 * g.r₀ *
                  Real.cos (T₀.pl.base.N0 *
                    (inner ℝ (T₀.pl.xiN 0 t') (y - T₀.xc t') + T₀.basePhaseOff t')) *
                  Pr.f (b.ell0⁻¹ • y)) (x + T₀.xc t')
            else ev _ (fun j ↦ (seq j).pl.omL m t') } }
  have hxiN : ∀ t', T.pl.xiN 0 t' = T₀.pl.xiN 0 t' := fun _ ↦ rfl
  have hxcT : ∀ t', T.xc t' = T₀.xc t' := fun _ ↦ rfl
  have hoff : ∀ t', T.basePhaseOff t' = T₀.basePhaseOff t' := fun _ ↦ rfl
  have hOm : ∀ t', T.pl.Om0 t' = T₀.pl.Om0 t' := fun _ ↦ rfl
  have hbs : T.pl.base = T₀.pl.base := rfl
  refine ⟨T, tower_glue_ring_aux_main Cg b seq hagree hmono hB ev hev1 hev2 T rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_ ?_⟩
  · intro m t' hc
    change (if m = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.θL m t')) = _
    rw [ite_eq_right hc]
  · intro m t' hc
    change (if m = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.omL m t')) = _
    rw [ite_eq_right hc]
  · intro m t' hc
    change (if m = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.uL m t')) = _
    rw [ite_eq_right hc]
  · intro t' hpos hS x
    rw [hxiN, hxcT, hoff, hbs]
    change (if (0 : ℕ) = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.θL 0 t')) x = _
    rw [ite_eq_left ⟨rfl, hpos, hS⟩]
  · intro t' hpos hS x
    rw [hxiN, hxcT, hoff, hOm, hbs]
    change (if (0 : ℕ) = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.uL 0 t')) x = _
    rw [ite_eq_left ⟨rfl, hpos, hS⟩]
  · intro t' hpos hS x
    rw [hxiN, hxcT, hoff, hOm, hbs]
    change (if (0 : ℕ) = 0 ∧ 0 < t' ∧
        ¬ (∃ n, 1 ≤ n ∧ t' ≤ (seq n).pl.t n) then _ else ev _ (fun j ↦ (seq j).pl.omL 0 t')) x = _
    rw [ite_eq_left ⟨rfl, hpos, hS⟩]

/-- Node bounds `Lnode` of a layer `m < K` up to `t_K` pass to a tower that agrees through `K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_Lnode {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (m : ℕ) (hm : m + 1 ≤ K) (s t' : ℝ) (ht' : t' ≤ S.pl.t K)
    (h : S.Lnode Cg m s t') : T.Lnode Cg m s t' := by
  obtain ⟨-, hv, hsv, hxi, -, hsc, -⟩ := selfRunR_transport_s_cyl_1_aux_dict Cg S T K hA hmo h0
  obtain ⟨hb, hg, hN, hσ, -⟩ := hsc m (by omega)
  have htIn : T.pl.tIn (m + 1) = S.pl.tIn (m + 1) := by
    unfold Tower.TowerData.tIn; exact (hA.pl.times m (by omega)).1
  have htm : T.pl.t m = S.pl.t m := (hA.pl.times m (by omega)).1
  refine ⟨fun hle u hu ↦ ?_, fun hle u hu ↦ ?_, fun hle u hu ↦ ?_, fun u hu hin ↦
      ?_, fun u hu hin ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hv m (by omega) u (hu.2.trans ht'), hb, hg, hN, hσ]; exact h.vel
        (by rw [← htm]; exact hle) u hu
  · rw [(hxi m (by omega) u (hu.2.trans ht')).2.1,
        hv m (by omega) u (hu.2.trans ht'), hb, hg, hN, hσ]
    exact h.vel_normal (by rw [← htm]; exact hle) u hu
  · rw [(hxi m (by omega) u (hu.2.trans ht')).2.1,
        hv m (by omega) u (hu.2.trans ht'), hb, hg, hN, hσ]
    exact h.vel_normal_fine (by rw [← htm]; exact hle) u hu
  · rw [(hxi m (by omega) u (hu.2.trans ht')).1,
        (hxi m (by omega) u (hu.2.trans ht')).2.2, hb, hg, hN]
    exact h.sep_normal u hu (by rw [← htIn]; exact hin)
  · rw [hsv m hm u (hu.2.trans ht'), hb, hg, hN]
    exact h.sep u hu (by rw [← htIn]; exact hin)
  · have hnr : T.nodeRel m u = S.nodeRel m u := by
      unfold Tower.TowerData.nodeRel
      rw [hA.nodes m (by omega) u (hu.2.trans ht'), hA.site u (hu.2.trans ht')]
    rw [hnr, hb, hg, hN]
    exact h.dist u hu

/-- Jet bounds `Ljets` of a layer `m ≤ K` up to `t_K` pass to a tower that agrees through `K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_Ljets {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (m : ℕ) (hm : m ≤ K) (s t' : ℝ) (ht' : t' ≤ S.pl.t K)
    (h : S.Ljets Cg m s t') : T.Ljets Cg m s t' := by
  obtain ⟨-, -, -, -, hbg, hsc, -⟩ := selfRunR_transport_s_cyl_1_aux_dict Cg S T K hA hmo h0
  obtain ⟨-, hg, -, -, hP⟩ := hsc m hm
  refine ⟨fun u hu j hj ↦ ?_, fun u hu j hj ↦ ?_, fun u hu j hj i ↦ ?_, fun u hu ↦ ?_⟩
  · rw [(hbg m hm u (hu.2.trans ht')).1, hg]; rw [hP] at hj; exact h.vort u hu j hj
  · rw [(hbg m hm u (hu.2.trans ht')).2.1, hg]; rw [hP] at hj; exact h.swirl u hu j hj
  · rw [(hbg m hm u (hu.2.trans ht')).2.2, hg]; rw [hP] at hj; exact h.vel u hu j hj i
  · rw [(hA.pl.fields m hm u (hu.2.trans ht')).2.2.2, hg]; exact h.curv u hu

/-- Base jet bounds up to `t_K` pass to a tower that agrees through `K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_LjetsBase {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (hK : 1 ≤ K) (s t' : ℝ) (ht' : t' ≤ S.pl.t K)
    (h : S.LjetsBase Cg s t') : T.LjetsBase Cg s t' := by
  obtain ⟨-, -, -, -, hbg, hsc, -⟩ := selfRunR_transport_s_cyl_1_aux_dict Cg S T K hA hmo h0
  obtain ⟨-, hg, -, -, hP⟩ := hsc 1 hK
  intro u hu j hj
  obtain ⟨hW, hG, hV⟩ := hbg 0 (Nat.zero_le _) u (hu.2.trans ht')
  rw [hP] at hj
  obtain ⟨h1, h2, h3⟩ := h u hu j hj
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hW, hg]; exact h1
  · rw [hG, hg]; exact h2
  · rw [hV, hg]; exact h3 i

/-- Base node bounds up to `t_K` pass to a tower that agrees through `K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_Lnode0 {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (hK : 1 ≤ K) (s t' : ℝ) (ht' : t' ≤ S.pl.t K)
    (h : S.Lnode0 Cg s t') : T.Lnode0 Cg s t' := by
  obtain ⟨-, hv, hsv, -, -, hsc, hOm⟩ := selfRunR_transport_s_cyl_1_aux_dict Cg S T K hA hmo h0
  obtain ⟨hb, hg, hN, -, -⟩ := hsc 1 hK
  have htIn : T.pl.tIn 1 = S.pl.tIn 1 := by
    unfold Tower.TowerData.tIn; exact (hA.pl.times 0 (by omega)).1
  refine ⟨fun u hu ↦ ?_, fun u hu hin ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hv 0 (by omega) u (hu.2.trans ht'), hOm u (hu.2.trans ht'), hb, hg, hN]; exact h.vel u hu
  · rw [hsv 0 hK u (hu.2.trans ht'), hb, hg, hN]; exact h.sep u hu (by rw [← htIn]; exact hin)
  · have hnr : T.nodeRel 0 u = S.nodeRel 0 u := by
      unfold Tower.TowerData.nodeRel
      rw [hA.nodes 0 (by omega) u (hu.2.trans ht'), hA.site u (hu.2.trans ht')]
    rw [hnr, hb, hg, hN]
    exact h.dist u hu

/-- Towers that agree through `K` have the same distance travelled by the centre up to any
`t' ≤ t_K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_dTot {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (t' : ℝ) (ht' : t' ≤ S.pl.t K) :
    T.dTot 0 t' = S.dTot 0 t' := by
  have htK : 0 ≤ S.pl.t K := h0.trans (hmo.monotoneOn (by simp) (by simp) (Nat.zero_le K))
  obtain ⟨hdot, -⟩ := selfRunR_transport_s_cyl_1_aux_dict (fun x ↦ x) S T K hA hmo h0
  unfold Tower.TowerData.dTot
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ≤ S.pl.t K := by
    rcases le_total 0 t' with h | h
    · rw [uIcc_of_le h] at hu; exact hu.2.trans ht'
    · rw [uIcc_of_ge h] at hu; exact hu.2.trans htK
  change ‖T.xcDot u‖ = ‖S.xcDot u‖
  rw [hdot u hu']

/-- At the junction time `t_{k+1}` of a stage run of `S2`, the centre and the nodes `j ≤ k + 1`
inserted before that time of a tower that agrees with `S2` through `k + 2` are differentiable within
`Ici 0`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_junction {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2) (S2 T : Tower.TowerData g κc Pr) (k : ℕ)
    (hA2 : S2.AgreesUpTo T (k + 2))
    (hmo2 : StrictMonoOn S2.pl.t {i | i ≤ k + 2}) (h02 : 0 ≤ S2.pl.t 0)
    (c2 : Tower.ControlMember Tower.flatScheme)
    (β2 Λ2 a2 : ℝ) (h2 : S2.IsStageRun pde K S2 (k + 1) c2 β2 Λ2 a2) :
    DifferentiableWithinAt ℝ T.xc (Ici 0) (S2.pl.t (k + 1)) ∧
    ∀ j, j ≤ k + 1 → T.pl.tIn j < S2.pl.t (k + 1) →
    DifferentiableWithinAt ℝ (T.node j) (Ici 0) (S2.pl.t (k + 1)) := by
  set τ := S2.pl.t (k + 1)
  have h0τ : 0 < τ :=
    lt_of_le_of_lt h02 (hmo2 (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega)
    (by omega : 0 < k + 1))
  have hτlt : τ < S2.pl.t (k + 2) :=
    hmo2 (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega)
    (by omega : k + 1 < k + 2)
  obtain ⟨hcen, hnod, -, -, -, -, -, -⟩ := h2.nodeKin
  have hnh : Icc (0 : ℝ) (S2.pl.t (k + 2)) ∈ 𝓝[Ici 0] τ :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h0τ hτlt)
  have hev : ∀ᶠ u in 𝓝[Ici (0 : ℝ)] τ, u ≤ S2.pl.t (k + 2) := by
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [Iio_mem_nhds hτlt] with u hu
    exact le_of_lt hu
  refine ⟨?_, fun j hj hjlt ↦ ?_⟩
  · have hS : DifferentiableWithinAt ℝ S2.xc (Ici 0) τ :=
      ((hcen τ ⟨h0τ.le, hτlt.le⟩).differentiableWithinAt).mono_of_mem_nhdsWithin hnh
    exact hS.congr_of_eventuallyEq (hev.mono fun u hu ↦ hA2.site u hu) (hA2.site τ hτlt.le)
  · have htIn : T.pl.tIn j = S2.pl.tIn j := by
      unfold Tower.TowerData.tIn; exact (hA2.pl.times (j - 1) (by omega)).1
    rw [htIn] at hjlt
    have hnh' : Icc (S2.pl.tIn j) (S2.pl.t (k + 2)) ∈ 𝓝[Ici 0] τ :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hjlt hτlt)
    have hS : DifferentiableWithinAt ℝ (S2.node j) (Ici 0) τ :=
      ((hnod j (by omega) τ
        ⟨hjlt.le, hτlt.le⟩ h0τ.le).differentiableWithinAt).mono_of_mem_nhdsWithin hnh'
    exact hS.congr_of_eventuallyEq (hev.mono fun u hu ↦ hA2.nodes j (by omega) u hu)
        (hA2.nodes j (by omega) τ hτlt.le)

/-- Node bounds `LnodeGrow` of a layer `m ≤ K` up to `t_K` pass to a tower that agrees through
`K`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_LnodeGrow {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cx : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) (m : ℕ) (hm : m ≤ K) (s t' : ℝ) (ht' : t' ≤ S.pl.t K)
    (h : S.LnodeGrow Cx m s t') : T.LnodeGrow Cx m s t' := by
  obtain ⟨-, hv, -, -, -, hsc, -⟩ := selfRunR_transport_s_cyl_1_aux_dict Cx S T K hA hmo h0
  obtain ⟨-, hpt, -, -, -, -⟩ := Tower.glue_pins S.pl T.pl K hA.pl hmo h0
  obtain ⟨hb, hg, hN, hσ, -⟩ := hsc m hm
  have htm : T.pl.t m = S.pl.t m := (hA.pl.times m hm).1
  have hxi : ∀ u, u ≤ S.pl.t K → T.pl.xi m u = S.pl.xi m u := fun u hu ↦ (hpt m hm u hu).2.1
  have hxiHat : ∀ u, u ≤ S.pl.t K → T.xiHat m u = S.xiHat m u := fun u hu ↦ by
    unfold Tower.TowerData.xiHat Tower.TowerData.Nprime; rw [hxi u hu]
  have hnr : ∀ u, u ≤ S.pl.t K → T.nodeRel m u = S.nodeRel m u := fun u hu ↦ by
    unfold Tower.TowerData.nodeRel; rw [hA.nodes m hm u hu, hA.site u hu]
  have hmonoK : ∀ i, i ≤ K → S.pl.t i ≤ S.pl.t K :=
    fun i hi ↦ hmo.monotoneOn (by simpa using hi) (by simp) hi
  have hLS : T.LandedR m → S.LandedR m :=
    fun hL ↦ (Tower.TowerData.LandedR_transport S T K hA hmonoK m hm).2 hL
  refine ⟨fun hL hle u hu ↦ ?_, fun hL hle u hu ↦ ?_, fun hL hle u hu ↦ ?_, fun u hu ↦
      ?_, fun hle u hu ↦ ?_⟩
  · rw [hv m hm u (hu.2.trans ht'), hb, hg, hN, hσ]; exact h.vel (hLS hL)
        (by rw [← htm]; exact hle) u hu
  · rw [hxiHat u (hu.2.trans ht'), hv m hm u (hu.2.trans ht'), hb, hg, hN, hσ]
    exact h.vel_normal (hLS hL) (by rw [← htm]; exact hle) u hu
  · rw [hxiHat u (hu.2.trans ht'), hv m hm u (hu.2.trans ht'), hb, hg, hN, hσ]
    exact h.vel_normal_fine (hLS hL) (by rw [← htm]; exact hle) u hu
  · rw [hnr u (hu.2.trans ht'), hb, hg, hN]; exact h.dist u hu
  · rw [hxi u (hu.2.trans ht'), hnr u (hu.2.trans ht'), hb, hg, hN]; exact h.phase
        (by rw [← htm]; exact hle) u hu

/-- `LnodeGrow` with gauge exponent `Cd` implies `LnodeGrow` with a larger exponent `Cg`, when
`N_m ≥ e`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_LnodeGrow_mono {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (Cd Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m) (s t' : ℝ)
    (hC : Cd (T.pl.P m).β ≤ Cg (T.pl.P m).β) (hN : Real.exp 1 ≤ T.pl.N m)
    (h : T.LnodeGrow Cd m s t') : T.LnodeGrow Cg m s t' := by
  have hNpos : 0 < T.pl.N m := (Real.exp_pos 1).trans_le hN
  have hlog : 1 ≤ Real.log (T.pl.N m) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hN
    rwa [Real.log_exp] at h1
  have hNm : (T.pl.P m).N = T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hg : T.gaugeL Cd m ≤ T.gaugeL Cg m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hNm]
    exact Real.rpow_le_rpow_of_exponent_le hlog hC
  have hN0 : 0 ≤ T.pl.N m := hNpos.le
  have hσ : 0 ≤ T.pl.sigmaFlat m := by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  refine ⟨fun hL hle u hu ↦ (h.vel hL hle u hu).trans ?_, fun hL hle u hu ↦
      (h.vel_normal hL hle u hu).trans ?_,
    fun hL hle u hu ↦ (h.vel_normal_fine hL hle u hu).trans ?_, fun u hu ↦ (h.dist u hu).trans ?_,
    fun hle u hu ↦ (h.phase hle u hu).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left hg (mul_nonneg hσ (Real.rpow_nonneg hN0 _))
  · exact mul_le_mul_of_nonneg_left hg (mul_nonneg hσ (Real.rpow_nonneg hN0 _))
  · exact mul_le_mul_of_nonneg_left hg (mul_nonneg hσ (Real.rpow_nonneg hN0 _))
  · exact mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN0 _)
  · exact mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN0 _)

/-- The gauge `P_m` increases with the gauge exponent, when `N_m ≥ e`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_gaugeL_mono {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (Cx Cy : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (hC : Cx (T.pl.P m).β ≤ Cy (T.pl.P m).β) (hN : Real.exp 1 ≤ T.pl.N m) :
      T.gaugeL Cx m ≤ T.gaugeL Cy m := by
  have hlog : 1 ≤ Real.log (T.pl.N m) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hN
    rwa [Real.log_exp] at h1
  have hNm : (T.pl.P m).N = T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
  rw [hNm]
  exact Real.rpow_le_rpow_of_exponent_le hlog hC

/-- The gauge `P_m` is nonnegative when `N_m ≥ e`. -/
private theorem towerSpec_of_glue_ring_s_cyl_1_aux_gaugeL_nonneg {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cx : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m) (hN : Real.exp 1 ≤ T.pl.N m) :
      0 ≤ T.gaugeL Cx m := by
  have hlog : 1 ≤ Real.log (T.pl.N m) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hN
    rwa [Real.log_exp] at h1
  have hNm : (T.pl.P m).N = T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
  rw [hNm]
  exact Real.rpow_nonneg (by linarith) _

/-- The glued tower meets the ring specification: if `T` agrees with every prefix of a sequence
whose first member has `BaseFactsRing` and whose members satisfy `StageFactsRing`, and `T` has the
base conditions, then `TowerSpecRing` holds for `T`. -/
theorem towerSpec_of_glue_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g) (seq : ℕ → Tower.TowerData g κc Pr)
    (T : Tower.TowerData g κc Pr)
    (hagT : ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n)
    (h1 : BaseFactsRing pde K NStar Cr Cd Cg Cε En b (seq 1) ∧ ((seq 1).pl.P 1).β = 1 / 80 ∧
      ((seq 2).pl.P 2).β = 1 / 80)
    (hfacts : ∀ n, 1 ≤ n → StageFactsRing pde K NStar Cr Cd Cg Cε En b (seq (n + 1)) n)
    (hTbase : T.BaseOKRing Cg b ∧ T.Ineq911At Cg b) (hκ : 0 < κc)
    (hCdCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cd β ≤ Cg β)
    (hNe : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Real.exp 1 ≤ NStar β)
    (hSpCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → speedLetter En β ≤ Cg β) :
    TowerSpecRing pde K NStar Cr Cg b T := by
  obtain ⟨hBF, hβ1, hβ2⟩ := h1
  have hBF' := hBF
  obtain ⟨hB1, _, hS1, _, hN1, hC1, hfree1, hsmall1, _, hreg1, _, _, _, _, hrun0, hdrive0, _, _, _,
      hburn1, hnode1, hslot0,
    hdress0⟩ := hBF'
  have hmn : ∀ n, 1 ≤ n → StrictMonoOn (seq n).pl.t {i | i ≤ n} ∧ 0 ≤ (seq n).pl.t 0 ∧
      (seq n).State pde Cg n ∧
      (seq n).BaseOKRing Cg b := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      exact ⟨hS1.1.t_mono, le_of_eq hB1.t_zero.symm, hS1, hB1⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨fS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fbase, -, -, -, -⟩ :=
        hfacts m (by omega)
      exact ⟨fS.1.t_mono, le_of_eq fbase.t_zero.symm, fS, fbase⟩
  have hmle : ∀ n, 1 ≤ n → ∀ i, i ≤ n → (seq n).pl.t i ≤ (seq n).pl.t n := fun n hn i hi ↦
    (hmn n hn).1.monotoneOn (by simpa using hi) (by simp) hi
  have hTt : ∀ n, 1 ≤ n → ∀ i, i ≤ n → T.pl.t i = (seq n).pl.t i :=
    fun n hn i hi ↦ ((hagT n hn).pl.times i hi).1
  have hTP : ∀ n, 1 ≤ n → ∀ i, i ≤ n → T.pl.P i = (seq n).pl.P i :=
    fun n hn i hi ↦ ((hagT n hn).pl.params i hi).1
  have hmanS : ∀ n, 1 ≤ n → ∀ m, 1 ≤ m → m ≤ n → (seq n).pl.manStart m ≤ (seq n).pl.t m := by
    intro n hn m hm hmn'
    have hms : (seq n).pl.manStart m = (seq m).pl.manStart m := by
      rw [← ((hagT n hn).pl.times m hmn').2, ((hagT m hm).pl.times m le_rfl).2]
    have htm : (seq n).pl.t m = (seq m).pl.t m := by grind
    rw [hms, htm]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      obtain ⟨c0, hc0⟩ := hrun0
      exact hc0.tD_gt.2.le
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, ⟨hDm, hrunm⟩, -⟩ := hfacts m' (by omega)
      exact hrunm.tD_gt.2.le
  have pins : ∀ n, 1 ≤ n → _ :=
    fun n hn ↦ Tower.glue_pins (seq n).pl T.pl n (hagT n hn).pl (hmn n hn).1 (hmn n hn).2.1
  have sc : ∀ n, 1 ≤ n → _ := fun n hn ↦
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars (seq n).pl T.pl n
      (hagT n hn).pl (hmn n hn).1
  have hlt : ∀ n, T.pl.t n < T.pl.t (n + 1) := by
    intro n
    rw [hTt (n + 1) (by omega) n (by omega), hTt (n + 1) (by omega) (n + 1) le_rfl]
    exact (hmn (n + 1) (by omega)).1 (by simp) (by simp) (Nat.lt_succ_self n)
  have hTmono : StrictMono T.pl.t := strictMono_nat_of_lt_succ hlt
  have hstage : ∀ s, s < T.pl.Tstar → ∃ n, s < T.pl.t n := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have : T.pl.Tstar ≤ s := ciSup_le hcon
    linarith
  refine ⟨hκ, ?usesK, hTbase.1, hTbase.2, fun k hk ↦ ?state, fun k hk ↦ ?run, fun k hk ↦
      ?parks, fun k hk ↦ ?self, fun k ↦ ?reg, fun m hm ↦ ?nodesGrow,
    fun j hj ↦ ?psi0Floor, fun k u hu ↦ ?siteSpeed, fun k m hm hmk s hs ↦ ?burnin, fun k hk ↦
      ?params, fun k hk ↦ ?gain, fun k hk ↦ ?length, ?free, ?jets, ?basesmall,
    fun m hm ↦ ?thresholds, fun k hk ↦ ?esc, ?halving, fun k hk t' ht' m hmk ↦
      ?windows, fun k hk t' ht' m hm1 hm2 ↦ ?older, fun k t' ht' ↦ ?basenode,
    fun k t' ht' ↦ ?dtot, fun m hm ↦ ?child, fun k hk t' ht' ↦ ?cond, fun k t' ht' ↦
      ?drive, fun k s hs ↦ ?slotbox, fun k ↦ ?dress, ?run0⟩
  case nodesGrow =>
    have hβm := (hmn m hm).2.2.1.1.beta_dyadic m m hm le_rfl le_rfl
    have hsrc : NStar ((seq m).pl.P m).β ≤ (seq m).pl.N m ∧
        (seq m).LnodeGrow Cd m ((seq m).pl.tIn m) ((seq m).pl.t m) := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · obtain rfl : m = 1 := by omega
        exact ⟨hN1, hnode1.1⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨-, -, -, -, -, -, -, ft, -, -, -, -, -, -, -, fP, -⟩ := hfacts k (by omega)
        exact ⟨ft, fP.2.2.2.2.2.2.2.2.1 (by omega)⟩
    have hlift := towerSpec_of_glue_ring_s_cyl_1_aux_LnodeGrow_mono Cd Cg (seq m) m hm _ _
        (hCdCg _ hβm.1 hβm.2.1)
      ((hNe _ hβm.1 hβm.2.1).trans hsrc.1) hsrc.2
    rw [hTt m hm m le_rfl, show T.pl.tIn m =
        (seq m).pl.tIn m from by unfold Tower.TowerData.tIn; exact hTt m hm (m - 1) (by omega)]
    exact towerSpec_of_glue_ring_s_cyl_1_aux_LnodeGrow Cg (seq m) T m (hagT m hm) (hmn m hm).1
        (hmn m hm).2.1 m le_rfl _ _ le_rfl hlift
  case psi0Floor =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fP, -⟩ := hfacts j hj
    have hNj : T.pl.N j = (seq (j + 1)).pl.N j := ((sc (j + 1) (by omega)).1 j (by omega)).2.2.2.1
    have hPj : T.pl.P j = (seq (j + 1)).pl.P j := ((sc (j + 1) (by omega)).1 j (by omega)).2.2.1
    have hψ : T.pl.psi0 (j + 1) = (seq (j + 1)).pl.psi0 (j + 1) :=
      ((sc (j + 1) (by omega)).1 (j + 1) le_rfl).2.2.2.2.2.2.2.2
    have hG : T.pl.gaugeJ Cg j = (seq (j + 1)).pl.gaugeJ Cg j := by
      unfold Tower.TowerData.gaugeJ; rw [hNj, hPj]
    rw [hG, hNj, hPj, hψ]
    exact fP.2.2.2.2.2.2.2.2.2.2.1 j hj (by omega)
  case siteSpeed =>
    have hk1 : 1 ≤ k + 1 := by omega
    obtain ⟨hdot, -, -, -, -, hscE, -⟩ :=
      selfRunR_transport_s_cyl_1_aux_dict (speedLetter En) (seq (k + 1)) T (k + 1)
          (hagT (k + 1) hk1)
      (hmn (k + 1) hk1).1 (hmn (k + 1) hk1).2.1
    obtain ⟨hb, hg, hN, -, -⟩ := hscE 1 hk1
    have hu' : u ∈ Icc 0 ((seq (k + 1)).pl.t (k + 1)) := by
      rw [← hTt (k + 1) hk1 (k + 1) le_rfl]; exact hu
    have hsrc : ‖(seq (k + 1)).xcDot u‖ ≤
        16 * (seq (k + 1)).pl.N 1 ^ (-2 + 2 * (seq (k + 1)).betaL 1) * (seq (k + 1)).gaugeL
        (speedLetter En) 1 ^ 2 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · subst hk0; exact hnode1.2.2.2.1 u hu'
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fP, -⟩ := hfacts k hk
        exact fP.2.2.2.2.2.2.2.2.2.2.2.1 u hu'
    have hP1 : T.pl.P 1 = (seq 1).pl.P 1 := hTP 1 le_rfl 1 le_rfl
    have hN1T : T.pl.N 1 = (seq 1).pl.N 1 := ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1
    have hth : NStar (1 / 80) ≤ (seq 1).pl.N 1 := by have h := hN1; rw [hβ1] at h; exact h
    have heN : Real.exp 1 ≤ T.pl.N 1 := by rw [hN1T]; exact (hNe _ (by norm_num) le_rfl).trans hth
    have hlift : T.gaugeL (speedLetter En) 1 ≤ T.gaugeL Cg 1 :=
      towerSpec_of_glue_ring_s_cyl_1_aux_gaugeL_mono (speedLetter En) Cg T 1 le_rfl
        (by rw [hP1, hβ1]; exact hSpCg _ (by norm_num) le_rfl) heN
    have hlift2 : T.gaugeL (speedLetter En) 1 ^ 2 ≤ T.gaugeL Cg 1 ^ 2 :=
      pow_le_pow_left₀ (towerSpec_of_glue_ring_s_cyl_1_aux_gaugeL_nonneg
        (speedLetter En) T 1 le_rfl heN) hlift 2
    have hN0 : 0 ≤ T.pl.N 1 := ((Real.exp_pos 1).trans_le heN).le
    rw [hdot u hu'.2]
    refine hsrc.trans ?_
    rw [← hb, ← hg, ← hN]
    exact mul_le_mul_of_nonneg_left hlift2 (mul_nonneg (by norm_num) (Real.rpow_nonneg hN0 _))
  case self =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fsk, -, -, -, -, -, -⟩ :=
      hfacts k hk
    exact selfRunR_transport pde hloc K (seq (k + 1)) T k hk (hagT (k + 1) (by omega))
        (hmn (k + 1) (by omega)).1
      (hmn (k + 1) (by omega)).2.1 (hmanS (k + 1) (by omega)) fsk
  case reg =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      rw [show T.pl.t (0 + 1) = (seq 1).pl.t 1 from hTt 1 le_rfl 1 le_rfl]
      exact selfRunR_transport_s_cyl_1_aux_reg (seq 1) T 1 0 (hagT 1 le_rfl) (hmn 1 le_rfl).1
          (hmn 1 le_rfl).2.1 (by omega) _ le_rfl hreg1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, frg, -, -, -, -, -⟩ := hfacts k hk
      rw [hTt (k + 1) (by omega) (k + 1) le_rfl]
      exact selfRunR_transport_s_cyl_1_aux_reg (seq (k + 1)) T (k + 1) k (hagT (k + 1) (by omega))
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 (by omega) _ le_rfl frg
  case burnin =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      obtain rfl : m = 1 := by omega
      have hs1 : s ≤ (seq 1).pl.t 1 := by rw [← hTt 1 le_rfl 1 le_rfl]; exact hs.2
      have hb := hburn1 s (by rwa [hTt 1 le_rfl 0 (by omega), hTt 1 le_rfl 1 le_rfl] at hs)
      rw [nbg_transport (seq 1) T 1 (hagT 1 le_rfl) (hmle 1 le_rfl) 1 le_rfl s hs1]
      have hNm : T.pl.N (1 - 1) = (seq 1).pl.N (1 - 1) := by
        unfold Tower.TowerData.N; rw [(hagT 1 le_rfl).pl.base, hTP 1 le_rfl (1 - 1) (by omega)]
      rw [hNm]; exact hb
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPDEk, -⟩ := hfacts k hk
      have hb :=
        hPDEk.2.2.2.2.2.2.1 m hm hmk s
            (by rwa [hTt (k + 1) (by omega) k (by omega),
                 hTt (k + 1) (by omega) (k + 1) le_rfl] at hs)
      have hs' : s ≤ (seq (k + 1)).pl.t (k + 1) := by
        rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact hs.2
      rw [nbg_transport (seq (k + 1)) T (k + 1) (hagT (k + 1) (by omega))
          (hmle (k + 1) (by omega)) m hmk s hs']
      have hNm : T.pl.N (m - 1) = (seq (k + 1)).pl.N (m - 1) := by
        unfold Tower.TowerData.N; rw [(hagT (k + 1) (by omega)).pl.base,
            hTP (k + 1) (by omega) (m - 1) (by omega)]
      rw [hNm]; exact hb
  case parks =>
    obtain ⟨-, -, -, fp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    have hDs : T.pl.Dsel k = (seq (k + 1)).pl.Dsel k :=
      ((hagT (k + 1) (by omega)).pl.params k (by omega)).2 (by omega)
    rw [hDs, hTt (k + 1) (by omega) (k + 1) le_rfl,
        ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.2.1]
    exact fp
  case params =>
    obtain ⟨-, -, frun, -, fpar, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    obtain ⟨hD, hrun⟩ := frun
    have hmsle : (seq (k + 1)).pl.manStart (k + 1) ≤ (seq (k + 1)).pl.t (k + 1) := hrun.tD_gt.2.le
    have hfa : T.pl.frakAman k = (seq (k + 1)).pl.frakAman k := by
      unfold Tower.TowerData.frakAman
      rw [((hagT (k + 1) (by omega)).pl.times (k + 1) le_rfl).2,
        ((pins (k + 1) (by omega)).2.1 k (by omega) _ hmsle).2.2.2.2.2.2.1]
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) (k + 1) le_rfl,
      ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.1, hfa,
        ((sc (k + 1) (by omega)).2.1 (k + 1) (by omega)).1]
    exact fpar
  case gain =>
    obtain ⟨-, -, -, -, -, fg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) (k + 1) le_rfl,
      ((pins (k + 1) (by omega)).2.1 (k + 1) le_rfl _ le_rfl).2.2.1,
        ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.2.1]
    exact fg
  case length =>
    obtain ⟨-, -, -, -, -, -, fl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    rw [hTt (k + 1) (by omega) (k + 1) le_rfl, hTt (k + 1) (by omega) k (by omega),
        (sc (k + 1) (by omega)).2.2.1 k (by omega)]
    exact fl
  case free =>
    rw [(sc 1 le_rfl).2.2.2, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hfree1
  case basesmall =>
    rw [(sc 1 le_rfl).2.2.2, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hsmall1
  case thresholds =>
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      rw [hTP 1 le_rfl 1 le_rfl, ((sc 1 le_rfl).1 1 le_rfl).2.2.2.1]; exact hN1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, -, -, -, -, -, ft, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts k (by omega)
      rw [hTP (k + 1) (by omega) (k + 1) le_rfl,
          ((sc (k + 1) (by omega)).1 (k + 1) le_rfl).2.2.2.1]; exact ft
  case esc =>
    obtain ⟨-, -, -, -, -, -, -, -, fe, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl]
    exact Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ k _
        ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.1
      ((sc (k + 1) (by omega)).1 k (by omega)).2.2.2.2.2.2.1 fe
  case halving =>
    refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · change (T.pl.P 1).β = 1 / 80
      rw [hTP 1 le_rfl 1 le_rfl]; exact hβ1
    · change (T.pl.P 2).β = 1 / 80
      rw [hTP 2 (by omega) 2 le_rfl]; exact hβ2
    · obtain ⟨-, -, -, -, -, -, -, -, -, fh, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts
          (n + 1) (by omega)
      have fh' := fh (by omega)
      change (SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho (n + 1)
          ((T.pl.P (n + 1)).β / 2) →
          (T.pl.P (n + 2)).β = (T.pl.P (n + 1)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho (n + 1)
          ((T.pl.P (n + 1)).β / 2) →
          (T.pl.P (n + 2)).β = (T.pl.P (n + 1)).β)
      have hfA := ((sc (n + 2) (by omega)).1 (n + 1) (by omega)).2.2.2.2.2.1
      have hρ := ((sc (n + 2) (by omega)).1 (n + 1) (by omega)).2.2.2.2.2.2.1
      rw [hTP (n + 2) (by omega) (n + 1) (by omega), hTP (n + 2) (by omega) (n + 2) le_rfl]
      exact ⟨fun he ↦
          fh'.1 (Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ (n + 1) _ hfA.symm hρ.symm he),
        fun he ↦ fh'.2 (fun he' ↦
          he (Tower.tower_prefixes_aux_esc NStar κc _ _ _ _ (n + 1) _ hfA hρ he'))⟩
  case child =>
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      exact hloc.childBuilt (seq 1) T 1 (hagT 1 le_rfl) (hmle 1 le_rfl) Cr 1 le_rfl hC1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fc, -, -, -, -, -, -, -, -⟩ :=
        hfacts k (by omega)
      exact hloc.childBuilt (seq (k + 1)) T (k + 1) (hagT (k + 1) (by omega))
          (hmle (k + 1) (by omega)) Cr (k + 1) le_rfl
        (fc (k + 1) (by omega) le_rfl)
  case cond =>
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fcd, -, -⟩ :=
      hfacts k hk
    have hmem : t' ∈ Icc ((seq (k + 1)).pl.t k) ((seq (k + 1)).pl.t (k + 1)) :=
      ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
        by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
    exact Tower.stageCond_transport (seq (k + 1)).pl T.pl k (hagT (k + 1) (by omega)).pl
        (hmn (k + 1) (by omega)).1
      (hmn (k + 1) (by omega)).2.1 t' hmem (fcd t' hmem).1
  case drive =>
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hmem : t' ∈ Icc ((seq 1).pl.t 0) ((seq 1).pl.t 1) :=
        ⟨by rw [← hTt 1 le_rfl 0 (by omega)]; exact ht'.1,
          by rw [← hTt 1 le_rfl 1 le_rfl]; exact ht'.2⟩
      exact Tower.stageDrive_transport (seq 1).pl T.pl 0 (hagT 1 le_rfl).pl (hmn 1 le_rfl).1
          (hmn 1 le_rfl).2.1 t' hmem
        (hdrive0 t' hmem).1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, fcd, -, -⟩ := hfacts k hk
      have hmem : t' ∈ Icc ((seq (k + 1)).pl.t k) ((seq (k + 1)).pl.t (k + 1)) :=
        ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
          by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
      exact Tower.stageDrive_transport (seq (k + 1)).pl T.pl k (hagT (k + 1) (by omega)).pl
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 t' hmem (fcd t' hmem).2
  case slotbox =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      obtain ⟨c0, hc0⟩ := hrun0
      exact Tower.slotbox_transport (seq 1).pl T.pl 0 (hagT 1 le_rfl).pl (hmn 1 le_rfl).1
          (hmn 1 le_rfl).2.1 hc0.tD_gt.2.le
        hslot0 s hs
    · obtain ⟨-, -, ⟨hDk, hrunk⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, fsl, -⟩ := hfacts k hk
      exact Tower.slotbox_transport (seq (k + 1)).pl T.pl k (hagT (k + 1) (by omega)).pl
          (hmn (k + 1) (by omega)).1
        (hmn (k + 1) (by omega)).2.1 hrunk.tD_gt.2.le fsl s hs
  case dress =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      obtain ⟨c0, hc0⟩ := hrun0
      obtain ⟨d, εR, ηR, h1, h2, h3, h4, hdC1, hbox, hsol⟩ := hdress0
      exact ⟨d, hdC1, fun _ ↦ ⟨εR, ηR, h1, h2, h3, h4, hbox⟩, fun h ↦ absurd h (by omega),
        fun h ↦ absurd h (by omega),
        Tower.dress_transport (seq 1).pl T.pl 0 (hagT 1 le_rfl).pl (hmn 1 le_rfl).1
          (hmn 1 le_rfl).2.1
          hc0.tD_gt.2.le _
          hsol⟩
    · obtain ⟨-, -, ⟨hDk, hrunk⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, -, fdr⟩ := hfacts k hk
      obtain ⟨d, hd1, hd2, hd3, hd4⟩ := fdr
      exact ⟨d, hd1, fun h ↦ absurd h (by omega), hd2, hd3,
        Tower.dress_transport (seq (k + 1)).pl T.pl k (hagT (k + 1) (by omega)).pl
          (hmn (k + 1) (by omega)).1
          (hmn (k + 1) (by omega)).2.1 hrunk.tD_gt.2.le d hd4⟩
  case state =>
    exact stateR_transport pde hloc Cg (seq k) T k (hagT k hk) (hmn k hk).2.2.1
  case run =>
    obtain ⟨-, -, frun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts k hk
    obtain ⟨hD, hrun⟩ := frun
    obtain ⟨-, -, frun2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      hfacts (k + 1) (by omega)
    obtain ⟨hD2, hrun2⟩ := frun2
    have hd2 := hrun2.smooth_ends.1
    rw [← hTt (k + 2) (by omega) (k + 1) (by omega)] at hd2
    have hdiff : DifferentiableAt ℝ T.pl.ψ ((seq (k + 1)).pl.t (k + 1)) := by
      rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (hlt (k + 1))] with u hu
      exact ((hagT (k + 2) (by omega)).pl.control u
          (by rw [← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact le_of_lt hu))
    obtain ⟨hxcT, hndT⟩ := towerSpec_of_glue_ring_s_cyl_1_aux_junction pde K (seq (k + 2)) T k
        (hagT (k + 2) (by omega))
      (hmn (k + 2) (by omega)).1 (hmn (k + 2) (by omega)).2.1 _ _ _ _ hrun2
    rw [← hTt (k + 2) (by omega) (k + 1) (by omega),
        hTt (k + 1) (by omega) (k + 1) le_rfl] at hxcT hndT
    have hr := selfRunR_transport_s_cyl_1_aux_run pde hloc K (seq (k + 1)) T k
        (hagT (k + 1) (by omega))
      (hmn (k + 1) (by omega)).1 (hmn (k + 1) (by omega)).2.1 (hmanS (k + 1) (by omega)) _ _ _ _
        hrun hdiff hxcT hndT
    have hDs : T.pl.Dsel k = (seq (k + 1)).pl.Dsel k :=
      ((hagT (k + 1) (by omega)).pl.params k (by omega)).2 (by omega)
    refine ⟨⟨by rw [hDs]; exact hD.1, by rw [hDs]; exact hD.2⟩, ?_⟩
    rw [hTP (k + 1) (by omega) (k + 1) le_rfl]
    convert hr using 2
  case run0 =>
    obtain ⟨c, hc⟩ := hrun0
    obtain ⟨-, -, ⟨hD2, hrun2⟩, -⟩ := hfacts 1 le_rfl
    have hd2 := hrun2.smooth_ends.1
    rw [← hTt 2 (by omega) 1 (by omega)] at hd2
    have hdiff : DifferentiableAt ℝ T.pl.ψ ((seq 1).pl.t 1) := by
      rw [← hTt 1 le_rfl 1 le_rfl]
      refine hd2.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (hlt 1)] with u hu
      exact ((hagT 2 (by omega)).pl.control u
          (by rw [← hTt 2 (by omega) 2 le_rfl]; exact le_of_lt hu))
    obtain ⟨hxcT, hndT⟩ := towerSpec_of_glue_ring_s_cyl_1_aux_junction pde K (seq 2) T 0
        (hagT 2 (by omega))
      (hmn 2 (by omega)).1 (hmn 2 (by omega)).2.1 _ _ _ _ hrun2
    rw [← hTt 2 (by omega) 1 (by omega), hTt 1 le_rfl 1 le_rfl] at hxcT hndT
    refine ⟨c, ?_⟩
    rw [hTP 1 le_rfl 1 le_rfl, hβ1]
    exact selfRunR_transport_s_cyl_1_aux_run pde hloc K (seq 1) T 0 (hagT 1 le_rfl) (hmn 1 le_rfl).1
      (hmn 1 le_rfl).2.1 (hmanS 1 le_rfl) _ _ _ _ hc hdiff hxcT hndT
  case basenode =>
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    have hmem : t' ∈ Icc ((seq (k + 1)).pl.t k) ((seq (k + 1)).pl.t (k + 1)) :=
      ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
        by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
    have hfact : (seq (k + 1)).Lnode0 Cg 0 t' ∧ (seq (k + 1)).LjetsBase Cg 0 t' := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · subst hk0
        exact ⟨(hdrive0 t' hmem).2.1, (hdrive0 t' hmem).2.2.1⟩
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fn, -, -, -, -,
            -, -, -, -, -, -, -, -⟩ := hfacts k hk
        exact ⟨(fn t' hmem).1, (fn t' hmem).2.1⟩
    exact ⟨towerSpec_of_glue_ring_s_cyl_1_aux_Lnode0 Cg (seq (k + 1)) T (k + 1)
        (hagT (k + 1) (by omega))
        (hmn (k + 1) (by omega)).1 (hmn (k + 1) (by omega)).2.1 (by omega) 0 t' hmem.2 hfact.1,
      towerSpec_of_glue_ring_s_cyl_1_aux_LjetsBase Cg (seq (k + 1)) T (k + 1)
        (hagT (k + 1) (by omega))
        (hmn (k + 1) (by omega)).1 (hmn (k + 1) (by omega)).2.1 (by omega) 0 t' hmem.2 hfact.2⟩
  case dtot =>
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    have hN1' : T.pl.N 1 = (seq (k + 1)).pl.N 1 := ((sc (k + 1) (by omega)).1 1 (by omega)).2.2.2.1
    have hP1' : T.pl.P 1 = (seq (k + 1)).pl.P 1 := hTP (k + 1) (by omega) 1 (by omega)
    have hb1 : T.betaL 1 = (seq (k + 1)).betaL 1 := by unfold Tower.TowerData.betaL; rw [hP1']
    have hg1 : T.gaugeL Cg 1 = (seq (k + 1)).gaugeL Cg 1 := by
      unfold Tower.TowerData.gaugeL; rw [hP1']
    rw [towerSpec_of_glue_ring_s_cyl_1_aux_dTot (seq (k + 1)) T (k + 1) (hagT (k + 1) (by omega))
      (hmn (k + 1) (by omega)).1 (hmn (k + 1) (by omega)).2.1 t'
      (by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2), hN1', hb1, hg1]
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hmem : t' ∈ Icc ((seq (0 + 1)).pl.t 0) ((seq (0 + 1)).pl.t (0 + 1)) :=
        ⟨by rw [← hTt (0 + 1) (by omega) 0 (by omega)]; exact ht'.1,
          by rw [← hTt (0 + 1) (by omega) (0 + 1) le_rfl]; exact ht'.2⟩
      exact (hdrive0 t' hmem).2.2.2
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fn, -, -, -, -,
          -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have hmem : t' ∈ Icc ((seq (k + 1)).pl.t k) ((seq (k + 1)).pl.t (k + 1)) :=
        ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
          by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
      exact (fn t' hmem).2.2
  case usesK =>
    have hcov : ∀ t, t < T.pl.Tstar → ∃ n, 1 ≤ n ∧ t ≤ (seq (n + 1)).pl.t (n + 1) ∧
        t < T.pl.t n := by
      intro t ht
      obtain ⟨n, hn⟩ := hstage t ht
      refine ⟨max n 1, le_max_right _ _, ?_, lt_of_lt_of_le hn (hTmono.monotone (le_max_left _ _))⟩
      rw [← hTt (max n 1 + 1) (by omega) (max n 1 + 1) le_rfl]
      exact (lt_of_lt_of_le hn (hTmono.monotone (by omega))).le
    refine ⟨fun m t ht htIn y hy ↦ ?_, fun t ht y hy ↦ ?_⟩
    · obtain ⟨n, hn1, htle, htn⟩ := hcov t ht.2
      have hA := hagT (n + 1) (by omega)
      obtain ⟨-, hU, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts n hn1
      have hmn' : m ≤ n := by
        by_contra hh
        push Not at hh
        have h1 : T.pl.t n ≤ T.pl.tIn m := by
          unfold Tower.TowerData.tIn
          exact hTmono.monotone (by omega)
        linarith
      have htIn' : (seq (n + 1)).pl.tIn m ≤ t := by
        have : (seq (n + 1)).pl.tIn m = T.pl.tIn m := by
          unfold Tower.TowerData.tIn; exact (hTt (n + 1) (by omega) (m - 1) (by omega)).symm
        rw [this]; exact htIn
      have hf := hA.pl.fields m (by omega) t htle
      rw [hA.site t htle, hf.2.2.1]
      have hom : (fun y' ↦ T.pl.omL m t (y' - (seq (n + 1)).xc t)) =
          fun y' ↦ (seq (n + 1)).pl.omL m t (y' - (seq (n + 1)).xc t) := by cas
      rw [hom]
      exact hU.1 m (by omega) t ⟨ht.1, htle⟩ htIn' y hy
    · obtain ⟨n, hn1, htle, _⟩ := hcov t ht.2
      have hA := hagT (n + 1) (by omega)
      obtain ⟨-, hU, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts n hn1
      rw [(hA.steer t htle).1, (hA.steer t htle).2]
      exact hU.2 t ⟨ht.1, htle⟩ y hy
  case windows =>
    have hWB : ∀ (S : BoussinesqBlowup.Tower.TowerData κc Pr) (K : ℕ), S.AgreesUpTo T.pl K →
        StrictMonoOn S.t {i | i ≤ K} → 0 ≤ S.t 0 →
        ∀ m, m + 2 ≤ K → ∀ t', t' ≤ S.t K → S.WindowsB m (S.tIn m) t' →
        T.pl.WindowsB m (T.pl.tIn m) t' := by
      intro S K hA hmo h0 m hm t' ht' hw
      obtain ⟨-, hpt, hcl, -, -, -⟩ := Tower.glue_pins S T.pl K hA hmo h0
      obtain ⟨hsK, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars
          S T.pl K hA hmo
      have htIn : T.pl.tIn m = S.tIn m := by
        unfold Tower.TowerData.tIn; exact (hA.times (m - 1) (by omega)).1
      have ht1 : T.pl.t (m + 1) = S.t (m + 1) := (hA.times (m + 1) (by omega)).1
      have ht2 : T.pl.t (m + 2) = S.t (m + 2) := (hA.times (m + 2) hm).1
      have htm : T.pl.t m = S.t m := (hA.times m (by omega)).1
      have hψ0 : T.pl.psi0 (m + 1) = S.psi0 (m + 1) := (hsK (m + 1) (by omega)).2.2.2.2.2.2.2.2
      have hψm : T.pl.psi0 m = S.psi0 m := (hsK m (by omega)).2.2.2.2.2.2.2.2
      have hAf : T.pl.Aflat m = S.Aflat m := (hsK m (by omega)).2.2.2.2.1
      have hρ : T.pl.rho (m + 1) = S.rho (m + 1) := (hsK (m + 1) (by omega)).2.2.2.2.2.2.1
      rw [htIn]
      obtain ⟨⟨wc, wa, wam, wg, wt, wd⟩, wr⟩ := hw
      refine ⟨⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu v hv ↦ ?_, fun u hu hle ↦
          ?_, fun u hu hle ↦ ?_,
        fun h1 u hu v hv hle ↦ ?_⟩, fun u hu hle ↦ ?_⟩
      · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).1]; exact wc u hu (ht1 ▸ hle)
      · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2, hψ0]; exact wa u hu (ht1 ▸ hle)
      · rw [ht1] at hv
        rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2,
            ((hcl m (by omega)).2 v (hv.2.trans (hu.2.trans ht'))).2, hψ0]
        exact wam u hu v hv
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.1, hAf]; exact wg u hu (htm ▸ hle)
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.2.2, hψ0]; exact wt u hu (ht1 ▸ hle)
      · rw [(hA.kin m (by omega) v (hv.2.trans ht') u (hu.2.trans ht')).1, hψm]; exact wd h1 u hu v
            hv (htIn ▸ hle)
      · rw [((hcl m (by omega)).2 u (hu.2.trans ht')).2,
            ((hcl (m + 1) hm).2 u (hu.2.trans ht')).2, hρ]
        exact wr u hu (ht2 ▸ hle)
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    rcases lt_or_eq_of_le ht'.2 with hlt' | heq
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, fw, -, -, -, -, -, -,
          -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have hw := fw t' ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
        by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact hlt'⟩ m hmk
      exact hWB (seq (k + 1)).pl (k + 1) (hagT (k + 1) (by omega)).pl (hmn (k + 1) (by omega)).1
          (hmn (k + 1) (by omega)).2.1
        m (by omega) t' (by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2) hw
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, fw, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hfacts
          (k + 1) (by omega)
      have hw := fw t' ⟨by rw [heq, hTt (k + 2) (by omega) (k + 1) (by omega)],
        by rw [heq, ← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact hlt (k + 1)⟩ m (by omega)
      exact hWB (seq (k + 2)).pl (k + 2) (hagT (k + 2) (by omega)).pl (hmn (k + 2) (by omega)).1
          (hmn (k + 2) (by omega)).2.1
        m (by omega) t'
          (by rw [heq, ← hTt (k + 2) (by omega) (k + 2) le_rfl]; exact (hlt (k + 1)).le) hw
  case older =>
    have hIL : ∀ (S : BoussinesqBlowup.Tower.TowerData κc Pr) (K : ℕ), S.AgreesUpTo T.pl K →
        StrictMonoOn S.t {i | i ≤ K} → 0 ≤ S.t 0 →
        ∀ m, m + 1 ≤ K → ∀ t', t' ≤ S.t K →
          (S.IntervalL m (S.tIn m) t' → T.pl.IntervalL m (T.pl.tIn m) t') ∧
          (S.Abandoned m (S.t (m + 1)) t' → T.pl.Abandoned m (T.pl.t (m + 1)) t') := by
      intro S K hA hmo h0 m hm t' ht'
      obtain ⟨-, hpt, -, -, -, -⟩ := Tower.glue_pins S T.pl K hA hmo h0
      obtain ⟨hsK, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars
          S T.pl K hA hmo
      have htIn : T.pl.tIn m = S.tIn m := by
        unfold Tower.TowerData.tIn; exact (hA.times (m - 1) (by omega)).1
      have ht1 : T.pl.t (m + 1) = S.t (m + 1) := (hA.times (m + 1) (by omega)).1
      have htm : T.pl.t m = S.t m := (hA.times m (by omega)).1
      have hPm : T.pl.P m = S.P m := (hA.params m (by omega)).1
      have hNm : T.pl.N m = S.N m := (hsK m (by omega)).2.2.2.1
      have hAf : T.pl.Aflat m = S.Aflat m := (hsK m (by omega)).2.2.2.2.1
      have hσ : T.pl.sigmaFlat m = S.sigmaFlat m := (hsK m (by omega)).2.2.2.2.2.2.2.1
      have hψ0 : T.pl.psi0 (m + 1) = S.psi0 (m + 1) := (hsK (m + 1) hm).2.2.2.2.2.2.2.2
      rw [htIn, ht1]
      refine ⟨fun hl ↦ ⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩,
        fun hab ↦ ⟨fun u hu ↦ ?_⟩⟩
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.1, hAf]; exact hl.A_window
            u hu (htm ▸ hle)
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.1, hσ]; exact hl.Omega_le
            u hu (htm ▸ hle)
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.1, hPm, hNm]; exact hl.stretch u hu
      · rw [(hA.kin m (by omega) u (hu.2.trans ht') v (hv.2.trans ht')).1, hPm];
            exact hl.deform u hu v hv
      · rw [(hpt m (by omega) u (hu.2.trans ht')).2.2.2.2.2.2.2.2, hψ0]; exact hab.tilt u hu
    have main : ∀ (K : ℕ), 1 ≤ K → m ≤ K →
        t' ∈ Icc ((seq (K + 1)).pl.t K) ((seq (K + 1)).pl.t (K + 1)) →
        T.IntervalLRing Cg m (T.pl.tIn m) t' ∧ (m + 1 ≤ K → T.pl.Abandoned m (T.pl.t (m + 1)) t') ∧
        pde.stagePDE T Cr m t' ∧ pde.forceOK T m t' ∧ pde.sizes T Cr m t' := by
      intro K hK hmK hmem
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fo, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts K hK
      have ht'le : t' ≤ (seq (K + 1)).pl.t (K + 1) := hmem.2
      obtain ⟨hL, hAb, hp1, hp2, hp3⟩ := fo t' hmem m hm1 hmK
      have hA := hagT (K + 1) (by omega)
      have hil := hIL (seq (K + 1)).pl (K + 1) hA.pl (hmn (K + 1) (by omega)).1
          (hmn (K + 1) (by omega)).2.1
        m (by omega) t' ht'le
      have htIn : T.pl.tIn m = (seq (K + 1)).pl.tIn m := by
        unfold Tower.TowerData.tIn; exact (hA.pl.times (m - 1) (by omega)).1
      have hmo := hmle (K + 1) (by omega)
      refine ⟨⟨hil.1 hL.L, ?_, ?_⟩, fun hmk ↦
          hil.2 (hAb hmk), hloc.stagePDE _ T (K + 1) hA hmo Cr m (by omega) t' ht'le hp1,
        hloc.forceOK _ T (K + 1) hA hmo m (by omega) t' ht'le hp2,
          hloc.sizes _ T (K + 1) hA hmo Cr m (by omega) t' ht'le hp3⟩
      · rw [htIn]
        exact towerSpec_of_glue_ring_s_cyl_1_aux_Lnode Cg (seq (K + 1)) T (K + 1) hA
            (hmn (K + 1) (by omega)).1
          (hmn (K + 1) (by omega)).2.1 m (by omega) _ t' ht'le hL.Lnode
      · rw [htIn]
        exact towerSpec_of_glue_ring_s_cyl_1_aux_Ljets Cg (seq (K + 1)) T (K + 1) hA
            (hmn (K + 1) (by omega)).1
          (hmn (K + 1) (by omega)).2.1 m (by omega) _ t' ht'le hL.Ljets
    simp only [Tower.TowerData.I, Set.mem_Icc] at ht'
    exact main k hk hm2 ⟨by rw [← hTt (k + 1) (by omega) k (by omega)]; exact ht'.1,
      by rw [← hTt (k + 1) (by omega) (k + 1) le_rfl]; exact ht'.2⟩
  case jets =>
    refine ⟨Cε, fun k hk ↦ ?_, fun i s hs hsT ↦ ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, fa, -, -, -,
          -, -, -, -, -, -, -, -⟩ := hfacts k hk
      have h2 : T.pl.Abs10Sched Cε (k + 1 + 1) :=
        Tower.tower_prefixes_aux_abs10 Cε (seq (k + 1)).pl T.pl (k + 1) (fun i hi ↦
          ((sc (k + 1) (by omega)).1 i hi).2.2.1)
          (fun i hi ↦ ((sc (k + 1) (by omega)).1 i hi).2.2.2.1) (fun i hi ↦
            ((sc (k + 1) (by omega)).2.1 i hi).2) fa
      exact ⟨fun j hj ↦ h2.1 j (by omega), fun j hj ↦ h2.2 j (by omega)⟩
    · obtain ⟨n, hn⟩ := hstage s hsT
      have hin : i < n := by
        by_contra hh
        push Not at hh
        have := hTmono.monotone hh
        linarith
      obtain ⟨n', hn'2, hnn'⟩ : ∃ n', 2 ≤ n' ∧ n ≤ n' :=
        ⟨max n 2, le_max_right _ _, le_max_left _ _⟩
      have hsn : s ≤ T.pl.t n' := hn.le.trans (hTmono.monotone hnn')
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, fh, -, -, -, -, -, -, -, -, -, -⟩ :=
        hfacts (n' - 1) (by omega)
      have hn1 : n' - 1 + 1 = n' := by omega
      rw [hn1] at fh
      have hj := fh i (by omega) s ⟨by rw [← hTt n' (by omega) i (by omega)]; exact hs,
        by rw [← hTt n' (by omega) n' le_rfl]; exact hsn⟩
      exact siteJetBoundsRing_transport (seq n') T n' (hagT n' (by omega)) (hmn n' (by omega)).1
        (hmn n' (by omega)).2.1 (by omega) Cε i (by omega) s
          (by rw [← hTt n' (by omega) n' le_rfl]; exact hsn) hj

/-- Existence of the ring tower: given the step theorem `HStepRing` and a first stage `T₁` with
`BaseFactsRing` and `β₁ = 1/80`, there is a tower satisfying `TowerSpecRing` with the same base as
`T₁`. -/
theorem towerExists_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g)
    (hκ : 0 < κc) (hH : HStepRing Pr κc pde K NStar Cr Cd Cg Cε En b)
    (T₁ : Tower.TowerData g κc Pr) (hBF : BaseFactsRing pde K NStar Cr Cd Cg Cε En b T₁)
    (hβ1 : (T₁.pl.P 1).β = 1 / 80)
    (hCdCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cd β ≤ Cg β)
    (hNe : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Real.exp 1 ≤ NStar β)
    (hSpCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → speedLetter En β ≤ Cg β) :
    ∃ T : Tower.TowerData g κc Pr, TowerSpecRing pde K NStar Cr Cg b T ∧
    T.pl.base = T₁.pl.base := by
  obtain ⟨seq, hseq1, h1base, hβ1', hβ2, hBall, hagree, -, hfacts, -⟩ :=
    tower_prefixes_ring pde K NStar Cr Cd Cg Cε En b hH T₁ hBF hβ1
  have hmono : ∀ n, 1 ≤ n → (seq (n + 1)).pl.t n < (seq (n + 1)).pl.t (n + 1) := by
    intro n hn
    obtain ⟨-, -, ⟨hD, hrun⟩, -⟩ := hfacts n hn
    exact hrun.tD_gt.1.trans hrun.tD_gt.2
  obtain ⟨T, hTbase, hagT⟩ := tower_glue_ring Cg b seq hagree hmono hBall
  exact ⟨T, towerSpec_of_glue_ring pde hloc K NStar Cr Cd Cg Cε En b seq T hagT ⟨h1base, hβ1', hβ2⟩
      hfacts hTbase hκ hCdCg hNe hSpCg,
    by rw [← hseq1]; exact (hagT 1 le_rfl).pl.base⟩

end Tower
end EulerBlowup.Ring
