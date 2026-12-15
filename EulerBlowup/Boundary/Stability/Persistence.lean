/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ClosingEstimates
public import EulerBlowup.Boundary.Stability.SublinearVelocity

/-!
# The bootstrap assumptions persist

## Motivation

The energy estimate of the Euler bootstrap is proved for solutions that satisfy Assumption 1'
(the scale times the support size is small) and Assumption 2 (the flow points outward on the
circle `|x| = ν/2`). Why do these two assumptions hold at every time of the life span of the
solution, and not only up to some horizon? (steps 4 and 5 of the Euler outline, the closing of
Part I, Section 6.5; questions `bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.5, improve the bootstrap assumptions on the support
(Assumption 1', (6.114)) and on the flow (Assumption 2, (6.71)) along the solution, and conclude
that they hold for all rescaled times. This file is the continuity argument behind that
conclusion, for a solution of the rescaled system with its life span `[0, T)`.

Let `Q(t)` be Assumption 1' and Assumption 2 at time `t`. If `Q` holds on `[0, t₀)`, then for every
`t < t₀` the split history with horizon `t` (`ClosingEstimates.split`) is a bootstrap history, so
the energy estimate gives `E_{4,m} < E_*` and (6.91) on `[0, t]`, and the growth estimate (6.116)
holds at `t` (`VelocityGrowth`); at `t₀ = 0` the growth estimate holds by the data.
The growth gives the margins: `C_l (1 + S) ≤ m/2` on `[0, t₀)` with `m = min(δ, ν₂, 4⁻⁶)` (the
support control) and a uniform positive margin `μ` in Assumption 2. By continuity in time,
Assumption 2 holds at `t₀`; the support propagates over a short time, so Assumption 1' holds on a
right neighbourhood of `t₀`, and so does Assumption 2. The induction on the real line
(`forall_mem_lifeSpan_of_step`) then gives `Q` on `[0, T)`
(`forall_isSupportSmall_and_isOutgoing`).

## Main results

* `forall_isSupportSmall_and_isOutgoing`: Assumptions 1' and 2 hold at every time of the life
  span (all admissible histories whose support reaches `ν` at time zero, with the closing
  estimates, the growth estimate, the energy estimate for bootstrap histories and the margins
  as hypotheses).
* `forall_mem_lifeSpan_of_step`: continuity induction on a life span. A property that holds on
  a right neighbourhood of `t₀` whenever it holds on `[0, t₀)` holds on `[0, T)` (all
  properties).
* `SplitHistory.outflow` (definition): the quantity `(c_l x + u) · x` of Assumption 2, with
  `SplitHistory.isOutgoing_iff`.
* `SplitHistory.withSplit` (definition): the history with another horizon and another split;
  `SplitHistory.IsAdmissible.withSplit`: it stays admissible.

## Relations

The split on every horizon comes from `ClosingEstimates` (`ClosingEstimates.lean`), and the
growth estimate is `VelocityGrowth` with `SplitHistory.HasVelocityGrowth`
(`SublinearVelocity.lean`). The assumptions `SplitHistory.IsSupportSmall`,
`SplitHistory.IsOutgoing` and the bootstrap histories are defined in `SplitHistory.lean`.

`exists_isGlobalWallSolution` (`Closing.lean`) applies `forall_isSupportSmall_and_isOutgoing` to
the normalized rescaling of the physical solution and derives its hypotheses there.
`Improvement.lean` uses `SplitHistory.outflow` for the margin of Assumption 2.

## What stays open

The margins (`hzero`, `hcontrol`, `hmargin`), the propagation of the support over a short time
(`hprop`) and the continuity of the flow on the circle `|x| = ν/2` (`hopen`, `hclosed`) are
hypotheses of `forall_isSupportSmall_and_isOutgoing`, and so are the energy estimate and the
continuity of the energy for bootstrap histories. `Closing.lean` derives them.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **Continuity induction on a life span.** If a property holds on a right neighbourhood of every
time `t₀ ∈ [0, T)` as soon as it holds on `[0, t₀)`, then it holds on `[0, T)`. -/
theorem forall_mem_lifeSpan_of_step {T : ℝ≥0∞} {Q : ℝ → Prop}
    (hstep : ∀ t₀ ∈ lifeSpan T, (∀ s ∈ Ico 0 t₀, Q s) →
      ∃ h > 0, ∀ s ∈ Ico t₀ (t₀ + h), s ∈ lifeSpan T → Q s) :
    ∀ s ∈ lifeSpan T, Q s := by
  by_contra hbad
  push Not at hbad
  set B := {s | s ∈ lifeSpan T ∧ ¬ Q s} with hB
  have hne : B.Nonempty := by
    obtain ⟨s, hs, hQ⟩ := hbad
    exact ⟨s, hs, hQ⟩
  have hbdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
  set t₀ := sInf B with ht₀
  obtain ⟨s₁, hs₁⟩ := hne
  have ht₀s₁ : t₀ ≤ s₁ := csInf_le hbdd hs₁
  have ht₀0 : 0 ≤ t₀ := le_csInf ⟨s₁, hs₁⟩ fun s hs ↦ hs.1.1
  have ht₀mem : t₀ ∈ lifeSpan T :=
    ⟨ht₀0, (ENNReal.ofReal_le_ofReal ht₀s₁).trans_lt hs₁.1.2⟩
  have hbefore : ∀ s ∈ Ico 0 t₀, Q s := by
    intro s hs
    by_contra hQ
    have hsmem : s ∈ lifeSpan T :=
      ⟨hs.1, (ENNReal.ofReal_le_ofReal (hs.2.le.trans ht₀s₁)).trans_lt hs₁.1.2⟩
    have := csInf_le hbdd ⟨hsmem, hQ⟩
    linarith [hs.2]
  obtain ⟨h, hh, hafter⟩ := hstep t₀ ht₀mem hbefore
  obtain ⟨b, hb, hbt⟩ := exists_lt_of_csInf_lt ⟨s₁, hs₁⟩ (show sInf B < t₀ + h by linarith)
  have hbt₀ : t₀ ≤ b := csInf_le hbdd hb
  exact hb.2 (hafter b ⟨hbt₀, hbt⟩ hb.1)

/-- The quantity `(c_l x + u) · x` of Assumption 2 at time `t`. -/
def SplitHistory.outflow (S : SplitHistory) (t : ℝ) (x : ℝ^2) : ℝ :=
  (S.cl t * x 0 + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x 0) * x 0 +
    (S.cl t * x 1 + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x 1) * x 1

/-- Assumption 2 at time `t` says that the outflow `(c_l x + u) · x` is positive on the part `|x| =
ν/2` of the closed upper half-plane. True by definition. -/
theorem SplitHistory.isOutgoing_iff (S : SplitHistory) (ν t : ℝ) :
    S.IsOutgoing ν t ↔ ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → 0 < S.outflow t x :=
  Iff.rfl

/-- The history with another horizon and another split. -/
def SplitHistory.withSplit (S : SplitHistory) (t : ℝ) (W₁ : ℝ → PerturbationState)
    (φ₁ ψ₂ : ℝ → ℝ^2 → ℝ) : SplitHistory :=
  { S with horizon := t, remainder := W₁, remainderStream := φ₁, modeStream := ψ₂ }

section Persistence

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}
  {ν ν₂ δ ν₁ νG A δu μ : ℝ} {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}

/-- A history keeps its admissibility when the horizon and the split change. -/
theorem SplitHistory.IsAdmissible.withSplit
    (h : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (t : ℝ) (W₁ : ℝ → PerturbationState)
    (φ₁ ψ₂ : ℝ → ℝ^2 → ℝ) : (S.withSplit t W₁ φ₁ ψ₂).IsAdmissible P χ ν S₀ k α ω₀ θ₀ T where
  cutoff := h.cutoff
  order := h.order
  exponent_pos := h.exponent_pos
  exponent_lt := h.exponent_lt
  data := h.data
  lifeSpan_pos := h.lifeSpan_pos
  solution := h.solution
  initial := h.initial
  spatialRate := h.spatialRate
  energy_lt := h.energy_lt
  profileStream := h.profileStream
  slices := h.slices
  symmetric := h.symmetric
  jets := h.jets
  particleField := h.particleField

/-- **The bootstrap assumptions persist** (Part I, Section 6.5): Assumptions 1' and 2 hold on the
whole life span, given the margins of the improvement (`hzero`, `hcontrol`, `hmargin`), the short
time propagation of the support (`hprop`) and the continuity of the flow on the circle
`|x| = ν/2` (`hopen`, `hclosed`). With it the energy estimate, which is proved for bootstrap
histories, applies on every horizon of the life span. Proof: continuity induction
(`forall_mem_lifeSpan_of_step`). If both assumptions hold on `[0, t₀)`, the split histories with
horizons `t < t₀` are bootstrap histories, so the growth estimate holds before `t₀`; it gives
the margin of Assumption 2 up to `t₀` and the support control, and the propagation of the
support and the continuity of the flow extend both assumptions to a right neighbourhood of
`t₀`. -/
theorem forall_isSupportSmall_and_isOutgoing (hadm : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T)
    (E : ClosingEstimates P D χ ν₂ ν₁) (hν : ν₁ ≤ ν) (hδ : δ ≤ ν₁⁻¹)
    (hG : VelocityGrowth P D B χ ν₂ νG A δu) (hGν : νG ≤ ν) (hGδ : δ ≤ νG⁻¹)
    (hboot : ∀ S' : SplitHistory, S'.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ t ∈ Icc 0 S'.horizon, S'.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
        ∀ k, |S'.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k)
    (hcont : ∀ S' : SplitHistory, S'.IsBootstrapHistory P D χ ν ν₂ δ →
      ContinuousOn (S'.energy P χ ν) (Icc 0 S'.horizon))
    (hsupp0 : ν ≤ S.support 0)
    (hm : 0 < min δ (min ν₂ (1 / 4 ^ 6)))
    (hzero : S.scale 0 * (1 + S.support 0) ≤ min δ (min ν₂ (1 / 4 ^ 6)) / 2)
    (hcontrol : ∀ t₀ ∈ lifeSpan T, (∀ t ∈ Ico 0 t₀, S.IsSupportSmall ν₂ δ t) →
      (∀ t ∈ Ico 0 t₀, S.HasVelocityGrowth A δu t) →
      ∀ t ∈ Ico 0 t₀, S.scale t * (1 + S.support t) ≤ min δ (min ν₂ (1 / 4 ^ 6)) / 2)
    (hμ : 0 < μ)
    (hmargin : ∀ t ∈ lifeSpan T, S.HasVelocityGrowth A δu t → S.IsSupportSmall ν₂ δ t →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → μ ≤ S.outflow t x)
    (hprop : ∀ t₀ ∈ lifeSpan T, ∃ h > 0, ∀ t₁ ∈ Icc 0 t₀, t₀ - h < t₁ →
      S.scale t₁ * (1 + S.support t₁) ≤ min δ (min ν₂ (1 / 4 ^ 6)) / 2 →
      ∀ t ∈ Icc t₁ (t₀ + h), t ∈ lifeSpan T → S.IsSupportSmall ν₂ δ t)
    (hopen : ∀ t₀ ∈ lifeSpan T, S.IsOutgoing ν t₀ →
      ∃ h > 0, ∀ t ∈ Ico t₀ (t₀ + h), t ∈ lifeSpan T → S.IsOutgoing ν t)
    (hclosed : ∀ t₀ ∈ lifeSpan T, 0 < t₀ →
      (∀ t ∈ Ico 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → μ ≤ S.outflow t x) →
      S.IsOutgoing ν t₀) :
    ∀ t ∈ lifeSpan T, S.IsSupportSmall ν₂ δ t ∧ S.IsOutgoing ν t := by
  set m := min δ (min ν₂ (1 / 4 ^ 6)) with hmdef
  have hlife : ∀ {t₀ t : ℝ}, t₀ ∈ lifeSpan T → t ∈ Icc 0 t₀ → t ∈ lifeSpan T :=
    fun ht₀ ht ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt ht₀.2⟩
  -- the growth estimate at a horizon where the assumptions hold before it
  have hgrowth : ∀ t ∈ lifeSpan T, (∀ s ∈ Icc 0 t, S.IsSupportSmall ν₂ δ s) →
      (t = 0 ∨ ∀ s ∈ Icc 0 t, S.IsOutgoing ν s) → S.HasVelocityGrowth A δu t := by
    intro t ht hA1 hcase
    obtain ⟨W₁, φ₁, ψ₂, hsplit⟩ := E.split ν hν δ hδ (S.withSplit t S.remainder
      S.remainderStream S.modeStream) S₀ k α ω₀ θ₀ T (hadm.withSplit _ _ _ _) ht hsupp0 hA1
    set S' := S.withSplit t W₁ φ₁ ψ₂ with hS'
    have hsplit' : S'.IsSplit P D χ ν := hsplit
    have hadm' : ∃ (S₀ : ℝ) (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ) (T : ℝ≥0∞),
        S'.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T ∧ S'.horizon ∈ lifeSpan T :=
      ⟨S₀, k, α, ω₀, θ₀, T, hadm.withSplit _ _ _ _, ht⟩
    have hrun : runningMax (S'.energy P χ ν) S'.horizon < ENNReal.ofReal energyThreshold ∧
        ∀ s ∈ Ico 0 S'.horizon, ∀ k,
          |S'.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k := by
      rcases hcase with rfl | hA2'
      · refine ⟨?_, fun s hs ↦ absurd hs.2 (not_lt.2 hs.1)⟩
        have h0 : runningMax (S'.energy P χ ν) 0 = S'.energy P χ ν 0 := by
          simp [runningMax, Icc_self]
        change runningMax (S'.energy P χ ν) 0 < _
        rw [h0, hsplit'.energy_zero le_rfl]
        exact hadm.energy_lt
      · have hB : S'.IsBootstrapHistory P D χ ν ν₂ δ :=
          { admissible := hadm'
            split := hsplit'
            support_ge := hsupp0
            support := hA1
            outgoing := hA2' }
        refine ⟨runningMax_lt ht.1 (hcont S' hB) fun s hs ↦ (hboot S' hB s hs).1,
          fun s hs ↦ (hboot S' hB s (Ico_subset_Icc_self hs)).2⟩
    exact hG ν hGν δ hGδ S' ⟨hadm', hsplit', hsupp0, hA1⟩ hrun.1 hrun.2
  refine forall_mem_lifeSpan_of_step fun t₀ ht₀ hbefore ↦ ?_
  -- the growth estimate before `t₀`
  have hgrowth_before : ∀ t ∈ Ico 0 t₀, S.HasVelocityGrowth A δu t := by
    intro t ht
    have htl : t ∈ lifeSpan T := hlife ht₀ (Ico_subset_Icc_self ht)
    refine hgrowth t htl (fun s hs ↦ (hbefore s ⟨hs.1, hs.2.trans_lt ht.2⟩).1)
      (Or.inr fun s hs ↦ (hbefore s ⟨hs.1, hs.2.trans_lt ht.2⟩).2)
  -- Assumption 2 at `t₀`
  have hA2t₀ : S.IsOutgoing ν t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
    · subst h0
      have hA1 : ∀ s ∈ Icc (0 : ℝ) 0, S.IsSupportSmall ν₂ δ s := by
        intro s hs
        rw [show s = 0 from le_antisymm hs.2 hs.1]
        exact hzero.trans_lt (half_lt_self hm)
      have hg := hgrowth 0 ht₀ hA1 (Or.inl rfl)
      exact fun x hx hxν ↦ hμ.trans_le (hmargin 0 ht₀ hg (hA1 0 ⟨le_rfl, le_rfl⟩) x hx hxν)
    · refine hclosed t₀ ht₀ hpos fun t ht ↦ ?_
      exact hmargin t (hlife ht₀ (Ico_subset_Icc_self ht)) (hgrowth_before t ht)
        (hbefore t ht).1
  -- Assumption 1' after `t₀`
  have hctl := hcontrol t₀ ht₀ (fun t ht ↦ (hbefore t ht).1) hgrowth_before
  obtain ⟨h₁, hh₁, hprop₁⟩ := hprop t₀ ht₀
  have hA1after : ∀ t ∈ Ico t₀ (t₀ + h₁), t ∈ lifeSpan T → S.IsSupportSmall ν₂ δ t := by
    rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
    · subst h0
      exact fun t ht htl ↦ hprop₁ 0 ⟨le_rfl, le_rfl⟩ (by linarith) hzero t
        ⟨ht.1, ht.2.le⟩ htl
    · set t₁ := max (t₀ - h₁ / 2) (t₀ / 2) with ht₁
      have ht₁0 : 0 ≤ t₁ := le_max_of_le_right (by linarith)
      have ht₁t₀ : t₁ < t₀ := max_lt (by linarith) (by linarith)
      have ht₁h : t₀ - h₁ < t₁ := lt_max_of_lt_left (by linarith)
      exact fun t ht htl ↦ hprop₁ t₁ ⟨ht₁0, ht₁t₀.le⟩ ht₁h (hctl t₁ ⟨ht₁0, ht₁t₀⟩) t
        ⟨ht₁t₀.le.trans ht.1, ht.2.le⟩ htl
  obtain ⟨h₂, hh₂, hA2after⟩ := hopen t₀ ht₀ hA2t₀
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun t ht htl ↦ ⟨?_, ?_⟩⟩
  · exact hA1after t ⟨ht.1, ht.2.trans_le (by simp)⟩ htl
  · exact hA2after t ⟨ht.1, ht.2.trans_le (by simp)⟩ htl

end Persistence

end Euler.BoundaryBlowup
