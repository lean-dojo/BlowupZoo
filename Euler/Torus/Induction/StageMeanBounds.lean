/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStageMeanBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalMeanBounds
public import Euler.Torus.Induction.ParentGeometry
public import Euler.Torus.Induction.StageVelocityJetBounds

/-!
# The mean solve over a stage of the induction: Proposition 5.2 with uniform constants

Over a stage of the induction, the mean correction of a level is bounded by its source, with
constants independent of the stage. `TorusEuler.InductiveEulerStage.exists_onSlab_meanSeminormBound`
gives `p`, `s₀` and `C n ≥ 0` with `‖B‖_[n] ≤ C n λ_j^(9(p+2+2s)) ‖f‖_[n+1]` for every stage with
`λ_j ≥ 2` on `[0, T]`, `T ≤ 1`, every `s ≥ s₀` and every source `f` equal to its phase average. Here
`B` is the mean that the solvers select for `f`, and the label radius is `λ_j^(-9s)`.
`Euler.Torus.Induction.ProfileBounds` uses it for all levels.

## Motivation

Each level of the expansion over a parent has a mean correction `B`, which solves the linearized
Euler equation (5.11) of the paper with zero displacement at both ends of the time slab.
Proposition 5.2 (Section 5.3) bounds it by its source: `‖B‖_[n] ≤ C_n D^C ‖f̄‖_[n+1]`, which is
(5.12). Does this bound hold for the parents of the induction with one exponent and one family of
constants, whatever the stage, the slab and the level? This module proves that it does. The level
bounds of Theorem 5.6 for the expansions of Theorem 7.1 need it.

## The idea

The general bound holds for a smooth periodic velocity `U` with flow `X` on `[0, T]`, `T ≤ 1`,
when a number `D ≥ 2` bounds the Jacobians of the flow and of its inverse and the derivatives of
`U` satisfy `|∇ᵏU| ≤ R_n Dᵏ` for `1 ≤ k ≤ n`. For a stage `U_j` of the induction take `D = λ_j⁹`.
The Jacobians are at most `λ_j ≤ D` by (T2). The stage has frequencies at most `2 λ_j⁵` and size
at most `λ_j` by (T1) and (T2), so the Bernstein inequality gives `|∇ᵏU_j| ≤ K_k λ_j^(5k+1)`, which
is at most `R_n Dᵏ` with constants `R_n` that do not depend on the stage. So the constants of the
general bound, which depend only on the sequence `R_n`, serve for all stages at once. The label
radius is `ℓ = D⁻ˢ = λ_j^(-9s)` for any `s` above a threshold, and the bound has the power
`D^(p + 2 + 2s)`. It is the concrete unweighted bound for the mean solve on each endpoint slab of
the induction, uniform in the parent and in the level of the correction.

## Main results

* **family** `TorusEuler.InductiveEulerStage.exists_onSlab_meanSeminormBound`: there are exponents
  `p` and `s₀` and constants `C_n ≥ 0` such that for every schedule, every stage `U_j` with
  `λ_j ≥ 2`, restricted to a slab `[0, T]` with `T ≤ 1` and with its coefficient profiles, every
  `s ≥ s₀`, every phase width `h`, every order `n` and every source that does not depend on the
  phase, the mean `B` that the solvers of the expansion select satisfies
  `‖B‖_[n] ≤ C_n λ_j^(9(p + 2 + 2s)) ‖source‖_[n+1]`. Both norms are the unweighted norm of (D.1)
  with the label radius `λ_j^(-9s)`.

## Relations

The theorem is a corollary of
`TorusEuler.HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound`
(`Euler.Torus.Hierarchy.PhysicalMeanBounds`), applied with the derivative bounds
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds`
(`Euler.Torus.Induction.StageVelocityJetBounds`) and with the restriction of a stage to a slab,
`TorusEuler.InductiveEulerStage.OnSlab` (`Euler.Torus.Induction.ParentGeometry`).
`TorusEuler.InductiveEulerStage.OnSlab.exists_inductiveProfileBounds`
(`Euler.Torus.Induction.ProfileBounds`) uses it as the mean part of the recurrence between the
levels of the expansion.

## What stays open

The exponent `p`, the threshold `s₀` and the constants `C_n` are not computed. The bound is for the
solution that the solvers select, which has zero displacement at both ends; nothing is said about
other solutions of the mean equation. The source must equal its phase average. The loss of one
derivative, from `n` to `n + 1`, is that of Proposition 5.2.
-/

@[expose] public section

open Set

namespace TorusEuler.InductiveEulerStage

open HierarchyTwistedProfile

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The physical mean callback for the actual parent, at label radius
`(λ ^ (9 * s))⁻¹`. The exponent and the constants are selected before
the parent, endpoint, depth and source.

Statement: there are natural numbers `p` and `s₀` and constants `C n ≥ 0` with the following
property. Let `parent` be a stage of index `j` of any schedule with `λ = P.frequency j ≥ 2`, and
let `data` be its restriction to a slab `[0, T]` with `T ≤ 1`, with its coefficient profiles. For
every `s ≥ s₀`, every phase width `h`, every order `n` and every source `force` that equals its
phase average, the mean `B` that the solvers of the expansion select for this source satisfies
`‖B‖_[n] ≤ C n * λ ^ (9 * (p + 2 + 2 * s)) * ‖force‖_[n+1]` in the unweighted norm with the label
radius `(λ ^ (9 * s))⁻¹`.

This is the bound (5.12) of Proposition 5.2 for the parents of the induction, and
`TorusEuler.InductiveEulerStage.OnSlab.exists_inductiveProfileBounds` uses it for the means of all
levels. The proof applies the general bound
`TorusEuler.HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound` with `D = λ⁹`: the
Jacobians of the flow are at most `λ ≤ D` by the stage, and the derivative of the order `r` of
the velocity is at most `R m * D ^ r` for `1 ≤ r ≤ m`, by the Bernstein bounds of the stage. -/
theorem exists_onSlab_meanSeminormBound :
    ∃ (p s₀ : ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {P : InductiveEulerParameters} {j : ℕ} {activation T : ℝ}
        {parent : InductiveEulerStage P j activation} {k : Vec3}
        {hT : 0 < T} (data : parent.OnSlab hT k) (hT₁ : T ≤ 1),
      2 ≤ P.frequency j →
      ∀ s : ℕ, s₀ ≤ s → ∀ (h : ℝ) (n : ℕ)
        (force : HierarchyTwistedProfile T k Vec3)
        (hforce : (HierarchyTwistedProfile.twistedHierarchyOperators hT
          data.geometry.inverse data.geometry.strain data.geometry.covector).average force = force),
        let freq := P.frequency j
        let ℓ := (freq ^ (9 * s))⁻¹
        let solvers := HierarchyTwistedProfile.physicalSolvers hT hT₁
          data.geometry.inverse data.geometry.strain data.geometry.covector
          data.geometry.mean data.geometry.oscillation
        unweightedSeminorm False ℓ h n hT (solvers.solveMean force hforce).val.B ≤
          C n * freq ^ (9 * (p + 2 + 2 * s)) * unweightedSeminorm False ℓ h (n + 1) hT force := by
  obtain ⟨R, hR, hJets⟩ := exists_velocity_jet_bounds
  obtain ⟨p, s₀, C, hC, hMean⟩ := HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound R hR
  refine ⟨p, s₀, C, hC, ?_⟩
  intro P j activation T parent k hT data hT₁ hFreq s hs h n force hforce
  let freq := P.frequency j
  let D := freq ^ 9
  let geom := data.geometry
  have hfreq : 1 ≤ freq := (by norm_num : (1 : ℝ) ≤ 2).trans hFreq
  have hfreqD : freq ≤ D := by
    simpa only [pow_one] using (pow_le_pow_right₀ hfreq (by decide : 1 ≤ 9))
  have hD : 2 ≤ D := hFreq.trans hfreqD
  -- the Jacobians of the flow and of its inverse are at most `λ ≤ D`
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
      ‖fderiv ℝ (parent.flow 0 t) a‖ ≤ D :=
    (((data.deformationOn.bounds t ht).2.1 a).2).trans hfreqD
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
      ‖fderiv ℝ (parent.flow t 0) (parent.flow 0 t a)‖ ≤ D :=
    (((data.deformationOn.bounds t ht).2.2 (parent.flow 0 t a)).2).trans hfreqD
  -- the derivatives of the velocity, from its Fourier band
  have hUjets (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖iteratedFDeriv ℝ r (parent.velocity t) x‖ ≤ R m * D ^ r :=
    hJets parent hfreq m r hr hrm t (data.subset ht) x
  have hGin : geom.mean.inverse_bound ≤ D := data.inverse_bound.le.trans hfreqD
  have hMin : geom.mean.strain_bound ≤ D := data.strain_bound.le
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
      geom.mean.strain (t, toUnitTorus a) = fderiv ℝ (parent.velocity t) (parent.flow 0 t a) :=
    (geom.mean.strain_value (t, a, 0) ⟨ht, mem_univ _⟩).symm.trans
      (geom.strain_value (t, a, 0) ⟨ht, mem_univ _⟩)
  -- the general bound with `D = λ⁹`
  have hBound := hMean hT hT₁ hD data.deformationOn.flow data.smooth_velocity
    (fun t _ => parent.periodic_velocity t) hF hG hUjets
    geom.inverse geom.strain geom.covector geom.mean hGin hMin geom.deformation_value hM
    geom.oscillation s hs h n force hforce
  simpa only [D, freq, ← pow_mul] using hBound

end

end TorusEuler.InductiveEulerStage
