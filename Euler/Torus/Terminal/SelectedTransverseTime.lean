/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalSelectedTransverseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Terminal.TransverseTime

/-!
# The oscillatory corrections of the expansion in the time norms

At level `i ≥ 2` of the expansion, `V_i` and its pressure `p_i` solve the transverse equation.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTransverse_timeJet_le`: if
`‖V_i‖ ≤ C₀ ‖f‖` in the weighted norm for the source `f` and the coefficients are at most `C` in
`J_q`, then `J_q(V_i) + freq J_q(p_i) ≤ transverseTimeCost T n q C₀ C * J_q(f)` in the weighted
norms. `TorusEuler.HierarchyTwistedProfile.transverseTimeCost_le_parentPower` bounds the cost by a
multiple of `D^(a+b(q+1))` when `C₀ ≤ A₀ D^a`, `C ≤ A D^b`, `D ≥ 1` and `T ≤ 1`.
`Euler.Torus.Terminal.InductiveTransverseTime` applies both, the first through
`selectedTransverse_timeJet_le_of_spatialRow`.

## Motivation

At each level `i` from `2` to the depth `P`, the oscillatory correction `V_i` of the expansion and
its pressure `𝗽_i` are the solution of the transverse equation (5.15) of the paper with the source
`f_i + f_i^S` of that level. The auxiliary note on terminal smoothness bounds their time
derivatives by those of the source (Section 2, the paragraph on the two inverses): the bound
(5.21) holds in the norms `J_q` with a constant times a power of the parent frequency. The time
bound for one transverse solve is proved for an abstract solution. Does it apply to the profiles
that the expansion selects, and how does its constant depend on the parent? This module applies
it to the profiles of the expansion over a parent geometry, in the form that the table of norms
of the induction over the levels uses, and shows that the constant is one power of the parent
scale. The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

By the construction of the expansion, the profile and the pressure of level `i` are the output
of the transverse solve for the source of level `i`. So the time bound for a solve applies to
them as it stands. It has two inputs: the bound at the time order zero, which is the estimate
(5.21) of the paper for the same profiles, and bounds in `J_q` for the four coefficients of the
equation. Its constant is a polynomial in these two inputs: of degree one in the constant `C₀`
of the order zero and of degree `q + 1` in the bound `C` for the coefficients. If
`C₀ ≤ A₀ D^a` and `C ≤ A D^b` with `D ≥ 1`, and the slab has length at most one, the polynomial is
at most its value at `(A₀, A)` on a slab of length one times `D^(a + b (q + 1))`. In this way the
power of the parent scale is separated from the constants that depend on the order.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.transverseTimeCost_le_parentPower`: for
  `0 ≤ T ≤ 1`, `D ≥ 1`, `0 ≤ C₀ ≤ A₀ D^a` and `0 ≤ C ≤ A D^b`,
  `transverseTimeCost T n q C₀ C ≤ transverseTimeCost 1 n q A₀ A · D^(a + b (q + 1))`.
* **definition**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTransverseForce`: the
  source `f_i + f_i^S` of the transverse equation of level `i` of an expansion.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedTransverse_timeJet_le`:
  for the expansion of depth `P` over a parent geometry and a level `2 ≤ i ≤ P`, if in the
  weighted norm of order `n` the profile `V_i` is at most `C₀` times its source, and the four
  coefficients of the transverse equation are at most `C` in the unweighted `J_q` of order `n`,
  then the weighted `J_q` norm of `V_i` plus `λ` times that of `𝗽_i` is at most
  `transverseTimeCost T n q C₀ C` times the weighted `J_q` norm of the source.
* **family** `PhysicalApproximationData.selectedTransverse_timeJet_le_of_spatialRow`, in the
  namespace `TorusEuler.HierarchyTwistedProfile`: the same conclusion when the hypothesis at the
  time order zero is the entry of the table of norms without time derivatives: the norm of `V_i`
  plus `λ` times that of `𝗽_i` is at most `C₀` times the norm of the source.

## Relations

The time bound for one solve is `TorusEuler.HierarchyTwistedProfile.TransverseResult.timeJet_bound`
(`Euler.Torus.Terminal.TransverseTime`), with the cost
`TorusEuler.HierarchyTwistedProfile.transverseTimeCost` and the coefficients
`TorusEuler.HierarchyTwistedProfile.TransverseTimeCoefficients`. That the profile of level `i` is
the output of the solve is `TorusEuler.FiniteHierarchySolvers.construct_transverse_selected`
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`). The table of norms without time
derivatives is `TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels`
(`Euler.Torus.Hierarchy.ActualNorms`). The two theorems and the lemma are used by
`TorusEuler.InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseTimeBudget_of_stage`
(`Euler.Torus.Terminal.InductiveTransverseTime`), which
`TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeBudget` applies to a
scheduled step.

## What stays open

The bound at the time order zero and the bounds for the four coefficients are hypotheses. The
first is supplied in `Euler.Torus.Terminal.InductiveTransverseTime` from the estimate for the
transverse solve without time derivatives, the second in
`Euler.Torus.Terminal.ScheduledTransverseTime` from the bounds for the coefficients of the
parent. The source of each level is not bounded here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T D : ℝ} {k : Vec3}

/-- Replacing the analytic bounds by old-parent powers leaves one power
depending only on the time order and the input powers.

Let `0 ≤ T ≤ 1` and `D ≥ 1`. If `0 ≤ C₀ ≤ A₀ D^a` and `0 ≤ C ≤ A D^b`, then
`transverseTimeCost T n q C₀ C ≤ transverseTimeCost 1 n q A₀ A · D^(a + b (q + 1))`.

This separates the power of the parent scale in the constant of the time bound for the
transverse solve from the constants that depend on the order, which are fixed before the
schedule. The proof bounds the three factors of the cost one by one, each by its value at
`(A₀, A)` times a power of `D`, and adds the exponents. -/
theorem transverseTimeCost_le_parentPower {C₀ C A₀ A : ℝ} {a b n q : ℕ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hD : 1 ≤ D) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (h₀ : C₀ ≤ A₀ * D ^ a) (h₁ : C ≤ A * D ^ b) :
    transverseTimeCost T n q C₀ C ≤ transverseTimeCost 1 n q A₀ A * D ^ (a + b * (q + 1)) := by
  let K := terminalApplyFieldCost Vec3 Vec3 n
  let L := terminalApplyFieldCost Vec3 ℝ n
  have hK : 0 ≤ K := terminalApplyFieldCost_nonneg Vec3 Vec3 n
  have hL : 0 ≤ L := terminalApplyFieldCost_nonneg Vec3 ℝ n
  have hA₀ : 0 ≤ A₀ := nonneg_of_mul_nonneg_left (hC₀.trans h₀) (by positivity)
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (hC.trans h₁) (by positivity)
  have haD : 1 ≤ D ^ a := one_le_pow₀ hD
  have hbD : 1 ≤ D ^ b := one_le_pow₀ hD
  -- each factor of the cost is at most its value at `(A₀, A)` times a power of `D`
  have hw₀ : C₀ + 1 ≤ (A₀ + 1) * D ^ a := by
    rw [add_mul, one_mul]
    exact add_le_add h₀ haD
  have hwL : 1 + 2 * L * C ≤ (1 + 2 * L * A) * D ^ b := by
    rw [add_mul, one_mul, mul_assoc (2 * L)]
    exact add_le_add hbD (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hwK : 1 + T * K * C ≤ (1 + K * A) * D ^ b := by
    rw [add_mul, one_mul, mul_assoc K]
    refine add_le_add hbD ((mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hK hT₁) hC).trans ?_)
    exact mul_le_mul_of_nonneg_left h₁ hK
  have htail : 2 * L * C ≤ 2 * L * A * D ^ (a + b * (q + 1)) := by
    rw [mul_assoc (2 * L)]
    have hb : b ≤ a + b * (q + 1) := by rw [Nat.mul_succ]; omega
    exact mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hb) hA))
      (by positivity)
  -- multiply the bounds of the factors and add the exponents
  unfold transverseTimeCost
  change (1 + 2 * L * C) * ((1 + T * K * C) ^ q * (C₀ + 1)) + 2 * L * C ≤ _
  calc
    _ ≤ ((1 + 2 * L * A) * D ^ b) * ((((1 + K * A) * D ^ b) ^ q) * ((A₀ + 1) * D ^ a)) +
        2 * L * A * D ^ (a + b * (q + 1)) := by
      refine add_le_add (mul_le_mul hwL (mul_le_mul (pow_le_pow_left₀ (by positivity) hwK q) hw₀
        (by positivity) (by positivity)) (by positivity) (by positivity)) htail
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_succ, pow_add D a, pow_add D (b*q)]
      change _ = ((1 + 2 * L * A) * ((1 + 1 * K * A) ^ q * (A₀ + 1)) + 2 * L * A) *
        (D ^ a * (D ^ (b * q) * D ^ b))
      ring

section Actual

variable {U : Velocity} {X : ℝ → Velocity} {hT : 0 < T}
  {d : ParentGeometry hT U X k} {p : Pressure} {P i : ℕ}

local notation "VQ" => HierarchyTwistedProfile T k Vec3

/-- The actual source selected by the finite recurrence at a transverse
correction level. For the expansion `cfg` and a level `i` it is `-(H - ⟨H⟩)` minus the advection
of the phase by the means, where `H` is the field of (5.25), (5.26) at the level `i`: the source
`f_i + f_i^S` of (5.27) and (5.28), with which the transverse equation of level `i` is solved.
The time bounds for the oscillatory corrections are stated with its norm on the right. -/
abbrev PhysicalApproximationData.selectedTransverseForce (cfg : PhysicalApproximationData d p P)
    (i : ℕ) : VQ :=
  let H := cfg.operators.sourceBeforeMean cfg.profiles P cfg.leading.completionSwitch i;
  -(H - cfg.operators.average H) -
    hierarchyAdvectionAtLevel P 1 i (cfg.operators.meanPhaseProduct cfg.profiles)

/-- The time inverse applies to the exact forcing and both exact retained
profiles of a selected hierarchy, with the same level-zero spatial estimate.

Let `cfg` be the expansion of depth `P` over a parent geometry on `[0, T]`, let `2 ≤ i ≤ P`, and
let `γ` be continuous and positive on `[t₀, T]`. Write `W`, `Q` for the weighted norms of order `n`
of vector and scalar profiles and `N`, `NP` for the unweighted norms of order `n` of the two kinds
of coefficients. Assume `W (V_i) ≤ C₀ · W (f)` for the source `f = selectedTransverseForce i`, and
that the four coefficients of the transverse equation, with the wave vector divided by
`freq > 0` in the two coefficients of the pressure, are at most `C` in the norms `J_q` built on
`N` and `NP`; `C₀, C ≥ 0`. Then the norm `J_q` built on `W` of `V_i`, plus `freq` times the norm
`J_q` built on `Q` of the pressure of level `i`, is at most `transverseTimeCost T n q C₀ C` times
the norm `J_q` built on `W` of `f`.

This is the bound (5.21) of the paper for the time derivatives, for the profiles of the
expansion. The proof identifies the profile and the pressure of level `i` with the output of the
transverse solve for `f` and applies `TransverseResult.timeJet_bound`. -/
theorem PhysicalApproximationData.selectedTransverse_timeJet_le (cfg : PhysicalApproximationData d p P)
    (hi : i ∈ Finset.Icc 2 P)
    {t₀ freq : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (hf : 0 < freq)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (ℓ h : ℝ) (n q : ℕ) {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) :
    let W := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
    let Q := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
    let N := unweightedSeminorm (E := Vec3 →L[ℝ] Vec3) (k := k) False ℓ h n hT
    let NP := unweightedSeminorm (E := Vec3 →L[ℝ] ℝ) (k := k) False ℓ h n hT
    let coeff := d.oscillation.timeCoefficients freq hf.ne'
    W (cfg.profiles.V i) ≤ C₀ * W (cfg.selectedTransverseForce i) →
    timeJetSeminorm hT q N coeff.velocity ≤ C →
    timeJetSeminorm hT q N coeff.source ≤ C →
    timeJetSeminorm hT q NP coeff.pressureVelocity ≤ C →
    timeJetSeminorm hT q NP coeff.pressureSource ≤ C →
    timeJetSeminorm hT q W (cfg.profiles.V i) + freq * timeJetSeminorm hT q Q (cfg.profiles.p i) ≤
      transverseTimeCost T n q C₀ C * timeJetSeminorm hT q W (cfg.selectedTransverseForce i) := by
  dsimp only
  intro hbase hA hB hP hQ
  obtain ⟨hF, hV, hp⟩ := cfg.solvers.construct_transverse_selected hi cfg.leading.completionSwitch
    cfg.parentResidual cfg.parentResidual_average cfg.leading.output
  let r := solveTransverse hT d.inverse d.strain d.covector d.oscillation (cfg.selectedTransverseForce i) hF
  have hVEq : cfg.profiles.V i = r.output.V := hV
  have hpEq : cfg.profiles.p i = r.output.p := hp
  rw [hVEq] at hbase
  rw [hVEq, hpEq]
  exact r.timeJet_bound hT ht₀ htT hγ hγ₀ ℓ h n q hf
    (d.oscillation.timeCoefficients freq hf.ne') hC₀ hC hbase hA hB hP hQ

/-- The undifferentiated bound can be supplied as the ordinary measured
oscillatory row, with its carrier-normalized pressure included.

The statement is that of `selectedTransverse_timeJet_le` with a different hypothesis at the time
order zero: in the table of norms of the expansion without time derivatives
(`actualMeasuredLevels`), the entry of the oscillatory profile of level `i`, which is the weighted
norm of `V_i` plus `freq` times that of its pressure, is at most `C₀` times the entry of the
source of level `i`. This is the form in which the bound (5.21) of the paper is available for a
stage of the construction. The proof drops the pressure from the left side and applies
`selectedTransverse_timeJet_le`. -/
theorem PhysicalApproximationData.selectedTransverse_timeJet_le_of_spatialRow
    (cfg : PhysicalApproximationData d p P) (hi : i ∈ Finset.Icc 2 P)
    {t₀ freq : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (hf : 0 < freq)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (ℓ h : ℝ) (n q : ℕ) {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) :
    let W := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
    let Q := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
    let N := unweightedSeminorm (E := Vec3 →L[ℝ] Vec3) (k := k) False ℓ h n hT
    let NP := unweightedSeminorm (E := Vec3 →L[ℝ] ℝ) (k := k) False ℓ h n hT
    let coeff := d.oscillation.timeCoefficients freq hf.ne'
    let spatial := actualMeasuredLevels cfg.operators cfg.profiles P cfg.leading.completionSwitch
      cfg.parentResidual freq hf.le ℓ h hT ht₀ htT γ hγ hγ₀
    spatial.osc n i ≤ C₀ * spatial.oscSource n i →
    timeJetSeminorm hT q N coeff.velocity ≤ C →
    timeJetSeminorm hT q N coeff.source ≤ C →
    timeJetSeminorm hT q NP coeff.pressureVelocity ≤ C →
    timeJetSeminorm hT q NP coeff.pressureSource ≤ C →
    timeJetSeminorm hT q W (cfg.profiles.V i) + freq * timeJetSeminorm hT q Q (cfg.profiles.p i) ≤
      transverseTimeCost T n q C₀ C * timeJetSeminorm hT q W (cfg.selectedTransverseForce i) := by
  dsimp only
  intro hspatial
  let W := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
  let Q := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
  have hi₁ : i ≠ 1 := by have := (Finset.mem_Icc.mp hi).1; omega
  change W (cfg.profiles.V i) + freq * Q (cfg.profiles.p i) ≤
    C₀ * (if i = 1 then 0 else W (cfg.selectedTransverseForce i)) at hspatial
  rw [ite_eq_right hi₁] at hspatial
  exact cfg.selectedTransverse_timeJet_le hi ht₀ htT hf hγ hγ₀ ℓ h n q hC₀ hC
    ((le_add_of_nonneg_right (mul_nonneg hf.le (apply_nonneg Q _))).trans hspatial)

end Actual

end

end TorusEuler.HierarchyTwistedProfile
