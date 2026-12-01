/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperPhysicalLaterStep.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.GenericPhysicalPressure
public import Euler.Torus.Paper.GenericPhysicalResidual
public import Euler.Torus.Paper.GenericWaveSwitchDepth
public import Euler.Torus.Paper.PhysicalApproximationBounds
public import Euler.Torus.Paper.PhysicalParentInputs
public import Euler.Torus.Paper.PhysicalStepBudget

/-!
# Lemmas 5.8, 5.9 and 5.10 over a truncated parent, for every smooth switch

## Motivation

What does one step of the construction produce, under the hypotheses of Subsection 5.1 alone?
Lemmas 5.8, 5.9 and 5.10 of the paper (Subsection 5.6) answer for the approximate solution
`V = U + W♮` of the expansion of depth `P`: it is smooth, odd and divergence free and solves the
Euler equations up to the residual `R_V`, with the bounds (5.47) and (5.48); the added pressure
has a Hessian bounded above, (5.49), and the gradient at the origin is that of the parent plus
the rank-one term of the wave up to `λ^(-1/3)`, (5.50); and the flow of `V` plus a small
perturbation has deformation at most `C_step λ^(1/4)`, (5.53). This module proves the three
lemmas together, for one and the same expansion, under the smallness condition (5.43),
`C_step λ^(-1/12) ≤ 1` with `C_step = Γ_P D^b`.

## The idea

From the central wave one seed on the envelope is built, once. A switch is any smooth function
of time with values in `[0, 1]` that vanishes before the activation time. For each switch the
switched seed is level one of an expansion, and Theorem 5.6 bounds all its levels. The Eulerian
bounds are then read off. Lemma 5.7 turns the profile bounds into bounds for the oscillation
and the mean. The residual is the reading of the remainder `R_P`, of size `λ^(-5/4-2P/3)` before
two derivatives are taken, plus the switching term, which is the derivative of the switch
times the wave. The Hessian of the leading pressure is bounded above because the profile has
slope at least `-Ch` and `κ·Ma > 0`; the higher oscillatory pressures and the mean pressure are
smaller. The gradient at the origin comes from `F_h'(0) = 1`. The deformation follows from a
flow in the label and the phase as independent variables, in which the velocity gradient is
small. All constants that depend on the depth are collected into one number `Γ_P`, and all
powers of `D` into one exponent `b`.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`:
  there are exponents `a ≥ 30` and `b ≥ 1`, constants `Γ_P ≥ 1` and tables of constants for the
  Hölder bounds such that the following holds. Let the parent satisfy the hypotheses of
  Subsection 5.1 with the numbers `D` and `λ`, be odd and divergence free with an odd residual
  and a smooth periodic pressure. Let `0 ≤ t₀ < T`, `P ≥ 2`, and let the central wave have
  `|κ(t₀, 0)| = λ`, satisfy (5.5) with `D`, and have `γ ≤ 1` on `[t₀, T]`. If
  `Γ_P D^b λ^(-1/12) ≤ 1`, then there is a seed on the envelope of radius `D⁻ᵃ` such that for
  every smooth switch `χ̃` with values in `[0, 1]` that vanishes before `t₀` there is an expansion
  of depth `P` with level one `χ̃ A_1` that has all the conclusions of Lemmas 5.8, 5.9 and 5.10
  (`TorusEuler.HierarchyTwistedProfile.PaperPhysicalApproximationBounds`), with the step
  constant `Γ_P D^b` and with `‖χ̃' γ‖_∞` in the bound for the residual.

## Relations

The theorem assembles results of this folder for an arbitrary switch. Theorem 5.6 is
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_hierarchy_depth_of_cutoff`
(`Euler.Torus.Paper.GenericWaveSwitchDepth`). The regularity and the equation (5.46) are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.assemble_of_parent`
(`Euler.Torus.Hierarchy.PhysicalApproximation`). The Hölder bounds are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_profileHolder_of_levels`
(`Euler.Torus.Paper.PhysicalApproximationBounds`), the bound for the residual
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.residual_holder_of_paperCutoff`
(`Euler.Torus.Paper.GenericPhysicalResidual`), the pressure and the central gradient
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_pressureCenter`
(`Euler.Torus.Paper.ApproximateSolution`) with the leading bound of
`Euler.Torus.Paper.GenericPhysicalPressure`, and the flow
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma510_flowBounds`
(`Euler.Torus.Paper.FlowBounds`). The bounds for the parent are
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_physicalParentInputs`
(`Euler.Torus.Paper.PhysicalParentInputs`), and the constant `Γ_P` is chosen by
`TorusEuler.exists_paperPhysicalStepBudget` (`Euler.Torus.Paper.PhysicalStepBudget`). No other
module uses the theorem: the authors' ledger lists it under Lemmas 5.8, 5.9 and 5.10. The main
theorems do not go through it; they prove the same bounds for the expansion that the induction
selects.

## What stays open

The two conditions (5.5) for the central wave and the bound `γ ≤ 1` are hypotheses; Section 6
supplies them. The statement covers more switches than the paper uses: the switch of the first
wave, identically one, and the switch of Subsection 6.2 are two instances. The exponent `a` of
the radius is one fixed number here, and the Hölder bounds of (5.48) have their own constants
for each order in the place of `C_{m,P}`. The numbers `a`, `b`, `Γ_P` are not computed. The
cutoff in frequency, Proposition 5.11, is a separate statement
(`TorusEuler.paperProposition511_physicalCutoff`).
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open ChildFlow InductiveEulerStage LocalizedAmplitude PhysicalApproximationData

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "J(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

set_option maxHeartbeats 9000000 in
/-- One localized seed of the prescribed central wave serves every cutoff.
Each cutoff produces one hierarchy with all the estimates of Lemmas 5.8–5.10.

Statement. There are exponents `a ≥ 30` and `bExp ≥ 1`, constants `Γ depth ≥ 1` and tables
`oscCost`, `meanCost` with the following property. Let `data` be the hypotheses of
Subsection 5.1 for a parent `U` with pressure `p` and the numbers `D`, `freq`; let `U` be odd and
divergence free, its residual odd and `p` smooth and periodic. Let `0 ≤ t₀ < T`, `depth ≥ 2`,
`ell = D⁻ᵃ`, `h = freq^(-1/2)`, `γ(t) = freq^(3/4) |center t|`. Assume `|κ(t₀, 0)| = freq`, the two
conditions (5.5) for `center` with `D`, `γ ≤ 1` on `[t₀, T]`, and
`Γ depth · D^bExp · freq^(-1/12) ≤ 1`. Then there is a seed `w` on the envelope of radius `ell`
with central value `center`, smooth and even in the label, such that for every switch `cutoff`
(smooth on `[0, T]`, with values in `[0, 1]`, zero before `t₀`) there is an expansion `cfg` of
depth `depth` whose level one is the seed with this switch and which satisfies
`PaperPhysicalApproximationBounds` with the step constant `Γ depth`, the exponent `bExp`, the
switch size `sup_{[t₀, T]} |cutoff'| γ` and the costs `oscCost depth`, `meanCost depth`: the
conclusions of Lemma 5.8, of Lemma 5.9 and of Lemma 5.10.

Use. This is the content of Subsection 5.6 as one statement about one expansion; no module of
the library uses it.

Proof. The seed and the expansion with its level bounds come from Theorem 5.6 for an arbitrary
switch. Each clause of the conclusion is then the corresponding working estimate, with its
constant bounded by `Γ depth · D^bExp` through the budget of constants. -/
theorem exists_paper_physicalLaterStep :
    ∃ a bExp : ℕ, 30 ≤ a ∧ 1 ≤ bExp ∧
      ∃ (Γ : ℕ → ℝ) (oscCost meanCost : ℕ → ℕ → ℝ),
        (∀ depth, 1 ≤ Γ depth) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
          {T t₀ D freq : ℝ} {hT : 0 < T}
          {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          (hOdd : ∀ t ∈ I(T), Function.Odd (U t)) →
          (∀ t ∈ I(T), Function.Odd (momentumResidual I(T) U p t)) →
          ContDiffOn ℝ ∞ (Function.uncurry p) J(T) →
          (∀ t ∈ I(T), SpatiallyPeriodic (p t)) →
          (∀ t ∈ I(T), ∀ x, divergence (U t) x = 0) →
          0 ≤ t₀ → t₀ < T →
          ∀ {depth : ℕ}, 2 ≤ depth →
          let ell := (D ^ a)⁻¹
          let h := freq ^ (-1 / 2 : ℝ)
          let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖
          let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x)
          let κ (t : ℝ) (x : Vec3) := labelWaveVector X 0 x k t
          ‖κ t₀ 0‖ = freq →
          CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D →
          (∀ t ∈ Icc t₀ T, γ t ≤ 1) →
          Γ depth * D ^ bExp * freq ^ (-1 / 12 : ℝ) ≤ 1 →
          ∃ (Cseed : ℝ) (w : SeedOn M κ center t₀ T ell D Cseed)
            (reg : w.HierarchyRegularity 0 h)
            (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)),
            ∀ cutoff : PaperWaveCutoff t₀ T, ∃ cfg : PhysicalApproximationData d p depth,
              cfg.leading = PhysicalLeadingInput.ofPaperCutoff d w reg cutoff data.flow data.velocity_smooth
                data.velocity_periodic hOdd hAmp ∧
              PaperPhysicalApproximationBounds cfg t₀ D freq (Γ depth) bExp cutoff.value
                (cutoff.derivativeSize γ) center (oscCost depth) (meanCost depth) := by
  -- the fixed inputs: bounds for the parent, Theorem 5.6 for every switch, the activation
  -- term and the Hessian of the leading pressure
  obtain ⟨R, C, e, hR, hC, hInputs⟩ := exists_physicalParentInputs
  obtain ⟨aHierarchy, b₀, haHierarchy, _, Clevel, Ctotal, _, hCtotal, hHierarchy⟩ :=
    exists_paper_hierarchy_depth_of_cutoff
  obtain ⟨aPrimary, Cprimary, _, hCprimary, hPrimary⟩ :=
    exists_parent_activationPrimary_phaseJetBound R hR
  obtain ⟨aLead, Clead, _, hClead, hLead⟩ := exists_parent_genericLeading_pressure_hessian_bound R hR
  -- one radius exponent for all of them, the loss `Dʳ` of the hierarchy, and the step exponent
  let a := max aHierarchy (max aPrimary aLead)
  let r := 2 * a + b₀
  let aMean := a + 24 + e
  let bExp := paperPhysicalStepExponent a r aMean
  let L := stageCoframeOrderConstant C
  let Cfixed (depth : ℕ) := paperPhysicalLevelCostThrough (fun n => Ctotal n depth) 1
  have hL := stageCoframeOrderConstant_ge_one C hC
  have hCfixed (depth : ℕ) : 0 ≤ Cfixed depth := Finset.sum_nonneg fun j _ => hCtotal j depth
  have hCparent : 0 ≤ 3 * R 2 := mul_nonneg (by norm_num) (hR 2)
  -- the step constant `Γ depth`, which dominates every constant used below
  have hΓexists (depth : ℕ) := exists_paperPhysicalStepBudget a r aMean depth C hC
    (zero_le_one.trans (hL 2)) (zero_le_one.trans (hL 2)) (hCfixed depth) (hCtotal 2 depth)
    hCprimary hClead hCparent
  choose Γ hBudget using hΓexists
  have ha : 30 ≤ a := haHierarchy.trans (le_max_left _ _)
  have hPrimaryRadius : aPrimary ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hLeadRadius : aLead ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨a, bExp, ha, by dsimp only [bExp, paperPhysicalStepExponent]; omega,
    Γ, fun depth => paperPhysicalOscillationHolderCost depth (fun n => Ctotal n depth) L,
    fun depth => paperPhysicalMeanHolderCost depth (fun n => Ctotal n depth) L,
    fun depth => (hBudget depth 1 le_rfl).gamma_ge_one, ?_⟩
  intro U X p T t₀ D freq hT k center d data hOdd hOddRes hp hpper hDiv ht₀ htT depth hDepth
    ell h γ M κ hLaunch hCenter hγmax hSmall
  have hD : 1 ≤ D := one_le_two.trans data.scale_ge_two
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hf := data.frequency_ge_one
  have hfpos := zero_lt_one.trans_le hf
  let inputs := hInputs data ⟨ht₀, htT.le⟩ hLaunch a (by omega)
  let budget := hBudget depth D hD
  have hHierarchySmall := budget.hierarchySmall hD hf hSmall
  -- the seed, and for every switch the expansion with the bounds of Theorem 5.6
  obtain ⟨Cseed, w, reg, hAmp, hBuild⟩ :=
    hHierarchy data hOdd hOddRes hp hpper ht₀ htT a (le_max_left _ _)
      hLaunch hCenter hγmax hHierarchySmall
  refine ⟨Cseed, w, reg, hAmp, ?_⟩
  intro cutoff
  obtain ⟨cfg, hLeading, hLevels⟩ := hBuild cutoff hDepth
  -- Lemma 5.8: regularity, parity and the equation (5.46)
  have props := cfg.assemble_of_parent hDepth data.flow data.velocity_smooth hp
    data.velocity_periodic hpper hOdd hDiv
  have hγ : ContinuousOn γ (Icc t₀ T) := (HasDerivWithinAt.continuousOn hCenter.amplitude).norm.const_mul _
  have hpos (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < γ t :=
    mul_pos (Real.rpow_pos_of_pos hfpos _) (norm_pos_iff.mpr (hCenter.nonzero t ht).2.1)
  let S := tsupport (periodizeCentered (radialEnvelope ell))
  have hS : IsClosed S := isClosed_tsupport _
  have hInactive : cfg.leading.Inactive t₀ S := by
    rw [hLeading]
    exact PhysicalLeadingInput.ofPaperCutoff_inactive d w reg cutoff data.flow data.velocity_smooth
      data.velocity_periodic hOdd hAmp hS (subset_tsupport _)
  have hInactiveOsc (t : ℝ) (ht : t ∈ I(T)) (hpre : t < t₀) :
      cfg.oscillation t = 0 :=
    funext fun x => (cfg.inactive (by omega : 1 ≤ depth) hS hInactive ht x (Or.inl hpre)).1
  let B (t : ℝ) (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
  have hLoss : 1 ≤ D ^ r := one_le_pow₀ hD
  have hCfixed_le (n : ℕ) (hn : n ≤ 2) : Ctotal n depth ≤ Cfixed depth :=
    Finset.single_le_sum (fun j _ => hCtotal j depth) (Finset.mem_range.mpr (by omega))
  have hLevel (n : ℕ) (i : ℕ) (hi : i ∈ Finset.Icc 1 depth) :
      HierarchyLevelBound
        (actualMeasuredLevels cfg.operators cfg.profiles depth cfg.leading.completionSwitch cfg.parentResidual
          freq (zero_le_one.trans hf) ell h hT ht₀ htT.le γ hγ hpos) freq (D ^ r) (Ctotal n depth) n i :=
    (hLevels n).2.2.2.2 i hi
  have hLevel₂ (n : ℕ) (hn : n ≤ 2) (i : ℕ) (hi : i ∈ Finset.Icc 1 depth) :
      HierarchyLevelBound
        (actualMeasuredLevels cfg.operators cfg.profiles depth cfg.leading.completionSwitch cfg.parentResidual
          freq (zero_le_one.trans hf) ell h hT ht₀ htT.le γ hγ hpos) freq (D ^ r) (Cfixed depth) n i :=
    (hLevel n i hi).mono hf hLoss (hCfixed_le n hn)
  have hD₁ : 1 ≤ depth := by omega
  -- Lemma 5.8: the Hölder bounds (5.48) and the sup bound (5.47)
  have hHolder := cfg.paperLemma58_profileHolder_of_levels hD₁ props (fun n => Ctotal n depth) L
    (fun n => hCtotal n depth) hL hD hf inputs.radius_pos reg.phase_pos inputs.radius_inverse.le
    rfl inputs.carrier budget.graphPower budget.hierarchyPower ht₀ htT.le γ hγ hpos hγmax
    hInactiveOsc hLevel B inputs.inverse_smooth inputs.coframe_readout inputs.coframe_smooth inputs.scaled_coframe
  have hOsc := cfg.oscillation_sup_of_actualLevels hD₁ hf hLoss (hCfixed depth) ht₀ htT.le γ hγ hpos hγmax
    hInactiveOsc (hLevel₂ 0 (by decide)) budget.oscillationSup
  have hγ₀ (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 ≤ γ t := (hpos t ht).le
  have hRadius : ell ≤ (D ^ aPrimary)⁻¹ :=
    inv_anti₀ (pow_pos hDpos _) (pow_le_pow_right₀ hD hPrimaryRadius)
  -- Lemma 5.8: the residual, from the remainder and the switching term
  have hPrimary' := hPrimary (g := d) data.time_le_one data.scale_ge_two hRadius inputs.radius_inverse.le hf hLaunch
    data.flow data.velocity_smooth data.velocity_periodic data.deformation_le data.inverse_deformation_le
    inputs.velocity_jets hCenter w reg
  have hResidual := cfg.residual_holder_of_paperCutoff w reg cutoff data.flow data.velocity_smooth data.velocity_periodic
    hOdd hAmp hLeading hD hf (hL 2) (hCtotal 2 depth) hCprimary inputs.radius_inverse.le rfl inputs.carrier
    (inputs.scaled_coframe 2) (hLevels 2).2.2.2.1 hγ hPrimary' hγ₀ budget.residualTail budget.residualPrimary
  have hPeak (t : ℝ) (ht : t ∈ Icc t₀ T) : ‖center t‖ ≤ freq ^ (-3 / 4 : ℝ) := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring, Real.rpow_neg hfpos.le, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hfpos _)).mpr (by
      simpa only [γ, mul_comm] using hγmax t ht)
  -- Lemma 5.9: the Hessian of the leading pressure is bounded above
  have hLeadPress : ∀ t ∈ I(T), ∀ x v,
      ⟪v, fderiv ℝ (gradient (cfg.leadingPressure t)) x v⟫_ℝ ≤
        ((Clead * D ^ (2 * a + 74)) * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2 := by
    intro t ht x v
    unfold leadingPressure
    rw [hLeading]
    exact hLead hT data.time_le_one data.scale_ge_two hf hLeadRadius inputs.radius_inverse hLaunch inputs.carrier data.flow
      data.velocity_smooth data.velocity_periodic data.deformation_le data.inverse_deformation_le
      inputs.velocity_jets hPeak hCenter w reg cutoff t ht x v
  -- Lemma 5.9: the gradient of the leading wave at the origin is the rank-one term
  have hLeadCenter (t : ℝ) (ht : t ∈ Icc t₀ T) :
      fderiv ℝ (cfg.leadingVelocity t) 0 = cutoff.value t •
        InnerProductSpace.rankOne ℝ (center t) (labelWaveVector X 0 0 k t) := by
    unfold leadingVelocity
    rw [hLeading]
    exact SeedOn.genericLeading_parentGraph_center (seed := w) reg cutoff data.flow data.velocity_smooth
      data.velocity_periodic hOdd ht
  let Cjet := L 2 * D ^ (24 : ℕ)
  let CHigher := higherOscillatoryHessianPrefactor depth (Cfixed depth) (D ^ r) Cjet (D ^ a) D
  let CMean := (48 * ‖pressureHessianMultiplier‖ * (13824 * (((Finset.Icc 2 depth).card : ℝ) * Cfixed depth)) *
    (1 + 3 * R 2)) * D ^ (6 * r + 2 * aMean + 2)
  have hLevel₀ := hCfixed depth
  have hCjet : 0 ≤ Cjet := mul_nonneg (zero_le_one.trans (hL 2)) (pow_nonneg hDpos.le _)
  have hCHigher : 0 ≤ CHigher := by dsimp only [CHigher, higherOscillatoryHessianPrefactor]; positivity
  have hCMean : 0 ≤ CMean := by dsimp only [CMean]; positivity
  -- Lemma 5.9: the higher oscillatory pressures and the mean pressure, then (5.49) and (5.50)
  have hPressBounds := cfg.paperLemma59_higherMeanHessians hD₁ data.flow data.velocity_smooth
    data.velocity_periodic hDiv hS hInactive hD hf inputs.radius_pos rfl inputs.radius_inverse.le inputs.carrier
    (hCfixed depth) hCjet hCparent inputs.pressure_cost inputs.parent_gradient ht₀ htT.le γ hγ hpos hγmax
    inputs.pressure_coframe inputs.pressure_adjoint inputs.pressure_strain inputs.pressure_projection hLevel₂
  obtain ⟨hPressure, hCentral⟩ := cfg.paperLemma59_pressureCenter props hD₁ hf ht₀ htT.le hSmall
    data.flow data.velocity_smooth data.velocity_periodic hLeadCenter hCHigher hCMean budget.pressure
    hLeadPress hPressBounds.1 hPressBounds.2 γ hγ hpos hγmax inputs.radius_pos reg.phase_pos hD (hL 2)
    (hCfixed depth) inputs.radius_inverse.le rfl inputs.carrier
    (fun t ht j hj => inputs.scaled_coframe 2 t ht j (hj.trans (by decide)))
    (hLevel₂ 1 (by decide)) budget.center
  refine ⟨cfg, hLeading,
    ⟨props, hOsc, hHolder.1, hHolder.2, hResidual, hPressure, hCentral, ?_⟩⟩
  -- Lemma 5.10: the flow of `V + v` for a small divergence-free `v`
  intro v hv hvPer hvDiv hvSize
  exact cfg.paperLemma510_flowBounds data.flow data.velocity_smooth data.velocity_periodic hDiv
    inputs.deformation inputs.coframe_smooth inputs.coframe_jets inputs.radius_pos inputs.radius_le_one
    inputs.radius_scale inputs.radius_inverse.le inputs.carrier hD hC hf rfl props hDepth
    (hCfixed depth) ht₀ htT.le hS hInactive γ hγ hpos hγmax hLevel₂
    budget.flowPower budget.flowConstant hSmall hv hvPer hvDiv hvSize

end

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
