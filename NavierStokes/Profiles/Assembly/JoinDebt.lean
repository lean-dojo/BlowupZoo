/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Assembly.NominalSplice

/-!
# The join debt of the spliced profile

The five moment rows that the splice of the natural axis profile into the outgoing profile leaves
behind, written with the reset rows of the shape transition. Before the restoration of `U` to
`4η` the spliced moments are the raw rows of the seeds, the restoration changes the rows by
`restoreRows`, and the ideal profile has the rows `transitionIdealRows`.

## Main definitions

* `transitionIdealRows`: the ideal prefix moments as shape-transition rows.
* `Controls.rawRows`, `Controls.restoreRows`: the rows of the raw seeds and the rows changed by
  the restoration.
* `Controls.transitionDebt`: the join debt written with the reset rows.

## Main results

* `Controls.debt_eq_neg_transitionDebt`: the join debt is minus `Controls.transitionDebt`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.8: the five moment discrepancies of the join, before and after the
  restoration of `G_i` to `4η` on `-8 < log x < -7`.
-/

public section

open NavierStokes.FiveProfileMoments (Debt)

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes.OutgoingProfile

namespace NavierStokes.NominalProfile

/-- A prefix integral splits at an interior radius. -/
theorem prefix_integral_split {f : ℝ → ℝ} {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b)
    (hf : IntegrableOn f (Ioc 0 b)) :
    (∫ x in Ioc 0 b, f x) = (∫ x in Ioc 0 r, f x) + ∫ x in Ioc r b, f x := by
  rw [← Ioc_union_Ioc_eq_Ioc hr hrb]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hrb))
    (hf.mono_set (fun _ hx ↦ ⟨hr.trans_lt hx.1, hx.2⟩))

/-- The ideal prefix moments written with the shape-transition rows. -/
noncomputable def transitionIdealRows (F : Profile) (r eta : ℝ) : Debt :=
  ![ShapeTransition.idealM idealU r eta, ShapeTransition.idealI (idealAmplitude F) r eta,
    ShapeTransition.idealJ idealU (idealAmplitude F) r eta,
    ShapeTransition.idealS idealU (idealAmplitude F) r eta,
    ShapeTransition.idealP (idealAmplitude F) r eta]

/-- The ideal profile has the moments `transitionIdealRows`. -/
private theorem ideal_rows_moments (F : Profile) {r : ℝ} (hr : 0 ≤ r) (eta : ℝ) :
    moments (fun p ↦ idealU p.2) (idealE F) r eta = transitionIdealRows F r eta := by
  rcases ShapeTransition.ideal_rows_are_integrals hr idealU (idealAmplitude F) eta with
    ⟨hM, hI, hJ, hS, hP⟩
  ext i
  fin_cases i
  all_goals simp only [moments, density, transitionIdealRows, idealU, idealE,
    intervalIntegral.integral_of_le hr] at hM hI hJ hS hP ⊢
  exacts [hM.symm, hI.symm, hJ.symm, hS.symm, hP.symm]

namespace Controls

variable {F : Profile} {A : AxisStage F} (c : Controls A)

/-- The axial seed in the normalized radius. -/
@[expose] noncomputable def rawU : Field := ShapeTransition.scaledFamily c.radius c.seedU
/-- The shaped azimuthal seed in the normalized radius. -/
@[expose] noncomputable def rawF : Field := ShapeTransition.scaledFamily c.radius c.shapedF
/-- The five shape-transition rows of the raw seeds. -/
noncomputable def rawRows (r eta : ℝ) : Debt :=
  ![ShapeTransition.rowM c.rawU r eta, ShapeTransition.rowI c.radius c.rawF r eta,
    ShapeTransition.rowJ c.radius c.rawU c.rawF r eta,
    ShapeTransition.rowS c.radius c.rawU c.rawF r eta, ShapeTransition.rowP c.radius c.rawF r eta]
/-- The rows changed by restoring `U` to `4η`. -/
noncomputable def restoreRows (r b eta : ℝ) : Debt :=
  ![ShapeTransition.restoreDebtM c.initialAxial r b eta, 0,
    ShapeTransition.restoreDebtJ c.initialAxial (idealAmplitude F) r b eta,
    ShapeTransition.restoreDebtS c.initialAxial r b eta, 0]
/-- The join debt written with the shape-transition reset rows. -/
@[expose] noncomputable def transitionDebt (eta : ℝ) : Debt :=
  ![ShapeTransition.resetDebtM c.rawU c.initialAxial c.separation matchFraction eta,
    ShapeTransition.resetDebtI c.radius c.rawF (idealAmplitude F) c.separation eta,
    ShapeTransition.resetDebtJ c.radius c.rawU c.rawF c.initialAxial (idealAmplitude F)
      c.separation matchFraction eta,
    ShapeTransition.resetDebtS c.radius c.rawU c.rawF c.initialAxial (idealAmplitude F)
      c.separation matchFraction eta,
    ShapeTransition.resetDebtP c.radius c.rawF (idealAmplitude F) c.separation eta]

/-- Before the restoration the spliced moments are the raw rows. -/
private theorem base_prefix_before_restore {r : ℝ} (hr : 0 ≤ r) (hr8 : r ≤ Real.exp (-8))
    (eta : ℝ) :
    moments (baseU F A.normalization c.seedU)
      (baseE F A.normalization c.shapeTime c.initialShape c.seedF) r eta = c.rawRows r eta := by
  have rawRows_eq_moments {r : ℝ} (hr : 0 ≤ r) (eta : ℝ) :
      c.rawRows r eta = moments c.rawU (ShapeTransition.scaledE c.radius c.rawF) r eta := by
    ext i
    fin_cases i <;> simp only [rawRows, ShapeTransition.rowM, ShapeTransition.rowI,
      ShapeTransition.rowJ, ShapeTransition.rowS, ShapeTransition.rowP,
      moments, density, intervalIntegral.integral_of_le hr] <;> rfl
  have rawE_eq (p : Point) :
      ShapeTransition.scaledE c.radius c.rawF p =
        preparedE F A.normalization c.shapeTime c.initialShape c.seedF p := by
    simp only [ShapeTransition.scaledE, rawF, ShapeTransition.scaledFamily, preparedE,
      radius, shapedF, mul_assoc]
  rw [rawRows_eq_moments hr]
  ext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hxc : x ≤ matchFraction := hx.2.trans (hr8.trans
    (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5)))
  have hU : baseU F A.normalization c.seedU (x, eta) = c.rawU (x, eta) := by
    rw [baseU, splice_inner _ _ hxc]
    exact restoredU_before c.radius_pos
      (mul_le_mul_of_nonneg_left (hx.2.trans hr8) c.radius_pos.le) c.seedU eta
  have hE : baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) =
      ShapeTransition.scaledE c.radius c.rawF (x, eta) :=
    (splice_inner _ _ hxc).trans (rawE_eq (x, eta)).symm
  simp only [density, hU, hE]

/-- On the restoration segment the spliced profiles are the restored axial profile and the ideal
azimuthal profile. -/
theorem base_restore_segment {x eta : ℝ} (hx : c.separation ≤ x) (hxb : x ≤ matchFraction)
    (hη : eta ∈ ReferencePath.parameterInterval) :
    baseU F A.normalization c.seedU (x, eta) =
        ShapeTransition.restore c.initialAxial (Real.log x, eta) ∧
    baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) = idealE F (x, eta) := by
  have hx0 := c.separation_pos.trans_le hx
  have hXi := c.shape_clock_after_Xi hx
  constructor
  · rw [baseU, splice_inner _ _ hxb]
    change restoredU c.radius c.seedU (c.radius * x, eta) = _
    rw [restoredU_scaled c.radius_pos hx0, c.seedU_held hXi]
    rfl
  · rw [baseE, splice_inner _ _ hxb]
    exact preparedE_ideal F A.normalization_pos c.shapeTime_pos hx c.initialShape c.seedF eta
      (c.seedF_held hXi hη)

/-- The restoration rows are the integrals of the density differences over the restoration segment.
-/
private theorem restoreRows_eq_integral {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval)
    (hsep : c.separation ≤ Real.exp (-8)) :
    c.restoreRows c.separation matchFraction eta = fun i ↦ ∫ x in Ioc c.separation matchFraction,
      density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
        (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i -
          density (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x i := by
  have base_restore_difference {x eta : ℝ} (hx : c.separation ≤ x) (hxb : x ≤ matchFraction)
      (hη : eta ∈ ReferencePath.parameterInterval) :
      density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
        (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x -
          density (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x =
        ![ShapeTransition.restoreDefect c.initialAxial (x, eta), 0,
          ShapeTransition.restoreDensityJ c.initialAxial (idealAmplitude F) (x, eta),
          ShapeTransition.restoreDensityS c.initialAxial (x, eta), 0] := by
    rcases c.base_restore_segment hx hxb hη with ⟨hU, hE⟩
    have hx0 := c.separation_pos.trans_le hx
    have hx1 := hxb.trans matchFraction_lt_one.le
    ext i
    fin_cases i <;> simp [density, hU, hE, F.U_ideal eta hx0 hx1, F.E_ideal eta hx0 hx1,
      idealE, idealAmplitude, ShapeTransition.restoreDefect, ShapeTransition.restoreDensityJ,
      ShapeTransition.restoreDensityS] <;> ring
  have hrb : c.separation ≤ matchFraction := hsep.trans
    (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5))
  have hpoint : (fun i ↦ ∫ x in Ioc c.separation matchFraction,
      density (fun t ↦ baseU F A.normalization c.seedU (t, eta))
        (fun t ↦ baseE F A.normalization c.shapeTime c.initialShape c.seedF (t, eta)) x i -
          density (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x i) =
      fun i ↦ ∫ x in Ioc c.separation matchFraction,
        ![ShapeTransition.restoreDefect c.initialAxial (x, eta), 0,
          ShapeTransition.restoreDensityJ c.initialAxial (idealAmplitude F) (x, eta),
          ShapeTransition.restoreDensityS c.initialAxial (x, eta), 0] i := by
    ext i
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact congrArg (fun q : Debt ↦ q i) (base_restore_difference hx.1.le hx.2 hη)
  rw [hpoint]
  ext i
  fin_cases i <;> simp [restoreRows, ShapeTransition.restoreDebtM, ShapeTransition.restoreDebtJ,
    ShapeTransition.restoreDebtS, intervalIntegral.integral_of_le hrb]

/-- The join debt is minus `transitionDebt`. -/
theorem debt_eq_neg_transitionDebt
    (hsep : c.separation ≤ Real.exp (-8)) {eta : ℝ} (hη : eta ∈ ReferencePath.parameterInterval) :
    c.debt eta = -c.transitionDebt eta := by
  have outgoing_transition_rows (F : Profile) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (eta : ℝ) :
      moments F.U F.E r eta = transitionIdealRows F r eta := by
    rw [← ideal_rows_moments F hr eta]
    ext i
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [density, F.U_ideal eta hx.1 (hx.2.trans hr1),
      F.E_ideal eta hx.1 (hx.2.trans hr1), idealU, idealE, idealAmplitude]
  have moment_difference_split (U E V G : Field) (eta : ℝ) {r b : ℝ} (hr : 0 ≤ r)
      (hrb : r ≤ b)
      (hU : ∀ i : Fin 5, IntegrableOn
        (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) (Ioc 0 b))
      (hV : ∀ i : Fin 5, IntegrableOn
        (fun x ↦ density (fun t ↦ V (t, eta)) (fun t ↦ G (t, eta)) x i) (Ioc 0 b)) :
      moments U E b eta - moments V G b eta = moments U E r eta - moments V G r eta +
        fun i ↦ ∫ x in Ioc r b, density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i -
          density (fun t ↦ V (t, eta)) (fun t ↦ G (t, eta)) x i := by
    ext i
    dsimp only [moments, Pi.sub_apply, Pi.add_apply]
    rw [prefix_integral_split hr hrb (hU i), prefix_integral_split hr hrb (hV i),
      integral_sub ((hU i).mono_set (fun _ hx ↦ ⟨hr.trans_lt (And.left hx), And.right hx⟩))
        ((hV i).mono_set (fun _ hx ↦ ⟨hr.trans_lt (And.left hx), And.right hx⟩))]
    ring
  have hrb : c.separation ≤ matchFraction := hsep.trans
    (Real.exp_le_exp.mpr (by norm_num : (-8 : ℝ) ≤ -5))
  have hd := moment_difference_split (baseU F A.normalization c.seedU)
    (baseE F A.normalization c.shapeTime c.initialShape c.seedF) F.U F.E eta
    c.separation_pos.le hrb (c.base_density_integrable hsep matchFraction_pos.le hη)
    (outgoing_density_integrable F eta matchFraction)
  rw [c.base_prefix_before_restore c.separation_pos.le hsep,
    outgoing_transition_rows F c.separation_pos.le (hrb.trans matchFraction_lt_one.le),
    ← c.restoreRows_eq_integral hη hsep] at hd
  have hdebt : c.debt eta = -(c.rawRows c.separation eta - transitionIdealRows F c.separation eta +
      c.restoreRows c.separation matchFraction eta) := by
    change _ - _ = _
    rw [← hd]
    abel
  rw [hdebt]
  congr 1
  ext i
  fin_cases i <;> simp [transitionDebt, rawRows, transitionIdealRows, restoreRows,
    ShapeTransition.resetDebtM, ShapeTransition.resetDebtI, ShapeTransition.resetDebtJ,
    ShapeTransition.resetDebtS, ShapeTransition.resetDebtP] <;> rfl

end Controls

end NavierStokes.NominalProfile
