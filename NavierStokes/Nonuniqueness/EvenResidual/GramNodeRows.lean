/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualShardsStored
public import NavierStokes.Nonuniqueness.EvenResidual.RowBudgetNumbers
public import NavierStokes.Nonuniqueness.EvenResidual.GramAssembly
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramNodeRows

/-!
# The row errors of the even nodes and the even residual energies

At every node `j ≤ 1806` the hypotheses of the even row error bounds hold for the exact first
stage at the scale `2^16` (`evH`), the profile first stage and the even node constants, so the
decoded residual rows are within `evErrRow a k / 2^80` of the exact rows in `ℓ¹`
(`evNode_rowL1`) and the decoded reduced pressure rows within `evErrY a k / 2^80`
(`evNode_pressL1`); the exact rows of the bounds are those of the analytic program
(`evNodeXex_evH`, `nodeGex_evκ`, `evNodeFex_evH`, by linearity of the exact series in the data).
With the pointwise errors that follow, the energy of every even field less its table is within
the split Gram error of the kernel sum (**`abs_evResidual_sub_le_of_rows`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open MeasureTheory PDE.Analysis CAS.Numerics Finset NavierStokes.SpectralProfile
open CAS.Analysis
open NavierStokes.Nonuniqueness.Determinant ResidualRows
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)

/-- The even-kernel radial node angle is the analytic 1806-grid quadrature node, aligning the
decoded rows with the exact energy rule. -/
theorem evBeta_eq_betaNode (j : ℕ) : evBeta j = betaNode 1806 j := by
  unfold evBeta betaNode; push_cast; ring

/-! ### The exact rows are linear in the data -/

/-- The exact even field-series program is linear in its first-stage data for every series selector
and coefficient; node constants and angular families remain fixed. -/
theorem evSeriesEx_mul (c : ℝ) (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p u : ℕ) :
    evSeriesEx (fun v l ↦ c * H v l) κ p u = c * evSeriesEx H κ p u := by
  unfold evSeriesEx
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun g _ ↦ ?_)
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, ← List.sum_map_mul_left]
  congr 2
  exact List.map_congr_left fun x _ ↦ by ring

/-- Padding preserves the linearity of an exact field series in its first-stage data, for either
choice of zero-padding side. -/
theorem evXpEx_mul (c : ℝ) (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p : ℕ) (top : Bool) (t : ℕ) :
    evXpEx (fun v l ↦ c * H v l) κ p top t = c * evXpEx H κ p top t := by
  unfold evXpEx
  split_ifs <;> simp [evSeriesEx_mul]

/-- The first-stage values used in the error analysis are `2^16` times the analytic first-stage
rows; the source scale `2^37` and stage rescaling `2^-21` account for this factor. -/
theorem evH_eq (a j : ℕ) : evH a j = fun v l ↦ 2 ^ 16 * evHs a (evBeta j) v l := by
  funext v l
  simp only [evH, evHs, evStage]
  ring

/-- Substituting the actual first-stage data and node constants into the error-analysis product rows
gives exactly the analytic padded field rows at that quadrature node. -/
theorem evNodeXex_evH (a j k : ℕ) :
    evNodeXex (evH a j) (evκ j) k = evResXEx a (betaNode 1806 j) k := by
  funext p i
  rw [evNodeXex, evH_eq, evXpEx_mul, evResXEx, ← evBeta_eq_betaNode]
  ring

/-- The corresponding substitution into the field-only error-analysis rows gives exactly the
analytic field-series rows, after canceling the common `2^16` scaling. -/
theorem evNodeFex_evH (a j : ℕ) : evNodeFex (evH a j) (evκ j) = evResFEx a (betaNode 1806 j) := by
  funext p i
  rw [evNodeFex, evH_eq, evSeriesEx_mul, evResFEx, ← evBeta_eq_betaNode]
  ring

/-- The error-analysis profile combinations with even node constants are the analytic residual
profile rows, since these combinations use only constants shared by both kernels. -/
theorem nodeGex_evκ (j : ℕ) :
    nodeGex (rgHA j) (evκ j) = resGEx (betaNode 1806 j) := by
  funext g t
  rw [nodeGex, comboEx_evκ, resGEx, ← evBeta_eq_betaNode, evBeta_eq_resBeta]

/-! ### The hypotheses of the row bounds at the nodes -/

/-- For stored even fields, the computed seventeen first-stage vectors approximate their exact data
at scale `2^83` within the coefficient-weighted transform error budgets. -/
theorem ev_hH (j : ℕ) {a : ℕ} (ha : a < 19) : ∀ v < 17, ∀ l < 150,
    |(evStageVal evenKernel (evStAt j) a v l : ℝ) - 2 ^ 83 * evH a j v l| ≤ evδ a v l := by
  intro v hv l hl
  have h := abs_evStageVal_sub_le j ha hv hl
  rw [show (2 : ℝ) ^ 83 * evH a j v l = 2 ^ 62 * evStageReal a v l (evBeta j) by
    simp only [evH]; ring]
  exact h

/-- **The `ℓ¹` error of a decoded even residual row at every node.** -/
theorem evNode_rowL1 {j : ℕ} (hj : j ≤ 1806) {a : ℕ} (ha : a < 19) {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (evRLen k), |(evNodeXi (evStAt j) (evPstAt j) j a k t : ℝ) / 2 ^ 48 -
        evResEx (evResXEx a (betaNode 1806 j) k) (resGEx (betaNode 1806 j))
          (evResFEx a (betaNode 1806 j)) k t| ≤ (evErrRow a k : ℝ) / 2 ^ 80 := by
  have hc : evNodeCheck evenRows (evStAt j) (evPstAt j) j (evNodeLitN j) = true :=
    evNode_check (by omega)
  have hres : residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v j) (pstAt j) j
      (resNodeLitN j) = true :=
    resNode_check (by omega)
  rw [← evNodeXex_evH, ← nodeGex_evκ, ← evNodeFex_evH]
  exact (sum_abs_evNodeXi_sub_evResEx_le hc hres ha (ev_hH j ha) (rg_hHA j)
    (fun n hn ↦ abs_evNodeConst_sub_le hj hn) hk).trans (evRowL1_node_le hj ha hk)

/-- The reduced pressure row of a node whose guards pass is the rounded series. -/
theorem evNodeY_eq {st pst : ℕ → ℕ} {j a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true)
    (hk : k < 2) {t : ℕ} (ht : t < 301) :
    evNodeY st j a k t = evYVal evenRows (evFieldSAt evenRows st a j (14 + k)) t := by
  obtain ⟨hfs, hslot⟩ := evPressSeries_facts st pst j hg hk
  obtain ⟨-, hs⟩ := slot_evPressYOf evenRows_rParamSpec evenRows_pParamSpec hfs hslot
  unfold evNodeY
  change (slot 168 t (evPressYOf evenRows (evFieldSAt evenRows st a j (14 + k))) : ℤ) -
    2 ^ 55 = _
  rw [show (168 : ℕ) = evenRows.Wp from rfl, hs t ht]
  change _ + (2 : ℤ) ^ 55 - 2 ^ 55 = _
  ring

/-- **The `ℓ¹` error of a decoded reduced pressure row at every node.** -/
theorem evNode_pressL1 {j : ℕ} (hj : j ≤ 1806) {a : ℕ} (ha : a < 19) {k : ℕ} (hk : k < 2) :
    ∑ t ∈ range 301, |(evNodeY (evStAt j) j a k t : ℝ) / 2 ^ 48 -
        evResFEx a (betaNode 1806 j) (14 + k) t| ≤ (evErrY a k : ℝ) / 2 ^ 80 := by
  have hc : evNodeCheck evenRows (evStAt j) (evPstAt j) j (evNodeLitN j) = true :=
    evNode_check (by omega)
  have hS := evNodeCheck_seriesSpec hc ha (p := 14 + k) (by omega)
  have hg := evNodeCheck_field hc ha
  have hlen : evFLen (14 + k) = 301 := by interval_cases k <;> rfl
  refine le_trans ?_ (evErrY_node_le hj ha hk)
  have e : ∀ t ∈ range 301, |(evNodeY (evStAt j) j a k t : ℝ) / 2 ^ 48 -
      evResFEx a (betaNode 1806 j) (14 + k) t| ≤
      (1 / 2 + evSeriesErr (evH a j) (evδ a) (evκ j) evNcErr (14 + k) t / 2 ^ 68) / 2 ^ 48 := by
    intro t ht
    have h := abs_evYVal_sub_le hS hk (ev_hH j ha) (fun n hn ↦ abs_evNodeConst_sub_le hj hn)
      (mem_range.mp ht)
    rw [← evNodeY_eq hg hk (mem_range.mp ht)] at h
    have e2 : (2 : ℝ) ^ 32 * evSeriesEx (evH a j) (evκ j) (14 + k) t =
        2 ^ 48 * evResFEx a (betaNode 1806 j) (14 + k) t := by
      rw [evH_eq, evSeriesEx_mul, evResFEx, ← evBeta_eq_betaNode]
      ring
    rw [e2] at h
    rw [show (evNodeY (evStAt j) j a k t : ℝ) / 2 ^ 48 - evResFEx a (betaNode 1806 j) (14 + k) t =
      ((evNodeY (evStAt j) j a k t : ℝ) - 2 ^ 48 * evResFEx a (betaNode 1806 j) (14 + k) t) /
        2 ^ 48 by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right h (by positivity)
  refine (sum_le_sum e).trans (le_of_eq ?_)
  rw [evSeriesErrL1, hlen, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div]
  ring

/-! ### The energies -/

/-- **An even residual energy from the kernel and the stored row bounds.** -/
theorem abs_evResidual_sub_le_of_rows {a : ℕ} (ha : a < 19) {ex ey t t' : ℝ}
    (hR : ∀ k < 3, (evErrRow a k : ℝ) / 2 ^ 80 ≤ ex) (hP : ∀ k < 2, (evErrY a k : ℝ) / 2 ^ 80 ≤ ey)
    (ht : 0 < t) (ht' : 0 < t') :
    |(∫ x, ‖fieldOperator refinedCandidate (paperEvenFieldN a) x -
          tableField 22 (evPTab a) x‖ ^ 2) - 4 * Real.pi * 22 ^ 3 * evKernelGram a| ≤
      4 * Real.pi * 22 ^ 3 * residualGramErr
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a))
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a))
        (evKernelGram a) (evKernelGram a) (evKernelDefectSum a) (evKernelDefectSum a)
        (evKernelDefectAbs a) (evKernelDefectAbs a) ex ey t t' := by
  have hX : ∀ (n : Fin 613) (i : Fin 1807) (k : Fin 3),
      |evExactX a n i k - evKernelXA a n i k| ≤ ex ∧ |evKernelZA a n i k| ≤ ex := by
    intro n i k
    have hi : (i : ℕ) ≤ 1806 := Nat.lt_succ_iff.mp i.isLt
    exact abs_evKernelXA_le ha ((evNode_rowL1 hi ha k.isLt).trans (hR k k.isLt)) n
  have hY : ∀ (n : Fin 613) (i : Fin 1807) (k : Fin 3),
      |evExactY a n i k - evKernelYA a n i k| ≤ ey ∧ |evKernelZyA a n i k| ≤ ey := by
    intro n i k
    have hi : (i : ℕ) ≤ 1806 := Nat.lt_succ_iff.mp i.isLt
    exact abs_evKernelYA_le ha (fun k' hk' ↦ (evNode_pressL1 hi ha hk').trans (hP k' hk')) n k
  exact abs_evResidual_sub_le ha ht ht' (fun n i k ↦ (hX n i k).1) (fun n i k ↦ (hX n i k).2)
    (fun n i k ↦ (hY n i k).1) (fun n i k ↦ (hY n i k).2)

end NavierStokes.Nonuniqueness.EvenResidual
