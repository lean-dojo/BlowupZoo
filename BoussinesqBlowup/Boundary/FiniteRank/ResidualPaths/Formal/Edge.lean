module

public import BoussinesqBlowup.Boundary.FiniteRank.LocalResidualOperator
public import Upstream.PDEAtlas.Analysis.Scalar.OffsetResponse

/-!
# The weighted edge of the profile minus the evolving residual

## Motivation
How can the rectangle estimate retain cancellation between the numerical and Poisson residuals?

## The idea
Evaluate the exact mode identity at the two endpoints before taking an absolute value. Keep
both atoms with the profile and bound the time convolution of the signed edge density.

## Main results
* `abs_offset_sub_residual_edge_le` (all): the weighted increment for bounded continuous histories.
* `profile_sub_scaled_residual_edge_bounds` (all): single- and two-sign costs on a relaxed edge.

* `abs_offset_sub_residual_samples_le` (all): any finite signed observation at one history.

## Relations
Uses `localResidualOperator_residualOperator_component` and `forall_abs_sum_response_lt_iff`.

## What stays open
The fixed cell budgets must bound these atom and convolution costs on a common path.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData

open MeasureTheory Set PDE.Analysis.Evolution

/-- Observe any stopped mode sum at finitely many sites. The signed atoms are not
part of the time integral, and a spatial weight multiplies all three terms. -/
theorem stoppedSum_samples_eq
    {P : FrozenProfile} {D : FiniteRankData} (G : D.Mode → ℝ → PerturbationState)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) {ι : Type*} [Fintype ι] (site : ι → ℝ^2) (weight : ι → ℝ)
    (hi : ∀ m i, IntervalIntegrable (fun s ↦ (G m s).component j (site i)) volume 0 t) :
    let obs := fun H : PerturbationState ↦ ∑ i, H.component j (site i) * weight i
    let atom := fun m ↦ a m t * obs (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * obs (D.jump m) else 0
    obs (∑ m, D.localResidualTerm P a G m t) =
      (∑ m, atom m) + ∑ m, ∫ s in 0..t, a m s * obs (G m (t - s)) := by
  intro obs atom
  let conv := fun m ↦ ∫ s in 0..t, a m s * obs (G m (t - s))
  have hm (m : D.Mode) : obs (D.localResidualTerm P a G m t) = atom m + conv m := by
    have he : conv m =
        ∑ i, (∫ s in 0..t, a m s * (G m (t - s)).component j (site i)) * weight i := by
      dsimp only [conv, obs]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦
        (intervalIntegrable_mul_comp_sub ht
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hi m i)) (ha m)).mul_const _]
      simp only [intervalIntegral.integral_mul_const]
    rw [he]
    dsimp only [obs, atom]
    rw [localResidualTerm_component]
    split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_mul,
      Finset.sum_add_distrib, mul_assoc, Finset.mul_sum, add_zero]; ring
  dsimp only [obs]
  rw [PerturbationState.sum_component]
  simp only [Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ hm m

/-- Keep a fixed offset and the signed atoms together when pricing an observed stopped sum.
Only the resulting signed density is put inside the time-integrated absolute value. -/
theorem abs_offset_sub_stoppedSum_samples_le
    {P : FrozenProfile} {D : FiniteRankData} (G : D.Mode → ℝ → PerturbationState)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {c : D.Mode → ℝ} (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m)
    (j : Fin 3) {ι : Type*} [Fintype ι] (site : ι → ℝ^2) (weight : ι → ℝ) (offset : ℝ)
    (hi : ∀ m i, IntervalIntegrable (fun s ↦ (G m s).component j (site i)) volume 0 t) :
    let obs := fun H : PerturbationState ↦ ∑ i, H.component j (site i) * weight i
    let atom := fun m ↦ a m t * obs (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * obs (D.jump m) else 0
    |offset - obs (∑ m, D.localResidualTerm P a G m t)| ≤
      |offset - ∑ m, atom m| + ∑ m, c m * ∫ s in 0..t, |obs (G m s)| := by
  intro obs atom
  have hobs (m : D.Mode) : IntervalIntegrable (fun s ↦ obs (G m s)) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
      (fun i _ ↦ (hi m i).mul_const (weight i))
  let conv := fun m ↦ ∫ s in 0..t, a m s * obs (G m (t - s))
  have hs := stoppedSum_samples_eq (D := D) (P := P) G ht ha j site weight hi
  have hb : |∑ m, conv m| ≤ ∑ m, c m * ∫ s in 0..t, |obs (G m s)| := by
    by_contra! hlt
    exact (lt_irrefl _) ((forall_abs_sum_response_lt_iff ht
      (fun m ↦ (abs_nonneg _).trans (hc m t ⟨ht, le_rfl⟩)) hobs).2 hlt a hc)
  change obs _ = (∑ m, atom m) + ∑ m, conv m at hs
  rw [hs, ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add (le_refl _) hb)

namespace SeparatedSolution

/-- A continuous coefficient times the reversed corrected residual density is integrable:
add the weak evolution residual and the separated stream correction before observing it. -/
theorem intervalIntegrable_localEvolutionResidual_mul_comp_sub
    {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 t)) (m : D.Mode) (j : Fin 3) (y : ℝ^2) :
    IntervalIntegrable (fun s ↦ u s * (P.localEvolutionResidual (D.solution m)
      (D.solutionStream m) (t - s)).component j y) volume 0 t :=
  R.intervalIntegrable_localEvolutionResidual hP hreg hE ht hu m j y

/-- The unweighted corrected component is integrable on every finite time prefix. -/
theorem intervalIntegrable_localEvolutionResidual_component {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {t : ℝ} (ht : 0 ≤ t)
    (m : D.Mode) (j : Fin 3) (y : ℝ^2) :
    IntervalIntegrable (fun s ↦ (P.localEvolutionResidual (D.solution m)
      (D.solutionStream m) s).component j y) volume 0 t := by
  have h := (R.intervalIntegrable_localEvolutionResidual_mul_comp_sub hP hreg hE ht
    (u := fun _ ↦ 1) continuousOn_const m j y).comp_sub_left t
  simpa using h.symm

/-- The signed spatial observation of the actual residual, before taking absolute values,
is the sum of the two stopping atoms and the convolution of the corrected density. -/
theorem residual_samples_eq_stopped {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) {ι : Type*} [Fintype ι]
    (site : ι → ℝ^2) (weight : ι → ℝ) :
    let obs := fun H : PerturbationState ↦ ∑ i, H.component j (site i) * weight i
    let atom := fun m ↦ a m t * obs (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * obs (D.jump m) else 0
    let G := fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)
    obs (P.localResidualOperator (residualOperator P D a t) (∑ m, duhamel (a m) (D.solution m) t)) =
      (∑ m, atom m) + ∑ m, ∫ s in 0..t, a m s * obs (G m (t - s)) := by
  dsimp only
  rw [R.localResidualOperator_residualOperator_component hP hreg hE ht ha j]
  simpa only [PerturbationState.sum_component] using
    stoppedSum_samples_eq (D := D) (P := P)
      (fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m))
      ht ha j site weight
      (fun m i ↦ R.intervalIntegrable_localEvolutionResidual_component hP hreg hE ht m j (site i))

/-- Price a finite signed observation of one component at a fixed history. Keep the initial
and stopped atoms with the fixed offset before bounding the signed convolution density. -/
theorem abs_offset_sub_residual_samples_le {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {c : D.Mode → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) (j : Fin 3) {ι : Type*} [Fintype ι]
    (site : ι → ℝ^2) (weight : ι → ℝ) (offset : ℝ) :
    let obs := fun H : PerturbationState ↦ ∑ i, H.component j (site i) * weight i
    let atom := fun m ↦ a m t * obs (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * obs (D.jump m) else 0
    let G := fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)
    |offset - obs (P.localResidualOperator (residualOperator P D a t)
      (∑ m, duhamel (a m) (D.solution m) t))| ≤
      |offset - ∑ m, atom m| +
        ∑ m, c m * ∫ s in 0..t, |obs (G m s)| := by
  dsimp only
  rw [R.localResidualOperator_residualOperator_component hP hreg hE ht ha j]
  simpa only [PerturbationState.sum_component] using
    abs_offset_sub_stoppedSum_samples_le (D := D) (P := P)
      (fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m))
      ht ha hc j site weight offset
      (fun m i ↦ R.intervalIntegrable_localEvolutionResidual_component hP hreg hE ht m j (site i))

/-- The two-site specialization gives the weighted increment of the assembled residual. -/
theorem abs_offset_sub_residual_edge_le {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {c : D.Mode → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) (j : Fin 3) (x z : ℝ^2) (wx wz offset : ℝ) :
    let edge := fun H : PerturbationState ↦ H.component j x * wx - H.component j z * wz
    let atom := fun m ↦ a m t * edge (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * edge (D.jump m) else 0
    let G := fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)
    |offset - edge (P.localResidualOperator (residualOperator P D a t)
      (∑ m, duhamel (a m) (D.solution m) t))| ≤
      |offset - ∑ m, atom m| +
        ∑ m, c m * ∫ s in 0..t, |edge (G m s)| := by
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using
    R.abs_offset_sub_residual_samples_le hP hreg hE ht ha hc j ![x, z] ![wx, -wz] offset

/-- With fixed mode data, scaling the entire history scales every component of the actual
assembled residual, including the contributions at its stopping times. -/
theorem residualOperator_component_scale_history {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (q : ℝ) (j : Fin 3) (x : ℝ^2) :
    let field := fun b : D.Mode → ℝ → ℝ ↦ P.localResidualOperator (residualOperator P D b t)
      (∑ m, duhamel (b m) (D.solution m) t)
    (field (fun m s ↦ q * a m s)).component j x = q * (field a).component j x := by
  dsimp only
  rw [R.localResidualOperator_residualOperator_component (a := fun m s ↦ q * a m s) hP hreg hE ht
    (fun m ↦ continuousOn_const.mul (ha m)) j,
    R.localResidualOperator_residualOperator_component hP hreg hE ht ha j]
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [localResidualTerm_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> ring

/-- Price a relaxed history on this same weighted edge. A single normalized observation
pays an additive profile error; if both signs were checked, the sharper price follows. -/
theorem profile_sub_scaled_residual_edge_bounds {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) (x z : ℝ^2) (wx wz : ℝ)
    {q H : ℝ} (hq : 0 ≤ q) :
    let edge := fun W : PerturbationState ↦ W.component j x * wx - W.component j z * wz
    let L := fun b : D.Mode → ℝ → ℝ ↦ edge (P.localResidualOperator (residualOperator P D b t)
      (∑ m, duhamel (b m) (D.solution m) t))
    let F := edge (P.localResidual D.approx)
    |F - L a| ≤ H →
    |F - L (fun m s ↦ q * a m s)| ≤ q * H + |1 - q| * |F| ∧
      (|F - L (fun m s ↦ -a m s)| ≤ H → |F - L (fun m s ↦ q * a m s)| ≤
        q * H - (q - 1) * |F|) := by
  intro edge L F hplus
  have hscale (k : ℝ) : L (fun m s ↦ k * a m s) = k * L a := by
    dsimp only [L, edge]
    rw [R.residualOperator_component_scale_history hP hreg hE ht ha k j x,
      R.residualOperator_component_scale_history hP hreg hE ht ha k j z]; ring
  have hn : L (fun m s ↦ -a m s) = -L a := by simpa using hscale (-1)
  rw [hscale, hn, sub_neg_eq_add]
  exact ⟨PDE.Analysis.abs_sub_mul_le_of_edge hq hplus,
    PDE.Analysis.abs_sub_mul_le_of_symmetric_edges hq hplus⟩

end SeparatedSolution

end Boussinesq.BoundaryBlowup.FiniteRankData
