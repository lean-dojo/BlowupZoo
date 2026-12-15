module

public import Upstream.PDEAtlas.Analysis.Scalar.UniformSpan
public import BoussinesqBlowup.Boundary.FiniteRank.DuhamelVanishing
public import BoussinesqBlowup.Boundary.Analysis.InitialData

/-!
# One quadratic estimate for all times of the split

## Motivation
Can the finite modes spoil the frozen vorticity slope at progressively smaller radii?

## The idea
Every actual finite-mode field vanishes to second order. The separated spatial fields span a
finite-dimensional space containing all these snapshots. On the quadrant near the origin each
snapshot is the difference of two uniformly bounded fields. Finitely many point evaluations
therefore give one quadratic estimate, without estimating the coefficients of redundant modes.

## Main results
* `IsFiniteRankSplit.exists_uniform_vorticity_collar` (family): the entire perturbation obeys a
  quadratic bound on one quadrant neighborhood, simultaneously at all nonnegative times.

## Relations
Uses `Certificates.vanishesToOrder_duhamelSum_component` and `weightedNorm_omega_le_energy₄`.

## What stays open
This argument gives no numerical lower bound for the frozen profile at a prescribed point.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter PDE Asymptotics
open scoped Topology

/-- A family of stopped Duhamel sums can use different histories and different horizons.
Pointwise bounded full observations and subcritical weighted remainders give one quadratic
collar; no global consistency of the chosen coefficient histories is required. -/
theorem Certificates.exists_uniform_vorticity_collar {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (cert : Certificates P D B) {ι : Type*} {time : ι → ℝ}
    {coeff : ι → D.Mode → ℝ → ℝ} {total part : ι → ℝ^2 → ℝ} {bound : ℝ}
    (nonneg : ∀ idx, 0 ≤ time idx)
    (cont : ∀ idx m, ContinuousOn (coeff idx m) (Icc 0 (time idx)))
    (eqn : ∀ idx x, total idx x = part idx x + (D.duhamelSum (coeff idx) (time idx)).omega x)
    (observe : ∀ idx, ∀ x ∈ quadrant, |total idx x| ≤ bound)
    (energy : ∀ idx, weightedNorm (part idx) (decayWeight 0) < ENNReal.ofReal energyThreshold) :
    ∃ cost ≥ 0, ∀ᶠ x in 𝓝[quadrant] (0 : ℝ^2), ∀ idx, |total idx x| ≤ cost * ‖x‖ ^ 2 := by
  classical
  obtain ⟨rep, _, _, _, _⟩ := cert.separated.exists_separated
  let fields (t : ι) := (D.duhamelSum (coeff t) (time t)).component 0
  let modes (idx : Σ m, Fin (rep.size m)) := (rep.field idx.1 idx.2).component 0
  let space := Submodule.span ℝ (range modes)
  let : FiniteDimensional ℝ space := FiniteDimensional.span_of_finite ℝ (finite_range modes)
  have member (t : ι) : fields t ∈ space := by
    dsimp only [fields]
    rw [rep.duhamelSum_eq_sum_sigma (nonneg t) (cont t), PerturbationState.sum_component]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    rw [PerturbationState.smul_component]
    exact space.smul_mem _ (Submodule.subset_span (mem_range_self (f := modes) idx))
  have decay (t : ι) : fields t =O[𝓝[quadrant] 0] fun x ↦ ‖x‖ ^ 2 :=
    (cert.vanishesToOrder_duhamelSum_component (nonneg t) (cont t) 0).mono
      (nhdsWithin_mono _ fun _ hx ↦ hx.2.le)
  let region := {x : ℝ^2 | x ∈ quadrant ∧ ‖x‖ < 1}
  have inside : region ∈ 𝓝[quadrant] (0 : ℝ^2) := by
    change quadrant ∩ {x : ℝ^2 | ‖x‖ < 1} ∈ 𝓝[quadrant] (0 : ℝ^2)
    apply inter_mem self_mem_nhdsWithin
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have small (t : ι) (x : region) :
      |part t x| ≤ (energyThreshold : ℝ) * ‖(x : ℝ^2)‖ ^ 2 := by
    have hnorm := energy t
    refine (abs_le_mul_sq_of_weightedNorm_lt_top (hnorm.trans_le le_top)
      x.property.1 x.property.2.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.toReal_le_of_le_ofReal energyThreshold_pos.le hnorm.le) (sq_nonneg _)
  obtain ⟨cost, hcost, common⟩ := space.exists_uniform_isBigO_of_eval_le inside member decay
    (fun x : region ↦ bound + (energyThreshold : ℝ) * ‖(x : ℝ^2)‖ ^ 2) (fun t x ↦ by
      rw [show fields t x = total t x - part t x by
        change (D.duhamelSum (coeff t) (time t)).omega x = _
        linarith [eqn t x]]
      exact (abs_sub _ _).trans (add_le_add (observe t x x.property.1) (small t x)))
  refine ⟨energyThreshold + cost, add_nonneg energyThreshold_pos.le hcost, ?_⟩
  filter_upwards [inside, common] with x hx hbound
  intro t
  rw [eqn t x, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (small t ⟨x, hx⟩)
    (by
      change |fields t x| ≤ cost * ‖x‖ ^ 2
      simpa only [abs_of_nonneg (sq_nonneg ‖x‖)] using hbound t))

/-- A bounded perturbation with a subcritical energy part has one quadratic collar. The times
need no common bounds on the coefficients in a prescribed separated representation. -/
theorem IsFiniteRankSplit.exists_uniform_vorticity_collar {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (cert : Certificates P D B) {W part : ℝ → PerturbationState}
    (split : IsFiniteRankSplit P D W part) {bound : ℝ}
    (observe : ∀ t ≥ 0, ∀ x ∈ quadrant, |(W t).omega x| ≤ bound)
    (energy : ∀ t ≥ 0, energy₄ (part t) (W t) < ENNReal.ofReal energyThreshold) :
    ∃ cost ≥ 0, ∀ᶠ x in 𝓝[quadrant] (0 : ℝ^2), ∀ t ≥ 0, |(W t).omega x| ≤ cost * ‖x‖ ^ 2 := by
  let coeff := fun (_ : Ici (0 : ℝ)) m s ↦ D.coefficient P (part s) (W s) m
  obtain ⟨cost, hcost, common⟩ := cert.exists_uniform_vorticity_collar
    (time := fun t : Ici (0 : ℝ) ↦ (t : ℝ)) (coeff := coeff)
    (total := fun t ↦ (W t).omega) (part := fun t ↦ (part t).omega)
    (fun t ↦ t.property) (fun _ m ↦ (split.continuousOn_coefficient m).mono fun _ h ↦ h.1)
    (fun t x ↦ congrArg (fun state : PerturbationState ↦ state.omega x) (split.eq_add t t.property))
    (fun t ↦ observe t t.property)
    (fun t ↦ (weightedNorm_omega_le_energy₄ _ _).trans_lt (energy t t.property))
  refine ⟨cost, hcost, ?_⟩
  filter_upwards [common] with x hx using fun t ht ↦ hx ⟨t, ht⟩

end Boussinesq.BoundaryBlowup
