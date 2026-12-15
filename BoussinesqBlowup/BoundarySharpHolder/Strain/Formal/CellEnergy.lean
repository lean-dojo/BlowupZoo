import BoussinesqBlowup.Boundary.Blowup.SmallVorticity
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.NodalResponse
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.SampleDomain
import Upstream.PDEAtlas.Analysis.Calculus.Taylor.CellBranch

/-!
# Finite energy of a sampled nodal Poisson error

## Motivation
Is an observed active error in the domain of the velocity functional?

## The idea
Transfer the zero physical jets to a smooth first-cell representative, reflect its cubic
bound, and charge the remaining compact annulus at a finite price.

## Main results
* `IsTangentiallyOdd.exists_smallJet_of_branch` (all): a finite weighted price.
* `FiniteRankData.energy₃_nodal_sample_lt_top` (construction): finite sample energy.

## Relations
Uses `PolynomialSlab.tendsto_sample_jets`, `exists_smooth_modeErrorRemainder_firstCell`
and `IsSmallJet.pureVorticity`.

## What stays open
This tests the nodal construction; arbitrary responses and numerical rows are not certified.
-/

open PDE Set Filter Topology Metric

namespace Boussinesq.BoundaryBlowup

private theorem exists_smallJet_of_compact_local_cubic {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 1 f)
    {b ρ R A : ℝ}
    (hb : 0 ≤ b) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 ≤ A)
    (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0)
    (hlocal : ∀ x ∈ upperHalfPlane, ‖x‖ ≤ ρ → |f x| + ‖x‖ * ‖fderiv ℝ f x‖ ≤ A * ‖x‖ ^ 3)
    (hfar : ∀ x ∈ upperHalfPlane, R < ‖x‖ → f =ᶠ[𝓝 x] fun _ ↦ 0) : ∃ δ, IsSmallJet b δ f := by
  let price := fun x : ℝ^2 ↦ ((max ρ ‖x‖) ^ (-3 : ℝ) + ‖x‖ ^ b) *
    (|f x| + ‖x‖ * ‖fderiv ℝ f x‖)
  have hcont : Continuous price :=
    (((continuous_const.max continuous_norm).rpow_const (fun _ ↦ Or.inl
      (ne_of_gt (lt_of_lt_of_le hρ (le_max_left _ _))))).add
      (continuous_norm.rpow_const (fun _ ↦ Or.inr hb))).mul
        (hf.continuous.abs.add (continuous_norm.mul (hf.continuous_fderiv one_ne_zero).norm))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (2 * A) B, (hf.differentiable one_ne_zero).differentiableOn, haxis, ?_⟩
  intro x hx
  by_cases hsmall : ‖x‖ ≤ ρ
  · have hr := norm_pos_of_mem_upperHalfPlane hx
    have hle := hsmall.trans hρ1
    have hinv : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ (3 : ℕ) = 1 := by
      rw [Real.rpow_neg hr.le, show ‖x‖ ^ (3 : ℝ) = ‖x‖ ^ (3 : ℕ) by norm_cast,
        inv_mul_cancel₀ (by positivity)]
    apply le_trans _ (le_max_left _ _)
    calc jetWeight b x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖)
        ≤ (‖x‖ ^ (-3 : ℝ) + 1) * (A * ‖x‖ ^ 3) := by
            unfold jetWeight
            gcongr
            · exact Real.rpow_le_one hr.le hle hb
            · exact hlocal x hx hsmall
      _ = A * (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ (3 : ℕ)) + A * ‖x‖ ^ 3 := by ring
      _ ≤ 2 * A := by
        rw [hinv]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hle (n := 3)) hA]
  · by_cases hR : ‖x‖ ≤ R
    · have hball := hB x (mem_closedBall_zero_iff.2 hR)
      rw [Real.norm_eq_abs] at hball
      have hd := (le_abs_self (price x)).trans hball
      simpa only [price, jetWeight, max_eq_right (le_of_not_ge hsmall)] using
        hd.trans (le_max_right (2 * A) B)
    · have hz := hfar x hx (lt_of_not_ge hR)
      rw [hz.eq_of_nhds, hz.fderiv_eq, fderiv_const_apply, abs_zero, norm_zero, mul_zero,
        add_zero, mul_zero]
      exact (by positivity : 0 ≤ 2 * A).trans (le_max_left _ _)

end Boussinesq.BoundaryBlowup

open PDE PDE.Common PDE.Analysis Set Metric Filter Topology
namespace Boussinesq.BoundaryBlowup

private theorem quadrant_closure_of_upper {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hx0 : 0 ≤ x 0) :
    x ∈ closure quadrant := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨x + EuclideanSpace.single 0 (ε / 2), ⟨?_, ?_⟩, ?_⟩
  · simp; linarith
  · simpa using (show 0 < x 1 from hx)
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith

/-- One smooth corner branch, oddness and a bounded quadrant support give a finite price
for the weighted first jet at every nonnegative growth exponent. -/
theorem IsTangentiallyOdd.exists_smallJet_of_branch {f g : ℝ^2 → ℝ} (ho : IsTangentiallyOdd f)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 3 g) (h0 : ∀ j < 3, iteratedFDeriv ℝ j f 0 = 0)
    {r Y b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (he : EqOn f g {x | x 0 ∈ Ioo 0 r ∧ x 1 ∈ Ioo 0 r})
    (hfar : ∀ x ∈ quadrant, Y < x 0 ∨ Y < x 1 → f x = 0) : ∃ δ, IsSmallJet b δ f := by
  let U := quadrant ∩ ball (0 : ℝ^2) r
  have hU : IsOpen U := isOpen_quadrant.inter isOpen_ball
  have hzU : (0 : ℝ^2) ∈ closure U :=
    isOpen_ball.closure_inter ⟨mem_closure_iff_nhdsWithin_neBot.2 nhdsWithin_quadrant_neBot,
      mem_ball_self hr⟩
  have heU : EqOn f g U := by
    intro x hx
    have hnorm := mem_ball_zero_iff.1 hx.2
    exact he ⟨⟨hx.1.1,
      ((le_abs_self _).trans (EuclideanSpace.abs_apply_le_norm x 0)).trans_lt hnorm⟩,
      ⟨hx.1.2, ((le_abs_self _).trans (EuclideanSpace.abs_apply_le_norm x 1)).trans_lt hnorm⟩⟩
  obtain ⟨A, hA, hjet⟩ := exists_jet_bound_on_closure_of_branch (n := 3) hU hzU heU
    (fun j hj ↦ hf.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ 2 by omega)))
    hg h0 hr.le
  let ρ := min (r / 2) 1
  have hρ : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρr : ρ < r := (min_le_left ..).trans_lt (by linarith)
  have hright (x : ℝ^2) (hx : x ∈ upperHalfPlane) (hx0 : 0 ≤ x 0) (hxr : ‖x‖ ≤ ρ) :
      |f x| + ‖x‖ * ‖fderiv ℝ f x‖ ≤ (2 * A) * ‖x‖ ^ 3 := by
    have hxc : x ∈ closure U := isOpen_ball.closure_inter ⟨quadrant_closure_of_upper hx hx0,
      mem_ball_zero_iff.2 (hxr.trans_lt hρr)⟩
    have hval := hjet 0 (by decide) x hxc (hxr.trans hρr.le)
    have hgrad := hjet 1 (by decide) x hxc (hxr.trans hρr.le)
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.sub_zero] at hval
    simp only [norm_iteratedFDeriv_one, Nat.reduceSub] at hgrad
    linarith [mul_le_mul_of_nonneg_left hgrad (norm_nonneg x)]
  let σ := coordinateReflectionLinearIsometryEquiv (n := 2) 0
  have hσ (x : ℝ^2) (hx : x ∈ upperHalfPlane) : σ x ∈ upperHalfPlane := by
    change 0 < coordinateReflection 0 x 1
    simpa using (show 0 < x 1 from hx)
  have hneg (x : ℝ^2) (hx : x ∈ upperHalfPlane) : f ∘ σ =ᶠ[𝓝 x] -f :=
    mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) (fun y (hy : 0 < y 1) ↦ ho y hy.le)
  apply exists_smallJet_of_compact_local_cubic (A := 2 * A) (R := 2 * Y)
    (hf.of_le (by norm_num)) hb hρ (min_le_right ..)
    (mul_nonneg (by norm_num) hA) (fun x hx₀ hx₁ ↦ ho.apply_eq_zero hx₀ hx₁.le)
  · intro x hx hxr
    by_cases hx₀ : 0 ≤ x 0
    · exact hright x hx hx₀ hxr
    have hh := hright (σ x) (hσ x hx) (by
      change 0 ≤ coordinateReflection 0 x 0; simpa using (le_of_not_ge hx₀)) (by simpa using hxr)
    have heq := ((hneg x hx).iteratedFDeriv ℝ 1).eq_of_nhds
    have hop := σ.norm_iteratedFDeriv_comp_right f x 1
    rw [heq, iteratedFDeriv_neg_apply, norm_neg, norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_one] at hop
    have hsval : f (σ x) = -f x := (hneg x hx).eq_of_nhds
    simpa only [σ.norm_map, ← hop, hsval, abs_neg] using hh
  · intro x hx hR
    have hn : ∀ᶠ y in 𝓝 x, (2 * Y < ‖y‖ ∧ y ∈ upperHalfPlane) :=
      ((continuousAt_const (y := 2 * Y)).eventually_lt continuous_norm.continuousAt hR).and
        (isOpen_upperHalfPlane.mem_nhds hx)
    filter_upwards [hn] with y hy
    have out (z : ℝ^2) (hz : z ∈ quadrant) (hzn : 2 * Y < ‖z‖) : f z = 0 := by
      apply hfar z hz
      by_contra! h
      have hzsum := EuclideanSpace.norm_le_abs_add_abs_fin_two z
      rw [abs_of_pos hz.1, abs_of_pos hz.2] at hzsum
      linarith [h.1, h.2]
    obtain h | h | h := lt_trichotomy (y 0) 0
    · have heq := ho y (show 0 < y 1 from hy.2).le
      have hz : f (σ y) = 0 := out _ ⟨by change 0 < coordinateReflection 0 y 0; simpa using h,
        hσ y hy.2⟩ (by simpa using hy.1)
      change f (σ y) = -f y at heq
      linarith
    · exact ho.apply_eq_zero h (show 0 < y 1 from hy.2).le
    · exact out y ⟨h, hy.2⟩ hy.1

end Boussinesq.BoundaryBlowup

open CAS.Numerics.TensorSpline
open scoped ENNReal ContDiff

namespace Boussinesq.BoundaryBlowup
/-- An odd C² vorticity with vanishing two-jet limits, a C³ corner branch and bounded
quadrant support has finite pure-vorticity energy. No bound on its price is asserted. -/
theorem IsTangentiallyOdd.energy₃_lt_top_of_branch {f g : ℝ^2 → ℝ} (ho : IsTangentiallyOdd f)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 3 g) {r Y : ℝ} (hr : 0 < r)
    (he : EqOn f g {x | x 0 ∈ Ioo 0 r ∧ x 1 ∈ Ioo 0 r})
    (hfar : ∀ x ∈ quadrant, Y < x 0 ∨ Y < x 1 → f x = 0)
    (hv : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hD : ∀ i, Tendsto (∂[i] f) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hDD : ∀ i j, Tendsto (∂[j] (∂[i] f)) (𝓝[upperHalfPlane] 0) (𝓝 0)) :
    energy₃ ⟨f, 0, 0⟩ < ⊤ := by
  have := Boussinesq.neBot_upperHalfPlane
  have hj (j : ℕ) (hj : j < 3) : iteratedFDeriv ℝ j f 0 = 0 := by
    have hle : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
    apply tendsto_nhds_unique (((hf.continuous_iteratedFDeriv hle).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := upperHalfPlane)))
    apply PDE.tendsto_iteratedFDeriv_of_forall_word j isOpen_upperHalfPlane
      (hf.of_le hle).contDiffOn self_mem_nhdsWithin
    intro w hwlen
    interval_cases j
    · obtain rfl := List.length_eq_zero_iff.1 hwlen; exact hv
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hwlen; exact hD i
    · obtain ⟨i, k, rfl⟩ := List.length_eq_two.1 hwlen; exact hDD k i
  obtain ⟨δ, hδ⟩ := ho.exists_smallJet_of_branch hf hg hj hr (b := 1 / 4) (by norm_num) he hfar
  exact lt_of_le_of_lt ((le_max_left ..).trans (energy₄_le_of_isSmallState
    (hδ.pureVorticity (originLimit_eq_of_tendsto (hDD 1 0))))) ENNReal.ofReal_lt_top

namespace FiniteRankData

variable (base : FiniteRankData) (vorticity stream : base.Mode → Reconstruction ℝ)

local notation "𝒟" => base.withNodalEvolution vorticity stream

/-- At any point of a positive-length closed interval inside the active slab, the corrected
physical error has finite pure-vorticity energy. This is a domain conclusion, not its price. -/
theorem energy₃_nodal_sample_lt_top {P : FrozenProfile} {m : base.Mode} {n : ℕ}
    (S : (𝒟).PolynomialSlab m n) (R : (𝒟).SeparatedSolution)
    (hw : ∀ k, ContDiff ℝ 2 (R.field m k).omega) (hp : ∀ k, ContDiff ℝ 4 (R.numericalStream m k))
    {b : LocalEvolutionBudget (𝒟)} (hb : LocalEvolutionBounds P (𝒟) b) {a z : ℝ} (haz : a < z)
    (hslab : Icc a z ⊆ S.times) {γ : Fin 2 → ℝ} {C : (𝒟).Mode → ℝ} (hm : 0 < C m)
    (hfin : b.modeErrorControl γ C < ⊤) {u : ℝ} (hu : u ∈ Icc a z)
    (ho : IsTangentiallyOdd ((𝒟).modeErrorRemainder m u)) {r : ℝ} (hr : 0 < r)
    (hω : (vorticity m).Separated 0 r 0 r) (hφ : (stream m).Separated 0 r 0 r)
    (hws : ∀ i, ContDiff ℝ ∞ ((vorticity m).weight i))
    (hps : ∀ i, ContDiff ℝ ∞ ((stream m).weight i)) {Y : ℚ}
    (hωY : (vorticity m).VanishesOutside Y Y) (hφY : (stream m).VanishesOutside Y Y)
    (hcut : modeErrorCutoffScale 1 ≤ Y) : energy₃ ⟨(𝒟).modeErrorRemainder m u, 0, 0⟩ < ⊤ := by
  let f := (𝒟).modeErrorRemainder m u
  have ht := (S.active (hslab hu)).2
  have hf : ContDiff ℝ 2 f := ((R.firstSlice hw hp ht).1).sub
    (contDiff_const.mul contDiff_laplacian_modeErrorCorrector)
  obtain ⟨hv, hD, hDD⟩ := S.tendsto_sample_jets R hw hp hb haz hslab hm hfin hu
  obtain ⟨g, hg, he⟩ := base.exists_smooth_modeErrorRemainder_firstCell vorticity stream m ht hr
    hω hφ hws hps
  exact ho.energy₃_lt_top_of_branch hf (hg.of_le (by simp)) hr he (Y := Y)
    (fun x _ hx ↦ base.modeErrorRemainder_zero_of_nodal_exterior vorticity stream m ht
      hωY hφY hcut hx) hv hD hDD

end FiniteRankData
end Boussinesq.BoundaryBlowup
