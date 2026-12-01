/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Statements
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The nonzero tangential derivative of the vorticity of the data of Theorem 4

## Motivation

The local theory of Part I, Lemma 4.7 asks for `∂_x ω₀(0) ≠ 0`, which Theorem 4 does not list.
Why do the data of Theorem 4 satisfy it? (step 1 of the outline, the local theory; question
`bb-steps`)

## The idea

Part I, Lemma 4.7 assumes (4.47): `ω_{tot,0} ∈ C^{k₀,α₀}`, `θ_{tot,0} ∈ C^{k₀+1,α₀}`, compact
support of `ω_{tot,0}` and `∇θ_{tot,0}`, and `∂_x ω_{tot,0}(0) ≠ 0`. Theorem 4 lists only the
symmetry, the regularity and `E_in < E_*`. `IsAdmissibleData` carries the compact support. The
derivative condition is a consequence of finite initial energy: the decaying weight
`φ₁ ≥ |x₁|^{-1/2} |x|^{-12/5}` forces `|ω₀ - ω̄| ≤ M |x|²` near the origin on the quadrant, so the
derivatives of `ω₀` and of the profile at the origin agree along two independent directions of the
quadrant, hence everywhere, and `∂_x ω₀(0) = ω̄_x(0) ≠ 0` by `FrozenProfile.Spec`.

## Main results

* `inv_sq_le_decayWeight_zero`, `abs_le_mul_sq_of_weightedNorm_lt_top`: `φ₁ ≥ |x|⁻²` and
  `|f(x)| ≤ ‖f φ₁‖ |x|²` on the quadrant inside the unit ball (all `f` with `‖f φ₁‖ < ∞`).
* `IsTangentiallyOdd.apply_eq_zero`: a function odd in `x₁` on the closed upper half-plane
  vanishes on the vertical axis there (all such functions).
* `xDerivAtOrigin_eq_fderivWithin`: for `f` of class `C¹` on the closed upper half-plane, the
  trace `xDerivAtOrigin f` is the derivative within the closed half-plane at the origin, applied
  to `e₁` (all such `f`).
* `partialDeriv_vorticity_eq_of_weightedNorm_lt_top`: `∂_x ω₀(0) = xDerivAtOrigin ω̄` when
  `‖(ω₀ - ω̄) φ₁‖ < ∞` (all profiles with `FrozenProfile.Spec`, all differentiable `ω₀` odd in
  `x₁`).
* `IsAdmissibleData.partialDeriv_vorticity_ne_zero`: the data of Theorem 4 with finite `E_in`
  satisfy `∂_x ω₀(0) ≠ 0` (all admissible data with `k ≥ 1`).

## Relations

`IsAdmissibleData` and `initialPerturbation` are defined in `Interfaces/Statements.lean`, the
profile hypotheses `FrozenProfile.Spec.vorticity_x_ne_zero`, `FrozenProfile.Spec.symmetric` and
`FrozenProfile.Spec.vorticity_regular` in `Interfaces/ProfileSpec.lean`, and the energy in
`Interfaces/Energy.lean`.

`Stability/FiniteRankStability.lean` uses `IsAdmissibleData.partialDeriv_vorticity_ne_zero` to
supply the hypothesis `∂_x ω₀(0) ≠ 0` of `WellPosedness.exists_solution` in step 1
(`exists_admissibleHistory`). `IsTangentiallyOdd.apply_eq_zero` is used by about twenty modules of
`FiniteRank/`, `Stability/` and `EulerBlowup/Boundary/Stability/` (for example
`FiniteRank/NearField.lean`, `Stability/StrainRegularity.lean`,
`Stability/VelocityFunctionals.lean`).

## What stays open

Nothing in this module. The condition `ω̄_x(0) ≠ 0` on the profile is the field
`FrozenProfile.Spec.vorticity_x_ne_zero`.
-/

@[expose] public section

noncomputable section

open Set Filter PDE.Common IncompressibleFlow
open scoped ENNReal Topology

open EuclideanSpace (abs_apply_le_norm)
open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

/-- The decaying weight `φ₁` is at least `|x|⁻²` on the quadrant inside the unit ball. -/
theorem inv_sq_le_decayWeight_zero {x : ℝ^2} (hx : x ∈ quadrant) (hx1 : ‖x‖ ≤ 1) :
    (‖x‖ ^ 2)⁻¹ ≤ decayWeight 0 x := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hu : 0 < x 0 := hx.1
  have hut : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hc : ∀ k, 0 ≤ (decayCoeff 0 k : ℝ) := by
    intro k; fin_cases k <;> norm_num [decayCoeff]
  have hsum₁ : ‖x‖ ^ (-(12 / 5 : ℝ)) ≤ ∑ k : Fin 3,
      (decayCoeff 0 (Fin.castLE (by norm_num) k) : ℝ) *
        ‖x‖ ^ (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ) := by
    have h0 : (decayCoeff 0 (Fin.castLE (by norm_num) (0 : Fin 3)) : ℝ) *
        ‖x‖ ^ (decayExponent 0 (Fin.castLE (by norm_num) (0 : Fin 3)) : ℝ) =
          ‖x‖ ^ (-(12 / 5 : ℝ)) := by
      norm_num [decayCoeff, decayExponent]
    rw [← h0]
    exact Finset.single_le_sum
      (f := fun k : Fin 3 ↦ (decayCoeff 0 (Fin.castLE (by norm_num) k) : ℝ) *
        ‖x‖ ^ (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ))
      (fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg ht.le _)) (Finset.mem_univ 0)
  have hsum₂ : 0 ≤ ∑ k : Fin 2, (decayCoeff 0 (Fin.natAdd 3 k) : ℝ) *
      ‖x‖ ^ (decayExponent 0 (Fin.natAdd 3 k) : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg ht.le _)
  have ha : ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ |x 0| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_pos hu]
    exact Real.rpow_le_rpow_of_nonpos hu hut (by norm_num)
  have hpow : (‖x‖ ^ 2)⁻¹ ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(12 / 5 : ℝ)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht hx1 (by norm_num)
  unfold decayWeight
  calc (‖x‖ ^ 2)⁻¹ ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(12 / 5 : ℝ)) := hpow
    _ ≤ |x 0| ^ (-(1 / 2 : ℝ)) * ∑ k : Fin 3,
        (decayCoeff 0 (Fin.castLE (by norm_num) k) : ℝ) *
          ‖x‖ ^ (decayExponent 0 (Fin.castLE (by norm_num) k) : ℝ) := by
        gcongr
    _ ≤ _ := le_add_of_nonneg_right hsum₂

/-- **Quadratic vanishing from a finite `φ₁` norm.** If `‖f φ₁‖ < ∞`, then
`|f(x)| ≤ ‖f φ₁‖ |x|²` on the quadrant inside the unit ball. It is the only consequence of the
finite energy that this module uses. Proof: `|f φ₁| ≤ ‖f φ₁‖` at every point and `φ₁ ≥ |x|⁻²`
(`inv_sq_le_decayWeight_zero`). -/
theorem abs_le_mul_sq_of_weightedNorm_lt_top {f : ℝ^2 → ℝ}
    (hf : weightedNorm f (decayWeight 0) < ⊤) {x : ℝ^2} (hx : x ∈ quadrant) (hx1 : ‖x‖ ≤ 1) :
    |f x| ≤ (weightedNorm f (decayWeight 0)).toReal * ‖x‖ ^ 2 := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hρ := inv_sq_le_decayWeight_zero hx hx1
  have hρ0 : 0 < decayWeight 0 x := lt_of_lt_of_le (by positivity) hρ
  have hle : |f x * decayWeight 0 x| ≤ (weightedNorm f (decayWeight 0)).toReal := by
    have h : ‖f x * decayWeight 0 x‖ₑ ≤ weightedNorm f (decayWeight 0) :=
      le_iSup₂ (f := fun x (_ : x ∈ quadrant) ↦ ‖f x * decayWeight 0 x‖ₑ) x hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hf.ne] at h
    exact h
  rw [abs_mul, abs_of_pos hρ0] at hle
  calc |f x| = |f x| * (‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by field_simp
    _ ≤ |f x| * decayWeight 0 x * ‖x‖ ^ 2 := by gcongr
    _ ≤ (weightedNorm f (decayWeight 0)).toReal * ‖x‖ ^ 2 := by gcongr

/-- A function odd in `x₁` on the closed upper half-plane vanishes on the vertical axis there.
Proof: a point of the axis is its own reflection, so `f(x) = -f(x)`. -/
theorem IsTangentiallyOdd.apply_eq_zero {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) {x : ℝ^2}
    (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) : f x = 0 := by
  have h := hf x hx1
  rw [(coordinateReflection_eq_self_iff 0 x).2 hx0] at h
  linarith

/-- The `x₁`-derivative of a function `C¹` on the closed upper half-plane converges at the origin
from the open upper half-plane to the derivative within the closed half-plane:
`xDerivAtOrigin f = D_H f(0) e₁`. -/
theorem xDerivAtOrigin_eq_fderivWithin {f : ℝ^2 → ℝ} (hf : ContDiffOn ℝ 1 f {x | 0 ≤ x 1}) :
    xDerivAtOrigin f = fderivWithin ℝ f {x | 0 ≤ x 1} 0 (EuclideanSpace.single 0 1) := by
  set S := {x : ℝ^2 | 0 ≤ x 1}
  have hcont : ContinuousOn (fderivWithin ℝ f S) S :=
    hf.continuousOn_fderivWithin uniqueDiffOn_closedUpper le_rfl
  have h0S : (0 : ℝ^2) ∈ S := by simp [S]
  have hHS : upperHalfPlane ⊆ S := fun x (hx : (0 : ℝ) < x 1) ↦ show (0 : ℝ) ≤ x 1 from hx.le
  have hlim : Tendsto (fun x ↦ fderivWithin ℝ f S x (EuclideanSpace.single 0 1))
      (𝓝[upperHalfPlane] 0) (𝓝 (fderivWithin ℝ f S 0 (EuclideanSpace.single 0 1))) :=
    (((hcont 0 h0S).clm_apply continuousWithinAt_const).mono hHS).tendsto
  have heq : (fun x ↦ fderivWithin ℝ f S x (EuclideanSpace.single 0 1)) =ᶠ[𝓝[upperHalfPlane] 0]
      ∂[(0 : Fin 2)] f := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hSx : S ∈ 𝓝 x := Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) hHS
    rw [fderivWithin_of_mem_nhds hSx]
    rfl
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, upperHalfPlane, closure_coordinateUpperHalfSpace]
    simp
  exact (hlim.congr' heq).limUnder_eq

/-- **(4.47) from finite initial energy.** If `ω₀` is differentiable and odd in
`x₁`, the profile satisfies `FrozenProfile.Spec`, and `‖(ω₀ - ω̄) φ₁‖ < ∞`, then
`∂_x ω₀(0) = ω̄_x(0)`, the origin trace of the profile. Proof: both functions vanish at the origin
by oddness, and `|ω₀ - ω̄| ≤ M |x|²` on the quadrant near the origin, so the two derivatives at the
origin agree on every direction of the quadrant; the horizontal unit vector is a combination of
two such directions. -/
theorem partialDeriv_vorticity_eq_of_weightedNorm_lt_top {P : FrozenProfile} (hP : P.Spec)
    {ω₀ : ℝ^2 → ℝ} (hω : Differentiable ℝ ω₀) (hodd : IsTangentiallyOdd ω₀)
    (hfin : weightedNorm (fun x ↦ ω₀ x - P.vorticity x) (decayWeight 0) < ⊤) :
    (∂[(0 : Fin 2)] ω₀) 0 = xDerivAtOrigin P.vorticity := by
  set S := {x : ℝ^2 | 0 ≤ x 1}
  have hreg : ContDiffOn ℝ 4 P.vorticity S := hP.vorticity_regular.contDiffOn
  have h0S : (0 : ℝ^2) ∈ S := by simp [S]
  have hQS : quadrant ⊆ S := fun x hx ↦ hx.2.le
  set L₀ := fderiv ℝ ω₀ 0
  set L₁ := fderivWithin ℝ P.vorticity S 0
  have hD₀ : HasFDerivWithinAt ω₀ L₀ S 0 := (hω 0).hasFDerivAt.hasFDerivWithinAt
  have hD₁ : HasFDerivWithinAt P.vorticity L₁ S 0 :=
    ((hreg.differentiableOn (by norm_num)) 0 h0S).hasFDerivWithinAt
  have hz₀ : ω₀ 0 = 0 := hodd.apply_eq_zero (by simp) le_rfl
  have hz₁ : P.vorticity 0 = 0 := hP.symmetric.vorticity_odd.apply_eq_zero (by simp) le_rfl
  set M := (weightedNorm (fun x ↦ ω₀ x - P.vorticity x) (decayWeight 0)).toReal
  -- the two derivatives agree along every direction of the quadrant
  have hdir : ∀ v ∈ quadrant, L₀ v = L₁ v := by
    intro v hv
    set c : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    set d : ℕ → ℝ^2 := fun n ↦ (c n)⁻¹ • v
    have hc : ∀ n, 0 < c n := fun n ↦ by positivity
    have hdlim : Tendsto d atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ (c n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using this.smul_const v
    have hdQ : ∀ n, d n ∈ quadrant := fun n ↦ by
      refine ⟨?_, ?_⟩ <;> simp only [d, PiLp.smul_apply, smul_eq_mul]
      · exact mul_pos (inv_pos.2 (hc n)) hv.1
      · exact mul_pos (inv_pos.2 (hc n)) hv.2
    have hcd : (fun n ↦ c n • d n) = fun _ ↦ v := by
      funext n; simp only [d, smul_smul, mul_inv_cancel₀ (hc n).ne', one_smul]
    have hS : ∀ᶠ n in atTop, (0 : ℝ^2) + d n ∈ S :=
      Eventually.of_forall fun n ↦ by rw [zero_add]; exact hQS (hdQ n)
    have T₀ := hD₀.lim hdlim hS (by rw [hcd]; exact tendsto_const_nhds)
    have T₁ := hD₁.lim hdlim hS (by rw [hcd]; exact tendsto_const_nhds)
    have T : Tendsto (fun n ↦ c n • (ω₀ (0 + d n) - ω₀ 0) - c n • (P.vorticity (0 + d n) -
        P.vorticity 0)) atTop (𝓝 0) := by
      have hsmall : ∀ᶠ n in atTop, ‖d n‖ ≤ 1 :=
        (hdlim.eventually (Metric.closedBall_mem_nhds 0 one_pos)).mono fun n hn ↦ by
          simpa using hn
      have hbound : Tendsto (fun n ↦ (c n)⁻¹ * (M * ‖v‖ ^ 2)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (M * ‖v‖ ^ 2)
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [hsmall] with n hn
      rw [hz₀, hz₁, zero_add, sub_zero, sub_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hc n), Real.norm_eq_abs]
      have hb := abs_le_mul_sq_of_weightedNorm_lt_top hfin (hdQ n) hn
      have hnd : ‖d n‖ = (c n)⁻¹ * ‖v‖ := by
        simp only [d, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hc n)]
      calc c n * |ω₀ (d n) - P.vorticity (d n)| ≤ c n * (M * ‖d n‖ ^ 2) := by gcongr
        _ = (c n)⁻¹ * (M * ‖v‖ ^ 2) := by
          rw [hnd]; field_simp
    have hT := (T₀.sub T₁)
    have := tendsto_nhds_unique hT T
    exact sub_eq_zero.1 (by simpa using this)
  -- hence along the horizontal unit vector
  set v₁ : ℝ^2 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  set v₂ : ℝ^2 := EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1
  have hv₁ : v₁ ∈ quadrant := by simp [v₁, quadrant]
  have hv₂ : v₂ ∈ quadrant := by simp [v₂, quadrant]
  have he : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = (2 : ℝ) • v₁ - v₂ := by
    simp only [v₁, v₂]; module
  have hx : L₀ (EuclideanSpace.single 0 1) = L₁ (EuclideanSpace.single 0 1) := by
    rw [he, map_sub, map_sub, map_smul, map_smul, hdir v₁ hv₁, hdir v₂ hv₂]
  rw [xDerivAtOrigin_eq_fderivWithin (hreg.of_le (by norm_num))]
  exact hx

/-- The `φ₁` norm of the vorticity component is bounded by `E₄`. -/
theorem weightedNorm_omega_le_energy₄ (W₁ W : PerturbationState) :
    weightedNorm W₁.omega (decayWeight 0) ≤ energy₄ W₁ W :=
  calc weightedNorm W₁.omega (decayWeight 0)
      ≤ ⨆ i : Fin 3, weightedNorm (W₁.component i) (decayWeight i) :=
        le_iSup (fun i : Fin 3 ↦ weightedNorm (W₁.component i) (decayWeight i)) 0
    _ ≤ energy₁ W₁ := le_max_left _ _
    _ ≤ energy₂ W₁ := le_max_left _ _
    _ ≤ energy₃ W₁ := le_max_left _ _
    _ ≤ energy₄ W₁ W := le_max_left _ _

/-- **The data of Theorem 4 satisfy (4.47)**: admissible data with `k ≥ 1` and
finite initial energy `E_in` have `∂_x ω₀(0) = ω̄_x(0) ≠ 0`, the hypothesis of
`WellPosedness.exists_solution`. Compact support is part of `IsAdmissibleData`. Proof: the
energy `E₄` bounds `‖(ω₀ - ω̄) φ₁‖`, so `partialDeriv_vorticity_eq_of_weightedNorm_lt_top` applies,
and `ω̄_x(0) ≠ 0` is a hypothesis on the profile. -/
theorem IsAdmissibleData.partialDeriv_vorticity_ne_zero {P : FrozenProfile} (hP : P.Spec)
    {k : ℕ} {α : NNReal} {ω₀ θ₀ : ℝ^2 → ℝ} (hD : IsAdmissibleData k α ω₀ θ₀) (hk : 1 ≤ k)
    (hE : energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) < ⊤) :
    (∂[(0 : Fin 2)] ω₀) 0 ≠ 0 := by
  have hω : Differentiable ℝ ω₀ :=
    hD.vorticity_holder.1.differentiable (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk))
  have hfin := (weightedNorm_omega_le_energy₄ _ _).trans_lt hE
  rw [partialDeriv_vorticity_eq_of_weightedNorm_lt_top hP hω hD.symmetric.vorticity_odd hfin]
  exact hP.vorticity_x_ne_zero

end Boussinesq.BoundaryBlowup
