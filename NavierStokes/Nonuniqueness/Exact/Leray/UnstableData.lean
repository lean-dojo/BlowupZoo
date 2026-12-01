/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.FixedPoint
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.ForwardLift
public import PDE.Fluid.NavierStokes.Selfsimilar.ProfileMild

/-!
# The fixed point for every unstable datum

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 18-19:

> […] we need to show the existence of fixed points `T(U)_s = P_s U`, `T(U)_j = P_j U`, for
> appropriately chosen `U_j⁰ = P_j U(·, 0) ∈ X_j`. […] Hence, by the Banach fixed-point theorem,
> `T` has a fixed point for each sufficiently small admissible choice of `U_j⁰`. Each fixed
> point solves (2.27), and varying `U_j⁰` yields infinitely many distinct solutions,
> distinguished by their projections at `τ = 0`, i.e., `t = 1`.

## Motivation

The existing proof prescribes the unstable part at `τ = 0` along one eigenvector only,
`U⁰ = c e`. The paper prescribes any small datum in the unstable subspace. Does the fixed point
exist for every such datum, and is the datum recovered from it?

## The idea

Let `d` be a dichotomy of the linearized evolution, with projection `P`. On the range of `P` the
flow is invertible, and the dichotomy has the inverse as the unstable kernel
`K_u(r) = (S|ran P)(-r) P Π`, with `‖K_u(r)‖ ≤ M_u e^{-κr}` and `κ ≥ η`. So for `x ∈ ran P` the
backward orbit `τ ↦ K_u(-τ) x`, `τ ≤ 0`, times the weight `e^{-ητ}`, is a bounded continuous path
of norm at most `M_u ‖x‖_{H²}` (`unstablePath`). At `τ = 0` it is `x`: `K_u(-r) x = P S(r) x` for
`r > 0`, which tends to `P x = x` as `r ↓ 0`.

The contraction in the unit ball of `X` works for any free path of small norm
(`existsUnique_fixedPoint_of_path`), and the unstable coordinate of the fixed point at `τ = 0`
is that of the free path. So every small `x ∈ ran P` has exactly one fixed point, and `x` is
`P U(0)`.

## Main results

All for **all** unstable profiles `D` of PDEAtlas and **all** dichotomies `d : D.Dichotomy`:
one real projection `P` onto a finite-dimensional space of divergence-free fields in `H³`,
called the unstable subspace here.

* `unstablePath`, `norm_unstablePath_le`, `unstablePath_zero`: the free path of a datum.
* `existsUnique_fixedPoint_of_datum` (`R ≥ 1` with `C R^{-1/8} ≤ 1/6`, all `x ∈ H³` with
  `R^{1/8} M_u ‖x‖_{H²} ≤ 1/4`; the data of the paper are those with `P x = x`): exactly one
  fixed point of `T` in the unit ball of `X`.
* `exists_datum`: nonzero admissible data exist, for every `R ≥ 1`.
* `terminal_fixedPoint_of_datum` (any coefficient and forcing paths): `P U(0) = x`.
* `unstablePath_smul_eigenvector`: for the datum `c e` the free path is the path `b c` of the
  dichotomy, so the fixed point is the one of `existsUnique_fixedPoint`. For PDEAtlas's chosen
  dichotomy and small amplitudes it is `ancientCorrection`, which gives a solution of the
  Navier–Stokes equations.
* `datum_injective`: fixed points with the same value at `τ = 0` have the same datum.
* `ancientLift_unstablePath`, `fixedPoint_eq_duhamel` (all `R`, all data, all `τ ≤ 0`): the two
  components of (2.30). A fixed point has `(1 - P) U(τ) = ∫_{-∞}^τ e^{(τ-s)A_s} P_s g(s) ds` and
  `P U(τ) = e^{τA} x - ∫_τ^0 e^{(τ-s)A} P g(s) ds`, with `g = F + L_far U - (U·∇)U`.

* `leraySobolev_ancientLift_of_datum` (all forcing paths, all data, all `τ ≤ 0`): the fixed
  point is divergence free.
* `forwardMild_of_datum` (all forcing paths), `forwardMild_correctionForcing`,
  `forwardFreeMild_correctionForcing` (the cutoff of PDEAtlas; all `R`, all data, all `σ ≤ τ ≤ 0`):
  "each fixed point solves (2.27)", in mild form.
  `U(τ) = e^{(τ-σ)L_Ũ} U(σ) + ∫_σ^τ e^{(τ-r)L_Ũ} Π g(r) dr`, and the same with the free evolution
  `e^{tL₀}`.

* `isForwardLift_of_datum`, `exists_sobolev_lift_of_datum` (the cutoff of PDEAtlas; all `R`,
  all data, all `k`): the bootstrap of p. 20. The fixed point is a continuous path in vector
  `Hᵏ⁺³` on `τ ≤ 0` for every `k`.

## Readings

* The unstable subspace is the range of the projection of the dichotomy. For
  `Exact.rieszDichotomy` it is `⊕_j X_j`, the ranges of the Riesz projections of all eigenvalues
  with positive real part, read in `H³` (`rieszDichotomy_P_eq_iff`), and
  `Exact.Leray.FixedPointAllModes` states the fixed point for the real fields of `⊕_j X_j`. For
  PDEAtlas's chosen dichotomy the range is not known to hold all these modes.
* The smallness of the datum is in the `H²` norm of `x`, with the constant `M_u` of the
  unstable kernel, in place of `∑_j R^{α/2} ‖U_j⁰‖_{H³} ≤ η`.

## Relations

Uses `existsUnique_fixedPoint_of_path`, `ProfileDichotomy.projection_terminal_of_fixedPoint`,
`ProfileDichotomy.forwardMild_of_fixedPoint`, `IsForwardLift.exists_lift` (staged), PDEAtlas's
`eq_freeMild_of_profileMild`, `correctionForcing_sub_transport`,
the fields `Ku`, `norm_Ku_le`, `Ku_neg`, `continuous_Ku`, `semigroup_Ku`, `leraySobolev_P` of
PDEAtlas's `ProfileDichotomy`, and `profileGain_vectorLower`. `existsUnique_fixedPoint` of
`Exact.Leray.FixedPoint` is the case of a datum `c e` on the line of one eigenvector
(`unstablePath_smul_eigenvector`).

## What stays open

The solutions of the Navier–Stokes equations for these fixed points are in `Exact.Leray.Family`, for
every dichotomy and every localization. There the bootstrap is
`IsLocalization.exists_correctionLift_of_fixedPoint`, for the localization at a radius `R ≥ 1`.
`exists_sobolev_lift_of_datum` here is the same step for PDEAtlas's cutoff at every `R`, the
radius `R = 0` included, where the decomposition is not a localization. The step of the
induction is one theorem for both, the staged `ancientMild_memSobolev_succ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace PDE.Analysis.Evolution PDE.Common NavierStokes.Selfsimilar
open IncompressibleFlow NavierStokes.SobolevConvection
open scoped Sobolev BoundedContinuousFunction NNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {D : Nonuniqueness.UnstableProfile} (d : D.Dichotomy)

/-- The backward orbit of a datum, in the weight of `X`, is bounded by `M_u ‖x‖_{H²}`. -/
theorem norm_weighted_unstableKernel_le (x : VectorH 3 3) (τ : Iic (0 : ℝ)) :
    ‖Real.exp (-(d.η * τ)) • d.Ku (-(τ : ℝ)) (vectorLower 3 2 x)‖ ≤
      d.Mu * ‖vectorLower 3 2 x‖ := by
  have hτ : (τ : ℝ) ≤ 0 := τ.2
  have hK := d.norm_Ku_le (-(τ : ℝ)) (by linarith)
  have hκ := d.η_le_κ
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(d.η * τ)) * ‖d.Ku (-(τ : ℝ)) (vectorLower 3 2 x)‖
      ≤ Real.exp (-(d.η * τ)) *
          (d.Mu * Real.exp (-(d.κ * -(τ : ℝ))) * ‖vectorLower 3 2 x‖) :=
        mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (Real.exp_pos _).le
    _ = Real.exp ((d.κ - d.η) * τ) *
          (d.Mu * ‖vectorLower 3 2 x‖) := by
        rw [show (d.κ - d.η) * (τ : ℝ) =
          -(d.η * τ) + -(d.κ * -(τ : ℝ)) by ring, Real.exp_add]
        ring
    _ ≤ 1 * (d.Mu * ‖vectorLower 3 2 x‖) :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hτ))
          (mul_nonneg d.Mu_nonneg (norm_nonneg _))
    _ = d.Mu * ‖vectorLower 3 2 x‖ := one_mul _

/-- **The free path of an unstable datum**: `τ ↦ e^{-ητ} K_u(-τ) x` for `τ ≤ 0`, the backward
orbit of `x` under the linearized flow on the unstable subspace, in the weight of `X`. -/
def unstablePath (x : VectorH 3 3) : Iic (0 : ℝ) →ᵇ VectorH 3 3 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Iic (0 : ℝ) ↦
      Real.exp (-(d.η * τ)) • d.Ku (-(τ : ℝ)) (vectorLower 3 2 x))
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).smul
      ((d.continuous_Ku.comp continuous_subtype_val.neg).clm_apply continuous_const))
    (d.Mu * ‖vectorLower 3 2 x‖) (norm_weighted_unstableKernel_le d x)

/-- The free path of a datum at `τ`. -/
theorem unstablePath_apply (x : VectorH 3 3) (τ : Iic (0 : ℝ)) :
    unstablePath d x τ =
      Real.exp (-(d.η * τ)) • d.Ku (-(τ : ℝ)) (vectorLower 3 2 x) :=
  rfl

/-- The free path of a datum has norm at most `M_u ‖x‖_{H²}`. -/
theorem norm_unstablePath_le (x : VectorH 3 3) :
    ‖unstablePath d x‖ ≤ d.Mu * ‖vectorLower 3 2 x‖ :=
  (BoundedContinuousFunction.norm_le
    (mul_nonneg d.Mu_nonneg (norm_nonneg _))).mpr (norm_weighted_unstableKernel_le d x)

variable {d}

/-- **The free path starts at the datum**: for `x` in the unstable subspace, the path at
`τ = 0` is `x`. For `r > 0`, `K_u(-r) x = P S(r) x`, and `S(r) x → x` as `r ↓ 0`. -/
theorem unstablePath_zero {x : VectorH 3 3} (hx : d.P x = x) :
    unstablePath d x ⟨0, self_mem_Iic⟩ = x := by
  have hLx : leraySobolev 3 2 (vectorLower 3 2 x) = vectorLower 3 2 x := by
    rw [← vectorLower_leraySobolev, ← hx, d.leraySobolev_P]
  -- the kernel at `-r`, `r > 0`, is `P S(r) x`
  have hneg : ∀ r : ℝ, 0 < r → d.Ku (-r) (vectorLower 3 2 x) =
      d.P (profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 3) r.toNNReal x) := fun r hr ↦ by
    rw [d.Ku_neg r hr, hLx,
      profileGain_vectorLower (D.profileCoefficientBounds 2) (D.profileCoefficientBounds 3) hr]
  have h1 : Tendsto (fun r : ℝ ↦ d.Ku (-r) (vectorLower 3 2 x)) (𝓝[>] 0)
      (𝓝 (d.Ku (-0) (vectorLower 3 2 x))) :=
    (((d.continuous_Ku.comp continuous_neg).clm_apply
      continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ d.P (profileSemigroup 3 D.transportCoefficients
      D.stretchingCoefficients (D.profileCoefficientBounds 3) r.toNNReal x)) (𝓝[>] 0)
      (𝓝 (d.P (profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 3) (0 : ℝ).toNNReal x))) :=
    ((d.P.continuous.comp ((StronglyContinuousSemigroup.continuous_orbit _ x).comp
      continuous_real_toNNReal)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique (h1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr using hneg r hr)) h2
  rw [unstablePath_apply]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_smul]
  rw [neg_zero, Real.toNNReal_zero, StronglyContinuousSemigroup.map_zero_apply, hx] at h3
  exact h3

/-- The unstable kernel at `r = 0` is the identity on the unstable subspace. -/
theorem unstableKernel_zero {x : VectorH 3 3} (hx : d.P x = x) :
    d.Ku 0 (vectorLower 3 2 x) = x := by
  have h := unstablePath_zero hx
  rw [unstablePath_apply] at h
  simpa using h

variable (d) in
/-- **The linearized flow is injective on the unstable subspace**: if `x` is in the range of
`P` and `S(t) x = 0`, then `x = 0`. The flow maps the range of `P` onto itself, because
`S(t) K_u(t) x = x` there, and the range has finite dimension. -/
theorem eq_zero_of_profileSemigroup_eq_zero (t : ℝ≥0) {x : VectorH 3 3}
    (hx : d.P x = x)
    (h0 : profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 3) t x = 0) : x = 0 := by
  have hfin := d.finiteDimensional_range_P
  have hmem : ∀ y ∈ LinearMap.range d.P.toLinearMap,
      (profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 3) t).toLinearMap y ∈
        LinearMap.range d.P.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    exact ⟨profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 3) t y, d.P_semigroup t y⟩
  have hsurj : Function.Surjective ((profileSemigroup 3 D.transportCoefficients
      D.stretchingCoefficients (D.profileCoefficientBounds 3) t).toLinearMap.restrict hmem) := by
    rintro ⟨_, w, rfl⟩
    have hw : d.P (d.P w) = d.P w :=
      DFunLike.congr_fun d.isIdempotentElem_P.eq w
    refine ⟨⟨d.Ku t (vectorLower 3 2 (d.P w)),
      ⟨_, d.P_Ku _ _⟩⟩, Subtype.ext ?_⟩
    change profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 3) t (d.Ku t (vectorLower 3 2 (d.P w))) =
        d.P w
    rw [d.semigroup_Ku, sub_self, unstableKernel_zero hw]
  have hinj := LinearMap.injective_iff_surjective.mpr hsurj
  have hxmem : x ∈ LinearMap.range d.P.toLinearMap := ⟨x, hx⟩
  have h := @hinj ⟨x, hxmem⟩ 0 (Subtype.ext (by simpa using h0))
  exact congrArg Subtype.val h

variable (d) in
/-- **The backward orbit of the unstable eigenvector**: `K_u(t) e = e^{-μt} e` for `t ≥ 0`. -/
theorem unstableKernel_eigenvector (t : ℝ≥0) :
    d.Ku t (vectorLower 3 2 d.e) =
      Real.exp (-(d.μ * t)) • d.e := by
  rw [← sub_eq_zero]
  refine eq_zero_of_profileSemigroup_eq_zero d t ?_ ?_
  · rw [map_sub, d.P_Ku, _root_.map_smul, d.P_e]
  · rw [map_sub, d.semigroup_Ku, sub_self, unstableKernel_zero d.P_e,
      _root_.map_smul, d.semigroup_e, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul, sub_self]

variable (d) in
/-- **The free path of a datum on the line of the eigenvector is PDEAtlas's free path**:
`unstablePath d (c e) = b c`. So the fixed points of `existsUnique_fixedPoint` are the fixed
points of the data `c e` in `existsUnique_fixedPoint_of_datum`. -/
theorem unstablePath_smul_eigenvector (c : ℝ) :
    unstablePath d (c • d.e) = d.b c := by
  ext τ
  have hτ : (τ : ℝ) ≤ 0 := τ.2
  have hb := d.ancientLift_b c τ hτ
  have hmin : (⟨min (τ : ℝ) 0, min_le_right _ _⟩ : Iic (0 : ℝ)) = τ :=
    Subtype.ext (min_eq_left hτ)
  rw [ancientLift, ContinuousMap.coe_mk, hmin] at hb
  have hK := unstableKernel_eigenvector d (-(τ : ℝ)).toNNReal
  rw [Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ -(τ : ℝ))] at hK
  have hbτ : d.b c τ = Real.exp (-(d.η * τ)) •
      (Real.exp (d.μ * τ) • (c • d.e)) := by
    rw [← hb, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  rw [unstablePath_apply, hbτ, _root_.map_smul, _root_.map_smul, hK, smul_comm c,
    show -(d.μ * -(τ : ℝ)) = d.μ * τ by ring]

variable (d)

/-- **The fixed point of `T` for a datum in the unstable subspace** (pp. 18-19, "for each
sufficiently small admissible choice of `U_j⁰`"). Let `R ≥ 1` be so large that
`C R^{-1/8} ≤ 1/6`, and let `x ∈ H³` satisfy `R^{1/8} M_u ‖x‖_{H²} ≤ 1/4`. Then exactly one path
`u` with `‖U‖_X ≤ 1` solves `u = b_x + G(f_R + L_R u - B(u, u))`, where `b_x` is the free path
of `x`. The statement does not need `x` in the unstable subspace; if `P x = x`, then
`P U(0) = x` (`terminal_fixedPoint_of_datum`). -/
theorem existsUnique_fixedPoint_of_datum {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : contractionConstant d * (cutoffWeight R)⁻¹ ≤ 1 / 6) {x : VectorH 3 3}
    (hsmall : cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = unstablePath d x + d.green (cutoffPathForcing D R d.η u) :=
  existsUnique_fixedPoint_of_path d hR hRlarge
    ((mul_le_mul_of_nonneg_left (norm_unstablePath_le d x)
      (zero_le_one.trans (one_le_cutoffWeight hR))).trans hsmall)

/-- **There are admissible data other than zero**: for every `R ≥ 1` a nonzero `x` in the
unstable subspace satisfies the smallness condition of `existsUnique_fixedPoint_of_datum`, a
small multiple of the unstable eigenvector. -/
theorem exists_datum {R : ℝ} (hR : 1 ≤ R) :
    ∃ x : VectorH 3 3, x ≠ 0 ∧ d.P x = x ∧
      cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4 := by
  set K := cutoffWeight R * (d.Mu * ‖vectorLower 3 2 d.e‖) with hK
  have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans (one_le_cutoffWeight hR))
    (mul_nonneg d.Mu_nonneg (norm_nonneg _))
  have hpos : 0 < 4 * K + 1 := by linarith
  refine ⟨(4 * K + 1)⁻¹ • d.e,
    smul_ne_zero (inv_ne_zero hpos.ne') d.e_ne_zero, ?_, ?_⟩
  · rw [_root_.map_smul, d.P_e]
  · rw [_root_.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc cutoffWeight R * (d.Mu * ((4 * K + 1)⁻¹ * ‖vectorLower 3 2 d.e‖))
        = (4 * K + 1)⁻¹ * K := by
          rw [hK]
          ring
      _ ≤ 1 / 4 := by
          rw [inv_mul_le_iff₀ hpos]
          linarith

variable {d}

/-- **"`U_j⁰ = P_j U(·, 0)`"** (p. 18): the fixed point of the datum `x` in the unstable
subspace has the unstable part `x` at `τ = 0`. For any coefficient path `L` and forcing path
`f`; for the cutoff of PDEAtlas the forcing is `cutoffPathForcing D R d.η u`. -/
theorem terminal_fixedPoint_of_datum {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {f : Iic (0 : ℝ) →ᵇ VectorH 3 2} {x : VectorH 3 3} (hx : d.P x = x)
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (fullPathForcing L (-convection) f u)) :
    d.P (u ⟨0, self_mem_Iic⟩) = x := by
  rw [d.projection_terminal_of_fixedPoint hu, unstablePath_zero hx, hx]

/-- **"Varying `U_j⁰` yields infinitely many distinct solutions, distinguished by their
projections at `τ = 0`"** (p. 19), for all data of the unstable subspace: fixed points of two
data with the same value at `τ = 0` have the same datum. For any coefficient path `L` and
forcing path `f`. -/
theorem datum_injective {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {f : Iic (0 : ℝ) →ᵇ VectorH 3 2} {x x' : VectorH 3 3} (hx : d.P x = x)
    (hx' : d.P x' = x') {u u' : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (fullPathForcing L (-convection) f u))
    (hu' : u' = unstablePath d x' + d.green (fullPathForcing L (-convection) f u'))
    (h : u ⟨0, self_mem_Iic⟩ = u' ⟨0, self_mem_Iic⟩) : x = x' := by
  rw [← terminal_fixedPoint_of_datum hx hu, ← terminal_fixedPoint_of_datum hx' hu', h]

/-- The free path of a datum, decoded: `e^{τA} x` is `Ku(-τ) x` for `τ ≤ 0`. -/
theorem ancientLift_unstablePath (x : VectorH 3 3) {τ : ℝ} (hτ : τ ≤ 0) :
    ancientLift d.η (unstablePath d x) τ = d.Ku (-τ) (vectorLower 3 2 x) := by
  change Real.exp (d.η * τ) • unstablePath d x ⟨min τ 0, min_le_right τ 0⟩ = _
  rw [unstablePath_apply]
  simp only [min_eq_left hτ, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul]

/-- **(2.30), the two components of the fixed-point map** (p. 18), for every dichotomy `d` of
the linearized evolution, every radius `R` of PDEAtlas's cutoff and every datum `x` (for `x` in
the range of the projection `P` of `d` the free path `Ku(-τ) x` is `e^{τA} x`). A fixed point
`U = T(U)` satisfies, at every `τ ≤ 0`,

`(1 - P) U(τ) = ∫₀^∞ Ks(r) g(τ - r) dr`, that is `T(U)_s(τ) = ∫_{-∞}^τ e^{(τ-s)A_s} P_s g(s) ds`,
`P U(τ) = Ku(-τ) x - ∫_τ^0 Ku(s - τ) g(s) ds`, that is
`∑_j T(U)_j(τ) = e^{τA} x - ∫_τ^0 e^{(τ-s)A} P g(s) ds`,

with `g = F + L_far U - (U·∇)U`, the forcing `L_far U + F + N(U, U)` of (2.30) before the Leray
projection. The stable kernel `Ks(r)` is `e^{rA_s} P_s Π` and the unstable kernel `Ku(r)` is
`e^{-rA} P Π`, both from `H²` to `H³`. For `rieszDichotomy D` the projection is
`P = ∑_j P_{λ_j}`, so the second line is the sum over `j` of the printed lines for `T(U)_j`. -/
theorem fixedPoint_eq_duhamel {R : ℝ} {x : VectorH 3 3} {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u)) {τ : ℝ} (hτ : τ ≤ 0) :
    ancientLift d.η u τ - d.P (ancientLift d.η u τ) =
        ∫ r in Ioi (0 : ℝ), d.Ks r (correctionForcing D R (ancientLift d.η u) (τ - r)) ∧
      d.P (ancientLift d.η u τ) = d.Ku (-τ) (vectorLower 3 2 x) -
        ∫ s in τ..0, d.Ku (s - τ) (correctionForcing D R (ancientLift d.η u) s) := by
  have hb := ancientLift_unstablePath (d := d) x hτ
  constructor
  · rw [d.stable_ancientLift_fixedPoint hu hτ, hb, d.P_Ku, sub_self, zero_add, ancientDuhamel]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    change d.Ks r (ancientLift (2 * d.η) (cutoffPathForcing D R d.η u) (τ - r)) = _
    rw [ancientLift_cutoffPathForcing D R d.η_le u (by linarith [mem_Ioi.mp hr])]
  · rw [d.projection_ancientLift_fixedPoint hu hτ, hb, d.P_Ku, backwardDuhamel]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    change d.Ku (s - τ) (ancientLift (2 * d.η) (cutoffPathForcing D R d.η u) s) = _
    rw [ancientLift_cutoffPathForcing D R d.η_le u hs.2]

/-- **"`div U_cor = 0`"**: the fixed point of any datum is divergence free at every `τ ≤ 0`, for
every dichotomy `d` and every forcing path `g`. The free path `Ku(-τ) x` and both kernels of the
dichotomy take values in the divergence-free fields, because the Leray projection is in the
kernels. -/
theorem leraySobolev_ancientLift_of_datum {g : Iic (0 : ℝ) →ᵇ VectorH 3 2} {x : VectorH 3 3}
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = unstablePath d x + d.green g) {τ : ℝ}
    (hτ : τ ≤ 0) : leraySobolev 3 3 (ancientLift d.η u τ) = ancientLift d.η u τ :=
  d.leraySobolev_ancientLift_fixedPoint hu hτ (by
    rw [ancientLift_unstablePath (d := d) x hτ]
    exact d.leraySobolev_Ku _ _)

/-- **A fixed point of any datum in forward mild form**, for every dichotomy `d` and every
forcing path `g`: a path `u = b_x + G g` solves, for `σ ≤ τ ≤ 0`,

`U(τ) = S(τ - σ) U(σ) + ∫_σ^τ S(τ - r) Π g(r) dr`

with the linearized evolution `S = e^{tL_Ũ}` on `H³` and its gain from `H²`. The evolution
continues the free path of the datum: `S(t) Ku(-s) x = Ku(-(s + t)) x`. So the fixed points of
all unstable modes and of every localization (`Exact.Leray.FixedPointAllModes`) solve the forward
equation that starts at any time `σ ≤ 0`. -/
theorem forwardMild_of_datum {g : Iic (0 : ℝ) →ᵇ VectorH 3 2} {x : VectorH 3 3}
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hu : u = unstablePath d x + d.green g) {σ τ : ℝ}
    (hστ : σ ≤ τ) (hτ : τ ≤ 0) :
    ancientLift d.η u τ =
      profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
          (D.profileCoefficientBounds 3) (τ - σ).toNNReal (ancientLift d.η u σ) +
        ∫ r in σ..τ, profileGain 2 D.transportCoefficients D.stretchingCoefficients
          (D.profileCoefficientBounds 2) (τ - r)
          (leraySobolev 3 2 (ancientLift (2 * d.η) g r)) :=
  d.forwardMild_of_fixedPoint hu (h := fun t ↦ d.Ku (-t) (vectorLower 3 2 x))
    (fun _ ht ↦ ancientLift_unstablePath (d := d) x ht)
    (fun t s ↦ (d.semigroup_Ku t (-s) _).trans
      (congrArg (fun r ↦ d.Ku r (vectorLower 3 2 x)) (by ring))) hστ hτ

/-- **"Each fixed point solves (2.27)"** (p. 19), in mild form, for every dichotomy `d`, every
datum `x` and the cutoff of PDEAtlas: a fixed point `U = T(U)` satisfies, for `σ ≤ τ ≤ 0`,

`U(τ) = e^{(τ-σ)L_Ũ} U(σ) + ∫_σ^τ e^{(τ-r)L_Ũ} Π (F + L_far U - (U·∇)U)(r) dr`,

the Duhamel form of `∂_τ U = L_Ũ U + L_far U + F + N(U, U)` started at any time `σ`. For
`rieszDichotomy D` these are the fixed points of all unstable modes. This is also the first
step of the bootstrap of p. 20 ("on each positive-time interval"). -/
theorem forwardMild_correctionForcing {R : ℝ} {x : VectorH 3 3} {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u)) {σ τ : ℝ}
    (hστ : σ ≤ τ) (hτ : τ ≤ 0) :
    ancientLift d.η u τ =
      profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
          (D.profileCoefficientBounds 3) (τ - σ).toNNReal (ancientLift d.η u σ) +
        ∫ r in σ..τ, profileGain 2 D.transportCoefficients D.stretchingCoefficients
          (D.profileCoefficientBounds 2) (τ - r)
          (leraySobolev 3 2 (correctionForcing D R (ancientLift d.η u) r)) := by
  refine (forwardMild_of_datum hu hστ hτ).trans
    (congrArg₂ (· + ·) rfl (intervalIntegral.integral_congr fun r hr ↦ ?_))
  rw [uIcc_of_le hστ] at hr
  exact congrArg (fun z ↦ profileGain 2 D.transportCoefficients D.stretchingCoefficients
    (D.profileCoefficientBounds 2) (τ - r) (leraySobolev 3 2 z))
    (ancientLift_cutoffPathForcing D R d.η_le u (hr.2.trans hτ))

/-- **(2.27) in mild form with the free evolution**, for every dichotomy `d`, every datum `x`
and the cutoff of PDEAtlas: for `σ ≤ τ ≤ 0`,

`U(τ) = e^{(τ-σ)L₀} U(σ) + ∫_σ^τ Π e^{(τ-r)L₀} (F + L_far U - (U·∇)U - B U)(r) dr`,

with `B U = Ũ·∇U + U·∇Ũ`, the transport of the linearization at the profile. Parabolic
smoothing applies to this form (PDEAtlas's `forwardMild_memSobolev_succ`). -/
theorem forwardFreeMild_correctionForcing {R : ℝ} {x : VectorH 3 3} {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u)) {σ τ : ℝ}
    (hστ : σ ≤ τ) (hτ : τ ≤ 0) :
    ancientLift d.η u τ =
      vectorSelfsimilarHeat 3 3 (τ - σ).toNNReal (ancientLift d.η u σ) +
        ∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 2 (τ - r)
          (correctionForcing D R (ancientLift d.η u) r -
            (D.profileCoefficientBounds 2).transport (ancientLift d.η u r)) :=
  eq_freeMild_of_profileMild (D.profileCoefficientBounds 2) (D.profileCoefficientBounds 3) hστ
    (ancientLift d.η u).continuous.continuousOn
    (continuous_correctionForcing D R (ancientLift d.η u).continuous).continuousOn
    fun _ ht ↦ forwardMild_correctionForcing hu ht.1 (ht.2.trans hτ)

/-- The fixed point of any datum is a forward mild solution of order three of the localized
problem with the cutoff of PDEAtlas, in the form of the bootstrap (`IsForwardLift`). -/
theorem isForwardLift_of_datum {R : ℝ} {x : VectorH 3 3} {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u))
    (hm : (3 : ℝ) < 2 * (2 : ℕ)) : IsForwardLift D R 2 hm (ancientLift d.η u) := by
  refine ⟨(ancientLift d.η u).continuous.continuousOn, fun σ τ hστ hτ ↦ ?_⟩
  refine (forwardFreeMild_correctionForcing hu hστ hτ).trans
    (congrArg₂ (· + ·) rfl (intervalIntegral.integral_congr fun r _ ↦ ?_))
  exact congrArg _ (correctionForcing_sub_transport D R hm _ r)

/-- **"The smoothing estimates and (2.30) bootstrap the correction to all spatial Sobolev orders
on each positive-time interval"** (p. 20), for every dichotomy `d`, every datum `x` and the
cutoff of PDEAtlas. For every `k` the fixed point `U` is the lowering of a continuous path `W`
in vector `Hᵏ⁺³` on `τ ≤ 0` that solves the forward mild equation there: `U(τ) ∈ Hᵏ⁺³` for
every `τ ≤ 0`, continuously in `τ`. For `rieszDichotomy D` these are the fixed points of all
unstable modes. The similarity times `τ ≤ 0` are the physical times `0 < t ≤ 1`. -/
theorem exists_sobolev_lift_of_datum {R : ℝ} {x : VectorH 3 3}
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u)) (k : ℕ) :
    ∃ (W : ℝ → VectorH 3 (k + 2 + 1)) (hk : (3 : ℝ) < 2 * (k + 2 : ℕ)),
      IsForwardLift D R (k + 2) hk W ∧
      ∀ τ ≤ 0, vectorLowerOrderCLM (three_le_succ_of_three_lt_two_mul hk) (W τ) =
        ancientLift d.η u τ :=
  (isForwardLift_of_datum hu (by norm_num)).exists_lift k

/- The case of the cutoff of PDEAtlas: the fixed points of
`existsUnique_fixedPoint_of_datum` with the same value at `τ = 0` have the same datum. -/
example {R : ℝ} {x x' : VectorH 3 3} (hx : d.P x = x) (hx' : d.P x' = x')
    {u u' : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (cutoffPathForcing D R d.η u))
    (hu' : u' = unstablePath d x' + d.green (cutoffPathForcing D R d.η u'))
    (h : u ⟨0, self_mem_Iic⟩ = u' ⟨0, self_mem_Iic⟩) : x = x' :=
  datum_injective hx hx' hu hu' h

end NavierStokes.Nonuniqueness.Exact
