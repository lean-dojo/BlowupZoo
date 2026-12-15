/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.OriginJets
public import PDE.Analysis.ODE.Flow.Horizons
import PDE.Hyperbolic.Transport.Lagrangian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The angular momentum carried by the particles near the wall

## Motivation

The system near the wall is written for `θ = (r u^θ)²`, but a solution of the Euler equations
in the cylinder needs the swirl `u^θ` itself, as a `C¹` function. How is the swirl recovered
from `θ`? (step 1 of the Euler outline, the local theory near the wall, used for the lift to
the cylinder in step 6; question `bb-euler`)

## The idea

The unknown `θ = (r u^θ)²` of the physical system near the wall determines the swirl `u^θ` only
up to a sign, and `√θ` need not be smooth where `θ` vanishes. Chen and Hou, Part I, Theorem 5,
use data with `θ₀ = a₀²` for a smooth angular momentum `a₀ = r u^θ₀`; the angular momentum is
then transported by the flow, `a_t + u · ∇a = 0`, and `θ = a²` at all times.

This file carries `a` as its own field. For a solution of the physical system with a particle
field `v` (`IsWallParticleField`), `carriedSwirl v T a₀` is `a₀` at the label of the particle,
for the flow of `v` extended to negative times by `v 0`. It is jointly `C¹` on `ℝ² × [0, T)`,
has `C¹` slices, starts at `a₀` and solves `a_t + v · ∇a = 0` at every point and every time of
the life span, with a two-sided time derivative at `t = 0`.

`θ = a²` on the closed upper half-plane: the temperature solves `θ_t + v · ∇θ = 0` on the open
upper half-plane, by the temperature equation inside the disk of radius `1/4`, where `v` is the
velocity, and because `θ` vanishes near every other point of the open half-plane, since the
supports stay in a disk of radius `< 1/16` on compact time intervals. By continuity of the
derivative the equation extends to the closed half-plane, so `θ` is constant along the
trajectories of `v`, which stay in the closed half-plane since `v` is tangent to the wall, and
`θ(x, t) = θ₀(Y) = a₀(Y)² = a(x, t)²` at the label `Y` of the particle at `x`.

## Main results

* `carriedSwirl`: the carried angular momentum `r u^θ` (definition, a **construction** along
  the flow of the particle field).
* `exists_carriedSwirl`: swirl recovery. For **all** solutions of the physical system near the
  wall with a particle field and slices in the class, and all `C¹` data `a₀` with `θ₀ = a₀²` on
  the closed upper half-plane, there is an angular momentum that starts at `a₀`, satisfies
  `θ = a²` there at every time, is jointly `C¹` with `C¹` slices, and is transported by the
  particle field.
* `carriedSwirl_zero`, `contDiffOn_carriedSwirl`, `contDiff_carriedSwirl`,
  `hasDerivAt_carriedSwirl`, `temperature_eq_carriedSwirl_sq`: the five properties, one by one;
  `carriedSwirl_eq` computes the field with any horizon of the life span (**all** particle fields
  and `C¹` data).
* `fderiv_temperature_apply_eq_zero`: `θ_t + v · ∇θ = 0` on the closed upper half-plane at positive
  times, written with the joint derivative of `θ` (**all** solutions with slices in the class and a
  particle field).
* `IsWallParticleField.isC1FieldOn`: the particle field is a `C¹` field on every compact interval of
  the life span (**all** particle fields).

## Relations

The particle field `IsWallParticleField` and the classes `IsWallSolutionOn`, `HasWallSlicesOn`
are defined in `Interfaces/WellPosedness.lean`. The flow of a Lipschitz field, its invariance of
the half-plane for tangent fields and the regularity of a function carried by the flow are
theorems of the library.

`Blowup/LiftSolution.lean` uses `exists_carriedSwirl` for the swirl of the lifted solution of
the cylinder; the data are those of `wallPhysicalSwirl` (`Existence.lean`).

## What stays open

The square root `a₀` of the data is a hypothesis of these theorems: the admissible data of
Theorem 5 need none, and the data of the blowup theorem come with one
(`exists_smooth_admissibleData`). No smoothness of `a` beyond `C¹` is proved.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Theorem 5 and (6.6).
-/

@[expose] public noncomputable section

open Set Filter Function
open scoped Topology NNReal ENNReal

/-! ### The carried angular momentum -/

namespace Euler.BoundaryBlowup

open Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis.ODE
open Boussinesq.HalfPlane (lifeSpan)

set_option linter.missingDocs true

variable {P : VorticityStreamFields} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2} {a₀ : ℝ^2 → ℝ}

/-- Nonnegative times below a time of the life span are in the life span. -/
private theorem mem_lifeSpan_of_le {b r : ℝ} (hb : b ∈ lifeSpan T) (hr0 : 0 ≤ r) (hrb : r ≤ b) :
    r ∈ lifeSpan T :=
  ⟨hr0, (ENNReal.ofReal_le_ofReal hrb).trans_lt hb.2⟩

/-- **The particle field is a `C¹` field** on every compact interval `[0, b]` of the life span. -/
theorem IsWallParticleField.isC1FieldOn (hv : IsWallParticleField P v T) {b : ℝ}
    (hb : b ∈ lifeSpan T) : ∃ K, IsC1FieldOn v (fun r x ↦ fderiv ℝ (v r) x) 0 b K := by
  obtain ⟨K, hK⟩ := hv.lipschitz b hb
  have hs := PDE.Analysis.isSmoothFamilyOn_succ_iff.mp
    (show PDE.Analysis.IsSmoothFamilyOn (1 + 1) v (Icc 0 b) from hv.smooth b hb)
  exact ⟨K,
    { continuousOn := hK.continuousOn
      continuousOn_deriv := hs.2.2.continuousOn
      hasFDerivAt := fun t ht x ↦ ((hs.1 t ht) x).hasFDerivAt
      norm_le := fun t ht x ↦ norm_fderiv_le_of_lipschitz ℝ (hK.lipschitzWith t ht) }⟩

/-- The particle field extended to negative times is a `C¹` field on `[-1, b]`. -/
private theorem IsWallParticleField.isC1FieldOn_comp_max (hv : IsWallParticleField P v T)
    {b : ℝ} (hb : b ∈ lifeSpan T) :
    ∃ K, IsC1FieldOn (fun r ↦ v (max r 0)) (fun r x ↦ fderiv ℝ (v (max r 0)) x) (-1) b K := by
  obtain ⟨K, hK⟩ := hv.isC1FieldOn hb
  exact ⟨K, hK.comp_max hb.1 (-1)⟩

open Classical in
/-- **The angular momentum `a = r u^θ` carried by the particle field** `v` on the life span
`[0, T)`, from the initial value `a₀`: at the time `t`, the value of `a₀` at the label of the
particle at `x`, for the flow of `v` extended to negative times by `v 0` on an interval of times
`[-1, b]` with `t < b` in the life span. When no time of the life span exceeds `t` it is `a₀`. -/
def carriedSwirl (v : ℝ → ℝ^2 → ℝ^2) (T : ℝ≥0∞) (a₀ : ℝ^2 → ℝ) (x : ℝ^2) (t : ℝ) : ℝ :=
  if h : ∃ b ∈ lifeSpan T, t < b then
    a₀ (flowOn (fun r ↦ v (max r 0)) (-1) h.choose 0 t x)
  else a₀ x

/-- The carried angular momentum is computed with any horizon `b > t` of the life span. -/
theorem carriedSwirl_eq (hv : IsWallParticleField P v T) {b : ℝ} (hb : b ∈ lifeSpan T) {t : ℝ}
    (ht : t ∈ Ioo (-1) b) (x : ℝ^2) :
    carriedSwirl v T a₀ x t = a₀ (flowOn (fun r ↦ v (max r 0)) (-1) b 0 t x) := by
  have hex : ∃ b ∈ lifeSpan T, t < b := ⟨b, hb, ht.2⟩
  rw [carriedSwirl, dite_eq_left hex]
  obtain ⟨hb', htb'⟩ := hex.choose_spec
  obtain ⟨K, hK⟩ := hv.lipschitz b hb
  obtain ⟨K', hK'⟩ := hv.lipschitz _ hb'
  have hw := hK.comp_max hb.1 (-1)
  have hw' := hK'.comp_max hb'.1 (-1)
  have h0 : (0 : ℝ) ∈ Icc (-1) (min b hex.choose) := ⟨by norm_num, le_min hb.1 hb'.1⟩
  have htm : t ∈ Icc (-1) (min b hex.choose) := ⟨ht.1.le, le_min ht.2.le htb'.le⟩
  rw [← hw'.flowOn_eq_of_le (min_le_right _ _) h0 htm x,
    hw.flowOn_eq_of_le (min_le_left _ _) h0 htm x]

/-- **The initial value** of the carried angular momentum is `a₀`. -/
theorem carriedSwirl_zero (hv : IsWallParticleField P v T) (hT : 0 < T) (x : ℝ^2) :
    carriedSwirl v T a₀ x 0 = a₀ x := by
  have h0 : (0 : ℝ) ∈ lifeSpan T := ⟨le_rfl, by simpa using hT⟩
  obtain ⟨b, hb, hb0⟩ := exists_gt_mem_lifeSpan h0
  obtain ⟨K, hK⟩ := hv.lipschitz b hb
  rw [carriedSwirl_eq hv hb ⟨by norm_num, hb0⟩,
    (hK.comp_max hb.1 (-1)).flowOn_self (t := 0) ⟨by norm_num, hb.1⟩ x]

/-- **The carried angular momentum is jointly `C¹`** on `ℝ² × [0, T)` for `C¹` data. -/
theorem contDiffOn_carriedSwirl (hv : IsWallParticleField P v T) (ha₀ : ContDiff ℝ 1 a₀) :
    ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ carriedSwirl v T a₀ p.1 p.2) (univ ×ˢ lifeSpan T) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_
  obtain ⟨b, hb, hpb⟩ := exists_gt_mem_lifeSpan hp.2
  obtain ⟨K, hw⟩ := hv.isC1FieldOn_comp_max hb
  refine ⟨univ ×ˢ Ioo (-1) b, isOpen_univ.prod isOpen_Ioo,
    ⟨mem_univ _, by linarith [hp.2.1], hpb⟩, ?_⟩
  have h := (PDE.Hyperbolic.Transport.contDiffOn_comp_flowOn hw ⟨by norm_num, hb.1⟩ ha₀).mono
    (inter_subset_right (s := univ ×ˢ lifeSpan T))
  exact h.congr fun q hq ↦ carriedSwirl_eq hv hb hq.2.2 q.1

/-- **The slices of the carried angular momentum are `C¹`** for `C¹` data. -/
theorem contDiff_carriedSwirl (hv : IsWallParticleField P v T) (ha₀ : ContDiff ℝ 1 a₀)
    {t : ℝ} (ht : t ∈ lifeSpan T) : ContDiff ℝ 1 (fun x ↦ carriedSwirl v T a₀ x t) := by
  obtain ⟨b, hb, htb⟩ := exists_gt_mem_lifeSpan ht
  obtain ⟨K, hw⟩ := hv.isC1FieldOn_comp_max hb
  have htI : t ∈ Ioo (-1) b := ⟨by linarith [ht.1], htb⟩
  have h := (PDE.Hyperbolic.Transport.contDiffOn_comp_flowOn hw ⟨by norm_num, hb.1⟩
    ha₀).comp_contDiff (contDiff_prodMk_left t) fun x ↦ ⟨mem_univ _, htI⟩
  convert h using 1
  funext x
  exact carriedSwirl_eq hv hb htI x

/-- **The transport equation** `a_t + v · ∇a = 0` of the carried angular momentum, at every point
and every time of the life span, with a two-sided time derivative also at `t = 0`. -/
theorem hasDerivAt_carriedSwirl (hv : IsWallParticleField P v T) (ha₀ : ContDiff ℝ 1 a₀)
    {t : ℝ} (ht : t ∈ lifeSpan T) (x : ℝ^2) :
    HasDerivAt (fun s ↦ carriedSwirl v T a₀ x s)
      (-(fderiv ℝ (fun y ↦ carriedSwirl v T a₀ y t) x) (v t x)) t := by
  obtain ⟨b, hb, htb⟩ := exists_gt_mem_lifeSpan ht
  obtain ⟨K, hw⟩ := hv.isC1FieldOn_comp_max hb
  have htI : t ∈ Ioo (-1) b := ⟨by linarith [ht.1], htb⟩
  have hd := PDE.Hyperbolic.Transport.hasDerivAt_comp_flowOn_time hw ⟨by norm_num, hb.1⟩
    (ha₀.differentiable one_ne_zero) htI x
  simp only [max_eq_left ht.1] at hd
  have hslice : (fun y ↦ carriedSwirl v T a₀ y t) =
      fun y ↦ a₀ (flowOn (fun r ↦ v (max r 0)) (-1) b 0 t y) :=
    funext fun y ↦ carriedSwirl_eq hv hb htI y
  rw [hslice]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs using carriedSwirl_eq hv hb hs x

/-! ### The temperature is the square of the carried angular momentum -/

/-- **The temperature is transported by the particle field** on the closed upper half-plane: at
the positive times `r < b` of the life span, `θ_t + v · ∇θ = 0`, written with the joint
derivative of `θ`. -/
theorem fderiv_temperature_apply_eq_zero {k : ℕ} {α : ℝ≥0}
    (hsol : IsWallSolutionOn P (lifeSpan T)) (hslices : HasWallSlicesOn k α P T)
    (hv : IsWallParticleField P v T) {b : ℝ} (hb : b ∈ lifeSpan T) {r : ℝ} (hr : r ∈ Ioo 0 b)
    {y : ℝ^2} (hy : 0 ≤ y 1) :
    fderiv ℝ (uncurry P.temperature) (y, r) (v r y, 1) = 0 := by
  have hopen : IsOpen (univ ×ˢ Ioo (0 : ℝ) b : Set (ℝ^2 × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hθ : ContDiffOn ℝ 1 (uncurry P.temperature) (univ ×ˢ Ioo (0 : ℝ) b) :=
    hsol.regularity.temperature_contDiffOn.mono
      (prod_mono subset_rfl fun s hs ↦ mem_lifeSpan_of_le hb hs.1.le hs.2.le)
  have hrT : r ∈ lifeSpan T := mem_lifeSpan_of_le hb hr.1.le hr.2.le
  have hdiff (z : ℝ^2) : DifferentiableAt ℝ (uncurry P.temperature) (z, r) :=
    (hθ.contDiffAt (hopen.mem_nhds ⟨mem_univ z, hr⟩)).differentiableAt (by norm_num)
  obtain ⟨K, hK⟩ := hv.lipschitz b hb
  have hvr : Continuous (v r) := (hK.lipschitzWith r ⟨hr.1.le, hr.2.le⟩).continuous
  -- The set of points where the transport equation holds at the time `r` is closed.
  set S : Set (ℝ^2) := {z | fderiv ℝ (uncurry P.temperature) (z, r) (v r z, 1) = 0} with hS
  have hclosed : IsClosed S := by
    have hD : Continuous fun z : ℝ^2 ↦ fderiv ℝ (uncurry P.temperature) (z, r) :=
      (hθ.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous
        (continuous_id.prodMk continuous_const) fun z ↦ ⟨mem_univ z, hr⟩
    exact isClosed_eq (hD.clm_apply (hvr.prodMk continuous_const)) continuous_const
  obtain ⟨ρ, hρ, hsupp⟩ := hslices b hb
  -- It contains the open upper half-plane: inside the disk of radius `1/4` by the temperature
  -- equation, where `v` is the velocity; elsewhere the temperature vanishes near the point.
  have hH : upperHalfPlane ⊆ S := by
    intro z hz
    have hz1 : 0 < z 1 := hz
    change fderiv ℝ (uncurry P.temperature) (z, r) (v r z, 1) = 0
    by_cases hz4 : ‖z‖ < 1 / 4
    · rw [PDE.Representations.Similarity.fderiv_uncurry_apply_prod _ _ _ _ _ (hdiff z), one_smul]
      have h0 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le (p := 2) z 0
      have h1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le (p := 2) z 1
      have hdom : z ∈ rescaledDomain 1 := by
        refine ⟨?_, hz1, ?_⟩
        · rw [div_one]; linarith
        · rw [div_one]; linarith [le_abs_self (z 1)]
      have heq := hsol.temperature_equation r hrT z hdom
      rw [PDE.advectiveDerivative, ← hv.eq_velocity r hrT z hz1.le hz4] at heq
      linarith
    · rw [not_lt] at hz4
      have hU : IsOpen ({w : ℝ^2 | 0 < w 1} ∩ {w : ℝ^2 | ρ < ‖w‖}) :=
        (isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt continuous_const continuous_norm)
      have hzero : uncurry P.temperature =ᶠ[𝓝 (z, r)] fun _ ↦ 0 := by
        filter_upwards [(hU.prod isOpen_Ioo).mem_nhds
          (show (z, r) ∈ ({w : ℝ^2 | 0 < w 1} ∩ {w : ℝ^2 | ρ < ‖w‖}) ×ˢ Ioo 0 b from
            ⟨⟨hz1, (by linarith : ρ < ‖z‖)⟩, hr⟩)] with q hq
        exact ((hsupp q.2 ⟨hq.2.1.le, hq.2.2.le⟩).support q.1 hq.1.1.le hq.1.2.le).2
      rw [hzero.fderiv_eq]
      simp
  -- Hence it contains the closed upper half-plane.
  have hcl := closure_minimal hH hclosed
  rw [closure_upperHalfPlane] at hcl
  exact hcl hy

/-- **The temperature is the square of the carried angular momentum** on the closed upper
half-plane, at every time of the life span, for data `θ₀ = a₀²`. -/
theorem temperature_eq_carriedSwirl_sq {k : ℕ} {α : ℝ≥0}
    (hsol : IsWallSolutionOn P (lifeSpan T)) (hslices : HasWallSlicesOn k α P T)
    (hv : IsWallParticleField P v T)
    (hdata : ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x 0 = a₀ x ^ 2) {t : ℝ} (ht : t ∈ lifeSpan T)
    {x : ℝ^2} (hx : 0 ≤ x 1) : P.temperature x t = carriedSwirl v T a₀ x t ^ 2 := by
  have hT : 0 < T := zero_le.trans_lt ht.2
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · rw [← h0, carriedSwirl_zero hv hT, hdata x hx]
  obtain ⟨b, hb, htb⟩ := exists_gt_mem_lifeSpan ht
  obtain ⟨K, hK⟩ := hv.lipschitz b hb
  set w : ℝ → ℝ^2 → ℝ^2 := fun r ↦ v (max r 0) with hwdef
  have hw : IsLipschitzFieldOn w (-1) b K := hK.comp_max hb.1 (-1)
  have htan : ∀ r ∈ Icc (-1) b, ∀ y : ℝ^2, y 1 = 0 → w r y 1 = 0 := fun r hr y hy ↦
    hv.tangent _ (mem_lifeSpan_of_le hb (le_max_right _ _) (max_le hr.2 hb.1)) y hy
  have htI : t ∈ Icc (-1) b := ⟨by linarith, htb.le⟩
  -- The trajectory of the particle that is at `x` at the time `t`. It stays in the closed upper
  -- half-plane, because the field is tangent to the wall.
  set γ : ℝ → ℝ^2 := fun r ↦ flowOn w (-1) b r t x with hγdef
  have hγmem : ∀ r ∈ Icc (-1) b, 0 ≤ γ r 1 := fun r hr ↦
    hw.mapsTo_flowOn_nonneg htan hr htI hx
  have hγd : ∀ r ∈ Icc (-1) b, HasDerivAt γ (w r (γ r)) r := fun r hr ↦
    hw.hasDerivAt_flowOn hr htI x
  have hsub : Icc 0 t ⊆ Icc (-1) b := Icc_subset_Icc (by norm_num) htb.le
  -- The temperature along the trajectory is continuous on `[0, t]` with derivative zero inside.
  set g : ℝ → ℝ := fun r ↦ P.temperature (γ r) r with hgdef
  have hgc : ContinuousOn g (Icc 0 t) := by
    have hθc : ContinuousOn (uncurry P.temperature) (univ ×ˢ lifeSpan T) :=
      hsol.regularity.temperature_contDiffOn.continuousOn
    have hγc : ContinuousOn γ (Icc 0 t) := fun r hr ↦
      (hγd r (hsub hr)).continuousAt.continuousWithinAt
    exact hθc.comp (hγc.prodMk continuousOn_id) fun r hr ↦
      ⟨mem_univ _, mem_lifeSpan_of_le hb hr.1 (hr.2.trans htb.le)⟩
  have hgd : ∀ r ∈ Ioo 0 t, HasDerivAt g 0 r := by
    intro r hr
    have hrb : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans htb⟩
    have hopen : IsOpen (univ ×ˢ Ioo (0 : ℝ) b : Set (ℝ^2 × ℝ)) := isOpen_univ.prod isOpen_Ioo
    have hθ : ContDiffOn ℝ 1 (uncurry P.temperature) (univ ×ˢ Ioo (0 : ℝ) b) :=
      hsol.regularity.temperature_contDiffOn.mono
        (prod_mono subset_rfl fun s hs ↦ mem_lifeSpan_of_le hb hs.1.le hs.2.le)
    have hdiff : DifferentiableAt ℝ (uncurry P.temperature) (γ r, r) :=
      (hθ.contDiffAt (hopen.mem_nhds ⟨mem_univ _, hrb⟩)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun s ↦ (γ s, s)) (w r (γ r), (1 : ℝ)) r :=
      (hγd r ⟨by linarith [hr.1], hrb.2.le⟩).prodMk (hasDerivAt_id r)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (γ s, s)) r hdiff.hasFDerivAt hpath
    have hwr : w r (γ r) = v r (γ r) := by simp only [hwdef, max_eq_left hr.1.le]
    rw [hwr, fderiv_temperature_apply_eq_zero hsol hslices hv hb hrb
      (hγmem r ⟨by linarith [hr.1], hrb.2.le⟩)] at h
    exact h
  -- So it is constant: `θ(x, t) = θ₀(γ(0)) = a₀(γ(0))²`, the square of the carried value.
  obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) htpos hgc hgd
  have hgt : g t = g 0 := by
    have h := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
    linarith
  have hγt : γ t = x := hw.flowOn_self htI x
  have hγ0 := hγmem 0 ⟨by norm_num, hb.1⟩
  have hg0 : g 0 = a₀ (γ 0) ^ 2 := hdata _ hγ0
  have hgt' : g t = P.temperature x t := by simp only [hgdef, hγt]
  rw [← hgt', hgt, hg0, carriedSwirl_eq hv hb ⟨by linarith, htb⟩ x]

/-- **Swirl recovery** (Chen and Hou, Part I, Theorem 5 with data `θ₀ = a₀²`). For a solution of
the physical system near the wall with a particle field and `C¹` data `a₀` with `θ₀ = a₀²` on the
closed upper half-plane, there is an angular momentum `a = r u^θ` that starts at `a₀`, satisfies
`θ = a²` on the closed upper half-plane at every time of the life span, is jointly `C¹` with `C¹`
slices, and is transported by the particle field. It matters because the solution of the
cylinder needs the swirl, which `θ` gives only up to a sign. Proof: `a` is `a₀` at the label
of the particle along the flow of the particle field; the temperature is constant along the
same trajectories, so it stays the square of `a`. -/
theorem exists_carriedSwirl {k : ℕ} {α : ℝ≥0} (hsol : IsWallSolutionOn P (lifeSpan T))
    (hslices : HasWallSlicesOn k α P T) (hv : IsWallParticleField P v T) (hT : 0 < T)
    (ha₀ : ContDiff ℝ 1 a₀) (hdata : ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x 0 = a₀ x ^ 2) :
    ∃ a : ℝ^2 → ℝ → ℝ, (∀ x, a x 0 = a₀ x) ∧
      (∀ t ∈ lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 → P.temperature x t = a x t ^ 2) ∧
      ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ a p.1 p.2) (univ ×ˢ lifeSpan T) ∧
      (∀ t ∈ lifeSpan T, ContDiff ℝ 1 (fun x ↦ a x t)) ∧
      ∀ t ∈ lifeSpan T, ∀ x, HasDerivAt (fun s ↦ a x s) (-(fderiv ℝ (fun y ↦ a y t) x) (v t x)) t :=
  ⟨carriedSwirl v T a₀, carriedSwirl_zero hv hT,
    fun _ ht _ hx ↦ temperature_eq_carriedSwirl_sq hsol hslices hv hdata ht hx,
    contDiffOn_carriedSwirl hv ha₀, fun _ ht ↦ contDiff_carriedSwirl hv ha₀ ht,
    fun _ ht x ↦ hasDerivAt_carriedSwirl hv ha₀ ht x⟩

end Euler.BoundaryBlowup
