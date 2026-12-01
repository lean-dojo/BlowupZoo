/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Energy.ViscousBalance
import NavierStokes.R3.H3.Approximation.CompactHelpers
import PDE.Analysis.Integration.InnerProductByParts
import PDE.FDeriv.Laplacian.Commutation
import PDE.FDeriv.SpaceTime
import Questions.NavierStokes

/-!
# Derivative energies of smooth compactly supported fields on a slab

## Motivation

How do the Dirichlet energy `∑ᵢ ∫ ‖∂ᵢu‖²` (`dissipation u`) and the squared `L²` norm `∫ ‖Δu‖²` of
the Laplacian (`palinstrophy u`) of a smooth field change in time? The module answers this for
every field `u` that is smooth on a slab `[a, b] × ℝ³` with slices supported in a fixed compact
set. The statements use no equation. This is the calculus behind the regularity estimates of
`NavierStokes.Regularity`. The results that use it answer question `force` (Hou's second
question; thought experiment `force-size`): the balances and inequalities of
`NavierStokes.Regularity.Enstrophy` and the necessary bounds for the force of every flow of
Theorem 1.1 in `NavierStokes.Regularity.ForceBound`.

## The idea

The time derivative is taken under the integral: the field is smooth and its slices vanish
outside one compact set. Time and space derivatives commute at interior times. One integration
by parts in each coordinate moves a space derivative from `∂ₜu` to `u`, and the sum over the
coordinates is the Laplacian. This gives `d/dt ∑ᵢ ∫ ‖∂ᵢu‖² = -2 ∫ ⟪Δu, ∂ₜu⟫`. The same
computation for `Δu` in place of `u` gives the derivative of `∫ ‖Δu‖²`.

Two more facts are needed when an equation is inserted for `∂ₜu`. First, second derivatives are
controlled by the Laplacian: two integrations by parts give `∑ᵢⱼ ∫ ‖∂ⱼ∂ᵢv‖² = ∫ ‖Δv‖²` (the
Hessian identity). Second, a pressure gradient does not contribute: for a divergence-free
compactly supported velocity, `Δu` and its derivatives are divergence free, so their pairings
with `∇p` and with its derivatives vanish after an integration by parts.

## Main results

* **definition** `NavierStokesR3.Regularity.dirichlet`: the Dirichlet energy `∑ᵢ ∫ ‖∂ᵢv‖²` of a
  map on `ℝ³`. For a velocity field `u`, `NavierStokesR3.CompactEnergy.dissipation u t` is by
  definition `dirichlet (fun y ↦ u (t, y))`.
* **definition** `NavierStokesR3.Regularity.lapField`, `palinstrophy`: the Laplacian `Δu` of a
  space-time field, taken in space at each time, and the integral `∫ ‖Δu‖²` of a slice.
* **general lemma** `NavierStokesR3.Regularity.hasDerivAt_dissipation`: for every field `u` that is
  smooth on a slab `[a, b] × ℝ³` with all slices supported in one compact set, and every time
  `a < t < b`: `d/dt ∑ᵢ ∫ ‖∂ᵢu‖² = -2 ∫ ⟪Δu, ∂ₜu⟫`. No equation is assumed.
* **general lemma** `NavierStokesR3.Regularity.hasDerivAt_palinstrophy`: for the same fields and
  times, `d/dt ∫ ‖Δu‖² = -2 ∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ∂ₜu⟫`.
* **general lemma** `NavierStokesR3.Regularity.temporalDerivative_partialField`: for the same
  fields, time and space derivatives commute at interior times.
* **general lemma** `NavierStokesR3.Regularity.sum_dirichlet_partialDeriv`: the Hessian identity
  `∑ᵢⱼ ∫ ‖∂ⱼ∂ᵢv‖² = ∫ ‖Δv‖²` for every smooth compactly supported map from `ℝ³` into a real
  inner product space. `sum_dirichlet_partialDeriv_slice` and
  `sum_dirichlet_partialDeriv_partialDeriv_slice` are the forms for a slice of a field and for
  its third derivatives.
* **general lemma** `NavierStokesR3.Regularity.integral_inner_lapField_pressureGradient`,
  `sum_integral_inner_partialField_lapField_pressureGradient`: for smooth velocity and pressure
  slices with the velocity compactly supported and divergence free, `∫ ⟪Δu, ∇p⟫ = 0` and
  `∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ∇p⟫ = 0`. So the pressure terms of the two balances vanish.

## Relations

* Uses, of the older library: `NavierStokesR3.CompactEnergy.energy_hasDerivAt` (the derivative
  of `∫ ‖u‖²` under the same hypotheses), applied to the first derivatives of `u` and to `Δu`;
  `NavierStokesR3.H3Compact.partialWord_contDiffOn` and
  `NavierStokesR3.H3Compact.partialWord_support` for the smoothness and the supports of the
  derivatives; `NavierStokesR3.CompactEnergy.integral_fderiv_apply` and
  `NavierStokes.PeriodicUniqueness.inner_pressureGradient` for the pressure pairings.
* Uses, of LeanPDE: `PDE.Analysis.integral_inner_partialDeriv_eq_neg` (integration by parts),
  `PDE.hasDerivAt_partialDeriv_timeSlice_of_contDiffAt_two` (time and space derivatives
  commute; `temporalDerivative_partialField` is this statement in the notation of this project,
  time first) and `PDE.partialDeriv_laplacian`.
* `hasDerivAt_dissipation` and `hasDerivAt_palinstrophy` are the analogues, for the first
  derivatives and for the Laplacian, of `NavierStokesR3.CompactEnergy.energy_hasDerivAt`, and
  they are proved from it.
* `NavierStokes.Regularity.Enstrophy` inserts the Navier–Stokes equations:
  `hasDerivAt_dissipation_navierStokes` is a corollary of `hasDerivAt_dissipation` and
  `integral_inner_lapField_pressureGradient`, and `hasDerivAt_palinstrophy_navierStokes` is a
  corollary of `hasDerivAt_palinstrophy` and
  `sum_integral_inner_partialField_lapField_pressureGradient`.
* `NavierStokes.Regularity.Ladyzhenskaya` uses `dirichlet`. `NavierStokes.Regularity.Enstrophy`
  and `NavierStokes.Regularity.ForceBound` use the Hessian identity in the forms for slices.

## What stays open

* The statements are for fields that are smooth on a closed slab with all slices supported in
  one compact set. Fields with decay only, or of finite smoothness, are not treated.
* The derivatives are computed at interior times `a < t < b` only.
* `palinstrophy u t` is `∫ ‖Δu‖²`. For a smooth compactly supported divergence-free slice this is
  `∫ ‖∇ω‖²` with the vorticity `ω`, twice the palinstrophy in the convention with a factor one
  half. That identity is not formalized here; the name is used for every field.
* No equation is used. The balances for solutions of the Navier–Stokes equations are in
  `NavierStokes.Regularity.Enstrophy`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.Regularity

open ProblemStatement CompactEnergy H3Compact
open NavierStokes.ProblemStatement
  (temporalDerivative advection spatialDerivative spatialDivergence spatialLaplacian
    pressureGradient coordinateVector)
open NavierStokes.PeriodicUniqueness (slab)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Dirichlet energy `∑ᵢ ∫ ‖∂ᵢv‖²` of a map on `ℝ³`. For a velocity field `u` and a time `t`,
`CompactEnergy.dissipation u t` is by definition `dirichlet (fun y ↦ u (t, y))`. -/
def dirichlet (v : ℝ^3 → E) : ℝ := ∑ i : Fin 3, ∫ x, ‖∂[i] v x‖ ^ 2

/-- The Dirichlet energy is nonnegative. -/
theorem dirichlet_nonneg (v : ℝ^3 → E) : 0 ≤ dirichlet v :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The Laplacian `Δu` of a space-time field, taken in space at each time. -/
def lapField (u : VelocityField) : VelocityField := fun z ↦ spatialLaplacian u z.1 z.2

/-- The totalized integral `∫ ‖Δu‖²` of a slice. For a smooth compactly supported divergence-free
slice it is `∫ ‖∇ω‖²` with the vorticity `ω`, twice the palinstrophy in the convention with a
factor one half; that identity is not formalized here. The name is used for every field. -/
def palinstrophy (u : VelocityField) (t : ℝ) : ℝ := l2Sq (lapField u) t

/-- `∫ ‖Δu‖² ≥ 0`. -/
theorem palinstrophy_nonneg (u : VelocityField) (t : ℝ) : 0 ≤ palinstrophy u t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The Laplacian is the sum of the repeated coordinate derivatives. -/
theorem lapField_eq_sum (u : VelocityField) :
    lapField u = fun z ↦ ∑ i : Fin 3, partialWord [i, i] u z := rfl

/-- For `a < b`, the spatial Laplacian of a field smooth on `[a, b] × ℝ³` is smooth on that
slab. -/
theorem lapField_contDiffOn {a b : ℝ} (hab : a < b) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) : ContDiffOn ℝ ∞ (lapField u) (slab a b) := by
  rw [lapField_eq_sum]
  exact ContDiffOn.sum fun i _ ↦ partialWord_contDiffOn hab hu [i, i]

/-- If every velocity slice is supported in `K`, every spatial Laplacian slice is supported in
`K`. -/
theorem lapField_support {a b : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K) :
    ∀ t ∈ Icc a b, tsupport (fun x ↦ lapField u (t, x)) ⊆ K := by
  intro t ht
  have hclosed : IsClosed (⋃ i : Fin 3, tsupport (fun x ↦ partialWord [i, i] u (t, x))) :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _
  refine (closure_minimal (fun x hx ↦ ?_) hclosed).trans
    (iUnion_subset fun i ↦ partialWord_support hsupp [i, i] t ht)
  by_contra hnot
  simp only [mem_iUnion, not_exists] at hnot
  apply hx
  change ∑ i : Fin 3, partialWord [i, i] u (t, x) = 0
  exact Finset.sum_eq_zero fun i _ ↦
    image_eq_zero_of_notMem_tsupport (f := fun x ↦ partialWord [i, i] u (t, x)) (hnot i)

/-- **The Hessian identity.** For a smooth compactly supported map `v` from `ℝ³` into a real inner
product space, `∑ᵢ ∑ⱼ ∫ ‖∂ⱼ∂ᵢv‖² = ∫ ‖Δv‖²`.

Why it matters: the bounds for the advection term need the squared `L²` norms of all second
derivatives, and the viscous term controls `∫ ‖Δv‖²`; the identity says that these are the same.
Proof idea: expand `‖Δv‖²` as `∑ᵢⱼ ⟪∂ᵢ∂ᵢv, ∂ⱼ∂ⱼv⟫` and integrate by parts twice in each term. -/
theorem sum_dirichlet_partialDeriv {v : ℝ^3 → E} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) :
    ∑ i : Fin 3, dirichlet (∂[i] v) = ∫ x, ‖∑ i : Fin 3, ∂[i] (∂[i] v) x‖ ^ 2 := by
  have h1 (i : Fin 3) : ContDiff ℝ ∞ (∂[i] v) := hv.partialDeriv i
  have h2 (i j : Fin 3) : ContDiff ℝ ∞ (∂[j] (∂[i] v)) := (h1 i).partialDeriv j
  have hc1 (i : Fin 3) : HasCompactSupport (∂[i] v) := hvc.partialDeriv i
  have hc2 (i j : Fin 3) : HasCompactSupport (∂[j] (∂[i] v)) := (hc1 i).partialDeriv j
  have hcomm (i j : Fin 3) : ∂[i] (∂[j] v) = ∂[j] (∂[i] v) :=
    PDE.partialDeriv_partialDeriv_comm_of_contDiff i j (hv.of_le (by simp))
  -- each mixed pairing is the squared norm of a second derivative
  have hpair (i j : Fin 3) :
      ∫ x, ⟪∂[i] (∂[i] v) x, ∂[j] (∂[j] v) x⟫_ℝ = ∫ x, ‖∂[j] (∂[i] v) x‖ ^ 2 := by
    have hA := PDE.Analysis.integral_inner_partialDeriv_eq_neg j
      ((h2 i i).of_le (by simp)) ((h1 j).of_le (by simp)) (hc2 i i)
    have hB := PDE.Analysis.integral_inner_partialDeriv_eq_neg i
      ((h2 i j).of_le (by simp)) ((h1 j).of_le (by simp)) (hc2 i j)
    have hswap : ∂[j] (∂[i] (∂[i] v)) = ∂[i] (∂[j] (∂[i] v)) :=
      (PDE.partialDeriv_partialDeriv_comm_of_contDiff i j ((h1 i).of_le (by simp))).symm
    rw [hA, hswap, ← hB, hcomm i j]
    simp only [real_inner_self_eq_norm_sq]
  have hint (i j : Fin 3) : Integrable (fun x ↦ ⟪∂[i] (∂[i] v) x, ∂[j] (∂[j] v) x⟫_ℝ) :=
    ((h2 i i).continuous.inner (h2 j j).continuous).integrable_of_hasCompactSupport
      ((hc2 i i).mono fun x hx ↦ by
        contrapose hx
        simp only [mem_support, not_not] at hx ⊢
        rw [hx, inner_zero_left])
  have hexp (x : ℝ^3) : ‖∑ i : Fin 3, ∂[i] (∂[i] v) x‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪∂[i] (∂[i] v) x, ∂[j] (∂[j] v) x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ (hpair i j).symm

/-- The Hessian identity for a smooth compactly supported slice of a field:
`∑ᵢ dirichlet (∂ᵢu) = ∫ ‖Δu‖²`.

Why it matters: this is the form in which `NavierStokes.Regularity.Enstrophy` and
`NavierStokes.Regularity.ForceBound` use the identity.
Proof idea: `sum_dirichlet_partialDeriv` for the slice. -/
theorem sum_dirichlet_partialDeriv_slice {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x))) :
    ∑ i : Fin 3, dirichlet (∂[i] (fun y ↦ u (t, y))) = palinstrophy u t :=
  sum_dirichlet_partialDeriv hu hcu

/-- Third derivatives of a smooth compactly supported slice:
`∑ᵢ ∑ⱼ dirichlet (∂ᵢ∂ⱼu) = ∑ᵢ ∫ ‖∂ᵢΔu‖²`.

Why it matters: the bound for the derivatives of the advection term has the squared `L²` norms
of all third derivatives, and the viscous term of the balance of `∫ ‖Δu‖²` is `∑ᵢ ∫ ‖∂ᵢΔu‖²`.
Proof idea: the Hessian identity for each first derivative `∂ⱼu`; `∂ⱼ` commutes with the
Laplacian. -/
theorem sum_dirichlet_partialDeriv_partialDeriv_slice {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x))) :
    ∑ i : Fin 3, ∑ j : Fin 3, dirichlet (∂[i] (∂[j] (fun y ↦ u (t, y)))) =
      dissipation (lapField u) t := by
  have h1 (j : Fin 3) : ContDiff ℝ ∞ (∂[j] (fun y ↦ u (t, y))) := hu.partialDeriv j
  have h2 (i j : Fin 3) : ContDiff ℝ ∞ (∂[i] (∂[j] (fun y ↦ u (t, y)))) :=
    (h1 j).partialDeriv i
  -- apply the Hessian identity to each first derivative, then commute `∂ⱼ` with the Laplacian
  rw [Finset.sum_comm]
  have hstep (j : Fin 3) : ∑ i : Fin 3, dirichlet (∂[i] (∂[j] (fun y ↦ u (t, y)))) =
      ∫ x, ‖∂[j] (fun y ↦ lapField u (t, y)) x‖ ^ 2 := by
    rw [sum_dirichlet_partialDeriv (h1 j) (hcu.partialDeriv j)]
    congr 1
    funext x
    congr 2
    exact (congrFun (PDE.partialDeriv_laplacian j (hu.of_le (by simp))) x).symm
  simp_rw [hstep]
  rfl

/-- At interior times the time derivative of a field smooth on a slab is the joint derivative
in the time direction. -/
private theorem temporalDerivative_eq_fderiv {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) (x : ℝ^3) :
    temporalDerivative u t x = fderiv ℝ u (t, x) (1, 0) := by
  have h := (hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).hasDerivAt_prodMk_left_of_mem_nhds
    (Icc_mem_nhds ht.1 ht.2) (univ_mem : (univ : Set ℝ^3) ∈ 𝓝 x)
  change deriv (fun s ↦ u (s, x)) t = _
  exact h.deriv

/-- A field smooth on a slab is smooth at the interior points of the slab. -/
private theorem contDiffAt_interior {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) (x : ℝ^3) :
    ContDiffAt ℝ ∞ u (t, x) :=
  hu.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)

/-- The time derivative of a field smooth on a slab is smooth in space at interior times. -/
theorem temporalDerivative_contDiff {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) :
    ContDiff ℝ ∞ (fun y : ℝ^3 ↦ temporalDerivative u t y) := by
  have heq : (fun y : ℝ^3 ↦ temporalDerivative u t y) = fun y ↦ fderiv ℝ u (t, y) (1, 0) :=
    funext fun y ↦ temporalDerivative_eq_fderiv hu ht y
  rw [heq, contDiff_iff_contDiffAt]
  intro y
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ u) (t, y) :=
    (contDiffAt_interior hu ht y).fderiv_right (by simp)
  exact (hfd.comp y (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

/-- Time and space derivatives of a field smooth on a slab commute at interior times. This is
`PDE.hasDerivAt_partialDeriv_timeSlice_of_contDiffAt_two` in the notation of this project (time
first).

Why it matters: the derivatives of the two energies need `∂ₜ∂ᵢu = ∂ᵢ∂ₜu`.
Proof idea: the field is `C²` near an interior point of the slab, so its mixed second
derivatives agree there. -/
theorem temporalDerivative_partialField {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) (i : Fin 3) (x : ℝ^3) :
    temporalDerivative (partialField i u) t x = ∂[i] (fun y ↦ temporalDerivative u t y) x := by
  have hcda : ContDiffAt ℝ 2 (fun q : ℝ^3 × ℝ ↦ u (q.2, q.1)) (x, t) :=
    ((contDiffAt_interior hu ht x).of_le (by simp)).comp (x, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (PDE.hasDerivAt_partialDeriv_timeSlice_of_contDiffAt_two i _ x t hcda).deriv

/-- **The derivative of the Dirichlet energy.** For every field `u` that is smooth on a slab
`[a, b] × ℝ³` with slices supported in a fixed compact set, and every interior time `a < t < b`:
`d/dt ∑ᵢ ∫ ‖∂ᵢu‖² = -2 ∫ ⟪Δu, ∂ₜu⟫`. No equation is assumed.

Why it matters: inserting the Navier–Stokes equations for `∂ₜu` gives the balance of the
Dirichlet energy (`hasDerivAt_dissipation_navierStokes` of `NavierStokes.Regularity.Enstrophy`),
from which the force bounds of `NavierStokes.Regularity.ForceBound` start.
Proof idea: differentiate each `∫ ‖∂ᵢu‖²` under the integral (`CompactEnergy.energy_hasDerivAt`
for the field `∂ᵢu`), commute `∂ₜ` with `∂ᵢ`, integrate by parts in `xᵢ` and sum over `i`. -/
@[answers force : lemma]
theorem hasDerivAt_dissipation {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b) :
    HasDerivAt (dissipation u)
      (-2 * ∫ x, ⟪lapField u (t, x), temporalDerivative u t x⟫_ℝ) t := by
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hus : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)) := hu.contDiff_prodMk_right htI
  have hcu : HasCompactSupport (fun y : ℝ^3 ↦ u (t, y)) := slice_compact hK (hsupp t htI)
  have hg : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ temporalDerivative u t y) :=
    temporalDerivative_contDiff hu ht
  have h2 (i : Fin 3) : ContDiff ℝ ∞ (∂[i] (∂[i] (fun y : ℝ^3 ↦ u (t, y)))) :=
    (hus.partialDeriv i).partialDeriv i
  -- differentiate each `∫ ‖∂ᵢu‖²` under the integral
  have hsum : HasDerivAt (fun r ↦ ∑ i : Fin 3, l2Sq (partialField i u) r)
      (∑ i : Fin 3, energyRate (partialField i u) t) t :=
    HasDerivAt.fun_sum fun i _ ↦ energy_hasDerivAt hK (partialWord_contDiffOn hab hu [i])
      (partialWord_support hsupp [i]) ht
  -- commute `∂ₜ` with `∂ᵢ` and integrate by parts in `xᵢ`
  have hrate (i : Fin 3) : energyRate (partialField i u) t =
      -2 * ∫ x, ⟪∂[i] (∂[i] (fun y ↦ u (t, y))) x, temporalDerivative u t x⟫_ℝ := by
    unfold energyRate
    rw [integral_const_mul]
    have h1 : (fun x ↦ ⟪partialField i u (t, x),
        temporalDerivative (partialField i u) t x⟫_ℝ) =
        fun x ↦ ⟪∂[i] (fun y ↦ u (t, y)) x,
          ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ := by
      funext x
      rw [temporalDerivative_partialField hu ht i x]
      rfl
    rw [h1, PDE.Analysis.integral_inner_partialDeriv_eq_neg i
      ((hus.partialDeriv i).of_le (by simp)) (hg.of_le (by simp)) (hcu.partialDeriv i)]
    ring
  have hint (i : Fin 3) : Integrable
      (fun x ↦ ⟪∂[i] (∂[i] (fun y ↦ u (t, y))) x, temporalDerivative u t x⟫_ℝ) :=
    integrable_inner_left (h2 i).continuous hg.continuous
      ((hcu.partialDeriv i).partialDeriv i)
  -- the sum over `i` of the second derivatives is the Laplacian
  have hfinal : ∑ i : Fin 3, energyRate (partialField i u) t =
      -2 * ∫ x, ⟪lapField u (t, x), temporalDerivative u t x⟫_ℝ := by
    simp_rw [hrate]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint i]
    congr 2
    funext x
    rw [← sum_inner]
    rfl
  rw [← hfinal]
  exact hsum

/-- **The derivative of `∫ ‖Δu‖²`.** For a field smooth on a slab with slices supported in a
fixed compact set, `d/dt ∫ ‖Δu‖² = -2 ∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ∂ₜu⟫` at interior times. No equation is
assumed.

Why it matters: with the Navier–Stokes equations inserted it gives the second balance
(`hasDerivAt_palinstrophy_navierStokes`), which bounds `∫ ‖Δu‖²` and then the speed.
Proof idea: `CompactEnergy.energy_hasDerivAt` for the field `Δu`. The time derivative of `Δu` is
the Laplacian of `∂ₜu`, and one integration by parts in each coordinate moves a derivative from
`∂ₜu` to `Δu`. -/
theorem hasDerivAt_palinstrophy {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K) (ht : t ∈ Ioo a b) :
    HasDerivAt (palinstrophy u)
      (-2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ) t := by
  have hab : a < b := ht.1.trans ht.2
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hg : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ temporalDerivative u t y) :=
    temporalDerivative_contDiff hu ht
  have hΔ : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    (lapField_contDiffOn hab hu).contDiff_prodMk_right htI
  have hcΔ : HasCompactSupport (fun y : ℝ^3 ↦ lapField u (t, y)) :=
    slice_compact hK (lapField_support hsupp t htI)
  have hE := energy_hasDerivAt hK (lapField_contDiffOn hab hu) (lapField_support hsupp) ht
  -- the time derivative of the Laplacian is the Laplacian of the time derivative
  have htd (x : ℝ^3) : temporalDerivative (lapField u) t x =
      ∑ i : Fin 3, ∂[i] (∂[i] (fun y ↦ temporalDerivative u t y)) x := by
    have hd (i : Fin 3) : DifferentiableAt ℝ (fun s : ℝ ↦ partialWord [i, i] u (s, x)) t :=
      NavierStokes.PeriodicUniqueness.time_differentiable_at_interior
        (partialWord_contDiffOn hab hu [i, i]) ht x
    change fderiv ℝ (fun s : ℝ ↦ ∑ i : Fin 3, partialWord [i, i] u (s, x)) t 1 = _
    rw [fderiv_fun_sum fun i _ ↦ hd i, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hpw : ContDiffOn ℝ ∞ (partialField i u) (slab a b) :=
      partialWord_contDiffOn hab hu [i]
    change temporalDerivative (partialField i (partialField i u)) t x = _
    rw [temporalDerivative_partialField hpw ht i x]
    congr 1
    funext y
    exact temporalDerivative_partialField hu ht i y
  have hint (i : Fin 3) : Integrable (fun x ↦ ⟪lapField u (t, x),
      ∂[i] (∂[i] (fun y ↦ temporalDerivative u t y)) x⟫_ℝ) :=
    integrable_inner_left hΔ.continuous ((hg.partialDeriv i).partialDeriv i).continuous hcΔ
  -- one integration by parts in each coordinate
  have hrate : energyRate (lapField u) t =
      -2 * ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
        ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ := by
    unfold energyRate
    rw [integral_const_mul]
    simp_rw [htd, inner_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint i, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [PDE.Analysis.integral_inner_partialDeriv_eq_neg i (hΔ.of_le (by simp))
      ((hg.partialDeriv i).of_le (by simp)) hcΔ]
    have hrfl : (fun x ↦ ⟪∂[i] (fun y ↦ lapField u (t, y)) x,
        ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ) =
        fun x ↦ ⟪partialField i (lapField u) (t, x),
          ∂[i] (fun y ↦ temporalDerivative u t y) x⟫_ℝ := rfl
    rw [hrfl]
    ring
  rw [← hrate]
  exact hE

/-- The pointwise divergence `∑ᵢ (∂ᵢw)ᵢ` of a field on `ℝ³`. -/
private def div3 (w : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ := ∑ i : Fin 3, ∂[i] w x i

/-- The divergence commutes with a coordinate derivative of a smooth field. -/
private theorem div3_partialDeriv {w : ℝ^3 → ℝ^3} (hw : ContDiff ℝ ∞ w) (j : Fin 3)
    (x : ℝ^3) : div3 (∂[j] w) x = ∂[j] (div3 w) x := by
  have hcomp (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ ∂[i] w y i) x :=
    ((NavierStokes.PeriodicUniqueness.component_contDiff (hw.partialDeriv i) i).differentiable
      (by simp)) x
  change ∑ i : Fin 3, ∂[i] (∂[j] w) x i = ∂[j] (fun y ↦ ∑ i : Fin 3, ∂[i] w y i) x
  rw [PDE.partialDeriv_sum Finset.univ (fun i _ ↦ hcomp i) j]
  apply Finset.sum_congr rfl
  intro i _
  rw [← PDE.partialDeriv_apply j i (((hw.partialDeriv i).differentiable (by simp)) x),
    show ∂[i] (∂[j] w) = ∂[j] (∂[i] w) from
      PDE.partialDeriv_partialDeriv_comm_of_contDiff i j (hw.of_le (by simp))]

/-- A coordinate derivative of a smooth divergence-free field is divergence free. -/
private theorem div3_partialDeriv_eq_zero {w : ℝ^3 → ℝ^3} (hw : ContDiff ℝ ∞ w)
    (h : ∀ x, div3 w x = 0) (j : Fin 3) (x : ℝ^3) : div3 (∂[j] w) x = 0 := by
  rw [div3_partialDeriv hw j x, show div3 w = fun _ ↦ (0 : ℝ) from funext h]
  exact PDE.partialDeriv_const (i := j) (c := (0 : ℝ)) (x := x)

/-- The Laplacian of a smooth divergence-free field is divergence free. -/
private theorem div3_laplacian_eq_zero {w : ℝ^3 → ℝ^3} (hw : ContDiff ℝ ∞ w)
    (h : ∀ x, div3 w x = 0) (x : ℝ^3) :
    div3 (fun y ↦ ∑ j : Fin 3, ∂[j] (∂[j] w) y) x = 0 := by
  have h2 (j : Fin 3) : ContDiff ℝ ∞ (∂[j] (∂[j] w)) := (hw.partialDeriv j).partialDeriv j
  have hz (j : Fin 3) (y : ℝ^3) : div3 (∂[j] (∂[j] w)) y = 0 :=
    div3_partialDeriv_eq_zero (hw.partialDeriv j) (div3_partialDeriv_eq_zero hw h j) j y
  change ∑ i : Fin 3, ∂[i] (fun y ↦ ∑ j : Fin 3, ∂[j] (∂[j] w) y) x i = 0
  have hsum (i : Fin 3) : ∂[i] (fun y ↦ ∑ j : Fin 3, ∂[j] (∂[j] w) y) x i =
      ∑ j : Fin 3, ∂[i] (∂[j] (∂[j] w)) x i := by
    rw [PDE.partialDeriv_sum Finset.univ (fun j _ ↦ ((h2 j).differentiable (by simp)) x) i]
    change (EuclideanSpace.proj i) (∑ j : Fin 3, ∂[i] (∂[j] (∂[j] w)) x) = _
    simp only [map_sum]
    rfl
  simp_rw [hsum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ hz j x

/-- For smooth velocity and pressure slices, if the velocity is compactly supported and
divergence free, then `∫ ⟪Δu, ∇p⟫ = 0`. The pressure is any smooth function; no support or
decay of the pressure is assumed.

Why it matters: the pressure drops out of the balance of the Dirichlet energy.
Proof idea: integrate by parts. The divergence of `Δu` is the Laplacian of the divergence of
`u`, which is zero. -/
theorem integral_inner_lapField_pressureGradient {u : VelocityField} {p : PressureField}
    {t : ℝ} (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) :
    ∫ x, ⟪lapField u (t, x), pressureGradient p t x⟫_ℝ = 0 := by
  have hΔ : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ lapField u (t, x)) :=
    NavierStokes.PeriodicUniqueness.spatialLaplacian_contDiff hu
  have hcΔ : HasCompactSupport (fun x : ℝ^3 ↦ lapField u (t, x)) :=
    slice_compact hcu.isCompact
      (lapField_support (a := t) (b := t) (K := tsupport fun x : ℝ^3 ↦ u (t, x))
        (fun r hr ↦ by rw [show r = t from le_antisymm hr.2 hr.1]) t ⟨le_rfl, le_rfl⟩)
  have hzero (x : ℝ^3) : ∑ i : Fin 3, ∂[i] (fun y ↦ lapField u (t, y)) x i = 0 :=
    div3_laplacian_eq_zero hu hdiv x
  simp_rw [NavierStokes.PeriodicUniqueness.inner_pressureGradient]
  rw [integral_fderiv_apply hp hΔ hcΔ]
  simp [hzero]

/-- For smooth velocity and pressure slices, if the velocity is compactly supported and
divergence free, then `∑ᵢ ∫ ⟪∂ᵢΔu, ∂ᵢ∇p⟫ = 0`.

Why it matters: the pressure drops out of the balance of `∫ ‖Δu‖²`.
Proof idea: for each `i`, integrate by parts twice. The field `∂ᵢ∂ᵢΔu` is divergence free,
because `u` is. -/
theorem sum_integral_inner_partialField_lapField_pressureGradient {u : VelocityField}
    {p : PressureField} {t : ℝ} (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) :
    ∑ i : Fin 3, ∫ x, ⟪partialField i (lapField u) (t, x),
      ∂[i] (fun y ↦ pressureGradient p t y) x⟫_ℝ = 0 := by
  have hΔ : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ lapField u (t, x)) :=
    NavierStokes.PeriodicUniqueness.spatialLaplacian_contDiff hu
  have hcΔ : HasCompactSupport (fun x : ℝ^3 ↦ lapField u (t, x)) :=
    slice_compact hcu.isCompact
      (lapField_support (a := t) (b := t) (K := tsupport fun x : ℝ^3 ↦ u (t, x))
        (fun r hr ↦ by rw [show r = t from le_antisymm hr.2 hr.1]) t ⟨le_rfl, le_rfl⟩)
  have hdivΔ (x : ℝ^3) : div3 (fun y ↦ lapField u (t, y)) x = 0 :=
    div3_laplacian_eq_zero hu hdiv x
  have hgrad : ContDiff ℝ ∞ (pressureGradient p t) :=
    NavierStokes.PeriodicUniqueness.pressureGradient_contDiff hp
  apply Finset.sum_eq_zero
  intro i _
  have h1 : ContDiff ℝ ∞ (∂[i] (fun y ↦ lapField u (t, y))) := hΔ.partialDeriv i
  have h2 : ContDiff ℝ ∞ (∂[i] (∂[i] (fun y ↦ lapField u (t, y)))) := h1.partialDeriv i
  have hc2 : HasCompactSupport (∂[i] (∂[i] (fun y ↦ lapField u (t, y)))) :=
    (hcΔ.partialDeriv i).partialDeriv i
  have hzero (x : ℝ^3) :
      ∑ k : Fin 3, ∂[k] (∂[i] (∂[i] (fun y ↦ lapField u (t, y)))) x k = 0 :=
    div3_partialDeriv_eq_zero h1 (div3_partialDeriv_eq_zero hΔ hdivΔ i) i x
  change ∫ x, ⟪∂[i] (fun y ↦ lapField u (t, y)) x,
    ∂[i] (fun y ↦ pressureGradient p t y) x⟫_ℝ = 0
  rw [PDE.Analysis.integral_inner_partialDeriv_eq_neg i (h1.of_le (by simp))
    (hgrad.of_le (by simp)) (hcΔ.partialDeriv i)]
  simp_rw [NavierStokes.PeriodicUniqueness.inner_pressureGradient]
  rw [integral_fderiv_apply hp h2 hc2]
  simp [hzero]

end NavierStokesR3.Regularity
