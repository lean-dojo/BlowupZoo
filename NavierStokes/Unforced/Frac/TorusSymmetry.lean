/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusCoef
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Frac.DefsLemmas

/-!
# The fractional Laplacian is symmetric on smooth periodic fields

## Motivation

On the torus the proof needs the Fourier coefficients of `(-Δ)^α f` for a smooth periodic field
`f`. The library defines `(-Δ)^α` by a singular integral over `ℝ³`, so the definition does not
give the coefficients. This module proves the symmetry that their computation uses:
`∫_cell ⟨(-Δ)^α f, g⟩ = ∫_cell ⟨f, (-Δ)^α g⟩` for smooth periodic `f` and `g`. It serves the
analogue with fractional dissipation, in the statement on the torus (question `unforced`).

## The idea

The operator is `(-Δ)^α f(x) = c⁻¹ ∫ |z|^(-(3+2α)) R_f(x, z) dz`, where
`R_f(x, z) = f(x+z) - f(x) - Df(x) z - ½ D²f(x)(z, z)` is the second order remainder
(`secondOrderRemainder`) and `c` is `fractionalNormalizer α`. For a periodic function the
integral of a derivative over the unit cell vanishes. So one can integrate by parts on the cell
without boundary terms, and the integral over the cell does not change under a translation.
Together these give, for each `z`, `∫_cell ⟨R_v(x, z), φ(x)⟩ dx = ∫_cell ⟨v(x), R_φ(x, -z)⟩ dx`.
The weight `|z|^(-(3+2α))` is even, so the symmetry follows after an exchange of the integrals
in `x` and `z`. The exchange needs a bound. All derivatives of a smooth periodic field are
bounded, so `|R_v(x, z)| ≤ C |z|³` for `|z| ≤ 1` by the bound of the Taylor remainder, and
`|R_v(x, z)| ≤ C |z|²` for `|z| ≥ 1`. The weighted remainder is then at most `C |z|^(-2α)` near
zero and `C |z|^(-(1+2α))` far away, and this is integrable on `ℝ³` because `1 < α < 3/2`.

## Main results

* **all** `Breakdown.Periodic.periodicSymmetry_of`: for `1 < α < 3/2`, if the bound of the Taylor
  remainder `RemainderBoundStatement` holds, then `PeriodicSymmetry α` holds: for all smooth
  periodic `f`, `g : ℝ³ → ℝ³`, `fractionalPowerAt α f` is integrable on the unit cell and
  `∫_cell ⟨fractionalPowerAt α f, g⟩ = ∫_cell ⟨f, fractionalPowerAt α g⟩`.
* **all** `Breakdown.Periodic.TorusSymmetry.Internal.integral_cell_inner_remainder`: for smooth
  periodic `v`, `φ` and every `z`, `∫_cell ⟨R_v(x, z), φ(x)⟩ dx = ∫_cell ⟨v(x), R_φ(x, -z)⟩ dx`.
* **general lemma** `Breakdown.Periodic.TorusSymmetry.Internal.integral_cell_fderiv_eq_zero`: for a
  periodic `H : ℝ³ → ℝ` of class `C¹` and every `z`, `∫_cell DH(x) z dx = 0`.
* **general lemma** `Breakdown.Periodic.TorusSymmetry.Internal.integral_cell_inner_fderiv`:
  integration by parts on the cell for smooth periodic fields `a`, `b`:
  `∫_cell ⟨Da(x) z, b(x)⟩ dx = -∫_cell ⟨a(x), Db(x) z⟩ dx`.
* **general lemma** `Breakdown.Periodic.TorusSymmetry.Internal.integral_cell_add`: for a smooth
  periodic `H : ℝ³ → ℝ` and every `z`, `∫_cell H(x + z) dx = ∫_cell H(x) dx`.
* **all** `Breakdown.Periodic.TorusSymmetry.Internal.exists_dominating`: under the hypotheses of
  the first item, for a smooth periodic `v` there is an integrable `G` on `ℝ³` with
  `‖|z|^(-(3+2α)) R_v(x, z)‖ ≤ G(z)` for all `x` and `z`.
* **all** `Breakdown.Periodic.TorusSymmetry.Internal.continuous_fractionalPowerAt`: under the
  same hypotheses `fractionalPowerAt α v` is continuous.

The other 16 public declarations are steps of these proofs: periodicity of derivatives, a bound
for a continuous periodic function, continuity of the remainder, and the integrability on
`cell × ℝ³` that the exchange of the integrals needs.

## Relations

The module uses the definitions `Breakdown.fractionalPowerAt` and `Breakdown.secondOrderRemainder`
of `NavierStokes.Unforced.Frac.Defs`, the statement `Breakdown.Periodic.PeriodicSymmetry` of
`NavierStokes.Unforced.Frac.StTorusCoef`, and integrals over the unit cell from
`NavierStokes.Unforced.Torus.CoefCalculus`. `NavierStokes.Unforced.Frac.TorusExports` and
`NavierStokes.Unforced.Frac.TorusBlowupExports` feed `Breakdown.Periodic.periodicSymmetry_of`,
with `Breakdown.remainderBound`, into `Breakdown.Periodic.coefFractional_of`, which computes the
Fourier coefficients of `(-Δ)^α f` for a smooth periodic `f`.

The module uses the shared lemma `Breakdown.integrable_of_near_far` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

`Breakdown.RemainderBoundStatement` is a hypothesis of this module: `‖R_f(x, z)‖ ≤ C ‖z‖³` when
the third derivative of `f` is bounded by `C` on the closed ball of radius `‖z‖` about `x`. It
is proved in `NavierStokes.Unforced.Frac.OpRemainder` (`Breakdown.remainderBound`). The symmetry
is proved for `1 < α < 3/2` only.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace TorusSymmetry.Internal

theorem periodic_int_smul {E : Type*} {f : Space → E} (hp : IsPeriodic f) (i : Fin 3) (m : ℤ)
    (x : Space) : f (x + (m : ℝ) • unitVector i) = f x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    calc f (x + ((n + 1 : ℤ) : ℝ) • unitVector i)
          = f ((x + ((n : ℤ) : ℝ) • unitVector i) + unitVector i) := by
          congr 1
          push_cast
          rw [add_smul, one_smul, add_assoc]
      _ = f x := by rw [hp i, ih]
  | pred n ih =>
    rw [← hp i]
    convert ih x using 2
    push_cast
    rw [sub_smul, one_smul]
    abel

theorem periodic_freq {E : Type*} {f : Space → E} (hp : IsPeriodic f) (n : Lattice) (x : Space) :
    f (x + freq n) = f x := by
  rw [freq, Fin.sum_univ_three, ← add_assoc, ← add_assoc, periodic_int_smul hp 2,
    periodic_int_smul hp 1, periodic_int_smul hp 0]

theorem exists_bound_of_periodic {E : Type*} [NormedAddCommGroup E] {h : Space → E}
    (hc : Continuous h) (hp : IsPeriodic h) : ∃ C, ∀ x, ‖h x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cell.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  set n : Lattice := fun i => ⌊x i⌋ with hn
  have hmem : x - freq n ∈ cell := by
    intro i
    rw [PiLp.sub_apply, Internal.freq_apply]
    have a1 := Int.floor_le (x i)
    have a2 := Int.lt_floor_add_one (x i)
    simp only [hn]
    constructor <;> linarith
  have he := periodic_freq hp n (x - freq n)
  rw [sub_add_cancel] at he
  rw [he]
  exact hC _ hmem

theorem isPeriodic_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hp : IsPeriodic f) (n : ℕ) : IsPeriodic (iteratedFDeriv ℝ n f) := by
  intro i x
  have h : (fun y => f (y + unitVector i)) = f := funext (hp i)
  rw [← iteratedFDeriv_comp_add_right n (unitVector i) x, h]

theorem isPeriodic_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hp : IsPeriodic f) : IsPeriodic (fderiv ℝ f) := by
  intro i x
  have h : (fun y => f (y + unitVector i)) = f := funext (hp i)
  rw [← fderiv_comp_add_right (unitVector i), h]

theorem integral_cell_fderiv_eq_zero (H : Space → ℝ) (hH : ContDiff ℝ 1 H) (hp : IsPeriodic H)
    (z : Space) : ∫ x in cell, fderiv ℝ H x z = 0 := by
  have hd : ∀ x, HasFDerivAt H (fderiv ℝ H x) x := fun x => (hH.differentiable (by simp) x).hasFDerivAt
  have hc : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have e : ∀ x, fderiv ℝ H x z = ∑ i, z i * fderiv ℝ H x (unitVector i) := by
    intro x
    conv_lhs => rw [← sum_coord z]
    simp [map_sum, map_smul]
  simp_rw [e]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, CoefCalculus.Internal.integral_cell_eq_zero i H (fderiv ℝ H) hd
      (hc.clm_apply continuous_const) (hp i), mul_zero]
  · intro i _
    exact integrableOn_cell (continuous_const.mul (hc.clm_apply continuous_const))

theorem integral_cell_inner_fderiv (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : IsPeriodic a) (hpb : IsPeriodic b) (z : Space) :
    ∫ x in cell, inner ℝ (fderiv ℝ a x z) (b x) = -∫ x in cell, inner ℝ (a x) (fderiv ℝ b x z) := by
  have hH : ContDiff ℝ 1 (fun x => inner ℝ (a x) (b x)) := (ha.inner ℝ hb).of_le (by simp)
  have hp : IsPeriodic (fun x => inner ℝ (a x) (b x)) := fun i x => by simp only [hpa i x, hpb i x]
  have hZ := integral_cell_fderiv_eq_zero _ hH hp z
  have hder : ∀ x, fderiv ℝ (fun x => inner ℝ (a x) (b x)) x z =
      inner ℝ (fderiv ℝ a x z) (b x) + inner ℝ (a x) (fderiv ℝ b x z) := by
    intro x
    rw [fderiv_inner_apply ℝ (ha.differentiable (by simp) x) (hb.differentiable (by simp) x), add_comm]
  have ca : Continuous (fun x => fderiv ℝ a x z) := (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have cb : Continuous (fun x => fderiv ℝ b x z) := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  simp_rw [hder] at hZ
  rw [integral_add (integrableOn_cell (ca.inner hb.continuous)) (integrableOn_cell (ha.continuous.inner cb))] at hZ
  linarith

theorem integral_cell_add (H : Space → ℝ) (hH : ContDiff ℝ ∞ H) (hp : IsPeriodic H) (z : Space) :
    ∫ x in cell, H (x + z) = ∫ x in cell, H x := by
  have hc : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have hd : ∀ y, HasFDerivAt H (fderiv ℝ H y) y := fun y => (hH.differentiable (by simp) y).hasFDerivAt
  have hF : Continuous (fun q : Space × ℝ => fderiv ℝ H (q.1 + q.2 • z) z) :=
    (hc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const
  have hftc : ∀ x, H (x + z) - H x = ∫ t in (0 : ℝ)..1, fderiv ℝ H (x + t • z) z := by
    intro x
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ => H (x + t • z)) (f' := fun t => fderiv ℝ H (x + t • z) z) ?_ ?_
    · simpa using this.symm
    · intro t _
      have h1 : HasDerivAt (fun t : ℝ => x + t • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x
      exact (hd _).comp_hasDerivAt t h1
    · exact (hF.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
  have hslice : ∀ t : ℝ, ∫ x in cell, fderiv ℝ H (x + t • z) z = 0 := by
    intro t
    have hH' : ContDiff ℝ 1 (fun y => H (y + t • z)) :=
      (hH.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    have hp' : IsPeriodic (fun y => H (y + t • z)) := fun i y => by
      simp only
      rw [add_right_comm, hp i]
    have := integral_cell_fderiv_eq_zero _ hH' hp' z
    simpa [fderiv_comp_add_right] using this
  have hint : IntegrableOn (fun x => H (x + z)) cell :=
    integrableOn_cell (hH.continuous.comp (continuous_add_const z))
  have hint2 : IntegrableOn H cell := integrableOn_cell hH.continuous
  have hprod : Integrable (Function.uncurry fun (x : Space) (t : ℝ) => fderiv ℝ H (x + t • z) z)
      ((volume.restrict cell).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hK : IsCompact (cell ×ˢ Icc (0 : ℝ) 1) :=
      isCompact_cell.prod isCompact_Icc
    exact (hF.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono subset_rfl Ioc_subset_Icc_self)
  have hswap : ∫ x in cell, (∫ t in (0 : ℝ)..1, fderiv ℝ H (x + t • z) z) =
      ∫ t in (0 : ℝ)..1, ∫ x in cell, fderiv ℝ H (x + t • z) z := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hprod
  have h0 : ∫ x in cell, (H (x + z) - H x) = 0 := by
    simp_rw [hftc]
    rw [hswap]
    simp [hslice]
  rw [integral_sub hint hint2] at h0
  linarith

theorem integral_cell_inner_remainder (v φ : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hφ : ContDiff ℝ ∞ φ) (hpv : IsPeriodic v) (hpφ : IsPeriodic φ) (z : Space) :
    ∫ x in cell, inner ℝ (secondOrderRemainder v x z) (φ x) =
      ∫ x in cell, inner ℝ (v x) (secondOrderRemainder φ x (-z)) := by
  obtain ⟨_, hv1⟩ := contDiff_infty_iff_fderiv.1 hv
  obtain ⟨_, hφ1⟩ := contDiff_infty_iff_fderiv.1 hφ
  have hw : ContDiff ℝ ∞ (fun y => fderiv ℝ v y z) := hv1.clm_apply contDiff_const
  have hψ : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y z) := hφ1.clm_apply contDiff_const
  have hψ2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun u => fderiv ℝ φ u z) y z) :=
    (contDiff_infty_iff_fderiv.1 hψ).2.clm_apply contDiff_const
  have hw2 : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun u => fderiv ℝ v u z) y z) :=
    (contDiff_infty_iff_fderiv.1 hw).2.clm_apply contDiff_const
  have hpw := Periodic.isPeriodic_fderiv hpv z
  have hpψ := Periodic.isPeriodic_fderiv hpφ z
  have T0 : ∫ x in cell, inner ℝ (v (x + z)) (φ x) = ∫ x in cell, inner ℝ (v x) (φ (x - z)) := by
    have hH : ContDiff ℝ ∞ (fun x => inner ℝ (v x) (φ (x - z))) :=
      hv.inner ℝ (hφ.comp (contDiff_id.sub contDiff_const))
    have hpH : IsPeriodic (fun x => inner ℝ (v x) (φ (x - z))) := fun i x => by
      simp only
      rw [hpv i, add_sub_right_comm, hpφ i]
    have := integral_cell_add _ hH hpH z
    simpa using this
  have T2 := integral_cell_inner_fderiv v φ hv hφ hpv hpφ z
  have T3a := integral_cell_inner_fderiv (fun y => fderiv ℝ v y z) φ hw hφ hpw hpφ z
  have T3b := integral_cell_inner_fderiv v (fun y => fderiv ℝ φ y z) hv hψ hpv hpψ z
  have i0 : IntegrableOn (fun x => inner ℝ (v (x + z)) (φ x)) cell :=
    integrableOn_cell ((hv.continuous.comp (continuous_add_const z)).inner hφ.continuous)
  have i1 : IntegrableOn (fun x => inner ℝ (v x) (φ x)) cell :=
    integrableOn_cell (hv.continuous.inner hφ.continuous)
  have i2 : IntegrableOn (fun x => inner ℝ (fderiv ℝ v x z) (φ x)) cell :=
    integrableOn_cell (hw.continuous.inner hφ.continuous)
  have i3 : IntegrableOn (fun x => inner ℝ (fderiv ℝ (fun u => fderiv ℝ v u z) x z) (φ x)) cell :=
    integrableOn_cell (hw2.continuous.inner hφ.continuous)
  have j0 : IntegrableOn (fun x => inner ℝ (v x) (φ (x - z))) cell :=
    integrableOn_cell (hv.continuous.inner (hφ.continuous.comp (continuous_sub_right z)))
  have j2 : IntegrableOn (fun x => inner ℝ (v x) (fderiv ℝ φ x z)) cell :=
    integrableOn_cell (hv.continuous.inner hψ.continuous)
  have j3 : IntegrableOn (fun x => inner ℝ (v x) (fderiv ℝ (fun u => fderiv ℝ φ u z) x z)) cell :=
    integrableOn_cell (hv.continuous.inner hψ2.continuous)
  have hL : ∀ x, inner ℝ (secondOrderRemainder v x z) (φ x) =
      inner ℝ (v (x + z)) (φ x) - inner ℝ (v x) (φ x) - inner ℝ (fderiv ℝ v x z) (φ x)
        - (1 / 2 : ℝ) * inner ℝ (fderiv ℝ (fun u => fderiv ℝ v u z) x z) (φ x) := by
    intro x
    simp only [secondOrderRemainder, iteratedFDeriv_two_eq_fderiv_apply hv x z, inner_sub_left,
      real_inner_smul_left]
  have hR : ∀ x, inner ℝ (v x) (secondOrderRemainder φ x (-z)) =
      inner ℝ (v x) (φ (x - z)) - inner ℝ (v x) (φ x) + inner ℝ (v x) (fderiv ℝ φ x z)
        - (1 / 2 : ℝ) * inner ℝ (v x) (fderiv ℝ (fun u => fderiv ℝ φ u z) x z) := by
    intro x
    have e : iteratedFDeriv ℝ 2 φ x ![-z, -z] = iteratedFDeriv ℝ 2 φ x ![z, z] := by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp
    simp only [secondOrderRemainder, e, iteratedFDeriv_two_eq_fderiv_apply hφ x z,
      inner_sub_right, real_inner_smul_right, map_neg, inner_neg_right, ← sub_eq_add_neg]
    ring
  simp_rw [hL, hR]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_sub, integral_add,
    integral_sub, integral_const_mul]
  · rw [T0, T2, T3a, T3b]
    ring
  all_goals first
    | exact i0 | exact i1 | exact i2 | exact j0 | exact j2 | exact i0.sub i1 | exact j0.sub i1
    | exact (i0.sub i1).sub i2 | exact (j0.sub i1).add j2 | exact i3.const_mul _
    | exact j3.const_mul _

theorem exists_dominating (hR : RemainderBoundStatement) (α : ℝ) (h1 : 1 < α) (h2 : α < 3 / 2)
    (v : Space → Space) (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) :
    ∃ G : Space → ℝ, Integrable G ∧
      ∀ x z : Space, ‖‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z‖ ≤ G z := by
  obtain ⟨B0, hB0⟩ := exists_bound_of_periodic hv.continuous hp
  obtain ⟨B1, hB1⟩ := exists_bound_of_periodic (hv.continuous_fderiv (by simp)) (isPeriodic_fderiv hp)
  obtain ⟨B2, hB2⟩ := exists_bound_of_periodic
    (hv.continuous_iteratedFDeriv (m := 2) (by norm_cast)) (isPeriodic_iteratedFDeriv hp 2)
  obtain ⟨C3, hC3⟩ := exists_bound_of_periodic
    (hv.continuous_iteratedFDeriv (m := 3) (by norm_cast)) (isPeriodic_iteratedFDeriv hp 3)
  have e0 : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0)
  have e1 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have e2 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  have e3 : 0 ≤ C3 := (norm_nonneg _).trans (hC3 0)
  set D := 2 * B0 + B1 + B2 with hD
  have eD : 0 ≤ D := by positivity
  have hv3 : ContDiff ℝ 3 v := hv.of_le (by norm_cast)
  refine ⟨fun z => if ‖z‖ ≤ 1 then C3 * ‖z‖ ^ (-(2 * α)) else D * ‖z‖ ^ (-(1 + 2 * α)), ?_, ?_⟩
  · have hm : Measurable (fun z : Space =>
        if ‖z‖ ≤ 1 then C3 * ‖z‖ ^ (-(2 * α)) else D * ‖z‖ ^ (-(1 + 2 * α))) :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (measurable_const.mul (measurable_norm.pow_const _))
        (measurable_const.mul (measurable_norm.pow_const _))
    refine integrable_of_near_far hm.aestronglyMeasurable (a := 2 * α) (b := 1 + 2 * α)
      (C := C3 + D) (by linarith) (by linarith) ?_ ?_
    · intro z hz
      have hk : 0 ≤ ‖z‖ ^ (-(2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
      rw [ite_eq_left hz, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) hk
    · intro z hz
      by_cases h : ‖z‖ ≤ 1
      · have h' : ‖z‖ = 1 := le_antisymm h hz
        rw [ite_eq_left h, h', Real.one_rpow, Real.one_rpow, mul_one, mul_one, Real.norm_of_nonneg e3]
        linarith
      · have hk : 0 ≤ ‖z‖ ^ (-(1 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
        rw [ite_eq_right h, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) hk
  · intro x z
    dsimp only
    have hK0 : 0 ≤ ‖z‖ ^ (-(3 + 2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_smul, Real.norm_of_nonneg hK0]
    by_cases h : ‖z‖ ≤ 1
    · rw [ite_eq_left h]
      have hb := hR v hv3 x z C3 (fun y _ => hC3 y)
      calc ‖z‖ ^ (-(3 + 2 * α)) * ‖secondOrderRemainder v x z‖
          ≤ ‖z‖ ^ (-(3 + 2 * α)) * (C3 * ‖z‖ ^ 3) := mul_le_mul_of_nonneg_left hb hK0
        _ = C3 * ‖z‖ ^ (-(2 * α)) := by
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 3) (norm_nonneg _)
            (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((3 : ℕ) : ℝ) = -(2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring
    · rw [ite_eq_right h]
      have hz : 1 ≤ ‖z‖ := (not_le.1 h).le
      have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
      have hb : ‖secondOrderRemainder v x z‖ ≤ D * ‖z‖ ^ 2 := by
        refine (norm_remainder_le_far v x z hz).trans ?_
        have a0 := hB0 (x + z)
        have a1 := hB0 x
        have a2 := hB1 x
        have a3 := hB2 x
        have : (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) * ‖z‖ ^ 2 ≤
            (B0 + B1 + B2) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [hD]
        nlinarith
      calc ‖z‖ ^ (-(3 + 2 * α)) * ‖secondOrderRemainder v x z‖
          ≤ ‖z‖ ^ (-(3 + 2 * α)) * (D * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hb hK0
        _ = D * ‖z‖ ^ (-(1 + 2 * α)) := by
          have := (Real.rpow_add_natCast' (x := ‖z‖) (y := -(3 + 2 * α)) (n := 2) (norm_nonneg _)
            (by push_cast; linarith)).symm
          have he : -(3 + 2 * α) + ((2 : ℕ) : ℝ) = -(1 + 2 * α) := by push_cast; ring
          rw [he] at this
          rw [← this]
          ring


theorem continuous_remainder_increment (φ : Space → Space) (hφ : ContDiff ℝ ∞ φ) (x : Space) :
    Continuous (fun z : Space => secondOrderRemainder φ x z) := by
  have hc := hφ.continuous
  have hm : Continuous (fun z : Space => (![z, z] : Fin 2 → Space)) := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simpa using continuous_id'
  have h3 : Continuous (fun z : Space => iteratedFDeriv ℝ 2 φ x ![z, z]) :=
    continuous_eval.comp (continuous_const.prodMk hm)
  have h4 : Continuous (fun z : Space => fderiv ℝ φ x z) := (fderiv ℝ φ x).continuous
  have h5 : Continuous (fun z : Space => (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 φ x ![z, z]) :=
    h3.const_smul (1 / 2 : ℝ)
  have h6 : Continuous (fun z : Space => φ (x + z)) := hc.comp (continuous_const_add x)
  exact ((h6.sub continuous_const).sub h4).sub h5

theorem integrable_remainder_section (hR : RemainderBoundStatement) (α : ℝ) (h1 : 1 < α)
    (h2 : α < 3 / 2) (v : Space → Space) (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) (x : Space) :
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z) := by
  obtain ⟨G, hG, hdom⟩ := exists_dominating hR α h1 h2 v hv hp
  have hc : Continuous (fun z : Space => secondOrderRemainder v x z) :=
    continuous_remainder_increment v hv x
  have hK : Measurable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α))) := measurable_norm.pow_const _
  exact hG.mono' (hK.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => hdom x z)

theorem continuous_fractionalPowerAt (hR : RemainderBoundStatement) (α : ℝ) (h1 : 1 < α)
    (h2 : α < 3 / 2) (v : Space → Space) (hv : ContDiff ℝ ∞ v) (hp : IsPeriodic v) :
    Continuous (fractionalPowerAt α v) := by
  obtain ⟨G, hG, hdom⟩ := exists_dominating hR α h1 h2 v hv hp
  have hK : Measurable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α))) := measurable_norm.pow_const _
  have hI : Continuous (fun x : Space => ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z) := by
    refine continuous_of_dominated (μ := (volume : Measure Space)) (bound := G)
      (F := fun x z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder v x z) ?_ ?_ hG ?_
    · intro x
      have hcx : Continuous (fun z : Space => secondOrderRemainder v x z) :=
        continuous_remainder_increment v hv x
      exact hK.aestronglyMeasurable.smul hcx.aestronglyMeasurable
    · exact fun x => Filter.Eventually.of_forall fun z => hdom x z
    · refine Filter.Eventually.of_forall fun z => ?_
      exact Continuous.const_smul (continuous_remainder_section v hv z) (‖z‖ ^ (-(3 + 2 * α)))
  unfold fractionalPowerAt
  exact Continuous.const_smul hI (fractionalNormalizer α)⁻¹

theorem integrable_prod_cell (hR : RemainderBoundStatement) (α : ℝ) (h1 : 1 < α) (h2 : α < 3 / 2)
    (v φ : Space → Space) (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ) (hpv : IsPeriodic v)
    (hpφ : IsPeriodic φ) :
    Integrable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1))
      ((volume.restrict cell).prod volume) := by
  obtain ⟨G, hG, hdom⟩ := exists_dominating hR α h1 h2 v hv hpv
  obtain ⟨B, hB⟩ := exists_bound_of_periodic hφ.continuous hpφ
  have : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.2 isCompact_cell.measure_lt_top.ne
  have hin : Continuous (fun p : Space × Space => inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1)) :=
    (continuous_remainder_pair v hv).inner (hφ.continuous.comp continuous_fst)
  have hm : Measurable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder v p.1 p.2) (φ p.1)) :=
    ((measurable_snd.norm).pow_const _).mul hin.measurable
  refine ((hG.comp_snd (volume.restrict cell)).mul_const B).mono' hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [← real_inner_smul_left, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hdom p.1 p.2) (hB p.1) (norm_nonneg _) ((norm_nonneg _).trans (hdom p.1 p.2))

end TorusSymmetry.Internal

open TorusSymmetry.Internal in
theorem periodicSymmetry_of (α : ℝ) (h1 : 1 < α) (h2 : α < 3 / 2) (hR : RemainderBoundStatement) :
    PeriodicSymmetry α := by
  intro f g hf hg hpf hpg
  refine ⟨integrableOn_cell (continuous_fractionalPowerAt hR α h1 h2 f hf hpf), ?_⟩
  have hPL := integrable_prod_cell hR α h1 h2 f g hf hg hpf hpg
  have hPR : Integrable (fun p : Space × Space =>
      ‖p.2‖ ^ (-(3 + 2 * α)) * inner ℝ (f p.1) (secondOrderRemainder g p.1 p.2))
      ((volume.restrict cell).prod volume) := by
    refine (integrable_prod_cell hR α h1 h2 g f hg hf hpg hpf).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [real_inner_comm]
  have hLx : ∀ x, inner ℝ (fractionalPowerAt α f x) (g x) = (fractionalNormalizer α)⁻¹ *
      ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder f x z) (g x) := by
    intro x
    unfold fractionalPowerAt
    rw [real_inner_smul_left, real_inner_comm,
      ← integral_inner (integrable_remainder_section hR α h1 h2 f hf hpf x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [real_inner_smul_right, real_inner_comm]
  have hRx : ∀ x, inner ℝ (f x) (fractionalPowerAt α g x) = (fractionalNormalizer α)⁻¹ *
      ∫ z, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (f x) (secondOrderRemainder g x z) := by
    intro x
    unfold fractionalPowerAt
    rw [real_inner_smul_right, ← integral_inner (integrable_remainder_section hR α h1 h2 g hg hpg x)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [real_inner_smul_right]
  simp_rw [hLx, hRx]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have sL := integral_integral_swap (μ := volume.restrict cell) (ν := volume) (f := fun x z : Space =>
    ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder f x z) (g x)) hPL
  have sR := integral_integral_swap (μ := volume.restrict cell) (ν := volume) (f := fun x z : Space =>
    ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (f x) (secondOrderRemainder g x z)) hPR
  rw [sL, sR]
  have e1 : ∀ z : Space,
      ∫ x in cell, ‖z‖ ^ (-(3 + 2 * α)) * inner ℝ (secondOrderRemainder f x z) (g x) =
        (fun w : Space => ‖w‖ ^ (-(3 + 2 * α)) *
          ∫ x in cell, inner ℝ (f x) (secondOrderRemainder g x w)) (-z) := by
    intro z
    rw [integral_const_mul, integral_cell_inner_remainder f g hf hg hpf hpg z]
    simp only [norm_neg]
  refine (integral_congr_ae (Filter.Eventually.of_forall e1)).trans ?_
  refine (integral_neg_eq_self (fun w : Space => ‖w‖ ^ (-(3 + 2 * α)) *
    ∫ x in cell, inner ℝ (f x) (secondOrderRemainder g x w)) (volume : Measure Space)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_const_mul]

end Breakdown.Periodic
