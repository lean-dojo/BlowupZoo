/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CylChange
public import NavierStokes.Unforced.FracCell.AxisWeak
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Topology.Compactness

/-!
# Weak derivatives on `ℝ³` pass to the angular modes on the half plane

If `f` has the weak gradient `g` on `ℝ³`, both locally integrable, then the angular modes of `g` in
the radial and in the axial direction are the weak derivatives in `r` and in `z` of the angular mode
of `f` on the half plane. `Breakdown.CellCert.CellFormula.cylModeWeak` proves this as
`CylModeWeakStatement`, against test functions `ψ` with compact support in `r > 0`. A mode here is
the circle integral `∫_0^{2π} e^{-inmθ} L(cos θ, sin θ)(f) dθ`, for a smooth family `L` of linear
functionals. `NavierStokes.Unforced.CertCell.LocalModeWeak` and 19 other modules use it.

## Motivation

The velocity of a perturbation has only weak derivatives. The cell calculus needs the weak
derivatives in `r` and in `z` of its angular modes, which are functions on the half plane
`r > 0`. Is the mode of the derivative the weak derivative of the mode? This module proves
it. It serves the analogue with fractional dissipation, in the cell calculus; the cell layer
of the unforced equations also reaches it (question `unforced`).

## The idea

Let `f` be locally integrable on `ℝ³` with weak gradient `g`, with values in a finite
dimensional space, and let `L(cos θ, sin θ)` be a smooth family of linear functionals (in the
applications, a component in the moving frame). Put
`f̂(r, z) = ∫₀^{2π} e^{-inmθ} L(cos θ, sin θ)(f(r, θ, z)) dθ`. For a test function `ψ` on
the half plane, supported in `r > 0`, use on `ℝ³` the weight
`ψ(ρ, y₃)/ρ · W(y₁/ρ, y₂/ρ)`, where `ρ` is the distance to the axis and
`W(c, s) = (c - is)^N L(c, s)` with `N = nm` (or `(c + is)^(-N)` for `N < 0`). On the unit
circle `W` is `e^{-iNθ} L`. The weak identity on `ℝ³` for such weights, in the radial and in
the axial direction, is the statement `AxisWeakStatement`. The formula for integrals in
cylinder coordinates turns both sides into integrals over the half plane; the factor `1/ρ`
cancels the Jacobian `r`.

## Main results

* **general lemma** `Breakdown.CellCert.CellFormula.cylModeWeak`: the proposition
  `CylModeWeakStatement`. With `f`, `g`, `L`, `m`, `n` as above and `ψ` smooth with compact
  support in `r > 0`: `∫ ∂_r ψ · f̂ = -∫ ψ · ĝ_r` and `∫ ∂_z ψ · f̂ = -∫ ψ · ĝ_z`, where
  `ĝ_r`, `ĝ_z` are the same circle integrals of `g` applied to the radial unit vector and to
  the axial unit vector.
* **general lemma** `Breakdown.CellCert.CellFormula.cylModeWeak_of`: the same conclusion from the
  two propositions `CylChangeStatement` and `AxisWeakStatement` as hypotheses.

The module has 9 private declarations: the polynomial weight, its value on the circle, and
the pull back of an integral over `ℝ³` to the half plane.

## Relations

The three propositions are defined in `NavierStokes.Unforced.FracCell.StCylModeWeak`. The
hypotheses are proved by `Breakdown.CellCert.CellFormula.cylChange`
(`NavierStokes.Unforced.FracCell.CylChange`) and `Breakdown.CellCert.CellFormula.axisWeak`
(`NavierStokes.Unforced.FracCell.AxisWeak`). Eleven modules import this one, among them
`NavierStokes.Unforced.FracCell.HeightModeWeak` and
`NavierStokes.Unforced.FracCell.ModeHeightParts`. Twenty modules use the result, among them
`NavierStokes.Unforced.CertCell.LocalModeWeak`, `NavierStokes.Unforced.CertCell.LocalHeightWeak`
and `NavierStokes.Unforced.CertCell.LocalFaceTurn`.

## What stays open

Nothing: the lemma is proved in full generality as stated. The test functions vanish near the
axis; the behaviour of the modes at `r = 0` is not part of the statement.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert CellAnalysis

private def pw (N : ℤ) (q : ℝ × ℝ) : ℂ :=
  ((q.1 : ℂ) - (q.2 : ℂ) * Complex.I) ^ N.toNat * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ (-N).toNat

private theorem pw_smooth (N : ℤ) : ContDiff ℝ ∞ (pw N) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact ((h1.sub (h2.mul contDiff_const)).pow _).mul ((h1.add (h2.mul contDiff_const)).pow _)

private theorem pw_circle (N : ℤ) (θ : ℝ) :
    pw N (Real.cos θ, Real.sin θ) = Complex.exp (-((N : ℝ) * θ : ℝ) * Complex.I) := by
  have e1 : ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have e2 : ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hN : ((N.toNat : ℕ) : ℂ) - (((-N).toNat : ℕ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg N
  simp only [pw]
  rw [e1, e2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  rw [← hN]
  ring

private def wt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ → (F →L[ℝ] ℝ)) (N : ℤ)
    (q : ℝ × ℝ) : F →L[ℝ] ℂ :=
  (L q).smulRight (pw N q)

private theorem cyl_ratio {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    (cylPoint r θ z) 0 / cylRadius (cylPoint r θ z) = Real.cos θ ∧
      (cylPoint r θ z) 1 / cylRadius (cylPoint r θ z) = Real.sin θ ∧ (cylPoint r θ z) 2 = z := by
  rw [CellAnalysis.rad_cyl hr]
  refine ⟨?_, ?_, ?_⟩ <;> simp [cylPoint, hr.ne']

private theorem cylPull (h1 : CylChangeStatement) (a : ℝ × ℝ → ℝ) (ha : ∀ p, a p ≠ 0 → 0 < p.1) (K : Space → ℂ)
    (hi : Integrable (fun y => ((a (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) * K y)) :
    ∫ y, ((a (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) * K y =
      ∫ p, (a p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K (cylPoint p.1 θ p.2) := by
  rw [h1 _ hi, setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
    (g := fun p => (a p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K (cylPoint p.1 θ p.2)) ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero ?_]
  · intro p hp
    have hp' : a p = 0 := by
      by_contra hne
      exact hp ⟨ha p hne, Set.mem_univ _⟩
    simp [hp']
  · intro p hp
    have hp1 : 0 < p.1 := hp.1
    have e : ∀ θ, ((a (cylRadius (cylPoint p.1 θ p.2), (cylPoint p.1 θ p.2) 2) /
        cylRadius (cylPoint p.1 θ p.2) : ℝ) : ℂ) = ((a p / p.1 : ℝ) : ℂ) := fun θ => by
      rw [CellAnalysis.rad_cyl hp1, (cyl_ratio hp1 θ p.2).2.2]
    simp only [e, intervalIntegral.integral_const_mul]
    have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp1.ne'
    push_cast
    field_simp

/-- If `CylChangeStatement` and `AxisWeakStatement` hold, weak derivatives on `ℝ³` pass to the
angular modes on the half plane (`CylModeWeakStatement`). For `f` locally integrable with weak
gradient `g`, a smooth family `L` of linear functionals and `ψ` smooth with compact support in
`r > 0`, `∫ ∂_r ψ · f̂ = -∫ ψ · ĝ_r` and `∫ ∂_z ψ · f̂ = -∫ ψ · ĝ_z`. Here `f̂(r, z) = ∫₀^(2π) e^(-i
(azimuth m n) θ) L(cos θ, sin θ)(f(r, θ, z)) dθ`, and `ĝ_r`, `ĝ_z` are the same circle integrals of
`g` applied to the radial and to the axial unit vector. -/
theorem cylModeWeak_of (h1 : CylChangeStatement) (h2 : AxisWeakStatement) : CylModeWeakStatement := by
  intro F _ _ _ _ f g hf hg hw L hL m n ψ hψ hc hpos
  set N : ℤ := n * m with hNdef
  have hW : ContDiff ℝ ∞ (wt L N) := hL.smulRight (pw_smooth N)
  have hwc : ∀ θ (u : F), wt L N (Real.cos θ, Real.sin θ) u =
      Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (L (Real.cos θ, Real.sin θ) u : ℂ) := by
    intro θ u
    simp only [wt, ContinuousLinearMap.smulRight_apply, Complex.real_smul, pw_circle, azimuth, hNdef]
    push_cast
    ring
  obtain ⟨⟨i1, i2, i3, i4⟩, eR, eZ⟩ := h2 F f g hf hg hw (wt L N) hW ψ hψ hc hpos
  have sψ := fst_pos_of_ne_zero_of_tsupport hpos
  have sr := fst_pos_of_ne_zero_of_tsupport (fun p hp => hpos p (tsupport_fderiv_apply_subset ℝ (1, 0) hp))
  have sz := fst_pos_of_ne_zero_of_tsupport (fun p hp => hpos p (tsupport_fderiv_apply_subset ℝ (0, 1) hp))
  have kf : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ θ,
      Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (L (Real.cos θ, Real.sin θ) (f (cylPoint p.1 θ p.2)) : ℂ) =
        wt L N ((cylPoint p.1 θ p.2) 0 / cylRadius (cylPoint p.1 θ p.2),
          (cylPoint p.1 θ p.2) 1 / cylRadius (cylPoint p.1 θ p.2)) (f (cylPoint p.1 θ p.2)) := by
    intro p hp θ
    rw [(cyl_ratio hp θ p.2).1, (cyl_ratio hp θ p.2).2.1, hwc]
  have kr : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ θ,
      Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
          (L (Real.cos θ, Real.sin θ) (g (cylPoint p.1 θ p.2) (radialUnit θ)) : ℂ) =
        wt L N ((cylPoint p.1 θ p.2) 0 / cylRadius (cylPoint p.1 θ p.2),
          (cylPoint p.1 θ p.2) 1 / cylRadius (cylPoint p.1 θ p.2))
          (g (cylPoint p.1 θ p.2) (EuclideanSpace.single 0 ((cylPoint p.1 θ p.2) 0 / cylRadius (cylPoint p.1 θ p.2)) +
            EuclideanSpace.single 1 ((cylPoint p.1 θ p.2) 1 / cylRadius (cylPoint p.1 θ p.2)))) := by
    intro p hp θ
    rw [(cyl_ratio hp θ p.2).1, (cyl_ratio hp θ p.2).2.1, hwc]
    rfl
  have kz : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ θ,
      Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
          (L (Real.cos θ, Real.sin θ) (g (cylPoint p.1 θ p.2) axialUnit) : ℂ) =
        wt L N ((cylPoint p.1 θ p.2) 0 / cylRadius (cylPoint p.1 θ p.2),
          (cylPoint p.1 θ p.2) 1 / cylRadius (cylPoint p.1 θ p.2)) (g (cylPoint p.1 θ p.2) axialUnit) := by
    intro p hp θ
    rw [(cyl_ratio hp θ p.2).1, (cyl_ratio hp θ p.2).2.1, hwc]
  refine ⟨?_, ?_⟩
  · rw [integral_mul_integral_congr_of_fst_pos _ sr _ _ kf, integral_mul_integral_congr_of_fst_pos _ sψ _ _ kr, ← cylPull h1 _ sr _ i1, ← cylPull h1 _ sψ _ i3]
    exact eR
  · rw [integral_mul_integral_congr_of_fst_pos _ sz _ _ kf, integral_mul_integral_congr_of_fst_pos _ sψ _ _ kz, ← cylPull h1 _ sz _ i2, ← cylPull h1 _ sψ _ i4]
    exact eZ

/-- The angular mode of a weak gradient on `ℝ³` is the weak gradient in `(r, z)` of the angular
mode. If `g` is the weak gradient of `f`, both locally integrable, and `f̂`, `ĝ_r`, `ĝ_z` are the
circle integrals of `f`, `g e_r`, `g e_z` against `e^{-inmθ} L(cos θ, sin θ)` with `L` smooth, then
`∫ ∂_r ψ · f̂ = -∫ ψ · ĝ_r`, and likewise with `∂_z` and `ĝ_z`, for smooth `ψ` with compact support
in `r > 0`. The proof is `cylModeWeak_of` applied to `cylChange` and `axisWeak`. -/
theorem cylModeWeak : CylModeWeakStatement :=
  cylModeWeak_of cylChange axisWeak

end Breakdown.CellCert.CellFormula
