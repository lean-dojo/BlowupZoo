/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Residual.SlowExpansion
import NavierStokes.Base.Slow.Profiles.Recursion
import NavierStokes.Profiles.Residual.Leading.Stress
import NavierStokes.Base.Slow.Residual.Support
import NavierStokes.Base.Slow.Base.Swirl
import NavierStokes.Profiles.Moments.RenormalizedHeatMoment
import CAS.CEGA
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Finite slow residuals and their radial stress primitives

The finite slow expansion of Section 5.1 is matched against the stress representation of
Section 5.2. The profiles built by the recursion of Lemma 5.1 solve the angular and axial rows
(5.3) and (5.4) at every positive order, so the finite Navier–Stokes residual reduces to the
orders above `N`. The stored radial variable in `SlowRecursion` is `beta = V / X`, and its
conversion to a flux includes the factor `X`.

The weighted angular and axial residuals are integrated in the cylindrical radius into the
stresses `T_θ` and `T_z` of (5.9). The omitted transport and pressure products are listed as
finite families of monomials in `q`, with the lowest power `2 N h - 2`. SymLean's `cas` closes
the termwise identity of the angular convolution, and LeanPDE's parity lemmas make the first
derivative of an even profile vanish at the axis.

## Main definitions

* `hierarchyProfiles`: the profiles constructed by the recursion of Lemma 5.1.
* `thetaStress`, `zStress`: the stresses `T_θ` and `T_z` of (5.9).
* `tangentialStressForce`: the force of the tangential stresses.

## Main results

* `hierarchy_tangential_coefficients`: the hierarchy solves the angular and axial rows.
* `navierStokesResidual_eq_stress_add_truncation`: the residual is the stress force plus the
  truncation remainder.
* `transportTail_eq_finite_monomials`, `radialTail_eq_finite_monomials`: the remainders as
  finite families of monomials in `q`.
* `common_tail_power_lower`: the lowest omitted power is `2 N h - 2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 5.3, Step 1: the stresses (5.9) and the finite residual.
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NavierStokes.SlowResidualMatching

open SimilarityProfile (InnerPoint InnerProfile PhysicalPoint PhysicalProfile
  partialX partialEta T Z pullback)
open SlowExpansionResidual
open AxisymmetricFields (radialEnergy profilePoint)

/-- Convert a regular radial quotient `beta = V / X` to the radial flux `X * beta`. -/
noncomputable def ofBeta (phi axial beta pressure : ℕ → InnerProfile) : SlowProfiles where
  phi := phi
  axial := axial
  flux := fun n ↦ AxisSourceRegularity.axisFactor (beta n)
  pressure := pressure

/-- The profiles constructed by the regular-axis recursion of Lemma 5.1. -/
noncomputable def hierarchyProfiles {R : ℝ} {U : Set ℂ} {h C : ℝ}
    {base : Fin 5 → InnerProfile} (A : SlowRecursion.LocalHierarchy R U h C base) :
    SlowProfiles :=
  ofBeta (fun n ↦ SlowRecursion.profile (A.coefficients n 0))
    (fun n ↦ SlowRecursion.profile (A.coefficients n 1))
    (fun n ↦ SlowRecursion.profile (A.coefficients n 4))
    (fun n ↦ SlowRecursion.profile (A.coefficients n 3))

/-- The residual convolution agrees with the positive-axis convolution. -/
theorem convolution_eq_positiveAxis (F : ℕ → ℕ → ℝ) (n : ℕ) :
    convolution F n = PositiveAxisSystem.convolution n F :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ F n

/-- The preceding diffusion of the positive-axis system is the previous-order `Z2` term. -/
private theorem precedingDiffusion_eq_previous (h b : ℝ) (f : ℕ → InnerProfile)
    (n : ℕ) (w : InnerPoint) :
    PositiveAxisSystem.precedingDiffusion h b f n w =
      previous (fun j ↦ Z2 h (b + slowOrder h j) (f j) w) n := by
  cases n with
  | zero => simp [PositiveAxisSystem.precedingDiffusion, previous]
  | succ n => simp [PositiveAxisSystem.precedingDiffusion, previous, Z2,
      PositiveAxisSystem.slowPower, slowOrder, PositiveAxisSystem.dScale, CoordinateAlgebra.D]

/-- Off the axis, the angular convection sum of (5.3) for flux `X * beta` equals the
positive-axis angular convection. -/
private theorem angular_convection_ofBeta (h : ℝ) (phi axial beta pressure : ℕ → InnerProfile)
    (n : ℕ) {w : InnerPoint} (hX : w.1 ≠ 0) :
    convolution (fun i j ↦ (ofBeta phi axial beta pressure).flux i w *
        (partialX (phi j) w + phi j w / w.1) +
      axial i w * Z h (angularExponent h + slowOrder h j) (phi j) w) n =
    PositiveAxisSystem.convolution n
      (PositiveAxisSystem.angularConvection h w.2 w.1
        (fun j ↦ PositiveAxisSystem.profileJet (phi j) w)
        (fun j ↦ PositiveAxisSystem.profileJet (axial j) w) (fun j ↦ beta j w)) := by
  rw [convolution_eq_positiveAxis]
  apply Finset.sum_congr rfl
  intro i _
  change (w.1 * beta i w) * (partialX (phi (n - i)) w + phi (n - i) w / w.1) + _ = _
  rw [← PositiveAxisSystem.angularConvection_radial_term hX]
  rfl

/-- The axial convection sum of (5.4) for flux `X * beta` equals the positive-axis axial
convection. -/
private theorem axial_convection_ofBeta (h : ℝ) (phi axial beta pressure : ℕ → InnerProfile)
    (n : ℕ) (w : InnerPoint) :
    convolution (fun i j ↦ (ofBeta phi axial beta pressure).flux i w *
        partialX (axial j) w +
      axial i w * Z h (axialExponent h + slowOrder h j) (axial j) w) n =
    PositiveAxisSystem.convolution n
      (PositiveAxisSystem.axialConvection h w.2 w.1
        (fun j ↦ PositiveAxisSystem.profileJet (axial j) w) (fun j ↦ beta j w)) := by
  rw [convolution_eq_positiveAxis]
  apply Finset.sum_congr rfl
  intro i _
  change (w.1 * beta i w) * partialX (axial (n - i)) w + _ =
    beta i w * w.1 * partialX (axial (n - i)) w +
      axial i w * Z h (axialExponent h + slowOrder h (n-i)) (axial (n-i)) w
  ring

/-- The profiles of a local hierarchy make the angular and axial residual coefficients vanish at
every positive order inside the solved region. -/
theorem hierarchy_tangential_coefficients {R : ℝ} {U : Set ℂ} {h C : ℝ}
    {base : Fin 5 → InnerProfile} (A : SlowRecursion.LocalHierarchy R U h C base)
    {n : ℕ} (hn : 0 < n) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    angularCoefficient h (hierarchyProfiles A) n (X, eta) = 0 ∧
      axialCoefficient h (hierarchyProfiles A) n (X, eta) = 0 := by
  have he := A.equations n hn X hX eta heta
  simp only [SlowRecursion.OrderEquations, PositiveAxisSystem.PositiveOrderEquations,
    precedingDiffusion_eq_previous] at he
  unfold hierarchyProfiles
  constructor
  · apply (angularCoefficient_eq_zero_iff h _ n _).2
    erw [angular_convection_ofBeta h _ _ _ _ n hX.1.ne']
    exact he.2.2.1
  · apply (axialCoefficient_eq_zero_iff h _ n _).2
    erw [axial_convection_ofBeta]
    exact he.2.2.2

/-- The residual `Ω` coefficient of (5.6) is the one used by the axis source regularity. -/
theorem omegaCoefficient_eq_omega (h : ℝ) (f : SlowProfiles) (n : ℕ) (w : InnerPoint) :
    omegaCoefficient h f n w = AxisSourceRegularity.omega h f.axial f.flux n w := by
  rw [omegaCoefficient_eq]
  have hp : previous (fun j ↦ Z2 h (slowOrder h j) (f.flux j) w) n =
      AxisSourceRegularity.shiftedAxial h f.flux n w := by
    cases n <;> rfl
  rw [hp]
  rfl

/-- The previous-order `Ω` coefficient divided by `X` is the regular quotient used on the axis. -/
theorem previousOmega_ofBeta (h : ℝ) (phi axial beta pressure : ℕ → InnerProfile)
    (n : ℕ) (w : InnerPoint) (hX : w.1 ≠ 0) (hL : CoordinateAlgebra.L h w.2 ≠ 0)
    (hb : ∀ j < n, ContDiffAt ℝ 2 (beta j) w) :
    previous (fun j ↦ omegaCoefficient h (ofBeta phi axial beta pressure) j w) n /
        w.1 = AxisSourceRegularity.previousOmegaDivX h axial beta n w := by
  cases n with
  | zero => simp [previous, AxisSourceRegularity.previousOmegaDivX]
  | succ n =>
    simp only [previous_succ, AxisSourceRegularity.previousOmegaDivX]
    rw [omegaCoefficient_eq_omega]
    exact AxisSourceRegularity.omega_quotient_eq h axial beta n w
      (fun j hj ↦ hb j (Nat.lt_succ_of_le hj)) hL hX

/-- `partialX` respects equality of germs. -/
theorem partialX_congr_germ {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) : partialX f =ᶠ[𝓝 w] partialX g := by
  filter_upwards [hfg.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun L ↦ L (1, 0)) hy

/-- The operator `Z` of (4.2) respects equality of germs. -/
theorem Z_congr_germ (h b : ℝ) {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) : Z h b f =ᶠ[𝓝 w] Z h b g := by
  filter_upwards [hfg.eventuallyEq_nhds] with y hy
  exact AxisSourceRegularity.Z_congr_germ h b hy

/-- The operator `Z2` depends only on the germ at the point. -/
theorem Z2_congr_germ (h b : ℝ) {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) : Z2 h b f w = Z2 h b g w :=
  AxisSourceRegularity.Z_congr_germ h (b - CoordinateAlgebra.D h) (Z_congr_germ h b hfg)

/-- The operator `T` of (4.2) depends only on the germ at the point. -/
theorem T_congr_germ (h b : ℝ) {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) : T h b f w = T h b g w := by
  simp only [T, CoordinateAlgebra.timeCoeff, partialX, partialEta,
    hfg.eq_of_nhds, hfg.fderiv_eq]

/-- A finite residual coefficient depends only on the germs of the
coefficients through its own order. No global equality is required. -/
private theorem transportCoefficient_congr_germ (h e α m : ℝ)
    {v u f s v' u' f' s' : ℕ → InnerProfile} (n : ℕ) {w : InnerPoint}
    (hv : ∀ j ≤ n, v j =ᶠ[𝓝 w] v' j) (hu : ∀ j ≤ n, u j =ᶠ[𝓝 w] u' j)
    (hf : ∀ j ≤ n, f j =ᶠ[𝓝 w] f' j) (hs : s n w = s' n w) :
    transportCoefficient h e α m v u f s n w =
      transportCoefficient h e α m v' u' f' s' n w := by
  have hlin :
      transportLinear w.1 m (fun j ↦ T h (e + slowOrder h j) (f j) w)
          (fun j ↦ partialX (f j) w) (fun j ↦ partialX (partialX (f j)) w)
          (fun j ↦ s j w) n =
      transportLinear w.1 m (fun j ↦ T h (e + slowOrder h j) (f' j) w)
          (fun j ↦ partialX (f' j) w) (fun j ↦ partialX (partialX (f' j)) w)
          (fun j ↦ s' j w) n := by
    simp only [transportLinear, T_congr_germ h (e + slowOrder h n) (hf n le_rfl),
      (partialX_congr_germ (hf n le_rfl)).eq_of_nhds,
      (partialX_congr_germ (partialX_congr_germ (hf n le_rfl))).eq_of_nhds, hs]
  have hconv :
      convolution (transportPair w.1 α (fun j ↦ v j w) (fun j ↦ u j w)
        (fun j ↦ f j w) (fun j ↦ partialX (f j) w)
        (fun j ↦ Z h (e + slowOrder h j) (f j) w)) n =
      convolution (transportPair w.1 α (fun j ↦ v' j w) (fun j ↦ u' j w)
        (fun j ↦ f' j w) (fun j ↦ partialX (f' j) w)
        (fun j ↦ Z h (e + slowOrder h j) (f' j) w)) n := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have := Finset.mem_antidiagonal.mp hij
    have hi : ij.1 ≤ n := by omega
    have hj : ij.2 ≤ n := by omega
    simp only [transportPair, (hv ij.1 hi).eq_of_nhds, (hu ij.1 hi).eq_of_nhds,
      (hf ij.2 hj).eq_of_nhds, (partialX_congr_germ (hf ij.2 hj)).eq_of_nhds,
      (Z_congr_germ h (e + slowOrder h ij.2) (hf ij.2 hj)).eq_of_nhds]
  have hprev : previous (fun j ↦ Z2 h (e + slowOrder h j) (f j) w) n =
      previous (fun j ↦ Z2 h (e + slowOrder h j) (f' j) w) n := by
    cases n with
    | zero => rfl
    | succ n => exact Z2_congr_germ h (e + slowOrder h n) (hf n (Nat.le_succ n))
  exact congrArg₂ Sub.sub (congrArg₂ Add.add hlin hconv) hprev

/-- The angular residual coefficient depends only on the germs of the profiles up to order `n`. -/
theorem angularCoefficient_congr_germ (h : ℝ) {f g : SlowProfiles}
    (n : ℕ) {w : InnerPoint}
    (hv : ∀ j ≤ n, f.flux j =ᶠ[𝓝 w] g.flux j)
    (hu : ∀ j ≤ n, f.axial j =ᶠ[𝓝 w] g.axial j)
    (hf : ∀ j ≤ n, f.phi j =ᶠ[𝓝 w] g.phi j) :
    angularCoefficient h f n w = angularCoefficient h g n w :=
  transportCoefficient_congr_germ h (angularExponent h) 1 2 n hv hu hf rfl

/-- The axial residual coefficient depends only on the germs of the profiles up to order `n`. -/
theorem axialCoefficient_congr_germ (h : ℝ) {f g : SlowProfiles}
    (n : ℕ) {w : InnerPoint}
    (hv : ∀ j ≤ n, f.flux j =ᶠ[𝓝 w] g.flux j)
    (hu : ∀ j ≤ n, f.axial j =ᶠ[𝓝 w] g.axial j)
    (hp : f.pressure n =ᶠ[𝓝 w] g.pressure n) :
    axialCoefficient h f n w = axialCoefficient h g n w :=
  transportCoefficient_congr_germ h (axialExponent h) 0 1 n hv hu hu
    ((Z_congr_germ h (pressureExponent h + slowOrder h n) hp).eq_of_nhds)

/-- The `Ω` coefficient depends only on the germs of the flux and axial profiles up to order `n`. -/
theorem omegaCoefficient_congr_germ (h : ℝ) {f g : SlowProfiles}
    (n : ℕ) {w : InnerPoint}
    (hv : ∀ j ≤ n, f.flux j =ᶠ[𝓝 w] g.flux j)
    (hu : ∀ j ≤ n, f.axial j =ᶠ[𝓝 w] g.axial j) :
    omegaCoefficient h f n w = omegaCoefficient h g n w :=
  transportCoefficient_congr_germ h 0 (-(1 / 2)) 0 n hv hu hv rfl

/-- Monotonicity of slow orders is the precise reason every omitted pair
has at least the next power of q. -/
private theorem slowOrder_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (slowOrder h) := fun i j hij ↦ by
  unfold slowOrder
  gcongr

/-- The pair product of a transport row, evaluated at `w`, for the profiles `v`, `u` and `f`. -/
noncomputable def transportKernel (h e α : ℝ) (v u f : ℕ → InnerProfile)
    (w : InnerPoint) : ℕ → ℕ → ℝ :=
  transportPair w.1 α (fun j ↦ v j w) (fun j ↦ u j w) (fun j ↦ f j w)
    (fun j ↦ partialX (f j) w) (fun j ↦ Z h (e + slowOrder h j) (f j) w)

/-- The change from cylindrical radius R to the regular variable X. -/
noncomputable def radiusPoint (w : InnerPoint) : InnerPoint := (w.1 ^ 2 / 2, w.2)

/-- Pull a function of the cylindrical radius `R` back to the regular variable `X = R² / 2`. -/
noncomputable def fromRadius (F : InnerProfile) (w : InnerPoint) : ℝ :=
  F (Real.sqrt (2 * w.1), w.2)

/-- Push a function of `X` forward to the cylindrical radius, `f (R² / 2, η)`. -/
noncomputable def toRadius (f : InnerProfile) (w : InnerPoint) : ℝ := f (radiusPoint w)

/-- The swirl profile in the radius variable, `R / C * f (R² / 2, η)`. -/
noncomputable def swirlRadius (C : ℝ) (f : InnerProfile) (w : InnerPoint) : ℝ :=
  w.1 / C * toRadius f w

/-- The change of variables `R ↦ R² / 2` is smooth. -/
private theorem radiusPoint_smooth : ContDiff ℝ ∞ radiusPoint :=
  ((contDiff_fst.pow 2).div_const 2).prodMk contDiff_snd

/-- `fromRadius` preserves smoothness at positive `X`. -/
private theorem fromRadius_smoothAt {F : InnerProfile} {w : InnerPoint} (hX : 0 < w.1)
    (hF : ContDiffAt ℝ ∞ F (Real.sqrt (2 * w.1), w.2)) :
    ContDiffAt ℝ ∞ (fromRadius F) w :=
  hF.comp w (((contDiffAt_const.mul contDiffAt_fst).sqrt (by positivity)).prodMk contDiffAt_snd)

/-- Chain rule for `fromRadius`: `∂_X (F (√(2X))) = ∂_R F / √(2X)`. -/
private theorem partialX_fromRadius {F : InnerProfile} {w : InnerPoint} (hX : 0 < w.1)
    (hF : DifferentiableAt ℝ F (Real.sqrt (2 * w.1), w.2)) :
    partialX (fromRadius F) w =
      partialX F (Real.sqrt (2 * w.1), w.2) / Real.sqrt (2 * w.1) := by
  have hs := (Real.hasDerivAt_sqrt (show 2 * w.1 ≠ 0 by positivity)).comp w.1
    ((hasDerivAt_id w.1).const_mul 2)
  have hd := hF.hasFDerivAt.comp_hasDerivAt w.1
    (hs.prodMk (hasDerivAt_const w.1 w.2))
  have hc : DifferentiableAt ℝ (fromRadius F) w :=
    hF.comp w ((((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst).sqrt
      (by positivity)).prodMk differentiableAt_snd)
  have he := (LeadingStress.partialX_hasDerivAt hc).unique hd
  refine he.trans ?_
  simp only [SimilarityProfile.fderiv_inner_apply, mul_zero, add_zero,
    mul_one, one_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- At a positive radius the primitive stress is smooth without an axis
vanishing assumption. The latter is needed only to extend through R=0. -/
private theorem primitive_stress_smoothAt {S : Set ℝ} (hS : IsOpen S)
    {F : InnerProfile} (hF : SlowStressSupport.Smooth S F) (m : ℕ)
    {w : InnerPoint} (hR : 0 < w.1) (heta : w.2 ∈ S) :
    ContDiffAt ℝ ∞ (SlowStressSupport.stress m F) w := by
  have hP := (ProfileHistories.primitive_smooth
    (PositiveOrderMoments.parameterDomain S hS) hF).contDiffAt
      ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, heta⟩)
  have ht : ContDiffAt ℝ ∞ (fun p : InnerPoint ↦ -ProfileHistories.primitive F p / p.1 ^ m) w :=
    hP.neg.div (contDiffAt_fst.pow m) (pow_ne_zero m hR.ne')
  apply ht.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hR)] with p hp
  exact SlowStressSupport.stress_of_pos m F hp

/-- The primitive stress with weight `R^m` inverts the weighted radial divergence:
`m R^(m-1) S + R^m ∂_R S = -F`. -/
private theorem primitive_stress_radial_identity {S : Set ℝ} (hS : IsOpen S)
    {F : InnerProfile} (hF : SlowStressSupport.Smooth S F) (m : ℕ)
    {w : InnerPoint} (hR : 0 < w.1) (heta : w.2 ∈ S) :
    (m : ℝ) * w.1 ^ (m - 1) * SlowStressSupport.stress m F w +
      w.1 ^ m * partialX (SlowStressSupport.stress m F) w = -F w := by
  have ht := LeadingStress.partialX_hasDerivAt
    ((primitive_stress_smoothAt hS hF m hR heta).differentiableAt (by simp))
  have hp := ((hasDerivAt_id w.1).fun_pow m).fun_mul ht
  have he := hp.unique (SlowStressSupport.stress_weighted_hasDerivAt hS hF m hR heta)
  simpa only [id_eq, mul_one, Prod.eta] using he

/-- The R²-weighted angular residual. -/
noncomputable def thetaDensity (h C : ℝ) (f : SlowProfiles) (n : ℕ) (w : InnerPoint) : ℝ :=
  w.1 ^ 3 / C * angularCoefficient h f n (radiusPoint w)

/-- The R-weighted axial residual. -/
noncomputable def zDensity (h : ℝ) (f : SlowProfiles) (n : ℕ) (w : InnerPoint) : ℝ :=
  w.1 * axialCoefficient h f n (radiusPoint w)

/-- The angular stress `T_θ` of (5.9) at order `n`, as a function of `X`. -/
noncomputable def thetaStress (h C : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  fromRadius (SlowStressSupport.stress 2 (thetaDensity h C f n))

/-- The axial stress `T_z` of (5.9) at order `n`, as a function of `X`. -/
noncomputable def zStress (h : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  fromRadius (SlowStressSupport.stress 1 (zDensity h f n))

/-- The angular primitive has exactly the required unweighted divergence. -/
private theorem thetaStress_identity {S : Set ℝ} (hS : IsOpen S) (h C : ℝ)
    (f : SlowProfiles) (n : ℕ) (hF : SlowStressSupport.Smooth S (thetaDensity h C f n))
    {w : InnerPoint} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    Real.sqrt (2 * w.1) * partialX (thetaStress h C f n) w +
      2 * thetaStress h C f n w / Real.sqrt (2 * w.1) =
        -(Real.sqrt (2 * w.1) / C * angularCoefficient h f n w) := by
  let r := Real.sqrt (2 * w.1)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * w.1 := Real.sq_sqrt (by positivity)
  have hw : radiusPoint (r, w.2) = w := by
    ext <;> simp [radiusPoint, hr2]
  have hi := primitive_stress_radial_identity hS hF 2 (w := (r, w.2)) hr heta
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hi
  rw [thetaDensity, hw] at hi
  unfold thetaStress
  rw [partialX_fromRadius hX ((primitive_stress_smoothAt hS hF 2
    (w := (r, w.2)) hr heta).differentiableAt (by simp))]
  change r * (partialX (SlowStressSupport.stress 2 (thetaDensity h C f n)) (r, w.2) / r) +
      2 * SlowStressSupport.stress 2 (thetaDensity h C f n) (r, w.2) / r =
        -(r / C * angularCoefficient h f n w)
  apply mul_right_injective₀ (pow_ne_zero 2 hr.ne')
  field_simp [hr.ne']
  apply mul_left_cancel₀ hr.ne'
  linear_combination hi

/-- The axial stress solves the radial equation whose source is the axial residual coefficient. -/
private theorem zStress_identity {S : Set ℝ} (hS : IsOpen S) (h : ℝ)
    (f : SlowProfiles) (n : ℕ) (hF : SlowStressSupport.Smooth S (zDensity h f n))
    {w : InnerPoint} (hX : 0 < w.1) (heta : w.2 ∈ S) :
    Real.sqrt (2 * w.1) * partialX (zStress h f n) w +
      zStress h f n w / Real.sqrt (2 * w.1) = -axialCoefficient h f n w := by
  let r := Real.sqrt (2 * w.1)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * w.1 := Real.sq_sqrt (by positivity)
  have hw : radiusPoint (r, w.2) = w := by ext <;> simp [radiusPoint, hr2]
  have hi := primitive_stress_radial_identity hS hF 1 (w := (r, w.2)) hr heta
  norm_num only [Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, one_mul] at hi
  rw [zDensity, hw] at hi
  unfold zStress
  rw [partialX_fromRadius hX ((primitive_stress_smoothAt hS hF 1
    (w := (r, w.2)) hr heta).differentiableAt (by simp))]
  change r * (partialX (SlowStressSupport.stress 1 (zDensity h f n)) (r, w.2) / r) +
      SlowStressSupport.stress 1 (zDensity h f n) (r, w.2) / r = -axialCoefficient h f n w
  apply mul_right_injective₀ hr.ne'
  field_simp [hr.ne']
  linear_combination hi

/-- The finite physical angular stress, summed over the orders up to `N`. -/
noncomputable def physicalThetaStress (N : ℕ) (h C : ℝ) (f : SlowProfiles) : PhysicalProfile :=
  finiteProfile N h (angularExponent h) (thetaStress h C f)

/-- The finite physical axial stress, summed over the orders up to `N`. -/
noncomputable def physicalZStress (N : ℕ) (h : ℝ) (f : SlowProfiles) : PhysicalProfile :=
  finiteProfile N h (angularExponent h) (zStress h f)

/-- The weighted radial divergence is additive over finite sums. -/
theorem radialDivergence_sum {ι : Type*} (s : Finset ι) (k : ℝ)
    (F : ι → PhysicalProfile) (p : PhysicalPoint)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) p) :
    LeadingStress.radialDivergence k (fun y ↦ ∑ i ∈ s, F i y) p =
      ∑ i ∈ s, LeadingStress.radialDivergence k (F i) p := by
  unfold LeadingStress.radialDivergence
  change Real.sqrt (2 * p.2.1) * derivativeAlong (0, (1, 0)) _ p + _ = _
  rw [derivativeAlong_sum s F (0, (1, 0)) p hF]
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib]
  rfl

/-- The force of the tangential stresses `T_θ` and `T_z` of (5.9), written as a
Cartesian vector field. -/
noncomputable def tangentialStressForce (theta axial : PhysicalProfile)
    (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  let r := Real.sqrt (2 * radialEnergy x)
  let a := LeadingStress.radialDivergence 2 theta (profilePoint t x)
  let z := LeadingStress.radialDivergence 1 axial (profilePoint t x)
  AxisymmetricResidual.pack (x 1 / r * a) (-x 0 / r * a) (-z)

/-- The pressure recurrence contributes this separate radial vector. -/
private noncomputable def retainedRadialForce (N : ℕ) (h C : ℝ) (f : SlowProfiles)
    (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  let q := SimilarityProfile.q h (profilePoint t x)
  let w := SimilarityProfile.inner h (profilePoint t x)
  let r := (2 * w.1 * finiteSeries N q h (pressureExponent h)
    (fun n ↦ pressureCoefficient h C f n w)) / (2 * radialEnergy x)
  AxisymmetricResidual.pack (x 0 * r) (x 1 * r) 0

/-- If the pressure is recomputed from its radial recurrence (5.5), the
finite residual consists of the tangential stress force and the explicit tails. -/
theorem navierStokesResidual_eq_stress_add_truncation {S : Set ℝ} (hS : IsOpen S)
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (N : ℕ) (C : ℝ) (f : SlowProfiles)
    (hTheta : ∀ n ≤ N, SlowStressSupport.Smooth S (thetaDensity h C f n))
    (hZ : ∀ n ≤ N, SlowStressSupport.Smooth S (zDensity h f n))
    {t : ℝ} {x : ℝ^3} (ht : t < 1) (hs : 0 < radialEnergy x)
    (heta : (SimilarityProfile.inner h (profilePoint t x)).2 ∈ S)
    (hv : ∀ n ≤ N, ContDiffAt ℝ 2 (f.flux n) (SimilarityProfile.inner h (profilePoint t x)))
    (hphi : ∀ n ≤ N, ContDiffAt ℝ 2 (f.phi n) (SimilarityProfile.inner h (profilePoint t x)))
    (hu : ∀ n ≤ N, ContDiffAt ℝ 2 (f.axial n) (SimilarityProfile.inner h (profilePoint t x)))
    (hp : ∀ n ≤ N, DifferentiableAt ℝ (f.pressure n) (SimilarityProfile.inner h (profilePoint t x)))
    (hpressure : ∀ n ≤ N, pressureCoefficient h C f n
      (SimilarityProfile.inner h (profilePoint t x)) = 0) :
    ProblemStatement.navierStokesResidual (slowVelocity N h C f) (slowPressureField N h f) t x =
      tangentialStressForce (physicalThetaStress N h C f) (physicalZStress N h f) t x +
        truncationResidual N h C f t x := by
  have he : retainedRadialForce N h C f t x = 0 := by
    unfold retainedRadialForce
    dsimp only
    rw [finiteSeries_eq_zero _ _ _ _ _ hpressure]
    ext i
    fin_cases i <;> simp [AxisymmetricResidual.pack]
  suffices hres :
      ProblemStatement.navierStokesResidual (slowVelocity N h C f) (slowPressureField N h f) t x =
        tangentialStressForce (physicalThetaStress N h C f) (physicalZStress N h f) t x +
          retainedRadialForce N h C f t x + truncationResidual N h C f t x by grind
  rw [navierStokesResidual_slowVelocity hh hh1 N C f ht hs hv hphi hu hp]
  have hp1 : (profilePoint t x).1 < 1 := ht
  have hs1 : 0 < (profilePoint t x).2.1 := hs
  have ha : LeadingStress.radialDivergence 2 (physicalThetaStress N h C f) (profilePoint t x) =
      -(Real.sqrt (2 * (profilePoint t x).2.1) * C⁻¹ *
        finiteSeries N (SimilarityProfile.q h (profilePoint t x)) h (angularExponent h - 1)
          (fun n ↦ angularCoefficient h f n (SimilarityProfile.inner h (profilePoint t x)))) := by
    have hX := LeadingStress.inner_X_pos hh hh1 hp1 hs1
    have hd : ∀ n ≤ N,
        DifferentiableAt ℝ (thetaStress h C f n) (SimilarityProfile.inner h (profilePoint t x)) :=
      fun n hn ↦ (fromRadius_smoothAt hX (primitive_stress_smoothAt hS (hTheta n hn) 2
        (Real.sqrt_pos.2 (by positivity)) heta)).differentiableAt (by simp)
    unfold physicalThetaStress finiteProfile
    rw [radialDivergence_sum _ _ _ _ (fun n hn ↦ SimilarityProfile.pullback_differentiableAt
      hh hh1 hp1 (hd n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))]
    unfold finiteSeries
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnN := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    rw [LeadingStress.radialDivergence_pullback hh hh1 2 hp1 (hd n hnN),
      thetaStress_identity hS h C f n (hTheta n hnN) hX heta]
    have he := LeadingStress.radius_mul_rpow hh hh1 (angularExponent h - 1 + slowOrder h n) hp1
    rw [show angularExponent h - 1 + slowOrder h n + 1 / 2 =
      angularExponent h + slowOrder h n - 1 / 2 by ring] at he
    rw [show -(Real.sqrt (2 * (profilePoint t x).2.1) * C⁻¹ *
          (SimilarityProfile.q h (profilePoint t x) ^ (angularExponent h - 1 + slowOrder h n) *
            angularCoefficient h f n (SimilarityProfile.inner h (profilePoint t x)))) =
        -(Real.sqrt (2 * (profilePoint t x).2.1) *
          SimilarityProfile.q h (profilePoint t x) ^ (angularExponent h - 1 + slowOrder h n)) *
            (C⁻¹ * angularCoefficient h f n
              (SimilarityProfile.inner h (profilePoint t x))) by ring, he]
    ring
  have hz : LeadingStress.radialDivergence 1 (physicalZStress N h f) (profilePoint t x) =
      -finiteSeries N (SimilarityProfile.q h (profilePoint t x)) h (axialExponent h - 1)
        (fun n ↦ axialCoefficient h f n (SimilarityProfile.inner h (profilePoint t x))) := by
    have hX := LeadingStress.inner_X_pos hh hh1 hp1 hs1
    have hd : ∀ n ≤ N,
        DifferentiableAt ℝ (zStress h f n) (SimilarityProfile.inner h (profilePoint t x)) :=
      fun n hn ↦ (fromRadius_smoothAt hX (primitive_stress_smoothAt hS (hZ n hn) 1
        (Real.sqrt_pos.2 (by positivity)) heta)).differentiableAt (by simp)
    unfold physicalZStress finiteProfile
    rw [radialDivergence_sum _ _ _ _ (fun n hn ↦ SimilarityProfile.pullback_differentiableAt
      hh hh1 hp1 (hd n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))]
    unfold finiteSeries
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnN := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    rw [LeadingStress.radialDivergence_pullback hh hh1 1 hp1 (hd n hnN), one_mul,
      zStress_identity hS h f n (hZ n hnN) hX heta]
    rw [show angularExponent h + slowOrder h n - 1 / 2 =
      axialExponent h - 1 + slowOrder h n by unfold angularExponent axialExponent; ring]
    ring
  have hr : Real.sqrt (2 * radialEnergy x) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold tangentialStressForce
  rw [ha, hz]
  simp only [profilePoint] at *
  generalize Real.sqrt (2 * radialEnergy x) = r at *
  ext i
  fin_cases i <;>
    simp [retainedRadialForce, truncationResidual, radialFluxExpansion,
      angularExpansion, axialExpansion, AxisymmetricResidual.pack,
      ProblemStatement.coordinateVector, profilePoint]
  all_goals field_simp [hr, hs.ne']
  all_goals ring_nf

/-- `toRadius` preserves differentiability. -/
private theorem toRadius_differentiableAt {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) : DifferentiableAt ℝ (toRadius f) w :=
  hf.comp w (radiusPoint_smooth.differentiable (by simp)).differentiableAt

/-- A `C²` function at `radiusPoint w` is differentiable at `radiusPoint y` for `y` near `w`. -/
private theorem eventually_differentiableAt_radiusPoint {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f (radiusPoint w)) :
    ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ f (radiusPoint y) :=
  radiusPoint_smooth.continuous.continuousAt.eventually
    ((hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))

/-- Chain rule for `toRadius`: `∂_R f (R² / 2) = R ∂_X f`. -/
private theorem partialX_toRadius {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    partialX (toRadius f) w = w.1 * partialX f (radiusPoint w) := by
  have hs : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) w.1 w.1 := by cas
  have hd := hf.hasFDerivAt.comp_hasDerivAt w.1 (hs.prodMk (hasDerivAt_const w.1 w.2))
  have he := (LeadingStress.partialX_hasDerivAt (toRadius_differentiableAt hf)).unique hd
  simpa only [SimilarityProfile.fderiv_inner_apply, mul_zero, zero_mul, add_zero,
    radiusPoint, mul_comm] using he

/-- `toRadius` commutes with the `η` derivative. -/
private theorem partialEta_toRadius {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    partialEta (toRadius f) w = partialEta f (radiusPoint w) := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt w.2
    ((hasDerivAt_const w.2 (w.1 ^ 2 / 2)).prodMk (hasDerivAt_id w.2))
  have he := (PositiveAxisSystem.hasDerivAt_parameterProfile
    (toRadius_differentiableAt hf)).unique hd
  simpa only [SimilarityProfile.fderiv_inner_apply, mul_zero, zero_mul, zero_add,
    one_mul, mul_one, radiusPoint, Prod.eta] using he

/-- `swirlRadius` preserves differentiability. -/
private theorem swirlRadius_differentiableAt (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) : DifferentiableAt ℝ (swirlRadius C f) w := by
  change DifferentiableAt ℝ (fun y : InnerPoint ↦ y.1 / C * toRadius f y) w
  simpa only [div_eq_mul_inv] using ((show DifferentiableAt ℝ (fun y : InnerPoint ↦ y.1) w from
    differentiableAt_fst).mul_const C⁻¹).fun_mul (toRadius_differentiableAt hf)

/-- Radial derivative of the swirl profile in the radius variable. -/
private theorem partialX_swirlRadius (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    partialX (swirlRadius C f) w =
      f (radiusPoint w) / C + w.1 ^ 2 / C * partialX f (radiusPoint w) := by
  have hd := ((hasDerivAt_id w.1).div_const C).mul
    (LeadingStress.partialX_hasDerivAt (toRadius_differentiableAt hf))
  have he := (LeadingStress.partialX_hasDerivAt (swirlRadius_differentiableAt C hf)).unique hd
  rw [partialX_toRadius hf] at he
  exact he.trans (by simp only [id_eq, toRadius]; ring)

/-- `η` derivative of the swirl profile in the radius variable. -/
private theorem partialEta_swirlRadius (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    partialEta (swirlRadius C f) w = w.1 / C * partialEta f (radiusPoint w) := by
  have hd := (PositiveAxisSystem.hasDerivAt_parameterProfile
    (toRadius_differentiableAt hf)).const_mul (w.1 / C)
  have he := (PositiveAxisSystem.hasDerivAt_parameterProfile
    (swirlRadius_differentiableAt C hf)).unique hd
  simpa only [partialEta_toRadius hf] using he

/-- Second radial derivative of `toRadius f`. -/
private theorem partialXX_toRadius {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f (radiusPoint w)) :
    partialX (partialX (toRadius f)) w =
      partialX f (radiusPoint w) + w.1 ^ 2 * partialX (partialX f) (radiusPoint w) := by
  have he : partialX (toRadius f) =ᶠ[𝓝 w]
      AxisSourceRegularity.axisFactor (toRadius (partialX f)) :=
    (eventually_differentiableAt_radiusPoint hf).mono fun _ hy ↦ partialX_toRadius hy
  have hx := (PositiveAxisSystem.partialX_contDiffAt hf).differentiableAt (by norm_num)
  change (fderiv ℝ (partialX (toRadius f)) w) (1, 0) = _
  rw [he.fderiv_eq]
  change partialX (AxisSourceRegularity.axisFactor (toRadius (partialX f))) w = _
  rw [AxisSourceRegularity.partialX_axisFactor (toRadius_differentiableAt hx), partialX_toRadius hx]
  simp only [toRadius]
  ring

/-- The radius-variable time operator of `toRadius f` is `T` applied to `f`. -/
private theorem timeOp_toRadius (h b : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    SlowStressSupport.timeOp h b (toRadius f) w = T h b f (radiusPoint w) := by
  unfold SlowStressSupport.timeOp
  change (-b * toRadius f w + PositiveAxisSystem.dScale h * w.2 * partialEta (toRadius f) w +
    w.1 / 2 * partialX (toRadius f) w) / _ = _
  rw [partialX_toRadius hf, partialEta_toRadius hf]
  simp only [T, CoordinateAlgebra.timeCoeff, radiusPoint, toRadius,
    PositiveAxisSystem.dScale, CoordinateAlgebra.D, PositiveAxisSystem.ell, CoordinateAlgebra.L]
  ring

/-- The radius-variable axial operator of `toRadius f` is `Z` applied to `f`. -/
private theorem axialOp_toRadius (h b : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    SlowStressSupport.axialOp h b (toRadius f) w = Z h b f (radiusPoint w) := by
  unfold SlowStressSupport.axialOp
  change (2 * w.2 * b * toRadius f w + PositiveAxisSystem.edge w.2 * partialEta (toRadius f) w -
    w.2 * w.1 * partialX (toRadius f) w) / _ = _
  rw [partialX_toRadius hf, partialEta_toRadius hf]
  simp only [Z, CoordinateAlgebra.axialCoeff, radiusPoint, toRadius,
    PositiveAxisSystem.edge, CoordinateAlgebra.d, PositiveAxisSystem.ell, CoordinateAlgebra.L]
  ring

/-- The time operator on the swirl profile shifts the weight by `-1/2`. -/
private theorem timeOp_swirlRadius (h b C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    SlowStressSupport.timeOp h b (swirlRadius C f) w =
      w.1 / C * T h (b - 1 / 2) f (radiusPoint w) := by
  unfold SlowStressSupport.timeOp
  change (-b * swirlRadius C f w + PositiveAxisSystem.dScale h * w.2 * partialEta
    (swirlRadius C f) w +
    w.1 / 2 * partialX (swirlRadius C f) w) / _ = _
  rw [partialX_swirlRadius C hf, partialEta_swirlRadius C hf]
  simp only [T, CoordinateAlgebra.timeCoeff, swirlRadius, toRadius, radiusPoint,
    PositiveAxisSystem.dScale, CoordinateAlgebra.D, PositiveAxisSystem.ell, CoordinateAlgebra.L]
  ring

/-- The axial operator on the swirl profile shifts the weight by `-1/2`. -/
private theorem axialOp_swirlRadius (h b C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f (radiusPoint w)) :
    SlowStressSupport.axialOp h b (swirlRadius C f) w =
      w.1 / C * Z h (b - 1 / 2) f (radiusPoint w) := by
  unfold SlowStressSupport.axialOp
  change (2 * w.2 * b * swirlRadius C f w + PositiveAxisSystem.edge w.2 * partialEta
    (swirlRadius C f) w -
    w.2 * w.1 * partialX (swirlRadius C f) w) / _ = _
  rw [partialX_swirlRadius C hf, partialEta_swirlRadius C hf]
  simp only [Z, CoordinateAlgebra.axialCoeff, swirlRadius, toRadius, radiusPoint,
    PositiveAxisSystem.edge, CoordinateAlgebra.d, PositiveAxisSystem.ell, CoordinateAlgebra.L]
  ring

/-- The radius-variable axial operator depends only on the germ at the point. -/
theorem axialOp_congr_germ (h b : ℝ) {f g : InnerProfile} {w : InnerPoint}
    (hfg : f =ᶠ[𝓝 w] g) :
    SlowStressSupport.axialOp h b f w = SlowStressSupport.axialOp h b g w := by
  simp only [SlowStressSupport.axialOp, SlowStressSupport.dr, SlowStressSupport.de,
    ProfileHistories.radialPartial, ProfileHistories.parameterPartial,
    hfg.eq_of_nhds, hfg.fderiv_eq]

/-- The second radius-variable axial operator of `toRadius f` is `Z2` applied to `f`. -/
private theorem axialOp2_toRadius (h b : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f (radiusPoint w)) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    SlowStressSupport.axialOp2 h b (toRadius f) w = Z2 h b f (radiusPoint w) := by
  have he : SlowStressSupport.axialOp h b (toRadius f) =ᶠ[𝓝 w] toRadius (Z h b f) :=
    (eventually_differentiableAt_radiusPoint hf).mono fun _ hy ↦ axialOp_toRadius h b hy
  unfold SlowStressSupport.axialOp2
  rw [axialOp_congr_germ h (b - PositiveAxisSystem.dScale h) he,
    axialOp_toRadius h (b - PositiveAxisSystem.dScale h)
      ((SimilarityProfile.Z_smoothAt hf hL).differentiableAt (by norm_num))]
  rfl

/-- The second axial operator on the swirl profile shifts the weight by `-1/2`. -/
private theorem axialOp2_swirlRadius (h b C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f (radiusPoint w)) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    SlowStressSupport.axialOp2 h b (swirlRadius C f) w =
      w.1 / C * Z2 h (b - 1 / 2) f (radiusPoint w) := by
  have he : SlowStressSupport.axialOp h b (swirlRadius C f) =ᶠ[𝓝 w]
      swirlRadius C (Z h (b - 1 / 2) f) :=
    (eventually_differentiableAt_radiusPoint hf).mono fun _ hy ↦ axialOp_swirlRadius h b C hy
  unfold SlowStressSupport.axialOp2
  rw [axialOp_congr_germ h (b - PositiveAxisSystem.dScale h) he,
    axialOp_swirlRadius h (b - PositiveAxisSystem.dScale h) C
      ((SimilarityProfile.Z_smoothAt hf hL).differentiableAt (by norm_num))]
  rw [show b - PositiveAxisSystem.dScale h - 1 / 2 =
      b - 1 / 2 - CoordinateAlgebra.D h by
        unfold PositiveAxisSystem.dScale CoordinateAlgebra.D; ring]
  rfl

/-- Second radial derivative of the swirl profile in the radius variable. -/
private theorem partialXX_swirlRadius (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f (radiusPoint w)) :
    partialX (partialX (swirlRadius C f)) w =
      3 * w.1 / C * partialX f (radiusPoint w) +
        w.1 ^ 3 / C * partialX (partialX f) (radiusPoint w) := by
  have he : partialX (swirlRadius C f) =ᶠ[𝓝 w]
      (fun y ↦ toRadius f y / C + y.1 ^ 2 / C * toRadius (partialX f) y) :=
    (eventually_differentiableAt_radiusPoint hf).mono fun _ hy ↦ partialX_swirlRadius C hy
  have hf' := hf.differentiableAt (by norm_num)
  have hfx := (PositiveAxisSystem.partialX_contDiffAt hf).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ
      (fun y : InnerPoint ↦ toRadius f y / C + y.1 ^ 2 / C * toRadius (partialX f) y) w := by
    simpa only [div_eq_mul_inv] using ((toRadius_differentiableAt hf').mul_const C⁻¹).fun_add
      (((show DifferentiableAt ℝ (fun y : InnerPoint ↦ y.1) w from
          differentiableAt_fst).fun_pow 2).mul_const C⁻¹ |>.fun_mul (toRadius_differentiableAt hfx))
  have hd := ((LeadingStress.partialX_hasDerivAt
    (toRadius_differentiableAt hf')).div_const C).fun_add
    ((((hasDerivAt_id w.1).fun_pow 2).div_const C).fun_mul
      (LeadingStress.partialX_hasDerivAt (toRadius_differentiableAt hfx)))
  have hv := (LeadingStress.partialX_hasDerivAt hG).unique hd
  change (fderiv ℝ (partialX (swirlRadius C f)) w) (1, 0) = _
  rw [he.fderiv_eq]
  change partialX (fun y : InnerPoint ↦ toRadius f y / C +
    y.1 ^ 2 / C * toRadius (partialX f) y) w = _
  rw [hv, partialX_toRadius hf', partialX_toRadius hfx]
  simp only [toRadius, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

/-- An explicit finite index for all omitted transport terms. `none` is
the last axial-viscosity coefficient. -/
abbrev TailIndex := Option (ℕ × ℕ)

/-- The pair indices of the transport products omitted by the truncation at order `N`. -/
noncomputable def transportIndices (N : ℕ) : Finset TailIndex :=
  insert none (((pairs N).filter (fun ij ↦ N < ij.1 + ij.2)).image some)

/-- The power of `q` carried by each omitted transport term. -/
noncomputable def transportPower (N : ℕ) (h e : ℝ) : TailIndex → ℝ
  | none => e - 1 + slowOrder h (N + 1)
  | some ij => e - 1 + slowOrder h (ij.1 + ij.2)

/-- The inner profile multiplying each omitted power of `q` in a transport row. -/
noncomputable def transportTerm (N : ℕ) (h e α : ℝ)
    (v u f : ℕ → InnerProfile) : TailIndex → InnerProfile
  | none => fun w ↦ -Z2 h (e + slowOrder h N) (f N) w
  | some ij => fun w ↦ transportKernel h e α v u f w ij.1 ij.2

/-- A pair index is omitted exactly when its total order exceeds `N`. -/
theorem mem_transportIndices_some (N : ℕ) (ij : ℕ × ℕ) :
    some ij ∈ transportIndices N ↔ ij ∈ pairs N ∧ N < ij.1 + ij.2 := by
  simp [transportIndices]

/-- This equality is an identity of functions, suitable for taking
any fixed number of derivatives in q and the inner variables. -/
theorem transportTail_eq_finite_monomials (N : ℕ) (q h e α : ℝ)
    (v u f : ℕ → InnerProfile) (w : InnerPoint) :
    transportTail N q h e α v u f w =
      ∑ i ∈ transportIndices N, q ^ transportPower N h e i * transportTerm N h e α v u f i w := by
  unfold transportIndices
  rw [Finset.sum_insert (by simp), Finset.sum_image]
  · simp only [transportPower, transportTerm]
    change _ = _ + pairTail N (fun n ↦ q ^ (e - 1 + slowOrder h n))
      (transportKernel h e α v u f w)
    unfold transportTail transportKernel
    ring
  · intro i _ j _ he
    exact Option.some.inj he

/-- Every omitted transport power is at least the power of order `N + 1`. -/
theorem transportPower_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (e : ℝ)
    {i : TailIndex} (hi : i ∈ transportIndices N) :
    e - 1 + slowOrder h (N + 1) ≤ transportPower N h e i := by
  cases i with
  | none => exact le_rfl
  | some ij =>
    exact add_le_add_right (slowOrder_mono hh ((mem_transportIndices_some N ij).mp hi).2) _

/-- The transport pair product is smooth off the axis where `L ≠ 0`. -/
private theorem transportKernel_smoothAt (h e α : ℝ) (v u f : ℕ → InnerProfile)
    (i j : ℕ) {w : InnerPoint}
    (hv : ContDiffAt ℝ ∞ (v i) w) (hu : ContDiffAt ℝ ∞ (u i) w)
    (hf : ContDiffAt ℝ ∞ (f j) w) (hX : w.1 ≠ 0) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ transportKernel h e α v u f y i j) w :=
  (hv.mul ((AxisSourceRegularity.partialX_smooth hf).add
    ((contDiffAt_const.mul hf).div contDiffAt_fst hX))).add
      (hu.mul (AxisSourceRegularity.Z_smooth h (e + slowOrder h j) hf hL))

/-- The transport residual coefficient is smooth off the axis where `L ≠ 0`. -/
theorem transportCoefficient_smoothAt (h e α m : ℝ)
    (v u f source : ℕ → InnerProfile) (n : ℕ) {w : InnerPoint}
    (hv : ∀ j ≤ n, ContDiffAt ℝ ∞ (v j) w)
    (hu : ∀ j ≤ n, ContDiffAt ℝ ∞ (u j) w)
    (hf : ∀ j ≤ n, ContDiffAt ℝ ∞ (f j) w)
    (hs : ContDiffAt ℝ ∞ (source n) w)
    (hX : w.1 ≠ 0) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (transportCoefficient h e α m v u f source n) w := by
  have hx := AxisSourceRegularity.partialX_smooth (hf n le_rfl)
  have hxx := AxisSourceRegularity.partialX_smooth hx
  have hlin : ContDiffAt ℝ ∞
      (fun y ↦ transportLinear y.1 m (fun j ↦ T h (e + slowOrder h j) (f j) y)
        (fun j ↦ partialX (f j) y) (fun j ↦ partialX (partialX (f j)) y)
        (fun j ↦ source j y) n) w :=
    ((AxisSourceRegularity.T_smooth h (e + slowOrder h n) (hf n le_rfl) hL).sub
      (contDiffAt_const.mul ((contDiffAt_fst.mul hxx).add (contDiffAt_const.mul hx)))).add hs
  have hc : ContDiffAt ℝ ∞
      (fun y ↦ convolution (transportKernel h e α v u f y) n) w :=
    ContDiffAt.sum fun ij hij ↦ by
      have := Finset.mem_antidiagonal.mp hij
      exact transportKernel_smoothAt h e α v u f ij.1 ij.2 (hv ij.1 (by omega)) (hu ij.1 (by omega))
        (hf ij.2 (by omega)) hX hL
  have hp : ContDiffAt ℝ ∞
      (fun y ↦ previous (fun j ↦ Z2 h (e + slowOrder h j) (f j) y) n) w := by
    cases n with
    | zero => exact contDiffAt_const
    | succ n =>
      exact AxisSourceRegularity.Z2_smooth h (e + slowOrder h n) (hf n (Nat.le_succ n)) hL
  exact (hlin.add hc).sub hp

/-- Indices of the omitted pressure terms: transport terms and swirl products. -/
abbrev PressureIndex := Sum TailIndex TailIndex

/-- The omitted pressure indices at truncation order `N`. -/
noncomputable def pressureIndices (N : ℕ) : Finset PressureIndex :=
  ((transportIndices N).image Sum.inl) ∪ ((transportIndices N).image Sum.inr)

/-- The power of `q` carried by each omitted pressure term. -/
noncomputable def pressurePower (N : ℕ) (h : ℝ) : PressureIndex → ℝ
  | Sum.inl i => transportPower N h 0 i
  | Sum.inr none => pressureExponent h + slowOrder h (N + 1)
  | Sum.inr (some ij) => pressureExponent h + slowOrder h (ij.1 + ij.2)

/-- The inner profile multiplying each omitted power of `q` in the pressure row (5.5). -/
noncomputable def pressureTerm (N : ℕ) (h C : ℝ) (f : SlowProfiles) : PressureIndex → InnerProfile
  | Sum.inl i => transportTerm N h 0 (-(1 / 2)) f.flux f.axial f.flux i
  | Sum.inr none => omegaCoefficient h f N
  | Sum.inr (some ij) => fun w ↦ -(2 * w.1 * C⁻¹ ^ 2) * (f.phi ij.1 w * f.phi ij.2 w)

/-- The transport and swirl parts of the pressure indices are disjoint. -/
private theorem pressure_indices_disjoint (N : ℕ) :
    Disjoint ((transportIndices N).image (Sum.inl : TailIndex → PressureIndex))
      ((transportIndices N).image Sum.inr) := by
  simp [Finset.disjoint_left]

/-- The omitted pressure terms form a finite sum of monomials in `q`. -/
private theorem pressureTail_eq_finite_monomials (N : ℕ) (q h C : ℝ)
    (f : SlowProfiles) (w : InnerPoint) :
    pressureTail N q h C f w =
      ∑ i ∈ pressureIndices N, q ^ pressurePower N h i * pressureTerm N h C f i w := by
  unfold pressureIndices
  rw [Finset.sum_union (pressure_indices_disjoint N),
    Finset.sum_image (fun _ _ _ _ he ↦ Sum.inl.inj he),
    Finset.sum_image (fun _ _ _ _ he ↦ Sum.inr.inj he)]
  simp only [pressurePower, pressureTerm]
  rw [← transportTail_eq_finite_monomials]
  unfold transportIndices
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ he ↦ Option.some.inj he)]
  simp only []
  unfold pressureTail pairTail
  rw [Finset.mul_sum]
  have he : (∑ x ∈ {ij ∈ pairs N | N < ij.1 + ij.2},
      q ^ (pressureExponent h + slowOrder h (x.1 + x.2)) *
        (-(2 * w.1 * C⁻¹ ^ 2) * (f.phi x.1 w * f.phi x.2 w))) =
      -(∑ x ∈ {ij ∈ pairs N | N < ij.1 + ij.2},
        2 * w.1 * C⁻¹ ^ 2 *
          (q ^ (pressureExponent h + slowOrder h (x.1 + x.2)) * (f.phi x.1 w * f.phi x.2 w))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  ring

/-- Every omitted pressure power is at least the pressure power of order `N + 1`. -/
theorem pressurePower_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    {i : PressureIndex} (hi : i ∈ pressureIndices N) :
    pressureExponent h + slowOrder h (N + 1) ≤ pressurePower N h i := by
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    refine le_trans ?_ (transportPower_lower hh N 0 hi')
    unfold pressureExponent CoordinateAlgebra.A
    linarith
  | inr i =>
    have hi' : i ∈ transportIndices N := by simpa [pressureIndices] using hi
    cases i with
    | none => exact le_rfl
    | some ij =>
      exact add_le_add_right (slowOrder_mono hh ((mem_transportIndices_some N ij).mp hi').2) _

/-- Division by the physical radial energy is converted to a single q
power and an ordinary smooth inner coefficient away from X=0. -/
theorem radialTail_eq_finite_monomials {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (C : ℝ) (f : SlowProfiles) {p : PhysicalPoint} (hp : p.1 < 1)
    (hs : 0 < p.2.1) :
    pressureTail N (SimilarityProfile.q h p) h C f (SimilarityProfile.inner h p) / (2 * p.2.1) =
      ∑ i ∈ pressureIndices N,
        SimilarityProfile.q h p ^ (pressurePower N h i - 1) *
          (pressureTerm N h C f i (SimilarityProfile.inner h p) /
            (2 * (SimilarityProfile.inner h p).1)) := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  have hX := LeadingStress.inner_X_pos hh hh1 hp hs
  rw [pressureTail_eq_finite_monomials, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.rpow_sub hq, Real.rpow_one, ← q_mul_X hh hh1 hp]
  field_simp [hq.ne', hX.ne']

/-- The lowest omitted power is `2 N h - 2`, and it bounds the angular and axial powers from
below. -/
theorem common_tail_power_lower {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    pressureExponent h - 1 + slowOrder h (N + 1) = 2 * (N : ℝ) * h - 2 ∧
    pressureExponent h - 1 + slowOrder h (N + 1) ≤
      angularExponent h - 1 + slowOrder h (N + 1) ∧
    pressureExponent h - 1 + slowOrder h (N + 1) ≤
      axialExponent h - 1 + slowOrder h (N + 1) := by
  simp only [pressureExponent, angularExponent, axialExponent, CoordinateAlgebra.A,
    slowOrder, Nat.cast_add, Nat.cast_one]
  exact ⟨by ring, by linarith, by linarith⟩

/-- The stress order exponent is the axial exponent shifted by the slow order. -/
private theorem orderExponent_eq_axial (h : ℝ) (n : ℕ) :
    SlowStressSupport.orderExponent h n = axialExponent h + slowOrder h n := rfl

/-- The stress order exponent minus `1/2` is the angular exponent shifted by the slow order. -/
private theorem orderExponent_sub_half (h : ℝ) (n : ℕ) :
    SlowStressSupport.orderExponent h n - 1 / 2 = angularExponent h + slowOrder h n := by
  unfold SlowStressSupport.orderExponent angularExponent PositiveAxisSystem.a CoordinateAlgebra.A
  ring

/-- At a positive order, `previous a n = a (n - 1)`. -/
private theorem previous_of_pos (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : previous a n = a (n - 1) := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- The canonical R-coordinate weighted angular residual is exactly the
coefficient used by the finite Cartesian expansion. -/
private theorem angularWeighted_eq_thetaDensity (h C : ℝ) (hC : C ≠ 0)
    (f : SlowProfiles) {n : ℕ} (hn : 0 < n) {w : InnerPoint} (hR : w.1 ≠ 0)
    (hf : ∀ j ≤ n, ContDiffAt ℝ 2 (f.phi j) (radiusPoint w))
    (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    SlowStressSupport.angularWeighted h n (fun j ↦ toRadius (f.flux j))
      (fun j ↦ toRadius (f.axial j)) (fun j ↦ swirlRadius C (f.phi j)) w =
        thetaDensity h C f n w := by
  have hsum : (∑ j ∈ Finset.range (n + 1),
      (w.1 * toRadius (f.flux j) w * partialX (swirlRadius C (f.phi (n-j))) w +
        toRadius (f.flux j) w * swirlRadius C (f.phi (n-j)) w +
        w.1 ^ 2 * toRadius (f.axial j) w *
          SlowStressSupport.axialOp h (SlowStressSupport.orderExponent h (n-j))
            (swirlRadius C (f.phi (n-j))) w)) =
      w.1 ^ 3 / C * convolution
        (transportKernel h (angularExponent h) 1 f.flux f.axial f.phi (radiusPoint w)) n := by
    rw [convolution_eq_positiveAxis]
    unfold PositiveAxisSystem.convolution
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd := (hf (n-j) (Nat.sub_le _ _)).differentiableAt (by norm_num)
    rw [partialX_swirlRadius C hd, axialOp_swirlRadius h _ C hd, orderExponent_sub_half]
    cas [toRadius, swirlRadius, transportKernel, transportPair, radiusPoint]
  unfold SlowStressSupport.angularWeighted
  simp only [show SlowStressSupport.dr = partialX from rfl]
  change w.1 ^ 2 * SlowStressSupport.timeOp h (SlowStressSupport.orderExponent h n)
      (swirlRadius C (f.phi n)) w + _ -
    (w.1 ^ 2 * partialX (partialX (swirlRadius C (f.phi n))) w +
      w.1 * partialX (swirlRadius C (f.phi n)) w - swirlRadius C (f.phi n) w) - _ = _
  rw [hsum, timeOp_swirlRadius h _ C ((hf n le_rfl).differentiableAt (by norm_num)),
    partialXX_swirlRadius C (hf n le_rfl), partialX_swirlRadius C
      ((hf n le_rfl).differentiableAt (by norm_num)),
    axialOp2_swirlRadius h _ C (hf (n-1) (Nat.sub_le _ _)) hL,
    orderExponent_sub_half, orderExponent_sub_half]
  simp only [thetaDensity, angularCoefficient, transportCoefficient, recurrence, transportLinear,
    previous_of_pos _ hn, add_zero]
  simp only [swirlRadius, toRadius, radiusPoint, transportKernel]
  ring

/-- The canonical weighted axial residual uses the same pressure derivative
and preceding viscosity as the finite Cartesian expansion. -/
private theorem axialWeighted_eq_zDensity (h : ℝ) (f : SlowProfiles) {n : ℕ} (hn : 0 < n)
    {w : InnerPoint} (hf : ∀ j ≤ n, ContDiffAt ℝ 2 (f.axial j) (radiusPoint w))
    (hp : DifferentiableAt ℝ (f.pressure n) (radiusPoint w))
    (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    SlowStressSupport.axialWeighted h n (fun j ↦ toRadius (f.flux j))
      (fun j ↦ toRadius (f.axial j)) (toRadius (f.pressure n)) w = zDensity h f n w := by
  have hsum : (∑ j ∈ Finset.range (n+1),
      (toRadius (f.flux j) w * partialX (toRadius (f.axial (n-j))) w +
        w.1 * toRadius (f.axial j) w * SlowStressSupport.axialOp h
          (SlowStressSupport.orderExponent h (n-j)) (toRadius (f.axial (n-j))) w)) =
      w.1 * convolution
        (transportKernel h (axialExponent h) 0 f.flux f.axial f.axial (radiusPoint w)) n := by
    rw [convolution_eq_positiveAxis]
    unfold PositiveAxisSystem.convolution
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd := (hf (n-j) (Nat.sub_le _ _)).differentiableAt (by norm_num)
    rw [partialX_toRadius hd, axialOp_toRadius h _ hd, orderExponent_eq_axial]
    simp only [toRadius, transportKernel, transportPair, zero_mul, zero_div, add_zero]
    ring
  unfold SlowStressSupport.axialWeighted
  simp only [show SlowStressSupport.dr = partialX from rfl]
  change w.1 * SlowStressSupport.timeOp h (SlowStressSupport.orderExponent h n)
      (toRadius (f.axial n)) w + _ + _ -
    (w.1 * partialX (partialX (toRadius (f.axial n))) w +
      partialX (toRadius (f.axial n)) w) - _ = _
  rw [hsum, timeOp_toRadius h _ ((hf n le_rfl).differentiableAt (by norm_num)),
    partialXX_toRadius (hf n le_rfl), partialX_toRadius
      ((hf n le_rfl).differentiableAt (by norm_num)), axialOp_toRadius h _ hp,
    axialOp2_toRadius h _ (hf (n-1) (Nat.sub_le _ _)) hL,
    orderExponent_eq_axial, orderExponent_eq_axial]
  simp only [zDensity, axialCoefficient, transportCoefficient, recurrence, transportLinear,
    previous_of_pos _ hn, axialPressureSource]
  simp only [radiusPoint, transportKernel]
  change _ = w.1 * (T h (axialExponent h + slowOrder h n) (f.axial n) (radiusPoint w) -
    2 * (w.1^2 / 2 * partialX (partialX (f.axial n)) (radiusPoint w) +
      1 * partialX (f.axial n) (radiusPoint w)) +
    Z h (pressureExponent h + slowOrder h n) (f.pressure n) (radiusPoint w) + _ - _)
  simp only [radiusPoint, SlowStressSupport.pressureExponent, pressureExponent,
    PositiveAxisSystem.a, CoordinateAlgebra.A]
  ring

/-- The radial derivative of `toRadius f` vanishes on the axis. -/
private theorem partialX_toRadius_zero {f : InnerProfile} {eta : ℝ}
    (hf : DifferentiableAt ℝ (toRadius f) (0, eta)) : partialX (toRadius f) (0, eta) = 0 := by
  have he : Function.Even (fun R ↦ toRadius f (R, eta)) := fun R ↦ by
    simp [toRadius, radiusPoint]
  exact (LeadingStress.partialX_hasDerivAt hf).deriv.symm.trans
    (PDE.Analysis.odd_deriv_of_even he).map_zero

/-- The primitive source is the canonical conservative density, including
the axis. At the axis the equality uses the radial parity. -/
theorem thetaDensity_eq_angularDensity {S : Set ℝ} (hS : IsOpen S)
    (h C : ℝ) (hC : C ≠ 0) (f : SlowProfiles) {n : ℕ} (hn : 0 < n)
    (hv : ∀ j ≤ n, SlowStressSupport.Smooth S (toRadius (f.flux j)))
    (hu : ∀ j ≤ n, SlowStressSupport.Smooth S (toRadius (f.axial j)))
    (he : ∀ j ≤ n, SlowStressSupport.Smooth S (swirlRadius C (f.phi j)))
    (hf : ∀ w : InnerPoint, w.2 ∈ S → w.1 ≠ 0 → ∀ j ≤ n,
      ContDiffAt ℝ 2 (f.phi j) (radiusPoint w))
    (hL : ∀ eta ∈ S, CoordinateAlgebra.L h eta ≠ 0)
    (hdiv : ∀ w : InnerPoint, w.2 ∈ S → ∀ j ≤ n,
      SlowStressSupport.dr (toRadius (f.flux j)) w =
        -w.1 * SlowStressSupport.axialOp h (SlowStressSupport.orderExponent h j)
          (toRadius (f.axial j)) w) :
    EqOn (thetaDensity h C f n)
      (SlowStressSupport.angularDensity h n (fun j ↦ toRadius (f.flux j))
        (fun j ↦ toRadius (f.axial j)) (fun j ↦ swirlRadius C (f.phi j)))
      (SlowStressSupport.region S) := by
  intro w hw
  rw [← SlowStressSupport.angularWeighted_eq_density hS hv hu he h hw.2 (hdiv w hw.2)]
  by_cases hR : w.1 = 0
  · simp [thetaDensity, SlowStressSupport.angularWeighted, swirlRadius, hR]
  · exact (angularWeighted_eq_thetaDensity h C hC f hn hR (hf w hw.2 hR) (hL w.2 hw.2)).symm

/-- The primitive source of `T_z` is the canonical conservative axial density, including the
axis. -/
theorem zDensity_eq_axialDensity {S : Set ℝ} (hS : IsOpen S)
    (h : ℝ) (f : SlowProfiles) {n : ℕ} (hn : 0 < n)
    (hv : ∀ j ≤ n, SlowStressSupport.Smooth S (toRadius (f.flux j)))
    (hu : ∀ j ≤ n, SlowStressSupport.Smooth S (toRadius (f.axial j)))
    (hp : SlowStressSupport.Smooth S (toRadius (f.pressure n)))
    (hf : ∀ w : InnerPoint, w.2 ∈ S → w.1 ≠ 0 → ∀ j ≤ n,
      ContDiffAt ℝ 2 (f.axial j) (radiusPoint w))
    (hp' : ∀ w : InnerPoint, w.2 ∈ S → w.1 ≠ 0 →
      DifferentiableAt ℝ (f.pressure n) (radiusPoint w))
    (hL : ∀ eta ∈ S, CoordinateAlgebra.L h eta ≠ 0)
    (hdiv : ∀ w : InnerPoint, w.2 ∈ S → ∀ j ≤ n,
      SlowStressSupport.dr (toRadius (f.flux j)) w =
        -w.1 * SlowStressSupport.axialOp h (SlowStressSupport.orderExponent h j)
          (toRadius (f.axial j)) w) :
    EqOn (zDensity h f n)
      (SlowStressSupport.axialDensity h n (fun j ↦ toRadius (f.flux j))
        (fun j ↦ toRadius (f.axial j)) (toRadius (f.pressure n)))
      (SlowStressSupport.region S) := by
  intro w hw
  rw [← SlowStressSupport.axialWeighted_eq_density hS hv hu hp h hw.2 (hdiv w hw.2)]
  by_cases hR : w.1 = 0
  · have hdz : ∀ j ≤ n, SlowStressSupport.dr (toRadius (f.axial j)) w = 0 := by
      intro j hj
      have hw' : w = (0, w.2) := by ext <;> simp [hR]
      rw [hw']
      exact partialX_toRadius_zero (((hu j hj).contDiffAt (x := (0, w.2))
        ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hw.2⟩)).differentiableAt (by simp))
    simp only [zDensity, hR, zero_mul, SlowStressSupport.axialWeighted, add_zero, zero_add,
      sub_zero, hdz n le_rfl]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [hdz (n-j) (Nat.sub_le _ _), mul_zero]
  · exact (axialWeighted_eq_zDensity h f hn (hf w hw.2 hR) (hp' w hw.2 hR) (hL w.2 hw.2)).symm

/-- A function of `X` whose radius form is smooth is smooth at positive `X`. -/
private theorem inner_smoothAt_of_radial {S : Set ℝ} (hS : IsOpen S) {F E : InnerProfile}
    (hF : SlowStressSupport.Smooth S F)
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ S, F (R, eta) = E (R ^ 2 / 2, eta))
    {w : InnerPoint} (hX : 0 < w.1) (heta : w.2 ∈ S) : ContDiffAt ℝ ∞ E w := by
  have hs := fromRadius_smoothAt hX ((hF.contDiffAt
    ((isOpen_univ.prod hS).mem_nhds
      (show (Real.sqrt (2 * w.1), w.2) ∈ SlowStressSupport.region S from
      ⟨mem_univ _, heta⟩))))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioi.prod hS).mem_nhds ⟨hX, heta⟩] with y hy
  have hyX : 0 < y.1 := hy.1
  have hval := hFE (Real.sqrt (2 * y.1)) (Real.sqrt_pos.2 (by positivity)) y.2 hy.2
  rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ two_ne_zero] at hval
  exact hval.symm

/-- The second `z` derivative of a pulled-back profile is the pullback of `Z2`. -/
private theorem deriv_deriv_pullback_z {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : InnerProfile} {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (SimilarityProfile.inner h p)) :
    deriv (deriv (fun z ↦ pullback h b f (p.1, (p.2.1, z)))) p.2.2 =
      pullback h (b - 2 * CoordinateAlgebra.D h) (Z2 h b f) p := by
  have hc : ContinuousAt (fun z : ℝ ↦ (p.1, (p.2.1, z))) p.2.2 :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  have he : deriv (fun z ↦ pullback h b f (p.1, (p.2.1, z))) =ᶠ[𝓝 p.2.2]
      (fun z ↦ pullback h (b - CoordinateAlgebra.D h) (Z h b f) (p.1, (p.2.1, z))) := by
    have hlocal := hc.eventually (SimilarityProfile.eventually_C2_inner hh hh1 hp hf)
    filter_upwards [hlocal] with z hz
    exact (SimilarityProfile.hasDerivAt_pullback_z hh hh1
      (p := (p.1, (p.2.1, z))) hp (hz.differentiableAt (by norm_num))).deriv
  rw [he.deriv_eq]
  have hd := (SimilarityProfile.hasDerivAt_pullback_z hh hh1 hp
    ((SimilarityProfile.Z_smoothAt (b := b) hf
      (SimilarityProfile.L_pos hh hh1 hp).ne').differentiableAt (by norm_num))
    (b := b - CoordinateAlgebra.D h)).deriv
  rwa [show b - CoordinateAlgebra.D h - CoordinateAlgebra.D h =
    b - 2 * CoordinateAlgebra.D h by ring] at hd

/-- At the normalized physical point q=1, the second axial
derivative is exactly the canonical R-coordinate operator. -/
theorem normalized_axial_viscosity {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {F E : InnerProfile} (hF : SlowStressSupport.Smooth (Ioo (-1) 1) F)
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1, F (R, eta) = E (R ^ 2 / 2, eta))
    {eta R : ℝ} (heta : eta ∈ Ioo (-1 : ℝ) 1) (hR : 0 < R) :
    deriv (deriv (RenormalizedHeatMoment.uTheta h E (eta ^ 2) R)) eta =
      SlowStressSupport.axialOp2 h (-CoordinateAlgebra.A h) F (R, eta) := by
  obtain ⟨ht, hq, he⟩ := RenormalizedHeatMoment.normalized_coordinates hh hh1 heta
  let p : PhysicalPoint := (eta ^ 2, (R ^ 2 / 2, eta))
  have hqp : SimilarityProfile.q h p = 1 := hq
  have hep : SimilarityProfile.eta h p = eta := he
  have hip : SimilarityProfile.inner h p = radiusPoint (R, eta) := by
    ext <;> simp [SimilarityProfile.inner, SimilarityProfile.X, hqp, hep, radiusPoint, p]
  have hL : CoordinateAlgebra.L h eta ≠ 0 := hep ▸ (SimilarityProfile.L_pos hh hh1 (p := p) ht).ne'
  have hE := inner_smoothAt_of_radial isOpen_Ioo hF hFE
    (w := radiusPoint (R, eta)) (by dsimp [radiusPoint]; positivity) heta
  have hE2 : ContDiffAt ℝ 2 E (SimilarityProfile.inner h p) :=
    hip ▸ hE.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hg : F =ᶠ[𝓝 (R, eta)] toRadius E := eventually_of_mem
    ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨hR, heta⟩) fun y hy ↦ hFE y.1 hy.1 y.2 hy.2
  rw [show SlowStressSupport.axialOp2 h (-CoordinateAlgebra.A h) F (R, eta) =
      Z2 h (-CoordinateAlgebra.A h) E (radiusPoint (R, eta)) from
    (axialOp_congr_germ h _ (hg.eventuallyEq_nhds.mono fun _ hy ↦ axialOp_congr_germ h _ hy)).trans
      (axialOp2_toRadius h _ (hE.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hL)]
  have hfun : RenormalizedHeatMoment.uTheta h E (eta ^ 2) R =
      fun z ↦ pullback h (-CoordinateAlgebra.A h) E (p.1, (p.2.1, z)) :=
    funext (RenormalizedHeatMoment.uTheta_eq_similarity_pullback h E (eta ^ 2) R)
  rw [hfun, deriv_deriv_pullback_z hh hh1 (p := p) ht hE2]
  simp only [pullback, hqp, hip, Real.one_rpow, one_mul]

end NavierStokes.SlowResidualMatching
