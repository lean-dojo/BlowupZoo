/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

public import NavierStokes.Analysis.Parametric.TorusInverse

/-!
# Torus inversion for smooth finite-dimensional parameter families

A source is a jointly smooth function of a parameter `p ∈ P` and a point `Y` of the unit torus,
periodic in `Y`. Its Fourier coefficients are the unit-square integrals of the slices. A fixed
directional derivative on the torus is inverted on zero-mean sources, as in (8.10) in the proof of
Lemma 8.2 and in Lemma 8.6 (inverting the auxiliary-time derivative on zero-mean functions). The
inverse is a Fourier multiplier of polynomial growth, and every such multiplier maps smooth periodic
families to smooth periodic families, commutes with parameter derivatives and preserves parameter
supports. Mixed jets of the inverse are bounded by jets of the source with explicit constants, and
`nonbarPart` subtracts the torus mean. No output regularity or decay is assumed.

## Main definitions

* `coefficient`, `mean`, `ZeroMean`: Fourier coefficients and torus means of a source.
* `applyMultiplier`, `inverse`: a Fourier multiplier and the directional inverse.
* `JetBound`: bounds on finitely many joint jets.
* `nonbarPart`: the source minus its torus mean.

## Main results

* `inverse_smooth`, `inverse_periodic`: smoothness and periodicity of the inverse.
* `inverse_solves`: the inverse solves `∂_d u = f` for zero-mean sources.
* `inverse_preserves_parameter_support`: parameter supports are preserved.
* `inverse_finiteJets`, `nonbarPart_finiteJets`: jet bounds with explicit constants.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.6 and the multiplier bound (8.10) in the proof of Lemma 8.2, for smooth parameter
  families.
-/

public section

noncomputable section

namespace NavierStokes.SmoothFamilyTorusInverse

open Set Filter MeasureTheory TorusInverse
open scoped Topology ContDiff BigOperators

/-- Points of the family: a parameter and a torus point. -/
abbrev Point (P : Type) := P × Plane
/-- Complex sources on the family. -/
abbrev Source (P : Type) := Point P → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The torus slice of a source at a fixed parameter. -/
@[expose] noncomputable def slice (f : Source P) (p : P) : Plane → ℂ := fun Y ↦ f (p, Y)

/-- Every slice is unit periodic. -/
@[expose] def Periodic (f : Source P) : Prop :=
  ∀ p, SmoothFourierData.UnitPeriodic (slice f p)

/-- The torus Fourier coefficients of the slice at `p`. -/
@[expose] noncomputable def coefficient (f : Source P) (p : P) (k : Frequency) : ℂ :=
  SmoothFourierData.coefficient (slice f p) k

/-- The torus mean of the slice at `p`. -/
@[expose] noncomputable def mean (f : Source P) (p : P) : ℂ := coefficient f p 0
/-- Every slice has torus mean zero. -/
@[expose] def ZeroMean (f : Source P) : Prop := ∀ p, mean f p = 0

/-- The inverse of the directional derivative `d` on each slice, defined on Fourier coefficients. -/
@[expose] noncomputable def inverse (d : Direction) (f : Source P) (z : Point P) : ℂ :=
  directionalInverse d (coefficient f z.1) z.2

/-- The derivative of a source in a fixed direction of `P × Plane`. -/
@[expose] noncomputable def fixedPartial (v : Point P) (f : Source P) (z : Point P) : ℂ :=
  fderiv ℝ f z v

/-- The derivative of a source in a fixed parameter direction. -/
@[expose] noncomputable def parameterPartial (v : P) (f : Source P) : Source P :=
  fixedPartial (v, 0) f

/-- The `n`-th derivative in the first torus direction. -/
noncomputable def torusXJet (n : ℕ) (f : Source P) : Source P :=
  (fixedPartial (0, (1, 0)))^[n] f

/-- The source with the two torus coordinates exchanged. -/
noncomputable def swapTorus (f : Source P) : Source P :=
  fun z ↦ f (z.1, (z.2.2, z.2.1))

/-- Slices of a smooth source are smooth. -/
theorem slice_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (p : P) :
    ContDiff ℝ ∞ (slice f p) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- Fixed directional derivatives of a smooth source are smooth. -/
private theorem fixedPartial_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (v : Point P) :
    ContDiff ℝ ∞ (fixedPartial v f) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right (by simp))

/-- Parameter derivatives of a smooth source are smooth. -/
theorem parameterPartial_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (parameterPartial v f) := fixedPartial_smooth hf (v, 0)

/-- Fixed directional derivatives of a periodic source are periodic. -/
private theorem fixedPartial_periodic {f : Source P} (hp : Periodic f) (v : Point P) :
    Periodic (fixedPartial v f) := by
  intro p Y k
  have he : (fun z : Point P ↦ f (z + (0, ((k.1 : ℝ), (k.2 : ℝ))))) = f := by
    funext z
    change f (z.1 + 0, z.2 + ((k.1 : ℝ), (k.2 : ℝ))) = f (z.1, z.2)
    simpa [slice] using hp z.1 z.2 k
  have hd := congrArg (fun g : Source P ↦ fderiv ℝ g (p, Y)) he
  rw [fderiv_comp_add_right] at hd
  simpa only [slice, fixedPartial, Prod.mk_add_mk, add_zero] using
    congrArg (fun L : Point P →L[ℝ] ℂ ↦ L v) hd

/-- Parameter derivatives of a periodic source are periodic. -/
theorem parameterPartial_periodic {f : Source P} (hp : Periodic f) (v : P) :
    Periodic (parameterPartial v f) := fixedPartial_periodic hp (v, 0)

/-- Torus derivatives of a smooth source are smooth. -/
private theorem torusXJet_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (torusXJet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      rw [torusXJet, Function.iterate_succ_apply']
      exact fixedPartial_smooth ih _

/-- Exchanging the torus coordinates preserves smoothness. -/
private theorem swapTorus_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (swapTorus f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))

/-- The derivative of a slice is the torus part of the joint derivative. -/
private theorem slice_hasFDerivAt {f : Source P} (hf : ContDiff ℝ ∞ f) (p : P) (Y : Plane) :
    HasFDerivAt (slice f p)
      ((fderiv ℝ f (p, Y)).comp (ContinuousLinearMap.inr ℝ P Plane)) Y :=
  ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp Y
    ((hasFDerivAt_const p Y).prodMk (hasFDerivAt_id Y))

/-- Slices commute with torus derivatives. -/
private theorem slice_torusXJet {f : Source P} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : P) :
    slice (torusXJet n f) p = SmoothFourierData.xJet n (slice f p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [torusXJet, Function.iterate_succ_apply', SmoothFourierData.xJet_succ, ← ih]
      funext Y
      exact (congrArg (fun L : Plane →L[ℝ] ℂ ↦ L (1, 0))
        (slice_hasFDerivAt (torusXJet_smooth hf n) p Y).fderiv).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The torus mean is the unit-square integral. -/
theorem mean_eq_integral (f : Source P) (p : P) :
    mean f p = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (p, (x, y)) :=
  SmoothFourierData.coefficient_zero_eq_integral _

/-- The integrand of the `k`-th Fourier coefficient, as a function of the parameter and the torus
point. -/
noncomputable def weightedSource (k : Frequency) (f : Source P) (q : (P × ℝ) × ℝ) : ℂ :=
  SmoothFourierData.kernel k (q.2, q.1.2) * f (q.1.1, (q.2, q.1.2))

/-- The Fourier integrand is smooth. -/
private theorem weightedSource_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (k : Frequency) :
    ContDiff ℝ ∞ (weightedSource k f) :=
  ((ParametricTorusInverse.kernel_smooth k).comp
    (contDiff_snd.prodMk contDiff_fst.snd)).mul
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))

/-- Each Fourier coefficient is smooth in the parameter. -/
theorem coefficient_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (k : Frequency) :
    ContDiff ℝ ∞ (fun p ↦ coefficient f p k) := by
  have hi := PDE.Analysis.contDiff_intervalIntegral (weightedSource_smooth hf k) 0 1
  have ho := PDE.Analysis.contDiff_intervalIntegral hi 0 1
  simpa only [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral,
    weightedSource, slice] using ho

/-- Restricting the family to a line only changes its external
parameter. It leaves every torus Fourier integral unchanged. -/
noncomputable def lineSource (f : Source P) (p v : P) : ParametricTorusInverse.Source :=
  fun z ↦ f (p + z.1 • v, z.2)

/-- The restriction to a line is smooth. -/
private theorem lineSource_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) (p v : P) :
    ContDiff ℝ ∞ (lineSource f p v) :=
  hf.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)

/-- Restriction to a line commutes with the parameter derivative along the line. -/
private theorem parameterPartial_lineSource {f : Source P} (hf : ContDiff ℝ ∞ f) (p v : P) :
    ParametricTorusInverse.parameterPartial (lineSource f p v) =
      lineSource (parameterPartial v f) p v := by
  funext z
  have hd : HasDerivAt (fun t : ℝ ↦ f (p + t • v, z.2))
      (parameterPartial v f (p + z.1 • v, z.2)) z.1 := by
    apply ((hf.differentiable (by simp)) (p + z.1 • v, z.2)).hasFDerivAt.comp_hasDerivAt z.1
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id z.1).smul_const v |>.const_add p).prodMk
        (hasDerivAt_const z.1 z.2))
  exact (ParametricTorusInverse.parameter_slice_hasDerivAt
    (lineSource_smooth hf p v) z.1 z.2).unique hd

/-- The derivative of a Fourier coefficient is the coefficient of the parameter derivative. -/
private theorem coefficient_fderiv_apply {f : Source P} (hf : ContDiff ℝ ∞ f)
    (k : Frequency) (p v : P) :
    fderiv ℝ (fun q ↦ coefficient f q k) p v =
      coefficient (parameterPartial v f) p k := by
  have hline : HasFDerivAt (fun q ↦ coefficient f q k)
      (fderiv ℝ (fun q ↦ coefficient f q k) p) p :=
    ((coefficient_smooth hf k).differentiable (by simp) p).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ coefficient f (p + t • v) k)
      (fderiv ℝ (fun q ↦ coefficient f q k) p v) 0 := by
    apply hline.comp_hasDerivAt_of_eq (0 : ℝ)
    · simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    · simp
  have hs := ParametricTorusInverse.coefficient_hasDerivAt (lineSource_smooth hf p v) k 0
  rw [parameterPartial_lineSource hf p v] at hs
  change HasDerivAt (fun t : ℝ ↦ coefficient f (p + t • v) k)
    (coefficient (parameterPartial v f) (p + (0 : ℝ) • v) k) 0 at hs
  simpa only [zero_smul, add_zero] using hd.unique hs

/-- Parameter derivatives preserve zero mean. -/
theorem parameterPartial_zeroMean {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hm : ZeroMean f) (v : P) : ZeroMean (parameterPartial v f) := by
  intro p
  have he : (fun q ↦ coefficient f q 0) = fun _ ↦ (0 : ℂ) := funext hm
  rw [mean]
  simpa [he] using (coefficient_fderiv_apply hf 0 p v).symm

/-- Fourier coefficients decay like `weight k ^ (-n)` uniformly on compact parameter sets. -/
private theorem exists_uniform_coefficient_bound {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) (n : ℕ) {K : Set P} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k,
      weight k ^ n * ‖coefficient f p k‖ ≤ C := by
  let T : Set (Point P) := K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hT : IsCompact T := hK.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C₀, h₀⟩ := hT.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C₁, h₁⟩ := hT.exists_bound_of_continuousOn
    (torusXJet_smooth hf n).continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := hT.exists_bound_of_continuousOn
    (torusXJet_smooth (swapTorus_smooth hf) n).continuous.continuousOn
  let C := max 0 (max C₀ (max C₁ C₂))
  have hC : 0 ≤ C := le_max_left _ _
  have hC₀ : C₀ ≤ C := by simp [C]
  have hC₁ : C₁ ≤ C := by simp [C]
  have hC₂ : C₂ ≤ C := by simp [C]
  refine ⟨3 ^ n * C, mul_nonneg (by positivity) hC, fun p hparam k ↦ ?_⟩
  apply SmoothFourierData.coefficient_polynomial_bound (slice_smooth hf p) (hp p) n
  · intro x hx y hy
    exact (h₀ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₀
  · intro x hx y hy
    rw [← slice_torusXJet hf n p]
    exact (h₁ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₁
  · intro x hx y hy
    change ‖SmoothFourierData.xJet n (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) n p]
    exact (h₂ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₂

open ParametricTorusInverse (PolynomialGrowth)

/-- The Fourier multiplier `m` applied to each slice. -/
noncomputable def applyMultiplier (m : Frequency → ℂ) (f : Source P) (z : Point P) : ℂ :=
  series (fun k ↦ m k * coefficient f z.1 k) z.2

/-- Multiplied coefficients of a smooth periodic source decay rapidly. -/
private theorem multiplied_coeff_rapid {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (p : P) :
    Rapid (fun k ↦ m k * coefficient f p k) :=
  hm.rapid_mul (SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p))

/-- Uniform rapid decay of the multiplied coefficients on compact parameter sets. -/
private theorem uniform_multiplied_coeff_bound {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {K : Set P} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k,
      ‖m k * coefficient f p k‖ ≤ C * (weight k ^ 4)⁻¹ := by
  obtain ⟨s, M, hM, hm⟩ := hm
  obtain ⟨B, hB, hb⟩ := exists_uniform_coefficient_bound hf hp (s + 4) hK
  exact ⟨M * B, mul_nonneg hM hB,
    fun p hp k ↦ ParametricTorusInverse.multiplied_coeff_bound hM hm (hb p hp) k⟩

section JetNorms

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Jets of a directional derivative are bounded by `‖v‖` times the next jet. -/
private theorem norm_jet_partial {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ f x v) z‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖ := by
  simpa only [norm_iteratedFDeriv_fderiv] using
    (norm_iteratedFDeriv_clm_apply_const
      (hf.fderiv_right (by simp)).contDiffAt (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)
      (c := v) (x := z))

/-- Jets of a sum are bounded by the sum of the jets. -/
private theorem norm_jet_add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x + g x) z‖ ≤
      ‖iteratedFDeriv ℝ n f z‖ + ‖iteratedFDeriv ℝ n g z‖ := by
  change ‖iteratedFDeriv ℝ n (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    (hg.of_le (by exact_mod_cast le_top)).contDiffAt]
  exact norm_add_le _ _

/-- Jets of a finite sum are bounded by the sum of the jets. -/
private theorem norm_jet_sum {ι : Type} [Fintype ι] {f : ι → E → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (n : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ n (fun x ↦ ∑ i, f i x) z‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ n (f i) z‖ := by
  have he := iteratedFDeriv_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
    (hf i).of_le (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top))
  rw [he]
  simpa only [Finset.sum_apply] using norm_sum_le Finset.univ (fun i ↦ iteratedFDeriv ℝ n (f i) z)

/-- The `n`-fold derivative in the fixed direction `v`. -/
noncomputable def repeatPartial (v : E) (n : ℕ) (f : E → F) : E → F :=
  (fun g x ↦ fderiv ℝ g x v)^[n] f

/-- The `n`-fold directional derivative is bounded by `‖v‖ ^ n` times the `n`-th jet. -/
private theorem norm_repeatPartial {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v : E) (n : ℕ) (z : E) :
    ‖repeatPartial v n f z‖ ≤ ‖v‖ ^ n * ‖iteratedFDeriv ℝ n f z‖ := by
  induction n generalizing f with
  | zero => simp [repeatPartial]
  | succ n ih =>
      rw [repeatPartial, Function.iterate_succ_apply]
      have hp : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) :=
        (ContinuousLinearMap.apply ℝ F v).contDiff.comp (hf.fderiv_right (by simp))
      calc
        _ ≤ ‖v‖ ^ n * ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ f x v) z‖ := ih hp
        _ ≤ ‖v‖ ^ n * (‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖) :=
          mul_le_mul_of_nonneg_left (norm_jet_partial hf v n z) (by positivity)
        _ = _ := by rw [pow_succ]; ring

end JetNorms

section FiniteDimensional

variable [FiniteDimensional ℝ P]

/-- The index type of the chosen basis of `P`. -/
abbrev BasisIndex (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  Fin (Module.finrank ℝ P)

/-- The chosen finite basis of `P`. -/
noncomputable def parameterBasis : Module.Basis (BasisIndex P) ℝ P := Module.finBasis ℝ P
/-- The coordinate functionals of the chosen basis. -/
noncomputable def parameterCoord (i : BasisIndex P) : P →L[ℝ] ℝ :=
  ((parameterBasis (P := P)).coord i).toContinuousLinearMap

/-- The functional `v ↦ coord_i(v.1) • c`. -/
noncomputable def parameterLift (i : BasisIndex P) : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (Point P) ℂ
    ((parameterCoord i).comp (ContinuousLinearMap.fst ℝ P Plane))

/-- The functional `v ↦ v.2.1 • c`. -/
noncomputable def torusLiftX : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (Point P) ℂ
    (dx.comp (ContinuousLinearMap.snd ℝ P Plane))

/-- The functional `v ↦ v.2.2 • c`. -/
noncomputable def torusLiftY : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (Point P) ℂ
    (dy.comp (ContinuousLinearMap.snd ℝ P Plane))

/-- Values of `parameterLift`. -/
@[simp] theorem parameterLift_apply (i : BasisIndex P) (c : ℂ) (v : Point P) :
    parameterLift i c v = parameterCoord i v.1 • c := by rfl

omit [FiniteDimensional ℝ P] in
/-- Values of `torusLiftX`. -/
@[simp] theorem torusLiftX_apply (c : ℂ) (v : Point P) :
    torusLiftX c v = v.2.1 • c := by rfl

omit [FiniteDimensional ℝ P] in
/-- Values of `torusLiftY`. -/
@[simp] theorem torusLiftY_apply (c : ℂ) (v : Point P) :
    torusLiftY c v = v.2.2 • c := by rfl

/-- A continuous linear functional on `P` expands in the chosen basis. -/
private theorem clm_parameter_expansion (L : P →L[ℝ] ℂ) (v : P) :
    L v = ∑ i : BasisIndex P, parameterCoord i v • L (parameterBasis i) := by
  conv_lhs => rw [← (parameterBasis (P := P)).sum_repr v]
  simp only [map_sum, map_smul, parameterCoord, Module.Basis.coord_apply,
    LinearMap.coe_toContinuousLinearMap']

/-- The joint derivative of the `k`-th term of the multiplier series. -/
noncomputable def multiplierTermDerivative (m : Frequency → ℂ) (f : Source P)
    (k : Frequency) (z : Point P) : Point P →L[ℝ] ℂ :=
  (∑ i : BasisIndex P, parameterLift i
    (m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k * mode k z.2)) +
  torusLiftX (derivX m k * coefficient f z.1 k * mode k z.2) +
  torusLiftY (derivY m k * coefficient f z.1 k * mode k z.2)

/-- The `k`-th term of the multiplier series has derivative `multiplierTermDerivative`. -/
private theorem hasFDerivAt_multiplierTerm {f : Source P} (hf : ContDiff ℝ ∞ f)
    (m : Frequency → ℂ) (k : Frequency) (z : Point P) :
    HasFDerivAt (fun w : Point P ↦ m k * coefficient f w.1 k * mode k w.2)
      (multiplierTermDerivative m f k z) z := by
  let L := fderiv ℝ (fun q ↦ coefficient f q k) z.1
  have hc : HasFDerivAt (fun w : Point P ↦ coefficient f w.1 k)
      (L.comp (ContinuousLinearMap.fst ℝ P Plane)) z :=
    (((coefficient_smooth hf k).differentiable (by simp) z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst))
  have he : HasFDerivAt (fun w : Point P ↦ mode k w.2)
      (mode k z.2 • ((phase k).comp (ContinuousLinearMap.snd ℝ P Plane))) z :=
    ((phase k).hasFDerivAt.comp z (hasFDerivAt_snd)).cexp
  have hd : multiplierTermDerivative m f k z =
      (m k * coefficient f z.1 k) •
        (mode k z.2 • ((phase k).comp (ContinuousLinearMap.snd ℝ P Plane))) +
      mode k z.2 • (m k • (L.comp (ContinuousLinearMap.fst ℝ P Plane))) := by
    apply ContinuousLinearMap.ext
    intro v
    have hs : (∑ i : BasisIndex P, parameterCoord i v.1 •
        (m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k * mode k z.2)) =
        mode k z.2 * (m k * L v.1) := by
      rw [clm_parameter_expansion L v.1]
      simp_rw [show ∀ i : BasisIndex P, L (parameterBasis i) =
        coefficient (parameterPartial (parameterBasis i) f) z.1 k from
          fun _ ↦ coefficient_fderiv_apply hf k z.1 _, Complex.real_smul]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [multiplierTermDerivative, _root_.add_apply,
      _root_.sum_apply, parameterLift_apply, torusLiftX_apply, torusLiftY_apply]
    rw [hs]
    change mode k z.2 * (m k * L v.1) +
        v.2.1 • (freqX k * m k * coefficient f z.1 k * mode k z.2) +
        v.2.2 • (freqY k * m k * coefficient f z.1 k * mode k z.2) =
      (m k * coefficient f z.1 k) •
        (mode k z.2 • (v.2.1 • freqX k + v.2.2 • freqY k)) +
      mode k z.2 • (m k • L v.1)
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  rw [hd]
  exact (hc.const_mul (m k)).mul he

/-- A bound on the derivative of the `k`-th term. -/
private theorem norm_multiplierTermDerivative_le (m : Frequency → ℂ) (f : Source P)
    (k : Frequency) (z : Point P) :
    ‖multiplierTermDerivative m f k z‖ ≤
      (∑ i : BasisIndex P, ‖parameterLift i‖ *
        ‖m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k‖) +
      ‖torusLiftX (P := P)‖ * ‖derivX m k * coefficient f z.1 k‖ +
      ‖torusLiftY (P := P)‖ * ‖derivY m k * coefficient f z.1 k‖ := by
  unfold multiplierTermDerivative
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) ?_)) ?_) <;>
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp only [norm_mul, norm_mode, mul_one])

/-- The term derivatives are uniformly summable on compact parameter sets. -/
private theorem uniform_multiplierDerivative_bound {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {K : Set P} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Point P, z.1 ∈ K → ∀ k,
      ‖multiplierTermDerivative m f k z‖ ≤ C * (weight k ^ 4)⁻¹ := by
  have hparam := fun i : BasisIndex P ↦ uniform_multiplied_coeff_bound hm
    (parameterPartial_smooth hf (parameterBasis i))
    (parameterPartial_periodic hp (parameterBasis i)) hK
  choose CP hCP hP using hparam
  obtain ⟨CX, hCX, hX⟩ := uniform_multiplied_coeff_bound hm.mulX hf hp hK
  obtain ⟨CY, hCY, hY⟩ := uniform_multiplied_coeff_bound hm.mulY hf hp hK
  have hsum : 0 ≤ ∑ i : BasisIndex P, ‖parameterLift i‖ * CP i :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg (parameterLift i)) (hCP i))
  refine ⟨(∑ i : BasisIndex P, ‖parameterLift i‖ * CP i) +
    ‖torusLiftX (P := P)‖ * CX + ‖torusLiftY (P := P)‖ * CY, by positivity, ?_⟩
  intro z hz k
  apply (norm_multiplierTermDerivative_le m f k z).trans
  calc
    _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ * (CP i * (weight k ^ 4)⁻¹)) +
        ‖torusLiftX (P := P)‖ * (CX * (weight k ^ 4)⁻¹) +
        ‖torusLiftY (P := P)‖ * (CY * (weight k ^ 4)⁻¹) := by
      gcongr with i
      · exact hP i z.1 hz k
      · exact hX z.1 hz k
      · exact hY z.1 hz k
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul]; ring

/-- The multiplier series can be differentiated term by term. -/
private theorem hasFDerivAt_applyMultiplier {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (z : Point P) :
    HasFDerivAt (applyMultiplier m f) (∑' k, multiplierTermDerivative m f k z) z := by
  obtain ⟨C, _, hb⟩ := uniform_multiplierDerivative_bound hm hf hp
    (isCompact_closedBall z.1 (1 : ℝ))
  have hs := SmoothFourierData.summable_weight_inv_four.mul_left C
  have hbox : ∀ w ∈ Metric.ball z 1, w.1 ∈ Metric.closedBall z.1 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_fst_le (w - z)).trans (le_of_lt (by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hw))
  exact hasFDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
    (convex_ball z (1 : ℝ)).isPreconnected
    (fun k w _ ↦ hasFDerivAt_multiplierTerm hf m k w)
    (fun k w hw ↦ hb w (hbox w hw) k)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (summable_terms (multiplied_coeff_rapid hm hf hp z.1) z.2)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))

/-- The derivative of `applyMultiplier` in terms of multipliers of the derivatives. -/
private theorem fderiv_applyMultiplier {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (z : Point P) :
    fderiv ℝ (applyMultiplier m f) z =
      (∑ i : BasisIndex P, parameterLift i
        (applyMultiplier m (parameterPartial (parameterBasis i) f) z)) +
      torusLiftX (applyMultiplier (derivX m) f z) +
      torusLiftY (applyMultiplier (derivY m) f z) := by
  have hP := fun i : BasisIndex P ↦ summable_terms (multiplied_coeff_rapid hm
    (parameterPartial_smooth hf (parameterBasis i))
    (parameterPartial_periodic hp (parameterBasis i)) z.1) z.2
  have hLP := fun i : BasisIndex P ↦ (parameterLift i).summable (hP i)
  have hX := summable_terms (multiplied_coeff_rapid hm.mulX hf hp z.1) z.2
  have hY := summable_terms (multiplied_coeff_rapid hm.mulY hf hp z.1) z.2
  rw [(hasFDerivAt_applyMultiplier hm hf hp z).fderiv]
  simp only [multiplierTermDerivative]
  rw [Summable.tsum_add ((summable_sum fun i _ ↦ hLP i).add
      ((torusLiftX (P := P)).summable hX)) ((torusLiftY (P := P)).summable hY),
    Summable.tsum_add (summable_sum fun i _ ↦ hLP i) ((torusLiftX (P := P)).summable hX),
    Summable.tsum_finsetSum (fun i _ ↦ hLP i)]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    exact ((parameterLift i).map_tsum (hP i)).symm
  · exact ((torusLiftX (P := P)).map_tsum hX).symm
  · exact ((torusLiftY (P := P)).map_tsum hY).symm

/-- `applyMultiplier` gives `C^n` sources for every finite `n`. -/
private theorem applyMultiplier_smooth_nat (n : ℕ) {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ContDiff ℝ n (applyMultiplier m f) := by
  induction n generalizing m f with
  | zero =>
      exact contDiff_zero.mpr (show Differentiable ℝ (applyMultiplier m f) from
        fun z ↦ (hasFDerivAt_applyMultiplier hm hf hp z).differentiableAt).continuous
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
        contDiff_succ_iff_fderiv]
      refine ⟨fun z ↦ (hasFDerivAt_applyMultiplier hm hf hp z).differentiableAt, by simp, ?_⟩
      rw [funext (fderiv_applyMultiplier hm hf hp)]
      exact ((ContDiff.sum fun i _ ↦ (parameterLift i).contDiff.comp
          (ih hm (parameterPartial_smooth hf _) (parameterPartial_periodic hp _))).add
        ((torusLiftX (P := P)).contDiff.comp (ih hm.mulX hf hp))).add
        ((torusLiftY (P := P)).contDiff.comp (ih hm.mulY hf hp))

/-- `applyMultiplier` gives smooth sources. -/
private theorem applyMultiplier_smooth {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ContDiff ℝ ∞ (applyMultiplier m f) :=
  contDiff_infty.mpr (fun n ↦ applyMultiplier_smooth_nat n hm hf hp)

/-- The torus inverse of a smooth periodic source is smooth. -/
theorem inverse_smooth (d : Direction) {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ContDiff ℝ ∞ (inverse d f) :=
  applyMultiplier_smooth (ParametricTorusInverse.inverseMultiplier_growth d) hf hp

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The torus inverse is periodic. -/
theorem inverse_periodic (d : Direction) (f : Source P) : Periodic (inverse d f) := by
  intro p Y k
  exact directionalInverse_periodic d (coefficient f p) Y k.1 k.2

omit [FiniteDimensional ℝ P] in
/-- The mean of a multiplied source is `m 0` times the mean. -/
private theorem mean_applyMultiplier {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (p : P) :
    mean (applyMultiplier m f) p = m 0 * mean f p := by
  have ha := multiplied_coeff_rapid hm hf hp p
  let g : C(Torus, ℂ) :=
    ⟨torusSeries (fun k ↦ m k * coefficient f p k), continuous_torusSeries ha⟩
  have hg : SmoothFourierData.torusLift g = slice (applyMultiplier m f) p := by
    funext Y
    exact (series_eq_torusSeries (fun k ↦ m k * coefficient f p k) Y).symm
  change SmoothFourierData.coefficient (slice (applyMultiplier m f) p) 0 = _
  rw [← hg, SmoothFourierData.coefficient_zero_eq_mean]
  exact integral_torusSeries ha

omit [FiniteDimensional ℝ P] in
/-- The torus inverse has zero mean. -/
theorem inverse_zeroMean (d : Direction) {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ZeroMean (inverse d f) := by
  intro p
  change mean (applyMultiplier (multiplier d) f) p = 0
  rw [mean_applyMultiplier (ParametricTorusInverse.inverseMultiplier_growth d) hf hp p]
  simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, zero_mul]

/-- The torus derivative in direction `d`. -/
@[expose] noncomputable def directionalPartial (d : Direction) (f : Source P) (z : Point P) : ℂ :=
  fderiv ℝ f z (0, vector d)

/-- The torus inverse solves `∂_d u = f` for zero-mean sources. -/
theorem inverse_solves (d : Direction) {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) (hm : ZeroMean f) : directionalPartial d (inverse d f) = f := by
  funext z
  have hz := SmoothFourierData.inverse_solves_smooth_periodic d
    (slice_smooth hf z.1) (hp z.1) (by
      change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (z.1, (x, y))) = 0
      rw [← mean_eq_integral]
      exact hm z.1) z.2
  have hd := congrArg (fun L : Plane →L[ℝ] ℂ ↦ L (vector d))
    (slice_hasFDerivAt (inverse_smooth d hf hp) z.1 z.2).fderiv
  exact hd.symm.trans hz

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The torus inverse vanishes at parameters where the source vanishes. -/
theorem inverse_preserves_parameter_support (d : Direction) (f : Source P) (S : Set P)
    (hs : ∀ p, p ∉ S → ∀ Y, f (p, Y) = 0) :
    ∀ p, p ∉ S → ∀ Y, inverse d f (p, Y) = 0 := by
  apply TorusInverse.inverse_preserves_parameter_support d (coefficient f) S
  intro p hp k
  simp only [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral, slice,
    hs p hp, mul_zero, intervalIntegral.integral_zero]

/-- A prefix of full joint Fréchet-jet bounds on a parameter set.
The torus argument ranges over the whole universal cover. -/
@[expose] def JetBound (f : Source P) (S : Set P) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ≤ n, ∀ p ∈ S, ∀ Y, ‖iteratedFDeriv ℝ j f (p, Y)‖ ≤ C

omit [FiniteDimensional ℝ P] in
/-- A jet bound of order `n` gives one of every lower order. -/
private theorem JetBound.mono_order {f : Source P} {S : Set P} {n m : ℕ} {C : ℝ}
    (h : JetBound f S n C) (hm : m ≤ n) : JetBound f S m C :=
  fun j hj ↦ h j (hj.trans hm)

omit [FiniteDimensional ℝ P] in
/-- A jet bound of order `n + 1` gives one of order `n` for a fixed directional derivative, with
constant `‖v‖ * C`. -/
private theorem JetBound.fixedPartial {f : Source P} (hf : ContDiff ℝ ∞ f)
    {S : Set P} {n : ℕ} {C : ℝ} (h : JetBound f S (n + 1) C) (v : Point P) :
    JetBound (fixedPartial v f) S n (‖v‖ * C) := by
  intro j hj p hp Y
  exact (norm_jet_partial hf v j (p, Y)).trans
    (mul_le_mul_of_nonneg_left (h (j + 1) (Nat.add_le_add_right hj 1) p hp Y)
      (norm_nonneg _))

omit [FiniteDimensional ℝ P] in
/-- The torus derivative is bounded by the full jet. -/
private theorem norm_torusXJet_le {f : Source P} (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : Point P) :
    ‖torusXJet n f z‖ ≤ ‖iteratedFDeriv ℝ n f z‖ := by
  have h := norm_repeatPartial hf (0, (1, 0)) n z
  simp only [Prod.norm_def, norm_zero, norm_one, zero_le_one, sup_of_le_left, sup_of_le_right,
    one_pow, one_mul] at h
  exact h

omit [FiniteDimensional ℝ P] in
/-- Exchanging torus coordinates preserves jet norms. -/
private theorem norm_jet_swapTorus (f : Source P) (n : ℕ) (z : Point P) :
    ‖iteratedFDeriv ℝ n (swapTorus f) z‖ =
      ‖iteratedFDeriv ℝ n f (z.1, (z.2.2, z.2.1))‖ := by
  let e : Point P ≃ₗᵢ[ℝ] Point P :=
    { toLinearEquiv := (LinearEquiv.refl ℝ P).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
      norm_map' := fun z ↦ by
        change max ‖z.1‖ (max ‖z.2.2‖ ‖z.2.1‖) = max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
        rw [max_comm ‖z.2.2‖ ‖z.2.1‖] }
  exact e.norm_iteratedFDeriv_comp_right f z n

omit [FiniteDimensional ℝ P] in
/-- A jet bound of order `l + 4` gives decay of the Fourier coefficients. -/
private theorem coefficient_moment_bound {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (l : ℕ) {C : ℝ} (h : JetBound f S (l + 4) C)
    (p : P) (hps : p ∈ S) :
    coeffSeminorm l (coefficient f p) ≤
      (3 ^ (l + 4) * C) * ∑' k : Frequency, (weight k ^ 4)⁻¹ := by
  apply SmoothFourierData.coefficient_seminorm_bound (slice_smooth hf p) (hp p) l
  · intro x _ y _
    simpa only [slice, norm_iteratedFDeriv_zero] using h 0 (by omega) p hps (x, y)
  · intro x _ y _
    rw [← slice_torusXJet hf (l + 4) p]
    exact (norm_torusXJet_le hf (l + 4) (p, (x, y))).trans
      (h (l + 4) le_rfl p hps (x, y))
  · intro x _ y _
    change ‖SmoothFourierData.xJet (l + 4) (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) (l + 4) p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) (l + 4) (p, (x, y))).trans
    rw [norm_jet_swapTorus]
    exact h (l + 4) le_rfl p hps (y, x)

/-- The constants in the jet bounds for `applyMultiplier`, defined by recursion on the jet order. -/
noncomputable def multiplierJetConstant : ℕ → ℕ → ℝ
  | 0, l => 3 ^ (l + 4) * ∑' k : Frequency, (weight k ^ 4)⁻¹
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        multiplierJetConstant n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        multiplierJetConstant n (l + 1)

/-- The multiplier jet constants are nonnegative. -/
private theorem multiplierJetConstant_nonneg (n l : ℕ) :
    0 ≤ multiplierJetConstant (P := P) n l := by
  induction n generalizing l with
  | zero => unfold multiplierJetConstant; positivity
  | succ n ih =>
      rw [multiplierJetConstant]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

/-- The loss l+4 comes only from the order-l multiplier and the summable
two-dimensional lattice majorant; it does not grow with jet order. -/
private theorem norm_jet_applyMultiplier_le (n l : ℕ) {m : Frequency → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, ‖m k‖ ≤ B * weight k ^ l)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 4) C)
    (p : P) (hps : p ∈ S) (Y : Plane) :
    ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
      multiplierJetConstant (P := P) n l * B * C := by
  have hmg : PolynomialGrowth m := ⟨l, B, hB, hm⟩
  induction n generalizing l m B f C with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have ha := SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p)
      have hb : coeffSeminorm 0 (fun k ↦ m k * coefficient f p k) ≤
          B * coeffSeminorm l (coefficient f p) := by
        have hb' : ∀ k, ‖m k * coefficient f p k‖ ≤
            B * (weight k ^ l * ‖coefficient f p k‖) := by
          intro k
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (by ring)
        have hh := (multiplied_coeff_rapid hmg hf hp p).summable_norm.tsum_le_tsum hb'
          ((ha l).mul_left B)
        simpa only [coeffSeminorm, pow_zero, one_mul, tsum_mul_left] using hh
      calc
        _ ≤ coeffSeminorm 0 (fun k ↦ m k * coefficient f p k) :=
          norm_series_le Y
        _ ≤ B * coeffSeminorm l (coefficient f p) := hb
        _ ≤ B * ((3 ^ (l + 4) * C) * ∑' k : Frequency, (weight k ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (coefficient_moment_bound hf hp l (by simpa only [zero_add] using h) p hps) hB
        _ = _ := by simp only [multiplierJetConstant]; ring
  | succ n ih =>
      let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
      have hG : ∀ i : BasisIndex P, ContDiff ℝ ∞ (G i) :=
        fun i ↦ parameterPartial_smooth hf _
      have hPG : ∀ i : BasisIndex P, Periodic (G i) :=
        fun i ↦ parameterPartial_periodic hp _
      have hGb : ∀ i : BasisIndex P,
          ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
            multiplierJetConstant (P := P) n l * B *
              (‖(parameterBasis i, (0 : Plane))‖ * C) := by
        intro i
        apply ih l hB hm (hG i) (hPG i) (mul_nonneg (norm_nonneg _) hC)
        · have hi := h.fixedPartial hf (parameterBasis i, (0 : Plane))
          convert! hi using 1
          omega
        · exact hmg
      have hmxy {q : Frequency → ℂ} (hq : ∀ k, ‖q k‖ ≤ ‖omega‖ * weight k) (k : Frequency) :
          ‖q k * m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) :=
        (norm_mul_le _ _).trans ((mul_le_mul (hq k) (hm k) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (weight_pos k).le)).trans_eq (by ring))
      have hbshift : JetBound f S (n + (l + 1) + 4) C := by grind
      have hx := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (hmxy norm_freqX_le) hf hp hC hbshift
        hmg.mulX
      have hy := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (hmxy norm_freqY_le) hf hp hC hbshift
        hmg.mulY
      have hLS (i : BasisIndex P) : ContDiff ℝ ∞
          (fun z : Point P ↦ parameterLift i (applyMultiplier m (G i) z)) :=
        (parameterLift i).contDiff.comp (applyMultiplier_smooth hmg (hG i) (hPG i))
      have hLSum := ContDiff.sum (fun i (_ : i ∈ (Finset.univ : Finset (BasisIndex P))) ↦ hLS i)
      have hLX : ContDiff ℝ ∞
          (fun z : Point P ↦ torusLiftX (P := P) (applyMultiplier (derivX m) f z)) :=
        (torusLiftX (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulX hf hp)
      have hLY : ContDiff ℝ ∞
          (fun z : Point P ↦ torusLiftY (P := P) (applyMultiplier (derivY m) f z)) :=
        (torusLiftY (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulY hf hp)
      have he : fderiv ℝ (applyMultiplier m f) = fun z : Point P ↦
          (∑ i : BasisIndex P, parameterLift i (applyMultiplier m (G i) z)) +
          torusLiftX (P := P) (applyMultiplier (derivX m) f z) +
          torusLiftY (P := P) (applyMultiplier (derivY m) f z) :=
        funext (fderiv_applyMultiplier hmg hf hp)
      rw [← norm_iteratedFDeriv_fderiv, he]
      apply (norm_jet_add (hLSum.add hLX) hLY n (p, Y)).trans
      apply (add_le_add_left (norm_jet_add hLSum hLX n (p, Y)) _).trans
      apply (add_le_add_left (add_le_add_left (norm_jet_sum hLS n (p, Y)) _) _).trans
      calc
        _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (multiplierJetConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) +
            ‖torusLiftX (P := P)‖ *
              (multiplierJetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) +
            ‖torusLiftY (P := P)‖ *
              (multiplierJetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
          gcongr with i
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg (hG i) (hPG i)).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hGb i)
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg.mulX hf hp).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hx)
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg.mulY hf hp).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hy)
        _ = _ := by
          have hs : (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (multiplierJetConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) =
              (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                multiplierJetConstant (P := P) n l * B * C := by
            simp only [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [multiplierJetConstant, hs]
          ring

/-- Jet bounds for a multiplier bounded by `B * weight k ^ l`, with a constant independent of the
multiplier. -/
private theorem applyMultiplier_finiteJets (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k, ‖m k‖ ≤ B * weight k ^ l) →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 4) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), multiplierJetConstant (P := P) j l
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ ↦ multiplierJetConstant_nonneg j l)
  refine ⟨K, hK, fun m B hB hm f S C hf hp hC h j hj p hps Y ↦ ?_⟩
  apply (norm_jet_applyMultiplier_le j l hB hm hf hp hC
    (h.mono_order (by omega)) p hps Y).trans
  have hjK : multiplierJetConstant (P := P) j l ≤ K :=
    Finset.single_le_sum (fun k _ ↦ multiplierJetConstant_nonneg k l)
      (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjK hB) hC

/-- Uniform full-tensor bound with five torus derivatives lost. The
constant is chosen before the source, parameter set, or input bound. -/
theorem inverse_finiteJets (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 5) C → JetBound (inverse d f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets (P := P) n 1
  exact ⟨K * (6 * ‖omega⁻¹‖), by positivity, fun f S C hf hp hC h ↦
    hb (multiplier d) (6 * ‖omega⁻¹‖) (by positivity)
      (fun k ↦ by simpa only [pow_one] using norm_multiplier_le d k)
      f S C hf hp hC (by simpa only [Nat.add_assoc] using h)⟩

/-- The multiplier that removes the zero mode. -/
noncomputable def nonzeroMultiplier (k : Frequency) : ℂ := if k = 0 then 0 else 1

/-- The zero-mode remover has polynomial growth. -/
private theorem nonzeroMultiplier_growth :
    ParametricTorusInverse.PolynomialGrowth nonzeroMultiplier := by
  refine ⟨0, 1, zero_le_one, fun k ↦ ?_⟩
  by_cases hk : k = 0 <;> simp [nonzeroMultiplier, hk]

/-- The source minus its torus mean. -/
@[expose] noncomputable def nonbarPart (f : Source P) (z : Point P) : ℂ := f z - mean f z.1

omit [FiniteDimensional ℝ P] in
/-- Subtracting the mean is the multiplier that removes the zero mode. -/
private theorem nonbarPart_eq_applyMultiplier {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : nonbarPart f = applyMultiplier nonzeroMultiplier f := by
  funext ⟨p, Y⟩
  have hs : Summable fun k ↦ coefficient f p k * mode k Y :=
    summable_terms (SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p)) Y
  have hmode : mode 0 Y = 1 := by simp [mode, phase, freqX, freqY, liftX, liftY]
  have hfY : f (p, Y) = ∑' k, coefficient f p k * mode k Y :=
    (SmoothFourierData.series_coefficient (slice_smooth hf p) (hp p) Y).symm
  rw [nonbarPart, hfY, hs.tsum_eq_add_tsum_ite 0, hmode, mul_one, mean, add_sub_cancel_left]
  exact tsum_congr fun k ↦ by by_cases hk : k = 0 <;> simp [nonzeroMultiplier, hk]

/-- The mean-free part of a smooth periodic source is smooth. -/
theorem nonbarPart_smooth {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ContDiff ℝ ∞ (nonbarPart f) := by
  rw [nonbarPart_eq_applyMultiplier hf hp]
  exact applyMultiplier_smooth nonzeroMultiplier_growth hf hp

omit [FiniteDimensional ℝ P] in
/-- The mean-free part has zero mean. -/
theorem nonbarPart_zeroMean {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ZeroMean (nonbarPart f) := by
  rw [nonbarPart_eq_applyMultiplier hf hp]
  intro p
  rw [mean_applyMultiplier nonzeroMultiplier_growth hf hp p]
  simp [nonzeroMultiplier]

/-- Jet bounds for the mean-free part with a universal constant. -/
theorem nonbarPart_finiteJets (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 4) C → JetBound (nonbarPart f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets (P := P) n 0
  refine ⟨K, hK, fun f S C hf hp hC h ↦ ?_⟩
  rw [nonbarPart_eq_applyMultiplier hf hp]
  have hm : ∀ k, ‖nonzeroMultiplier k‖ ≤ (1 : ℝ) * weight k ^ 0 := by
    intro k
    by_cases hk : k = 0 <;> simp [nonzeroMultiplier, hk]
  simpa only [mul_one, add_zero] using
    hb nonzeroMultiplier 1 zero_le_one hm f S C hf hp hC (by simpa only [add_zero] using h)

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The mean-free part vanishes at parameters where the source vanishes. -/
theorem nonbarPart_preserves_parameter_support (f : Source P) (S : Set P)
    (hs : ∀ p, p ∉ S → ∀ Y, f (p, Y) = 0) :
    ∀ p, p ∉ S → ∀ Y, nonbarPart f (p, Y) = 0 := by
  intro p hp Y
  rw [nonbarPart, hs p hp Y, mean_eq_integral]
  simp only [hs p hp, intervalIntegral.integral_zero, sub_zero]

end FiniteDimensional
end NavierStokes.SmoothFamilyTorusInverse
