/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Slow.Residual.Matching
import CAS.CEGA

/-!
# Even profiles and moment corrections

The radial coordinate here is the physical similarity radius `R`, so `X = R² / 2`.
Smoothness at the axis is expressed through smooth even functions of the signed radius. Local
axis functions lift to such even profiles, and the moment corrections of Lemma 5.2 are supported
in a fixed positive-radius patch and reflected with the right parity. One repair step imposes the
five vanishing moments (5.10) and (5.11), after which `β` and the pressure vanish past the patch.

## Main definitions

* `EvenProfile`: smooth fields even in the signed radius.
* `cutoffLift`: the cutoff lift of a local axis function.
* `evenCorrection`: the even reflection `f(R) + f(-R)` of a smooth field.

## Main results

* `exists_repaired_order`: one repair step with the five zero moments.
* `reconstructed_beta_exterior`, `reconstructed_pressure_exterior`: if the moments vanish, the
  reconstructed `β` and pressure vanish past `B`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.2: the bump corrections (5.14) on the reserved patch `Ipos`, which make the
  five moments (5.10) and (5.11) vanish.
-/

noncomputable section

namespace NavierStokes.GlobalSlowProfiles

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open SlowStressSupport (Exterior Field History region Smooth dr de)

/-- A field that is smooth on `ℝ × S` and even in `R`. -/
structure Regular (S : Set ℝ) (f : Field) : Prop where
  /-- The profile is jointly smooth in radius and parameter on the prescribed domain. -/
  smooth : Smooth S f
  /-- The profile is even in the radial variable at every allowed parameter. -/
  even : ∀ eta ∈ S, ∀ R, f (-R, eta) = f (R, eta)

/-- Constants are regular. -/
theorem Regular.const (S : Set ℝ) (c : ℝ) : Regular S (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ rfl⟩

/-- Sums of regular fields are regular. -/
theorem Regular.add {S : Set ℝ} {f g : Field} (hf : Regular S f) (hg : Regular S g) :
    Regular S (f + g) :=
  ⟨hf.smooth.add hg.smooth, fun eta heta R ↦ congrArg₂ (· + ·) (hf.even eta heta R)
    (hg.even eta heta R)⟩

/-- Products of regular fields are regular. -/
theorem Regular.mul {S : Set ℝ} {f g : Field} (hf : Regular S f) (hg : Regular S g) :
    Regular S (f * g) :=
  ⟨hf.smooth.mul hg.smooth, fun eta heta R ↦ congrArg₂ (· * ·) (hf.even eta heta R)
    (hg.even eta heta R)⟩

/-- The algebra of regular fields. -/
noncomputable def regularAlgebra (S : Set ℝ) : Subalgebra ℝ Field where
  carrier := {f | Regular S f}
  zero_mem' := by exact Regular.const S 0
  one_mem' := by exact Regular.const S 1
  add_mem' := Regular.add
  mul_mem' := Regular.mul
  algebraMap_mem' := Regular.const S

/-- Even profiles: smooth fields even in the signed radius. -/
abbrev EvenProfile (S : Set ℝ) := ↥(regularAlgebra S)

/-- An even profile is a field. -/
instance {S : Set ℝ} : CoeFun (EvenProfile S) (fun _ ↦ Field) := ⟨fun f ↦ f.val⟩

/-- An even profile is smooth. -/
theorem EvenProfile.smooth {S : Set ℝ} (f : EvenProfile S) : Smooth S f := f.property.smooth

/-- An even profile is even in `R`. -/
theorem EvenProfile.even {S : Set ℝ} (f : EvenProfile S) {eta : ℝ} (heta : eta ∈ S)
    (R : ℝ) : f (-R, eta) = f (R, eta) := f.property.even eta heta R

/-- Each `η`-slice of a smooth field is smooth. -/
theorem slice_smooth {S : Set ℝ} {f : Field} (hf : Smooth S f)
    {eta : ℝ} (heta : eta ∈ S) : ContDiff ℝ ∞ (fun R ↦ f (R, eta)) := by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ ↦ ⟨mem_univ _, heta⟩)

/-- Addition of even profiles is pointwise. -/
@[simp] theorem add_apply {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    (f + g) w = f w + g w := rfl
/-- Multiplication of even profiles is pointwise. -/
@[simp] theorem mul_apply {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    (f * g) w = f w * g w := rfl
/-- Subtraction of even profiles is pointwise. -/
@[simp] theorem sub_apply {S : Set ℝ} (f g : EvenProfile S) (w : ℝ × ℝ) :
    (f - g) w = f w - g w := rfl
/-- Negation of even profiles is pointwise. -/
@[simp] theorem neg_apply {S : Set ℝ} (f : EvenProfile S) (w : ℝ × ℝ) :
    (-f) w = -f w := rfl
/-- The zero even profile is zero. -/
@[simp] theorem zero_apply {S : Set ℝ} (w : ℝ × ℝ) : (0 : EvenProfile S) w = 0 := rfl
/-- The unit even profile is one. -/
@[simp] theorem one_apply {S : Set ℝ} (w : ℝ × ℝ) : (1 : EvenProfile S) w = 1 := rfl

/-- Finite sums of even profiles are pointwise. -/
@[simp] theorem sum_apply {ι : Type*} {S : Set ℝ} (s : Finset ι)
    (f : ι → EvenProfile S) (w : ℝ × ℝ) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, add_apply, ih]

/-- The constant even profile. -/
noncomputable def constant (S : Set ℝ) (c : ℝ) : EvenProfile S :=
  algebraMap ℝ (EvenProfile S) c

/-- The constant even profile takes its value everywhere. -/
@[simp] theorem constant_apply (S : Set ℝ) (c : ℝ) (w : ℝ × ℝ) : constant S c w = c := rfl

/-- The even profile `X = R² / 2`. -/
noncomputable def radiusSquared (S : Set ℝ) : EvenProfile S :=
  ⟨fun w ↦ w.1 ^ 2 / 2, ⟨(contDiffOn_fst.pow 2).div_const 2,
    fun _ _ _ ↦ by simp only [neg_sq]⟩⟩

/-- The even profile `η`. -/
noncomputable def parameter (S : Set ℝ) : EvenProfile S :=
  ⟨Prod.snd, ⟨contDiffOn_snd, fun _ _ _ ↦ rfl⟩⟩

/-- The reciprocal of a nowhere-vanishing even profile. -/
noncomputable def inverse {S : Set ℝ} (f : EvenProfile S)
    (hf : ∀ w ∈ region S, f w ≠ 0) : EvenProfile S :=
  ⟨fun w ↦ (f w)⁻¹, ⟨f.smooth.inv hf, fun _ heta R ↦ congrArg Inv.inv (f.even heta R)⟩⟩

/-- The `η` derivative of a smooth field is smooth. -/
private theorem smooth_de {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f) :
    Smooth S (de f) :=
  ProfileHistories.parameterPartial_smooth (PositiveOrderMoments.parameterDomain S hS) hf

/-- The `η` partial is the derivative along `η`. -/
theorem parameter_derivative {S : Set ℝ} (hS : IsOpen S) {f : Field} (hf : Smooth S f)
    {eta : ℝ} (heta : eta ∈ S) (R : ℝ) :
    HasDerivAt (fun t ↦ f (R, t)) (de f (R, eta)) eta :=
  ProfileHistories.parameterPartial_hasDerivAt (PositiveOrderMoments.parameterDomain S hS)
    hf (p := (R, eta)) ⟨mem_univ _, heta⟩

/-- The mass history of an even profile has the parameter mass history as its `η` derivative. -/
theorem massHistory_hasDerivAt {S : Set ℝ} (hS : IsOpen S) (u : EvenProfile S) {eta : ℝ}
    (heta : eta ∈ S) (R : ℝ) :
    HasDerivAt (fun t ↦ PositiveOrderMoments.massHistory u (R, t))
      (PositiveOrderMoments.parameterMassHistory u (R, eta)) eta := by
  rw [← PositiveOrderMoments.massHistory_parameterPartial_on hS u.smooth heta]
  exact parameter_derivative hS (ProfileHistories.primitive_smooth
    (PositiveOrderMoments.parameterDomain S hS) (contDiffOn_fst.mul u.smooth)) heta R

/-- The `η` derivative of an even profile. -/
noncomputable def etaDerivative {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S) :
    EvenProfile S := by
  refine ⟨de f, ⟨smooth_de hS f.smooth, ?_⟩⟩
  intro eta heta R
  have he : (fun t ↦ f (-R, t)) =ᶠ[𝓝 eta] fun t ↦ f (R, t) := by
    filter_upwards [hS.mem_nhds heta] with t ht using f.even ht R
  exact (parameter_derivative hS f.smooth heta (-R)).unique
    ((parameter_derivative hS f.smooth heta R).congr_of_eventuallyEq he)

/-- The `X` derivative, smoothly continued through `R = 0`. -/
noncomputable def xDerivative {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S) :
    EvenProfile S :=
  ⟨fun w ↦ 2 * BoundaryAxisJets.radialJet f 1 w.1 w.2, ⟨
    contDiffOn_const.mul (BoundaryAxisJets.radialJet_joint_contDiffOn hS f.smooth 1),
    fun _ heta R ↦ congrArg (2 * ·) (BoundaryAxisJets.radialJet_even
      (fun r ↦ f.even heta r) 1 R)⟩⟩

/-- `R` times the `X` derivative is the radial derivative. -/
theorem radius_mul_xDerivative {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {eta : ℝ} (heta : eta ∈ S) (R : ℝ) :
    R * xDerivative hS f (R, eta) = dr f (R, eta) := by
  have hi := EvenSmoothDescent.radialDerivative_identity (slice_smooth f.smooth heta)
    (fun r ↦ f.even heta r) R
  have hd := ProfileHistories.radialPartial_hasDerivAt
    (PositiveOrderMoments.parameterDomain S hS) f.smooth (p := (R, eta)) ⟨mem_univ _, heta⟩
  change R * xDerivative hS f (R, eta) = ProfileHistories.radialPartial f (R, eta)
  rw [← hd.deriv]
  simpa only [xDerivative, BoundaryAxisJets.radialJet,
    EvenSmoothDescent.radialIterate_succ, EvenSmoothDescent.radialIterate_zero,
    smul_eq_mul, mul_assoc, mul_left_comm] using hi

/-- The cutoff in `X` alone. The same two radii are used at every order. -/
noncomputable def coreCutoff (inner stop : ℝ) (w : ℝ × ℝ) : ℝ :=
  1 - TransportPrimitive.cutoff inner stop (w.1 ^ 2 / 2)

/-- The core cutoff is smooth. -/
private theorem coreCutoff_smooth (inner stop : ℝ) : ContDiff ℝ ∞ (coreCutoff inner stop) :=
  contDiff_const.sub ((TransportPrimitive.cutoff_contDiff inner stop).comp
    ((contDiff_fst.pow 2).div_const 2))

/-- The core cutoff is `1` inside `X ≤ inner`. -/
private theorem coreCutoff_one {inner stop : ℝ} (his : inner < stop) {w : ℝ × ℝ}
    (hw : w.1 ^ 2 / 2 ≤ inner) : coreCutoff inner stop w = 1 := by
  simp [coreCutoff, TransportPrimitive.cutoff_zero his hw]

/-- The core cutoff is `0` beyond `X ≥ stop`. -/
private theorem coreCutoff_zero {inner stop : ℝ} (his : inner < stop) {w : ℝ × ℝ}
    (hw : stop ≤ w.1 ^ 2 / 2) : coreCutoff inner stop w = 0 := by
  simp [coreCutoff, TransportPrimitive.cutoff_one his hw]

/-- A normalized mass average. There is no division by the radius. -/
noncomputable def massAverage {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S) :
    EvenProfile S := by
  refine ⟨fun w ↦ 2 * ∫ t in (0 : ℝ)..1, t * f (t * w.1, w.2), ⟨?_, ?_⟩⟩
  · let G : (ℝ × ℝ) × ℝ → ℝ := fun w ↦ w.2 * f (w.2 * w.1.1, w.1.2)
    have hg : ContDiffOn ℝ ∞ G (region S ×ˢ univ) :=
      contDiffOn_snd.mul (f.smooth.comp
        ((contDiffOn_snd.mul contDiffOn_fst.fst).prodMk contDiffOn_fst.snd)
        (fun w hw ↦ ⟨mem_univ _, hw.1.2⟩))
    exact contDiffOn_const.mul
      (ParametricRephase.intervalIntegral_contDiffOn_of_joint G (region S)
        (isOpen_univ.prod hS) hg 0 1 zero_le_one)
  · intro eta heta R
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change t * f (t * -R, eta) = t * f (t * R, eta)
    rw [mul_neg, f.even heta]

/-- The mass history is `X` times the mass average. -/
private theorem massHistory_eq_massAverage {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    (w : ℝ × ℝ) :
    PositiveOrderMoments.massHistory f w = w.1 ^ 2 / 2 * massAverage hS f w := by
  rw [PositiveOrderMoments.massHistory, ProfileHistories.primitive_eq_mul_average]
  change w.1 * (∫ t in (0 : ℝ)..1, (t * w.1) * f (t * w.1, w.2)) =
    w.1 ^ 2 / 2 * (2 * ∫ t in (0 : ℝ)..1, t * f (t * w.1, w.2))
  have he : (fun t : ℝ ↦ (t * w.1) * f (t * w.1, w.2)) =
      fun t ↦ w.1 * (t * f (t * w.1, w.2)) := by funext t; ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

/-- The parameter mass history is `X` times the mass average of the `η` derivative. -/
private theorem parameterMassHistory_eq_massAverage {S : Set ℝ} (hS : IsOpen S)
    (f : EvenProfile S) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    PositiveOrderMoments.parameterMassHistory f w =
      w.1 ^ 2 / 2 * massAverage hS (etaDerivative hS f) w := by
  rw [← massHistory_eq_massAverage]
  apply intervalIntegral.integral_congr
  intro t _
  exact PositiveOrderMoments.weightedAxial_parameterPartial_on hS f.smooth hw

/-- A parameter set `S` that is open and on which the denominator `ℓ(η)` does not vanish. -/
structure Domain (S : Set ℝ) (h : ℝ) : Prop where
  /-- The real parameter domain is open. -/
  isOpen : IsOpen S
  /-- The axis denominator is nonzero throughout the real parameter domain. -/
  denominator : ∀ eta ∈ S, PositiveAxisSystem.ell h eta ≠ 0

/-- The even profile `1 / ℓ(η)`. -/
noncomputable def inverseDenominator {S : Set ℝ} {h : ℝ} (d : Domain S h) : EvenProfile S :=
  inverse (1 - constant S (2 * h) * parameter S ^ 2)
    (fun w hw ↦ d.denominator w.2 hw.2)

/-- The inverse denominator is `ℓ(η)⁻¹`. -/
@[simp] theorem inverseDenominator_apply {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (w : ℝ × ℝ) : inverseDenominator d w = (PositiveAxisSystem.ell h w.2)⁻¹ := rfl

/-- The normalized divergence reconstruction `V = X β`. -/
noncomputable def betaFromU {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (lam : ℝ) (u : EvenProfile S) : EvenProfile S :=
  (constant S 2 * parameter S * u -
    constant S (2 * (PositiveAxisSystem.dScale h + lam)) * parameter S * massAverage d.isOpen u -
    (1 - parameter S ^ 2) * massAverage d.isOpen (etaDerivative d.isOpen u)) *
      inverseDenominator d

/-- `X β` is the flux history of `U`. -/
theorem betaFromU_eq_fluxHistory {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (lam : ℝ) (u : EvenProfile S) {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    w.1 ^ 2 / 2 * betaFromU d lam u w = PositiveOrderMoments.fluxHistory h lam u w := by
  simp only [betaFromU, mul_apply, sub_apply, constant_apply, one_apply,
    inverseDenominator_apply, PositiveOrderMoments.fluxHistory,
    massHistory_eq_massAverage d.isOpen u, parameterMassHistory_eq_massAverage d.isOpen u hw]
  change w.1 ^ 2 / 2 * ((2 * w.2 * u w -
    2 * (PositiveAxisSystem.dScale h + lam) * w.2 * massAverage d.isOpen u w -
    (1 - w.2 ^ 2) * massAverage d.isOpen (etaDerivative d.isOpen u) w) *
      (PositiveAxisSystem.ell h w.2)⁻¹) = _
  simp only [PositiveAxisSystem.edge, div_eq_mul_inv]
  ring

/-- The radial derivative of `X β` is `-R` times the radial `Z` operator of `U`. -/
theorem reconstructed_flux_derivative {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (lam : ℝ) (u : EvenProfile S) {R eta : ℝ} (heta : eta ∈ S) :
    HasDerivAt (fun r ↦ r ^ 2 / 2 * betaFromU d lam u (r, eta))
      (-R * PositiveOrderMoments.radialZ h (-PositiveAxisSystem.a h + lam) u (R, eta)) R := by
  have he : (fun r ↦ r ^ 2 / 2 * betaFromU d lam u (r, eta)) =
      fun r ↦ PositiveOrderMoments.fluxHistory h lam u (r, eta) :=
    funext (fun r ↦ betaFromU_eq_fluxHistory d lam u (w := (r, eta)) heta)
  rw [he]
  exact PositiveOrderMoments.fluxHistory_hasDerivAt_on h lam d.isOpen u.smooth (w := (R, eta)) heta

/-- The time operator `T_b` on even profiles. -/
noncomputable def timeOp {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (b : ℝ) (f : EvenProfile S) : EvenProfile S :=
  (-constant S b * f + constant S (CoordinateAlgebra.D h) * parameter S *
    etaDerivative d.isOpen f + radiusSquared S * xDerivative d.isOpen f) * inverseDenominator d

/-- The axial operator `Z_b` on even profiles. -/
noncomputable def axialOp {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (b : ℝ) (f : EvenProfile S) : EvenProfile S :=
  (constant S (2 * b) * parameter S * f + (1 - parameter S ^ 2) * etaDerivative d.isOpen f -
    constant S 2 * parameter S * radiusSquared S * xDerivative d.isOpen f) * inverseDenominator d

/-- The second axial operator `Z_{b - D} Z_b`. -/
noncomputable def axialOp2 {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (b : ℝ) (f : EvenProfile S) : EvenProfile S :=
  axialOp d (b - CoordinateAlgebra.D h) (axialOp d b f)

/-- The shifted axial sources `Z² β` of the orders below. -/
noncomputable def shiftedAxial {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (beta : ℕ → EvenProfile S) : ℕ → EvenProfile S
  | 0 => 0
  | k + 1 => axialOp2 d (AxisSourceRegularity.slowOrder h k - 1) (beta k)

/-- The complete radial source divided by `X`, including both viscous terms. -/
noncomputable def omegaDivX {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (u beta : ℕ → EvenProfile S) (k : ℕ) : EvenProfile S :=
  timeOp d (AxisSourceRegularity.slowOrder h k - 1) (beta k) +
    (∑ ij ∈ Finset.antidiagonal k,
      (beta ij.1 *
          (constant S (1 / 2) * beta ij.2 + radiusSquared S * xDerivative d.isOpen (beta ij.2)) +
       u ij.1 * axialOp d (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta ij.2))) -
    (constant S 4 * xDerivative d.isOpen (beta k) + constant S 2 * radiusSquared S *
      xDerivative d.isOpen (xDerivative d.isOpen (beta k))) - shiftedAxial d beta k

/-- The source `ω / X` of the orders strictly below `n`. -/
noncomputable def previousOmegaDivX {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (u beta : ℕ → EvenProfile S) : ℕ → EvenProfile S
  | 0 => 0
  | k + 1 => omegaDivX d u beta k

/-- The angular field `R φ / C`. -/
noncomputable def angularField {S : Set ℝ} (C : ℝ) (phi : EvenProfile S) (w : ℝ × ℝ) : ℝ :=
  w.1 / C * phi w

/-- The angular field is smooth. -/
theorem angularField_smooth {S : Set ℝ} (C : ℝ) (phi : EvenProfile S) :
    Smooth S (angularField C phi) := (contDiffOn_fst.div_const C).mul phi.smooth

/-- The pressure source `C⁻² Σ φ_i φ_{n-i} - ω / 2` at order `n`. -/
noncomputable def pressureSource {S : Set ℝ} (C : ℝ) (phi : ℕ → EvenProfile S)
    (omega : EvenProfile S) (n : ℕ) : EvenProfile S :=
  constant S (C ^ 2)⁻¹ * (∑ i ∈ Finset.range (n + 1), phi i * phi (n - i)) -
    constant S (1 / 2) * omega

/-- The pressure with the given source, `X` times its mass average. -/
noncomputable def pressureFromSource {S : Set ℝ} (hS : IsOpen S)
    (source : EvenProfile S) : EvenProfile S := radiusSquared S * massAverage hS source

/-- The pressure from a source is the primitive of `R` times the source. -/
theorem pressureFromSource_eq_primitive {S : Set ℝ} (hS : IsOpen S)
    (source : EvenProfile S) (w : ℝ × ℝ) :
    pressureFromSource hS source w =
      ProfileHistories.primitive (fun p ↦ p.1 * source p) w :=
  (massHistory_eq_massAverage hS source w).symm

/-- The joint pressure gradient is `R` times the pressure source. -/
private theorem jointPressureGradient_eq {S : Set ℝ} (C : ℝ) (phi : ℕ → EvenProfile S)
    (omega : EvenProfile S) (n : ℕ) (w : ℝ × ℝ) :
    PositiveOrderMoments.jointPressureGradient n (fun j ↦ angularField C (phi j))
      (fun p ↦ p.1 ^ 2 / 2 * omega p) w = w.1 * pressureSource C phi omega n w := by
  have hs : (∑ i ∈ Finset.range (n + 1),
      angularField C (phi i) w * angularField C (phi (n - i)) w) =
      w.1 ^ 2 / C ^ 2 * ∑ i ∈ Finset.range (n + 1), phi i w * phi (n - i) w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    dsimp [angularField]
    ring
  change ((∑ i ∈ Finset.range (n + 1),
    angularField C (phi i) w * angularField C (phi (n - i)) w) - w.1 ^ 2 / 2 * omega w) / w.1 = _
  rw [hs]
  have hv : (∑ i ∈ Finset.range (n + 1), phi i * phi (n - i)) w =
      ∑ i ∈ Finset.range (n + 1), phi i w * phi (n - i) w := by norm_num
  simp only [pressureSource, sub_apply, mul_apply, constant_apply, hv]
  by_cases hR : w.1 = 0
  · simp [hR]
  · field_simp [hR]

/-- The pressure from its source is the pressure history. -/
theorem pressureFromSource_eq_pressureHistory {S : Set ℝ} (hS : IsOpen S) (C : ℝ)
    (phi : ℕ → EvenProfile S) (omega : EvenProfile S) (n : ℕ) :
    (pressureFromSource hS (pressureSource C phi omega n) : Field) =
      PositiveOrderMoments.pressureHistory n (fun j ↦ angularField C (phi j))
        (fun p ↦ p.1 ^ 2 / 2 * omega p) := by
  funext w
  rw [pressureFromSource_eq_primitive]
  unfold PositiveOrderMoments.pressureHistory
  congr 1
  funext p
  exact (jointPressureGradient_eq C phi omega n p).symm

/-- Pull a local even axis function to the physical similarity radius. -/
noncomputable def radialLift {rho : ℝ} {U : Set ℂ} (f : SlowRecursion.AxisFunction rho U)
    (w : ℝ × ℝ) : ℝ := (f (w.1 / Real.sqrt 2, (w.2 : ℂ))).re

/-- Inside `X < ρ²` the scaled radius `R / √2` lies in `(-ρ, ρ)`. -/
private theorem radialLift_mem {rho R : ℝ} (hrho : 0 < rho) (hR : R ^ 2 / 2 < rho ^ 2) :
    R / Real.sqrt 2 ∈ Ioo (-rho) rho := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by rw [div_pow, hs2]
  have hh : (R / Real.sqrt 2) ^ 2 < rho ^ 2 := by rw [he]; exact hR
  exact abs_lt.mp (abs_lt_of_sq_lt_sq hh hrho.le)

/-- Localizing never evaluates derivatives outside the common hierarchy
radius: the cutoff is already zero on a neighborhood of that boundary. -/
noncomputable def cutoffLift {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    (hrho : 0 < rho) (hU : IsOpen U) (_hS : IsOpen S)
    (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U)
    {inner stop : ℝ} (his : inner < stop) (hsrho : stop < rho ^ 2)
    (f : SlowRecursion.AxisFunction rho U) : EvenProfile S := by
  refine ⟨fun w ↦ coreCutoff inner stop w * radialLift f w, ⟨?_, ?_⟩⟩
  · intro w hw
    by_cases hR : w.1 ^ 2 / 2 < rho ^ 2
    · have hf :=
        f.smooth.contDiffAt (x := (w.1 / Real.sqrt 2, (w.2 : ℂ))) ((isOpen_Ioo.prod hU).mem_nhds
        ⟨radialLift_mem hrho hR, hSU w.2 hw.2⟩)
      have hc : ContDiffAt ℝ ∞ (radialLift f) w :=
        Complex.reCLM.contDiff.contDiffAt.comp w
          (hf.comp w ((contDiffAt_fst.div_const (Real.sqrt 2)).prodMk
            (Complex.ofRealCLM.contDiff.contDiffAt.comp w contDiffAt_snd)))
      exact ((coreCutoff_smooth inner stop).contDiffAt.mul hc).contDiffWithinAt
    · have he : (fun p : ℝ × ℝ ↦ coreCutoff inner stop p * radialLift f p) =ᶠ[𝓝 w]
          fun _ ↦ (0 : ℝ) := by
        have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 w, stop < p.1 ^ 2 / 2 :=
          (isOpen_lt continuous_const ((continuous_fst.pow 2).div_const 2)).mem_nhds
            (hsrho.trans_le (le_of_not_gt hR))
        filter_upwards [hn] with p hp
        rw [coreCutoff_zero his hp.le, zero_mul]
      exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) w).congr_of_eventuallyEq
          he).contDiffWithinAt
  · intro eta heta R
    have hcut : coreCutoff inner stop (-R, eta) = coreCutoff inner stop (R, eta) := by cas
    rw [hcut]
    by_cases hR : stop ≤ R ^ 2 / 2
    · rw [coreCutoff_zero his hR, zero_mul, zero_mul]
    · have hr := radialLift_mem hrho ((lt_of_not_ge hR).trans hsrho)
      congr 1
      dsimp only [radialLift]
      rw [neg_div, f.even hr (hSU eta heta)]

/-- Inside `X ≤ inner` the cutoff lift is the radial lift. -/
theorem cutoffLift_eq {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    (hrho : 0 < rho) (hU : IsOpen U) (hS : IsOpen S) (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U)
    {inner stop : ℝ} (his : inner < stop) (hsrho : stop < rho ^ 2)
    (f : SlowRecursion.AxisFunction rho U) {w : ℝ × ℝ} (hw : w.1 ^ 2 / 2 ≤ inner) :
    cutoffLift hrho hU hS hSU his hsrho f w = radialLift f w := by
  change coreCutoff inner stop w * radialLift f w = _
  rw [coreCutoff_one his hw, one_mul]

/-- Beyond `X ≥ stop` the cutoff lift vanishes. -/
theorem cutoffLift_zero {rho : ℝ} {U : Set ℂ} {S : Set ℝ}
    (hrho : 0 < rho) (hU : IsOpen U) (hS : IsOpen S) (hSU : ∀ eta ∈ S, (eta : ℂ) ∈ U)
    {inner stop : ℝ} (his : inner < stop) (hsrho : stop < rho ^ 2)
    (f : SlowRecursion.AxisFunction rho U) {w : ℝ × ℝ} (hw : stop ≤ w.1 ^ 2 / 2) :
    cutoffLift hrho hU hS hSU his hsrho f w = 0 := by
  change coreCutoff inner stop w * radialLift f w = _
  rw [coreCutoff_zero his hw, zero_mul]

/-- Every `η`-slice is supported in `(a, b)`. -/
noncomputable def PatchSupport (a b : ℝ) (f : Field) : Prop :=
  ∀ eta, tsupport (fun R ↦ f (R, eta)) ⊆ Ioo a b

/-- A patch-supported field vanishes outside `(a, b)`. -/
private theorem patch_zero {a b : ℝ} {f : Field} (hs : PatchSupport a b f)
    {R eta : ℝ} (hR : R ∉ Ioo a b) : f (R, eta) = 0 := by
  by_contra hn
  exact hR (hs eta (subset_closure hn))

/-- The even reflection `f(R) + f(-R)` of a smooth field. -/
noncomputable def evenCorrection {S : Set ℝ} {f : Field} (hf : Smooth S f) : EvenProfile S :=
  ⟨fun w ↦ f w + f (-w.1, w.2), ⟨hf.add (hf.comp
    (contDiffOn_fst.neg.prodMk contDiffOn_snd) (fun w hw ↦ ⟨mem_univ _, hw.2⟩)),
    fun _ _ _ ↦ by simp only [neg_neg, add_comm]⟩⟩

/-- Odd angular correction divided by `R`. The support gap proves
smoothness at zero instead of appealing to a formal cancellation. -/
private noncomputable def phiCorrection {S : Set ℝ} (_hS : IsOpen S) {a b : ℝ} (ha : 0 < a)
    {f : Field} (hf : Smooth S f) (hs : PatchSupport a b f) (C : ℝ) : EvenProfile S := by
  refine ⟨fun w ↦ C * (f w - f (-w.1, w.2)) / w.1, ⟨?_, ?_⟩⟩
  · intro w hw
    by_cases hR : w.1 = 0
    · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 w, |p.1| < a :=
        (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by simpa [hR] using ha)
      have he : (fun p : ℝ × ℝ ↦ C * (f p - f (-p.1, p.2)) / p.1) =ᶠ[𝓝 w]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hn] with p hp
        have h1 := patch_zero hs (eta := p.2) (R := p.1) (by grind)
        have h2 := patch_zero hs (eta := p.2) (R := -p.1) (by grind)
        simp [h1, h2]
      exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) w).congr_of_eventuallyEq
          he).contDiffWithinAt
    · have hfr := hf.comp (s := region S) (contDiffOn_fst.neg.prodMk contDiffOn_snd)
        (fun p hp ↦ (show (-p.1, p.2) ∈ region S from ⟨mem_univ _, hp.2⟩))
      exact (contDiffWithinAt_const.mul ((hf w hw).sub (hfr w hw))).div
        contDiffWithinAt_fst hR
  · intro eta _ R
    simp only [neg_neg]
    ring

/-- The `X` derivative keeps exterior vanishing. -/
private theorem exterior_xDerivative {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {B : ℝ} (hB : 0 < B) (hf : Exterior B S f) : Exterior B S (xDerivative hS f) := by
  have hd := SlowStressSupport.exterior_dr hS hf
  intro eta heta R hR
  have he := radius_mul_xDerivative hS f heta R
  change R * xDerivative hS f (R, eta) = ProfileHistories.radialPartial f (R, eta) at he
  have hz : ProfileHistories.radialPartial f (R, eta) = 0 := hd eta heta R hR
  rw [hz] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (hB.trans_le hR))

/-- The `η` derivative keeps exterior vanishing. -/
private theorem exterior_etaDerivative {S : Set ℝ} (hS : IsOpen S) (f : EvenProfile S)
    {B : ℝ} (hf : Exterior B S f) : Exterior B S (etaDerivative hS f) :=
  SlowStressSupport.exterior_de hS hf

/-- The time operator keeps exterior vanishing. -/
private theorem exterior_timeOp {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ)
    (f : EvenProfile S) {B : ℝ} (hB : 0 < B) (hf : Exterior B S f) :
    Exterior B S (timeOp d b f) := by
  intro eta heta R hR
  simp only [timeOp, mul_apply, add_apply, neg_apply,
    hf eta heta R hR, exterior_xDerivative d.isOpen f hB hf eta heta R hR,
    exterior_etaDerivative d.isOpen f hf eta heta R hR, mul_zero, add_zero, zero_mul]

/-- The axial operator keeps exterior vanishing. -/
private theorem exterior_axialOp {S : Set ℝ} {h : ℝ} (d : Domain S h) (b : ℝ)
    (f : EvenProfile S) {B : ℝ} (hB : 0 < B) (hf : Exterior B S f) :
    Exterior B S (axialOp d b f) := by
  intro eta heta R hR
  simp [axialOp, hf eta heta R hR, exterior_xDerivative d.isOpen f hB hf eta heta R hR,
    exterior_etaDerivative d.isOpen f hf eta heta R hR]

/-- The source `ω / X` vanishes outside `B` when the `β` profiles do. -/
private theorem exterior_omegaDivX {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (u beta : ℕ → EvenProfile S) (k : ℕ) {B : ℝ} (hB : 0 < B)
    (hb : ∀ j ≤ k, Exterior B S (beta j)) : Exterior B S (omegaDivX d u beta k) := by
  intro eta heta R hR
  have hsum : (∑ ij ∈ Finset.antidiagonal k,
      (beta ij.1 *
          (constant S (1 / 2) * beta ij.2 + radiusSquared S * xDerivative d.isOpen (beta ij.2)) +
       u ij.1 * axialOp d (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta ij.2))) (R, eta) =
           0 := by
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro ij hij
    have hi := (AxisSourceRegularity.antidiagonal_indices_le hij).1
    have hj := (AxisSourceRegularity.antidiagonal_indices_le hij).2
    simp [hb _ hi eta heta R hR, exterior_axialOp d _ _ hB (hb _ hj) eta heta R hR]
  have hshift : shiftedAxial d beta k (R, eta) = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      exact exterior_axialOp d _ _ hB (exterior_axialOp d _ _ hB (hb k k.le_succ)) eta heta R hR
  simp only [omegaDivX, sub_apply, add_apply, mul_apply, hsum, hshift,
    exterior_timeOp d _ _ hB (hb k le_rfl) eta heta R hR,
    exterior_xDerivative d.isOpen _ hB (hb k le_rfl) eta heta R hR,
    exterior_xDerivative d.isOpen _ hB (exterior_xDerivative d.isOpen _ hB (hb k le_rfl)) eta heta R
        hR,
    mul_zero, add_zero, sub_zero]

/-- The previous source vanishes outside `B` when the earlier `β` profiles do. -/
theorem exterior_previousOmegaDivX {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (u beta : ℕ → EvenProfile S) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hb : ∀ j < n, Exterior B S (beta j)) : Exterior B S (previousOmegaDivX d u beta n) := by
  cases n with
  | zero => intro eta _ R _; rfl
  | succ n => exact exterior_omegaDivX d u beta n hB (fun j hj ↦ hb j (Nat.lt_succ_iff.mpr hj))

/-- The pressure source vanishes outside `B` when the positive-order `φ` and `ω` do. -/
private theorem exterior_pressureSource {S : Set ℝ} (C : ℝ) (phi : ℕ → EvenProfile S)
    (omega : EvenProfile S) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hp : ∀ j, 0 < j → j ≤ n → Exterior B S (phi j)) (ho : Exterior B S omega) :
    Exterior B S (pressureSource C phi omega n) := by
  intro eta heta R hR
  have hs : (∑ i ∈ Finset.range (n + 1), phi i * phi (n - i)) (R, eta) = 0 := by
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst i
      simp [hp n hn le_rfl eta heta R hR]
    · simp [hp i (Nat.pos_of_ne_zero hi0) hin eta heta R hR]
  simp [pressureSource, hs, ho eta heta R hR]

/-- The Cauchy product at order `n` depends only on orders up to `n`. -/
private theorem cauchy_congr_prefix {u e u' e' : PositiveOrderMoments.History} (n : ℕ) (R : ℝ)
    (hu : ∀ j ≤ n, u j R = u' j R) (he : ∀ j ≤ n, e j R = e' j R) :
    PositiveOrderMoments.cauchy n u e R = PositiveOrderMoments.cauchy n u' e' R := by
  unfold PositiveOrderMoments.cauchy PositiveAxisSystem.convolution
  apply Finset.sum_congr rfl
  intro i hi
  change u i R * e (n - i) R = u' i R * e' (n - i) R
  rw [hu i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), he (n - i) (Nat.sub_le _ _)]

/-- The moments at order `n` depend only on the histories up to order `n` for `R > 0`. -/
theorem moments_congr_prefix {n : ℕ}
    {u e u' e' : PositiveOrderMoments.History} {omega omega' : ℝ → ℝ}
    (hu : ∀ R, 0 < R → ∀ j ≤ n, u j R = u' j R)
    (he : ∀ R, 0 < R → ∀ j ≤ n, e j R = e' j R)
    (ho : ∀ R, 0 < R → omega R = omega' R) :
    PositiveOrderMoments.moments n u e omega = PositiveOrderMoments.moments n u' e' omega' := by
  funext i
  apply setIntegral_congr_fun measurableSet_Ioi
  intro R hR
  simp only [PositiveOrderMoments.rowDensity, PositiveOrderMoments.pressureGradient,
    cauchy_congr_prefix n R (hu R hR) (he R hR), cauchy_congr_prefix n R (hu R hR) (hu R hR),
    cauchy_congr_prefix n R (he R hR) (he R hR), hu R hR n le_rfl, he R hR n le_rfl, ho R hR]

/-- The joint pressure gradient is smooth. -/
theorem jointPressureGradient_smooth {S : Set ℝ} (C : ℝ) (phi : ℕ → EvenProfile S)
    (omega : EvenProfile S) (n : ℕ) :
    Smooth S (PositiveOrderMoments.jointPressureGradient n (fun j ↦ angularField C (phi j))
      (fun p ↦ p.1 ^ 2 / 2 * omega p)) := by
  have he := funext (jointPressureGradient_eq C phi omega n)
  rw [he]
  exact contDiffOn_fst.mul (pressureSource C phi omega n).smooth

/-- One repair step. Only smooth profiles and their compact exterior
are inputs; the five zero moments are proved by the explicit linear repair. -/
theorem exists_repaired_order {S : Set ℝ} (hS : IsOpen S) {C lam a b B : ℝ}
    (hC : C ≠ 0) (hlam : 0 < lam) (ha : 0 < a) (hab : a < b) (hbB : b ≤ B)
    {n : ℕ} (hn : 0 < n) (u phi : ℕ → EvenProfile S) (omega : EvenProfile S)
    (A : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A S) (hAn : ∀ eta ∈ S, A eta ≠ 0)
    (hu0 : ∀ eta ∈ S, ∀ R ∈ Ioo a b, u 0 (R, eta) = 0)
    (he0 : ∀ eta ∈ S, ∀ R ∈ Ioo a b,
      angularField C (phi 0) (R, eta) = FiveRowRank.background lam (A eta) R)
    (huB : ∀ j ≤ n, Exterior B S (u j))
    (hpB : ∀ j, 0 < j → j ≤ n → Exterior B S (phi j))
    (hoB : Exterior B S omega) :
    ∃ un phin : EvenProfile S,
      (∀ eta R, |R| ≤ a → un (R, eta) = u n (R, eta)) ∧
      (∀ eta R, |R| ≤ a → phin (R, eta) = phi n (R, eta)) ∧
      Exterior B S un ∧ Exterior B S phin ∧
      (∀ eta R, b ≤ R → un (R, eta) = u n (R, eta)) ∧
      (∀ eta R, b ≤ R → phin (R, eta) = phi n (R, eta)) ∧
      ∀ eta ∈ S, PositiveOrderMoments.moments n
        (PositiveOrderMoments.slice (fun j ↦ (Function.update u n un j : Field)) eta)
        (PositiveOrderMoments.slice (fun j ↦ angularField C (Function.update phi n phin j)) eta)
        (fun R ↦ R ^ 2 / 2 * omega (R, eta)) = 0 := by
  classical
  let uraw : History := fun j ↦ u j
  let eraw : History := fun j ↦ angularField C (phi j)
  let oraw : Field := fun p ↦ p.1 ^ 2 / 2 * omega p
  have hd : ∀ i, Smooth S (fun w ↦ PositiveOrderMoments.jointRowDensity n uraw eraw oraw w i) :=
    PositiveOrderMoments.jointRowDensity_contDiffOn (fun j _ ↦ (u j).smooth)
      (fun j _ ↦ angularField_smooth C (phi j)) (jointPressureGradient_smooth C phi omega n)
  have hs : ∀ eta ∈ S, ∀ R, B ≤ R →
      PositiveOrderMoments.jointRowDensity n uraw eraw oraw (R, eta) = 0 := by
    intro eta heta R hR
    apply PositiveOrderMoments.jointRowDensity_exterior hn
    · intro j hj
      exact huB j hj eta heta R hR
    · intro j hj hjn
      change R / C * phi j (R, eta) = 0
      rw [hpB j hj hjn eta heta R hR, mul_zero]
    · change R ^ 2 / 2 * omega (R, eta) = 0
      rw [hoB eta heta R hR, mul_zero]
  have hB : 0 < B := ha.trans (hab.trans_le hbB)
  obtain ⟨du, de', hdu, hde, hduS, hdeS, hm⟩ :=
    PositiveOrderMoments.exists_parameterized_exact_repair lam a b hlam ha hab hS hn
      uraw eraw oraw A hA hAn hu0 he0 hd hB.le hs
  have hout : ∀ {f : Field}, PatchSupport a b f → ∀ {R : ℝ}, R ≤ a ∨ b ≤ R → ∀ eta,
      f (R, eta) = 0 := fun hs R hR eta ↦ patch_zero hs fun hh ↦
    hR.elim (fun h ↦ by linarith [hh.1]) (fun h ↦ by linarith [hh.2])
  have hneg : ∀ {R : ℝ}, 0 ≤ R → -R ≤ a ∨ b ≤ -R := fun hR ↦ .inl (by linarith)
  let un : EvenProfile S := u n + evenCorrection hdu
  let phin : EvenProfile S := phi n + phiCorrection hS ha hde hdeS C
  refine ⟨un, phin, fun eta R hR ↦ ?_, fun eta R hR ↦ ?_, fun eta heta R hR ↦ ?_,
    fun eta heta R hR ↦ ?_, fun eta R hR ↦ ?_, fun eta R hR ↦ ?_, ?_⟩
  · change u n (R, eta) + (du (R, eta) + du (-R, eta)) = _
    rw [hout hduS (.inl (abs_le.mp hR).2), hout hduS (.inl (by linarith [(abs_le.mp hR).1])),
      add_zero, add_zero]
  · change phi n (R, eta) + C * (de' (R, eta) - de' (-R, eta)) / R = _
    rw [hout hdeS (.inl (abs_le.mp hR).2), hout hdeS (.inl (by linarith [(abs_le.mp hR).1]))]
    simp
  · change u n (R, eta) + (du (R, eta) + du (-R, eta)) = 0
    rw [huB n le_rfl eta heta R hR, hout hduS (.inr (hbB.trans hR)),
        hout hduS (hneg (hB.le.trans hR))]
    simp
  · change phi n (R, eta) + C * (de' (R, eta) - de' (-R, eta)) / R = 0
    rw [hpB n hn le_rfl eta heta R hR, hout hdeS (.inr (hbB.trans hR)),
      hout hdeS (hneg (hB.le.trans hR))]
    simp
  · change u n (R, eta) + (du (R, eta) + du (-R, eta)) = u n (R, eta)
    rw [hout hduS (.inr hR), hout hduS (hneg ((ha.trans hab).le.trans hR)), add_zero, add_zero]
  · change phi n (R, eta) + C * (de' (R, eta) - de' (-R, eta)) / R = phi n (R, eta)
    rw [hout hdeS (.inr hR), hout hdeS (hneg ((ha.trans hab).le.trans hR)), sub_self, mul_zero,
      zero_div, add_zero]
  · intro eta heta
    rw [← hm eta heta]
    apply moments_congr_prefix
    · intro R hR j _
      by_cases hj : j = n
      · subst j
        simp only [PositiveOrderMoments.slice, Function.update_self, PositiveOrderMoments.increment]
        change u n (R, eta) + (du (R, eta) + du (-R, eta)) = u n (R, eta) + du (R, eta)
        rw [hout hduS (hneg hR.le), add_zero]
      · simp only [PositiveOrderMoments.slice, Function.update_of_ne hj,
          PositiveOrderMoments.increment]
        rfl
    · intro R hR j _
      by_cases hj : j = n
      · subst j
        simp only [PositiveOrderMoments.slice, Function.update_self, PositiveOrderMoments.increment]
        change R / C * (phi n (R, eta) + C * (de' (R, eta) - de' (-R, eta)) / R) =
          R / C * phi n (R, eta) + de' (R, eta)
        rw [hout hdeS (hneg hR.le), sub_zero]
        field_simp
      · simp only [PositiveOrderMoments.slice, Function.update_of_ne hj,
          PositiveOrderMoments.increment]
        rfl
    · intro R _
      rfl

/-- If the radial mass of `U` vanishes, the reconstructed `β` vanishes past `B`. -/
theorem reconstructed_beta_exterior {S : Set ℝ} {h : ℝ} (d : Domain S h)
    (lam : ℝ) (u : EvenProfile S) {B : ℝ} (hB : 0 < B) (hu : Exterior B S u)
    (hm : ∀ eta ∈ S, PositiveOrderMoments.positiveIntegral (fun R ↦ R * u (R, eta)) = 0) :
    Exterior B S (betaFromU d lam u) := by
  intro eta heta R hR
  have hz :=
      PositiveOrderMoments.fluxHistory_exterior_on h lam d.isOpen u.smooth hB.le hu hm hR heta
  rw [← betaFromU_eq_fluxHistory d lam u (w := (R, eta)) heta] at hz
  have hR0 : R ≠ 0 := ne_of_gt (hB.trans_le hR)
  exact (mul_eq_zero.mp hz).resolve_left (div_ne_zero (pow_ne_zero 2 hR0) (by norm_num))

/-- If the moments vanish, the reconstructed pressure vanishes past `B`. -/
theorem reconstructed_pressure_exterior {S : Set ℝ} (hS : IsOpen S) (C : ℝ)
    (u phi : ℕ → EvenProfile S) (omega : EvenProfile S) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hpB : ∀ j, 0 < j → j ≤ n → Exterior B S (phi j)) (hoB : Exterior B S omega)
    (hm : ∀ eta ∈ S, PositiveOrderMoments.moments n
      (PositiveOrderMoments.slice (fun j ↦ (u j : Field)) eta)
      (PositiveOrderMoments.slice (fun j ↦ angularField C (phi j)) eta)
      (fun R ↦ R ^ 2 / 2 * omega (R, eta)) = 0) :
    Exterior B S (pressureFromSource hS (pressureSource C phi omega n)) := by
  intro eta heta R hR
  have hs : Exterior B S (PositiveOrderMoments.jointPressureGradient n
      (fun j ↦ angularField C (phi j)) (fun p ↦ p.1 ^ 2 / 2 * omega p)) := by
    intro t ht r hr
    rw [jointPressureGradient_eq, exterior_pressureSource C phi omega hn hpB hoB t ht r hr,
        mul_zero]
  change (pressureFromSource hS (pressureSource C phi omega n) : Field) (R, eta) = 0
  rw [pressureFromSource_eq_pressureHistory]
  exact PositiveOrderMoments.pressureHistory_exterior_on hB hs hm hR heta

end NavierStokes.GlobalSlowProfiles
