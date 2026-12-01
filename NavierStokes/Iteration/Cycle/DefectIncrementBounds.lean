/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Bounds.MomentBounds
import NavierStokes.Mean.Bounds.IncrementBounds
import NavierStokes.Mean.Updates.RankUpdate
import NavierStokes.Iteration.Correction.State
import CAS.CEGA

/-!
# Defect changes under the slow rank update

This is the setting of Lemma 8.8 (Section 8.6). The pressure, azimuthal flux and axial flux
defects `P`, `Jθ`, `Jz` of (8.12) and (8.15) are radial moments of torus averages of
shell-supported fields. After a mean correction `h`, each defect changes by the linear rows of
(8.25) plus a quadratic remainder, and the radial-source remainder is the field `R g` of
(8.26). The quadratic flux remainders of (8.27) lie in the class of exponent
`H + 9/10 - 2κ`, and the three defects of a state are its correction debt.

## Main definitions

* `Shell`: smooth band families supported in a fixed radial shell.
* `barMoment`: the radial moment of the torus average.
* `pressureDefect`, `thetaDefect`, `axialDefect`, `defects`: the defects of (8.12), (8.15).
* `linearRows`, `remainders`: the linear rows of (8.25) and the remainders of (8.27).

## Main results

* `thetaAxial_update_split`, `axialAxial_update_split`, `radial_update_split`: the defect
  changes split into linear and remainder parts.
* `thetaQuadratic_mem`, `axialQuadratic_mem`: the class of the quadratic remainders.
* `defects_eq_stateDebt`: the defects are the correction debt.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.8: the linear rows of (8.25), the remainder (8.26) and the recomputed defects (8.27); the
  proof of Proposition 9.6, Step 4: the class `S_{H+0.9−2κs}`.
-/

namespace NavierStokes.DefectIncrementBounds

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval
open WeightedClasses MeanIncrementBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Points of the lifted chart: a radius `R` and a point of `P × Plane`. -/
abbrev Point (P : Type) := PressureStream.Lift P
export CorrectionState (ScalarField)

/-- The physical region `R > 0` of the lifted chart. -/
noncomputable def positiveDomain : Set (Point P) := {x | 0 < x.1}

omit [NormedSpace ℝ P] in
/-- The physical region `R > 0` is open. -/
theorem positiveDomain_open : IsOpen (positiveDomain (P := P)) :=
  isOpen_lt continuous_const continuous_fst

/-- A band family of globally smooth fields supported in the radial shell `a ≤ R ≤ b`. -/
structure Shell (a b : ℝ) (f : ScalarField (Point P)) : Prop where
  /-- Every band field is smooth on the whole product space. -/
  smooth : ∀ n, ContDiff ℝ ∞ (f n)
  /-- Every band field is supported in the prescribed radial shell. -/
  supported : ∀ n, RadialAlias.RadiallySupported a b (f n)

namespace Shell

variable {a b : ℝ} {f g : ScalarField (Point P)}

/-- A shell field vanishes at every point whose radius lies outside `[a, b]`. -/
private theorem zero_of_not_mem (hf : Shell a b f) (n : ℕ) (x : Point P)
    (hx : x.1 ∉ Icc a b) : f n x = 0 := by
  by_contra hn
  exact hx (hf.supported n hn)

/-- Shell fields are closed under addition. -/
theorem add (hf : Shell a b f) (hg : Shell a b g) : Shell a b (f + g) := by
  refine ⟨fun n ↦ (hf.smooth n).add (hg.smooth n), ?_⟩
  intro n x hx
  by_contra hn
  exact hx (by simp [hf.zero_of_not_mem n x hn, hg.zero_of_not_mem n x hn])

/-- Shell fields are closed under negation. -/
theorem neg (hf : Shell a b f) : Shell a b (-f) := by
  refine ⟨fun n ↦ (hf.smooth n).neg, ?_⟩
  intro n x hx
  exact hf.supported n (neg_ne_zero.mp hx)

/-- Shell fields are closed under subtraction. -/
theorem sub (hf : Shell a b f) (hg : Shell a b g) : Shell a b (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplying each band by a constant keeps a shell field in the shell. -/
theorem band_mul (hf : Shell a b f) (c : ℕ → ℝ) :
    Shell a b (fun n x ↦ c n * f n x) := by
  refine ⟨fun n ↦ contDiff_const.mul (hf.smooth n), ?_⟩
  intro n x hx
  exact hf.supported n (right_ne_zero_of_mul hx)

/-- Shell fields are closed under scalar multiplication. -/
theorem smul (hf : Shell a b f) (c : ℝ) : Shell a b (c • f) :=
  hf.band_mul (fun _ ↦ c)

/-- A directional derivative of a shell field is a shell field. -/
theorem directional (hf : Shell a b f) (v : Point P) :
    Shell a b (fun n x ↦ fderiv ℝ (f n) x v) :=
  ⟨fun n ↦ ((hf.smooth n).fderiv_right (by simp)).clm_apply contDiff_const,
    fun n ↦ RadialAlias.radialSupport_fderiv_apply (hf.supported n) v⟩

/-- Multiplying a shell field supported in `R ≥ a > 0` by a coefficient smooth on `R > 0` gives
a shell field. -/
theorem coefficient_mul (hf : Shell a b f) (ha : 0 < a)
    (hg : SmoothOn (positiveDomain (P := P)) g) : Shell a b (g * f) := by
  refine ⟨?_, fun n x hx ↦ hf.supported n (right_ne_zero_of_mul hx)⟩
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x.1 < a
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Point P ↦ (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with y hy
    have hzero := hf.zero_of_not_mem n y (fun h ↦ (not_le_of_gt hy) h.1)
    simp only [Pi.mul_apply, hzero, mul_zero]
  · have hpos : x ∈ positiveDomain (P := P) := ha.trans_le (le_of_not_gt hx)
    exact ((hg n).contDiffAt (positiveDomain_open.mem_nhds hpos)).mul (hf.smooth n).contDiffAt

end Shell

/-- Operators whose radius and coefficient are smooth on the region `R > 0`. -/
structure PositiveOperators (o : Operators (Point P)) : Prop where
  /-- The operator radius is the first product coordinate. -/
  radius_eq : o.radius = Prod.fst
  /-- The radial operator profile is smooth on the positive radial half-space. -/
  radialProfile : ContDiffOn ℝ ∞ o.radialProfile (positiveDomain (P := P))

/-- The inverse radius of positive operators is smooth on `R > 0`. -/
theorem PositiveOperators.invRadius_smooth {o : Operators (Point P)}
    (ho : PositiveOperators o) : SmoothOn (positiveDomain (P := P)) o.invRadius := by
  intro n
  change ContDiffOn ℝ ∞ (fun x ↦ (o.radius x)⁻¹) positiveDomain
  rw [ho.radius_eq]
  exact contDiffOn_fst.inv (fun x hx ↦ (ne_of_gt hx))

namespace Shell

variable {a b : ℝ} {f : ScalarField (Point P)} {o : Operators (Point P)}

/-- The radial derivative of a shell field supported away from the axis is a shell field. -/
theorem dr (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) :
    Shell a b (o.dr f) := by
  have hr := hf.directional o.eR
  have hv := ((hf.directional o.vR).coefficient_mul ha
    (fun _ ↦ ho.radialProfile)).band_mul o.radialFrequency
  exact hr.add hv

/-- The axial derivative of a shell field is a shell field. -/
theorem dz (hf : Shell a b f) (o : Operators (Point P)) : Shell a b (o.dz f) :=
  (hf.directional o.eZ).band_mul o.epsilon

/-- The time derivative of a shell field is a shell field. -/
theorem time (hf : Shell a b f) (o : Operators (Point P)) : Shell a b (o.time f) :=
  ((hf.directional o.eT).band_mul o.epsilon).neg.add
    ((hf.directional o.vT).band_mul o.fastCoefficient)

/-- Multiplication by the inverse radius keeps a shell field in the shell. -/
theorem inv_mul (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) :
    Shell a b (o.invRadius * f) := hf.coefficient_mul ha ho.invRadius_smooth

/-- The weighted radial divergence of a shell field is a shell field. -/
theorem radialDiv (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) (c : ℝ) :
    Shell a b (o.radialDiv c f) :=
  (hf.dr ha ho).add ((hf.inv_mul ha ho).smul c)

/-- The viscous operator applied to a shell field gives a shell field. -/
theorem viscosity (hf : Shell a b f) (ha : 0 < a) (ho : PositiveOperators o) (c : ℝ) :
    Shell a b (o.viscosity c f) := by
  exact (((((hf.dr ha ho).dr ha ho).add ((hf.dr ha ho).inv_mul ha ho)).add
    ((hf.dz o).dz o)).sub (((hf.inv_mul ha ho).inv_mul ha ho).smul c)).band_mul o.epsilon

end Shell

/-! ## The three moments and their linearity -/

/-- The radial moment `∫ R^k ⟨f⟩_Y dR` of the torus average, the integral used for all three
defects. -/
noncomputable def barMoment (k : ℕ) (f : ScalarField (Point P)) : ScalarField P :=
  CorrectionState.radialMoment k f

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Unfolded form of `barMoment` at a band and a slow point. -/
theorem barMoment_apply (k : ℕ) (f : ScalarField (Point P)) (n : ℕ) (p : P) :
    barMoment k f n p = ∫ r, r ^ k * PressureStream.torusAverage (f n) (r, p) :=
  MeanMomentBounds.pressureMass_radialWeighted k (f n) p

omit [NormedSpace ℝ P] in
/-- The torus average is additive on continuous fields. -/
private theorem torusAverage_add {f g : Point P → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p : ℝ × P) :
    PressureStream.torusAverage (fun x ↦ f x + g x) p =
      PressureStream.torusAverage f p + PressureStream.torusAverage g p := by
  change FourierAlias.torusMean (fun Y ↦ f (p.1, (p.2, Y)) + g (p.1, (p.2, Y))) = _
  exact FourierAlias.torusMean_add
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

/-- The weighted torus average of a shell field is integrable in the radius. -/
private theorem Shell.barIntegrable {a b : ℝ} {f : ScalarField (Point P)} (hf : Shell a b f)
    (k n : ℕ) (p : P) :
    Integrable (fun r ↦ r ^ k * PressureStream.torusAverage (f n) (r, p)) :=
  IntegratedMeanBalances.weighted_integrable
    (PressureStream.torusAverage_slice_contDiff (hf.smooth n) p).continuous
    (PressureStream.torusAverage_slice_hasCompactSupport (hf.supported n) p) k

/-- The radial moment is additive on shell fields. -/
theorem barMoment_add {a b : ℝ} {f g : ScalarField (Point P)}
    (hf : Shell a b f) (hg : Shell a b g) (k : ℕ) :
    barMoment k (f + g) = barMoment k f + barMoment k g := by
  funext n p
  change barMoment k (f + g) n p = barMoment k f n p + barMoment k g n p
  have he : PressureStream.torusAverage ((f + g) n) =
      fun q ↦ PressureStream.torusAverage (f n) q + PressureStream.torusAverage (g n) q := by
    funext q
    exact torusAverage_add (hf.smooth n).continuous (hg.smooth n).continuous q
  simp only [barMoment_apply, he, mul_add]
  exact integral_add (hf.barIntegrable k n p) (hg.barIntegrable k n p)

/-- The radial moment is subtractive on shell fields. -/
theorem barMoment_sub {a b : ℝ} {f g : ScalarField (Point P)}
    (hf : Shell a b f) (hg : Shell a b g) (k : ℕ) :
    barMoment k (f - g) = barMoment k f - barMoment k g := by
  funext n p
  change barMoment k (f - g) n p = barMoment k f n p - barMoment k g n p
  have he : PressureStream.torusAverage ((f - g) n) =
      fun q ↦ PressureStream.torusAverage (f n) q - PressureStream.torusAverage (g n) q := by
    funext q
    exact PressureStream.torusAverage_sub (hf.smooth n).continuous (hg.smooth n).continuous q
  simp only [barMoment_apply, he, mul_sub]
  exact integral_sub (hf.barIntegrable k n p) (hg.barIntegrable k n p)

/-! ## Changes, linear rows, and explicit nonlinear remainders -/

/-- Linear part of the azimuthal flux change: `G∆v + V∆γ`. -/
noncomputable def thetaLeading (base h : Triple (Point P)) : ScalarField (Point P) :=
  base.axial * h.angular + base.angular * h.axial

/-- Linear part of the axial flux change: `2G∆γ`. -/
noncomputable def axialLeading (base h : Triple (Point P)) : ScalarField (Point P) :=
  (2 : ℝ) • (base.axial * h.axial)

/-- Quadratic part of the azimuthal flux change: `γ∆v + v∆γ + ∆γ∆v`. -/
noncomputable def thetaQuadratic (m h : Triple (Point P)) : ScalarField (Point P) :=
  m.axial * h.angular + h.axial * m.angular + h.axial * h.angular

/-- Quadratic part of the axial flux change: `2γ∆γ + (∆γ)²`. -/
noncomputable def axialQuadratic (m h : Triple (Point P)) : ScalarField (Point P) :=
  (2 : ℝ) • (m.axial * h.axial) + h.axial * h.axial

/-- The radial-source remainder `R g` of (8.26): the change of the radial source minus its
centrifugal linear row. -/
noncomputable def radialUpdateError (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField (Point P) :=
  gr o base (updated m h) W - gr o base m W - leadingRadial o base h

/-- The pressure defect `P = ∫ ⟨gr⟩_Y dR` of (8.12). -/
noncomputable def pressureDefect (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P := barMoment 0 (gr o base m W)

/-- The azimuthal flux defect `Jθ` of (8.15). -/
noncomputable def thetaDefect (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P :=
  barMoment 2 (thetaAxial base m + W 2 1)

/-- The axial flux defect `Jz` of (8.15), including the pressure term `-(1/2) ∫ R² ⟨gr⟩_Y dR`. -/
noncomputable def axialDefect (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ScalarField P :=
  barMoment 1 (axialAxial base m + W 2 2) - (1 / 2 : ℝ) • barMoment 2 (gr o base m W)

/-- The three defects `(P, Jθ, Jz)` as a vector. -/
noncomputable def defects (o : Operators (Point P)) (base m : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ℕ → P → Fin 3 → ℝ :=
  fun n p ↦ ![pressureDefect o base m W n p, thetaDefect base m W n p,
    axialDefect o base m W n p]

/-- The three linear rows of (8.25): the change of each defect that is linear in the increment. -/
noncomputable def linearRows (o : Operators (Point P)) (base h : Triple (Point P)) :
    ℕ → P → Fin 3 → ℝ := fun n p ↦
  ![barMoment 0 (leadingRadial o base h) n p,
    barMoment 2 (thetaLeading base h) n p,
    barMoment 1 (axialLeading base h) n p - (1 / 2) * barMoment 2 (leadingRadial o base h) n p]

/-- The three quadratic remainders of (8.27). -/
noncomputable def remainders (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) : ℕ → P → Fin 3 → ℝ := fun n p ↦
  ![barMoment 0 (radialUpdateError o base m h W) n p,
    barMoment 2 (thetaQuadratic m h) n p,
    barMoment 1 (axialQuadratic m h) n p -
      (1 / 2) * barMoment 2 (radialUpdateError o base m h W) n p]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The azimuthal flux of the updated triple splits into old, linear and quadratic parts. -/
theorem thetaAxial_update_split (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    thetaAxial base (updated m h) + W 2 1 =
      (thetaAxial base m + W 2 1) + thetaLeading base h + thetaQuadratic m h := by
  ext n x
  simp only [thetaAxial, updated, thetaLeading, thetaQuadratic, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The axial flux of the updated triple splits into old, linear and quadratic parts. -/
theorem axialAxial_update_split (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    axialAxial base (updated m h) + W 2 2 =
      (axialAxial base m + W 2 2) + axialLeading base h + axialQuadratic m h := by
  ext n x
  simp only [axialAxial, updated, axialLeading, axialQuadratic, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The radial source of the updated triple splits into old, linear and remainder parts. -/
theorem radial_update_split (o : Operators (Point P)) (base m h : Triple (Point P))
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) :
    gr o base (updated m h) W =
      gr o base m W + leadingRadial o base h + radialUpdateError o base m h W := by cas

section RemainderClasses

variable {s : StripData (Point P)} {o : Operators (Point P)} {κ H : ℝ}
  {base m h : Triple (Point P)} (ho : OperatorBounds s o κ)
  (hb : BaseBounds s base) (hm : CumulativeBounds s m) (hh : IncrementBounds s H h)
  (hH : 9 / 10 ≤ H)

include ho hm hh hH in
/-- The azimuthal quadratic flux lies in the class of exponent `H + 9/10 - 2κ`. -/
theorem thetaQuadratic_mem : MeanClass s (H + 9 / 10 - 2 * κ) (thetaQuadratic m h) := by
  have h1 : MeanClass s (H + 9 / 10) (m.axial * h.angular) := by
    simpa only [add_comm] using Class.product hm.axial hh.angular ho.weight_le_one
  have h2 := Class.product hh.axial hm.angular ho.weight_le_one
  have h3 := (Class.product hh.axial hh.angular ho.weight_le_one).mono_exponent
    (show H + 9 / 10 ≤ H + H from by linarith)
  exact ((h1.add h2).add h3).mono_exponent (by linarith [ho.kappa_nonneg])

include ho hm hh hH in
/-- The axial quadratic flux lies in the class of exponent `H + 9/10 - 2κ`. -/
theorem axialQuadratic_mem : MeanClass s (H + 9 / 10 - 2 * κ) (axialQuadratic m h) := by
  have h1 : MeanClass s (H + 9 / 10) ((2 : ℝ) • (m.axial * h.axial)) := by
    simpa only [add_comm] using Class.smul (Class.product hm.axial hh.axial ho.weight_le_one) 2
  have h2 := (Class.product hh.axial hh.axial ho.weight_le_one).mono_exponent
    (show H + 9 / 10 ≤ H + H from by linarith)
  exact (h1.add h2).mono_exponent (by linarith [ho.kappa_nonneg])

end RemainderClasses

/-! ## Radial slices -/

/-- The slice of a field at auxiliary coordinate zero, as a function of the radius. -/
noncomputable def slowSlice (f : ScalarField (Point P)) (n : ℕ) (p : P) (r : ℝ) : ℝ :=
  f n (r, (p, 0))

/-! ## The defects as the correction debt -/

/-- The three defects of a state are its correction debt. -/
theorem defects_eq_stateDebt (c : CorrectionState.Context (Point P))
    (u : CorrectionState.State (Point P)) :
    defects c.operators c.base u.mean u.covariance = CorrectionState.debt c u := rfl

end

end NavierStokes.DefectIncrementBounds
