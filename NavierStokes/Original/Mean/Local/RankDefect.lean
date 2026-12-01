/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Cycle.DefectIncrementBounds
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean

/-!
# Rank correction on the open slow domain

The five-dimensional moment correction of Section 8.6 is carried out here on
the local physical domain. Lemma 8.7 supplies the fixed linear map solving the
five radial moment equations (8.25). Lemma 8.8 computes the updated radial
source (8.26) and the recomputed defects (8.27), and places them in the
improved decay classes. The stream uses the variable similarity gauge. Its
zero weighted mass makes it equal to the same zero-axis primitive in every
containing gauge. All moment estimates use the local physical domain rather
than global slow data.

## Main definitions

* `LocalShell`: the local decay shell on the positive domain.
* `LocalTriple`, `LocalOperators`: local shells for triples and operators.
* `IsSlowOn`: slowness on a domain.
* `RankGeometry`: the geometric data of the rank stage.

## Main results

* `defects_after_solved_rows_on`: the defects once the rows are solved.
* `RankGeometry.debt_eq_remainders`: the debt equals the moment remainders.
* `RankGeometry.potential_class`, `RankGeometry.increment_bounds`: the class
  bounds for the rank stage.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.7: the five equations (8.25); Lemma 8.8: the remainder (8.26) and the defects (8.27).
-/

noncomputable section

namespace NavierStokes.LocalRankDefect

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval
open WeightedClasses MeanIncrementBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Points of the lifted domain: radius, slow parameter and fast torus variable. -/
abbrev Point (P : Type) := PressureStream.Lift P
export CorrectionState (ScalarField)

/-- The positive-radius part of the local slow domain over `U`. -/
noncomputable def positiveDomain (U : Set P) : Set (Point P) :=
  DefectIncrementBounds.positiveDomain ∩ PhysicalMeanDomain.slowDomain U

omit [NormedSpace ℝ P] in
/-- The positive local slow domain is open when `U` is open. -/
theorem positiveDomain_open {U : Set P} (hU : IsOpen U) : IsOpen (positiveDomain U) :=
  DefectIncrementBounds.positiveDomain_open.inter (PhysicalMeanDomain.slowDomain_open hU)

/-- Smoothness and radial support only where the slow parameter is used. -/
structure LocalShell (a b : ℝ) (U : Set P) (f : ScalarField (Point P)) : Prop where
  /-- The shell field is smooth on the slow physical domain. -/
  smooth : SmoothOn (PhysicalMeanDomain.slowDomain U) f
  /-- Every stage of the shell field is supported in the prescribed radial annulus. -/
  supported : ∀ n, PhysicalMeanDomain.SupportedOn a b U (f n)

namespace LocalShell

variable {a b : ℝ} {U : Set P} {f g : ScalarField (Point P)}

/-- A local shell field vanishes outside the radial band over `U`. -/
private theorem eq_zero_of_notMem (hf : LocalShell a b U f) (n : ℕ) (x : Point P)
    (hx : x.2.1 ∈ U) (hr : x.1 ∉ Icc a b) : f n x = 0 := by
  by_contra hn
  exact hr (hf.supported n x hx hn)

/-- Local shell fields are closed under addition. -/
theorem add (hf : LocalShell a b U f) (hg : LocalShell a b U g) :
    LocalShell a b U (f + g) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  intro n x hx hn
  by_contra hr
  exact hn (by simp [hf.eq_zero_of_notMem n x hx hr, hg.eq_zero_of_notMem n x hx hr])

/-- Local shell fields are closed under negation. -/
theorem neg (hf : LocalShell a b U f) : LocalShell a b U (-f) :=
  ⟨hf.smooth.neg, fun n x hx hn ↦ hf.supported n x hx (neg_ne_zero.mp hn)⟩

/-- Local shell fields are closed under subtraction. -/
theorem sub (hf : LocalShell a b U f) (hg : LocalShell a b U g) :
    LocalShell a b U (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Local shell fields are closed under multiplication. -/
theorem mul (hf : LocalShell a b U f) (hg : LocalShell a b U g) :
    LocalShell a b U (f * g) :=
  ⟨hf.smooth.mul hg.smooth, fun n x hx hn ↦ hf.supported n x hx (left_ne_zero_of_mul hn)⟩

/-- Multiplying by a stage-dependent constant preserves local shells. -/
theorem band_mul (hf : LocalShell a b U f) (c : ℕ → ℝ) :
    LocalShell a b U (fun n x ↦ c n * f n x) :=
  ⟨fun n ↦ contDiffOn_const.mul (hf.smooth n),
    fun n x hx hn ↦ hf.supported n x hx (right_ne_zero_of_mul hn)⟩

/-- Scalar multiples of local shell fields are local shell fields. -/
theorem smul (hf : LocalShell a b U f) (c : ℝ) : LocalShell a b U (c • f) :=
  hf.band_mul (fun _ ↦ c)

/-- A directional derivative of a local shell field is a local shell field. -/
theorem directional (hf : LocalShell a b U f) (hU : IsOpen U) (v : Point P) :
    LocalShell a b U (fun n x ↦ fderiv ℝ (f n) x v) := by
  refine ⟨hf.smooth.directional (PhysicalMeanDomain.slowDomain_open hU) v, ?_⟩
  intro n x hx hn
  by_contra hr
  have he : f n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(PhysicalMeanDomain.slowDomain_open hU).mem_nhds hx,
      (isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds hr] with y hy hyr
    exact hf.eq_zero_of_notMem n y hy hyr
  exact hn (by change fderiv ℝ (f n) x v = 0; rw [he.fderiv_eq]; simp)

/-- Multiplying by a coefficient smooth on the positive domain preserves local shells. -/
theorem coefficient_mul (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U)
    (hg : SmoothOn (positiveDomain U) g) : LocalShell a b U (g * f) := by
  refine ⟨?_, fun n x hx hn ↦ hf.supported n x hx (right_ne_zero_of_mul hn)⟩
  intro n x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hr : x.1 < a
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Point P ↦ (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [(PhysicalMeanDomain.slowDomain_open hU).mem_nhds hx,
      (isOpen_lt continuous_fst continuous_const).mem_nhds hr] with y hy hyr
    simp only [Pi.mul_apply, hf.eq_zero_of_notMem n y hy
        (fun hm ↦ (not_le_of_gt hyr) hm.1), mul_zero]
  · have hp : x ∈ positiveDomain U := ⟨ha.trans_le (le_of_not_gt hr), hx⟩
    exact ((hg n).contDiffAt ((positiveDomain_open hU).mem_nhds hp)).mul
      ((hf.smooth n).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hx))

/-- Right multiplication by a coefficient smooth on the positive domain preserves local shells. -/
theorem mul_coefficient (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U)
    (hg : SmoothOn (positiveDomain U) g) : LocalShell a b U (f * g) := by
  simpa only [mul_comm] using hf.coefficient_mul ha hU hg

/-- Freezing the slow parameter at a point of `U` gives a shell field of the fixed-parameter theory.
-/
private theorem freeze (hf : LocalShell a b U f) (hU : IsOpen U) {x : P} (hx : x ∈ U) :
    DefectIncrementBounds.Shell a b (fun n ↦ PhysicalMeanDomain.freezeSlow x (f n)) := by
  refine ⟨fun n ↦ VariableGaugeMean.freezeSlow_contDiff hU hx (hf.smooth n), ?_⟩
  intro n z hz
  exact hf.supported n (z.1, (x, z.2.2)) hx hz

end LocalShell

/-- All three components of a mean triple are local shell fields. -/
def LocalTriple (a b : ℝ) (U : Set P) (m : Triple (Point P)) : Prop :=
  m.Properties (LocalShell a b U) (LocalShell a b U) (LocalShell a b U)

/-- Updating a local triple by a local increment gives a local triple. -/
theorem LocalTriple.updated {a b : ℝ} {U : Set P} {m h : Triple (Point P)}
    (hm : LocalTriple a b U m) (hh : LocalTriple a b U h) :
    LocalTriple a b U (updated m h) :=
  ⟨hm.radial.add hh.radial, hm.angular.add hh.angular, hm.axial.add hh.axial⟩

/-- A local triple is smooth on the local slow domain. -/
theorem LocalTriple.smooth {a b : ℝ} {U : Set P} {m : Triple (Point P)}
    (hm : LocalTriple a b U m) : SmoothTriple (PhysicalMeanDomain.slowDomain U) m :=
  ⟨hm.radial.smooth, hm.angular.smooth, hm.axial.smooth⟩

/-- Operators whose radius is the first coordinate and whose radial profile is smooth on the
positive domain. -/
structure LocalOperators (U : Set P) (o : Operators (Point P)) : Prop where
  /-- The radial operator coordinate is the first coordinate of the product domain. -/
  radius_eq : o.radius = Prod.fst
  /-- The radial operator profile is smooth on the positive radial domain. -/
  radialProfile : ContDiffOn ℝ ∞ o.radialProfile (positiveDomain U)

/-- The inverse radius is smooth on the positive local domain. -/
theorem LocalOperators.invRadius_smooth {U : Set P} {o : Operators (Point P)}
    (ho : LocalOperators U o) : SmoothOn (positiveDomain U) o.invRadius := by
  intro n
  change ContDiffOn ℝ ∞ (fun x ↦ (o.radius x)⁻¹) (positiveDomain U)
  rw [ho.radius_eq]
  exact contDiffOn_fst.inv (fun _ hx ↦ (ne_of_gt hx.1))

namespace LocalShell

variable {a b : ℝ} {U : Set P} {f : ScalarField (Point P)} {o : Operators (Point P)}

/-- The radial derivative preserves local shells. -/
theorem dr (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U) (ho : LocalOperators U o) :
    LocalShell a b U (o.dr f) := by
  exact (hf.directional hU o.eR).add
    (((hf.directional hU o.vR).coefficient_mul ha hU
        (fun _ ↦ ho.radialProfile)).band_mul o.radialFrequency)

/-- The axial derivative preserves local shells. -/
theorem dz (hf : LocalShell a b U f) (hU : IsOpen U) (o : Operators (Point P)) :
    LocalShell a b U (o.dz f) := (hf.directional hU o.eZ).band_mul o.epsilon

/-- The time derivative preserves local shells. -/
theorem time (hf : LocalShell a b U f) (hU : IsOpen U) (o : Operators (Point P)) :
    LocalShell a b U (o.time f) :=
  ((hf.directional hU o.eT).band_mul o.epsilon).neg.add
    ((hf.directional hU o.vT).band_mul o.fastCoefficient)

/-- Multiplying by the inverse radius preserves local shells. -/
theorem inv_mul (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U)
    (ho : LocalOperators U o) : LocalShell a b U (o.invRadius * f) :=
  hf.coefficient_mul ha hU ho.invRadius_smooth

/-- The radial divergence operator preserves local shells. -/
theorem radialDiv (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U)
    (ho : LocalOperators U o) (c : ℝ) : LocalShell a b U (o.radialDiv c f) :=
  (hf.dr ha hU ho).add ((hf.inv_mul ha hU ho).smul c)

/-- The viscous operator preserves local shells. -/
theorem viscosity (hf : LocalShell a b U f) (ha : 0 < a) (hU : IsOpen U)
    (ho : LocalOperators U o) (c : ℝ) : LocalShell a b U (o.viscosity c f) :=
  (((((hf.dr ha hU ho).dr ha hU ho).add ((hf.dr ha hU ho).inv_mul ha hU ho)).add
    ((hf.dz hU o).dz hU o)).sub
        (((hf.inv_mul ha hU ho).inv_mul ha hU ho).smul c)).band_mul o.epsilon

end LocalShell

section FluxSupport

variable {a b : ℝ} (ha : 0 < a) {U : Set P} (hU : IsOpen U)
  {base m h : Triple (Point P)} (hb : SmoothTriple (positiveDomain U) base)
  (hm : LocalTriple a b U m) (hh : LocalTriple a b U h)

include ha hU hb hm in
/-- The azimuthal-axial flux term is a local shell field. -/
theorem thetaAxial_localShell : LocalShell a b U (thetaAxial base m) :=
  ((hm.angular.coefficient_mul ha hU hb.axial).add
    (hm.axial.coefficient_mul ha hU hb.angular)).add (hm.axial.mul hm.angular)

include ha hU hb hm in
/-- The axial-axial flux term is a local shell field. -/
theorem axialAxial_localShell : LocalShell a b U (axialAxial base m) :=
  ((hm.axial.coefficient_mul ha hU hb.axial).smul 2).add (hm.axial.mul hm.axial)

include ha hU hb hm in
/-- The axial-radial flux term is a local shell field. -/
private theorem axialRadial_localShell : LocalShell a b U (axialRadial base m) :=
  ((hm.axial.coefficient_mul ha hU hb.radial).add
    (hm.radial.mul_coefficient ha hU hb.axial)).add (hm.radial.mul hm.axial)

include ha hU hb hm in
/-- The radial-radial flux term is a local shell field. -/
private theorem radialRadial_localShell : LocalShell a b U (radialRadial base m) :=
  ((hm.radial.coefficient_mul ha hU hb.radial).smul 2).add (hm.radial.mul hm.radial)

include ha hU hb hm in
/-- The radial-angular flux term is a local shell field. -/
private theorem radialAngular_localShell : LocalShell a b U (radialAngular base m) :=
  ((hm.angular.coefficient_mul ha hU hb.angular).smul 2).add (hm.angular.mul hm.angular)

include ha hU hb hm in
/-- The radial source `gr` of (8.3) is a local shell field. -/
theorem gr_localShell {o : Operators (Point P)} (ho : LocalOperators U o)
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, LocalShell a b U (W i j)) :
    LocalShell a b U (gr o base m W) :=
  (((((hm.radial.time hU o).add
    (((radialRadial_localShell ha hU hb hm).add (hW 0 0)).radialDiv ha hU ho 1)).add
    (((axialRadial_localShell ha hU hb hm).add (hW 2 0)).dz hU o)).sub
    (((radialAngular_localShell ha hU hb hm).add (hW 1 1)).inv_mul ha hU ho)).sub
    (hm.radial.viscosity ha hU ho 1)).neg

include ha hU hb hh in
/-- The linear radial source of the increment is a local shell field. -/
private theorem leadingRadial_localShell {o : Operators (Point P)} (ho : LocalOperators U o) :
    LocalShell a b U (leadingRadial o base h) :=
  (((hh.angular.coefficient_mul ha hU hb.angular).smul 2).inv_mul ha hU ho)

include hm hh in
/-- The azimuthal quadratic flux of the increment is a local shell field. -/
theorem thetaQuadratic_localShell : LocalShell a b U (DefectIncrementBounds.thetaQuadratic m h) :=
  ((hm.axial.mul hh.angular).add (hh.axial.mul hm.angular)).add (hh.axial.mul hh.angular)

include hm hh in
/-- The axial quadratic flux of the increment is a local shell field. -/
theorem axialQuadratic_localShell : LocalShell a b U (DefectIncrementBounds.axialQuadratic m h) :=
  ((hm.axial.mul hh.axial).smul 2).add (hh.axial.mul hh.axial)

include ha hU hb hh in
/-- The azimuthal flux linear in the base is a local shell field. -/
private theorem thetaLeading_localShell :
    LocalShell a b U (DefectIncrementBounds.thetaLeading base h) :=
  (hh.angular.coefficient_mul ha hU hb.axial).add (hh.axial.coefficient_mul ha hU hb.angular)

include ha hU hb hh in
/-- The axial flux linear in the base is a local shell field. -/
private theorem axialLeading_localShell :
    LocalShell a b U (DefectIncrementBounds.axialLeading base h) :=
  (hh.axial.coefficient_mul ha hU hb.axial).smul 2

include ha hU hb hm hh in
/-- The quadratic radial remainder `R g` of (8.26) is a local shell field. -/
theorem radialUpdateError_localShell {o : Operators (Point P)} (ho : LocalOperators U o)
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, LocalShell a b U (W i j)) :
    LocalShell a b U (DefectIncrementBounds.radialUpdateError o base m h W) :=
  ((gr_localShell ha hU hb (hm.updated hh) ho W hW).sub
    (gr_localShell ha hU hb hm ho W hW)).sub (leadingRadial_localShell ha hU hb hh ho)

end FluxSupport

open DefectIncrementBounds

/-- Radial moments of a slow slice of a local shell field are integrable. -/
private theorem LocalShell.sliceIntegrable {a b : ℝ} {U : Set P} {f : ScalarField (Point P)}
    (hf : LocalShell a b U f) (k n : ℕ) {p : P} (hp : p ∈ U) :
    Integrable (fun r ↦ r ^ k * slowSlice f n p r) :=
  IntegratedMeanBalances.weighted_integrable
    (continuousOn_univ.1 ((hf.smooth n).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ by exact hp))
    (HasCompactSupport.intro isCompact_Icc fun r hr ↦ by
      by_contra h
      exact hr (hf.supported n (r, (p, 0)) hp h)) k

/-- Radial moments are additive on local shell fields. -/
private theorem barMoment_add_on {a b : ℝ} {U : Set P} (hU : IsOpen U) {f g : ScalarField (Point P)}
    (hf : LocalShell a b U f) (hg : LocalShell a b U g) (k n : ℕ) {p : P} (hp : p ∈ U) :
    barMoment k (f + g) n p = barMoment k f n p + barMoment k g n p := by
  have h := congrFun (congrFun (barMoment_add (hf.freeze hU hp) (hg.freeze hU hp) k) n) p
  simpa only [barMoment_apply, PressureStream.torusAverage, PressureStream.torusInner,
    PhysicalMeanDomain.freezeSlow, Pi.add_apply] using h

/-- Radial moments are subtractive on local shell fields. -/
theorem barMoment_sub_on {a b : ℝ} {U : Set P} (hU : IsOpen U) {f g : ScalarField (Point P)}
    (hf : LocalShell a b U f) (hg : LocalShell a b U g) (k n : ℕ) {p : P} (hp : p ∈ U) :
    barMoment k (f - g) n p = barMoment k f n p - barMoment k g n p := by
  have h := congrFun (congrFun (barMoment_sub (hf.freeze hU hp) (hg.freeze hU hp) k) n) p
  simpa only [barMoment_apply, PressureStream.torusAverage, PressureStream.torusInner,
    PhysicalMeanDomain.freezeSlow, Pi.sub_apply] using h

section ExactMoments

variable {a b : ℝ} (ha : 0 < a) {U : Set P} (hU : IsOpen U)
  {o : Operators (Point P)} (hop : LocalOperators U o)
  {base m h : Triple (Point P)} (hb : SmoothTriple (positiveDomain U) base)
  (hm : LocalTriple a b U m) (hh : LocalTriple a b U h)
  (W : Fin 3 → Fin 3 → ScalarField (Point P)) (hW : ∀ i j, LocalShell a b U (W i j))

include ha hU hop hb hm hh hW in
/-- The five defects after an update are the old defects plus the linear rows plus the remainders
of (8.27); so if the linear rows cancel the old defects, the updated defects are the remainders. -/
theorem defects_after_solved_rows_on (n : ℕ) {p : P} (hp : p ∈ U)
    (hrows : linearRows o base h n p = -defects o base m W n p) :
    defects o base (updated m h) W n p = remainders o base m h W n p := by
  have hr0 := gr_localShell ha hU hb hm hop W hW
  have hrl := leadingRadial_localShell ha hU hb hh hop
  have hrr := radialUpdateError_localShell ha hU hb hm hh hop W hW
  have hP : pressureDefect o base (updated m h) W n p = pressureDefect o base m W n p +
      barMoment 0 (leadingRadial o base h) n p +
        barMoment 0 (radialUpdateError o base m h W) n p := by
    unfold pressureDefect
    rw [radial_update_split, barMoment_add_on hU (hr0.add hrl) hrr 0 n hp,
      barMoment_add_on hU hr0 hrl 0 n hp]
  have hT : thetaDefect base (updated m h) W n p = thetaDefect base m W n p +
      barMoment 2 (thetaLeading base h) n p + barMoment 2 (thetaQuadratic m h) n p := by
    have h0 := (thetaAxial_localShell ha hU hb hm).add (hW 2 1)
    have hl := thetaLeading_localShell ha hU hb hh
    unfold thetaDefect
    rw [thetaAxial_update_split, barMoment_add_on hU (h0.add hl) (thetaQuadratic_localShell hm hh)
      2 n hp, barMoment_add_on hU h0 hl 2 n hp]
  have hZ : axialDefect o base (updated m h) W n p = axialDefect o base m W n p +
      (barMoment 1 (axialLeading base h) n p - (1 / 2) * barMoment 2 (leadingRadial o base h) n p) +
      (barMoment 1 (axialQuadratic m h) n p -
        (1 / 2) * barMoment 2 (radialUpdateError o base m h W) n p) := by
    have hz0 := (axialAxial_localShell ha hU hb hm).add (hW 2 2)
    have hzl := axialLeading_localShell ha hU hb hh
    unfold axialDefect
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [axialAxial_update_split, radial_update_split,
      barMoment_add_on hU (hz0.add hzl) (axialQuadratic_localShell hm hh) 1 n hp,
      barMoment_add_on hU hz0 hzl 1 n hp,
      barMoment_add_on hU (hr0.add hrl) hrr 2 n hp, barMoment_add_on hU hr0 hrl 2 n hp]
    ring
  have hU' : defects o base (updated m h) W n p =
      defects o base m W n p + linearRows o base h n p + remainders o base m h W n p := by
    funext i
    fin_cases i <;> simp [defects, linearRows, remainders, hP, hT, hZ]
  rw [hU', hrows]
  simp

end ExactMoments

/-- A field is slow on `U` when it does not depend on the fast torus variable over `U`. -/
noncomputable def IsSlowOn (U : Set P) (f : ScalarField (Point P)) : Prop :=
  ∀ n R p, p ∈ U → ∀ Y, f n (R, (p, Y)) = slowSlice f n p R

namespace IsSlowOn

variable {U : Set P} {f g : ScalarField (Point P)}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Slow fields are closed under addition. -/
theorem add (hf : IsSlowOn U f) (hg : IsSlowOn U g) : IsSlowOn U (f + g) := by
  intro n R p hp Y
  simp only [Pi.add_apply, slowSlice, hf n R p hp Y, hg n R p hp Y]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Slow fields are closed under multiplication. -/
theorem mul (hf : IsSlowOn U f) (hg : IsSlowOn U g) : IsSlowOn U (f * g) := by
  intro n R p hp Y
  simp only [Pi.mul_apply, slowSlice, hf n R p hp Y, hg n R p hp Y]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Scalar multiples of slow fields are slow. -/
theorem smul (hf : IsSlowOn U f) (c : ℝ) : IsSlowOn U (c • f) := by
  intro n R p hp Y
  simp only [Pi.smul_apply, smul_eq_mul, slowSlice, hf n R p hp Y]

end IsSlowOn

/-- The inverse radius is slow. -/
private theorem LocalOperators.invRadius_slow {U : Set P} {o : Operators (Point P)}
    (ho : LocalOperators U o) : IsSlowOn U o.invRadius := by
  intro n R p _ Y
  simp only [Operators.invRadius, slowSlice, ho.radius_eq]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A radial moment of a slow field is the moment of its slice. -/
private theorem barMoment_slow_on {U : Set P} {f : ScalarField (Point P)}
    (hf : IsSlowOn U f) (k n : ℕ) {p : P} (hp : p ∈ U) :
    barMoment k f n p = ∫ R, R ^ k * slowSlice f n p R := by
  rw [barMoment_apply]
  apply integral_congr_ae
  filter_upwards [] with R
  congr 1
  simp [PressureStream.torusAverage, PressureStream.torusInner, hf n R p hp]

/-- For slow data, the five-row solution of Lemma 8.7 makes the linear rows cancel the defects. -/
private theorem linearRows_eq_neg_of_fiveRows_on {a b : ℝ} (ha : 0 < a) {U : Set P} (hU : IsOpen U)
    {o : Operators (Point P)} (hop : LocalOperators U o) {base m h : Triple (Point P)}
    (hb : SmoothTriple (positiveDomain U) base) (hh : LocalTriple a b U h)
    (hV : IsSlowOn U base.angular) (hG : IsSlowOn U base.axial)
    (hv : IsSlowOn U h.angular) (hg : IsSlowOn U h.axial)
    (W : Fin 3 → Fin 3 → ScalarField (Point P)) (n : ℕ) {p : P} (hp : p ∈ U)
    (hrows : FiveRowRank.FiveRows (slowSlice base.angular n p) (slowSlice base.axial n p)
      (defects o base m W n p) (slowSlice h.angular n p) (slowSlice h.axial n p)) :
    linearRows o base h n p = -defects o base m W n p := by
  have hrslow : IsSlowOn U (leadingRadial o base h) :=
    hop.invRadius_slow.mul ((hV.mul hv).smul 2)
  have htslow : IsSlowOn U (thetaLeading base h) := (hG.mul hv).add (hV.mul hg)
  have hzslow : IsSlowOn U (axialLeading base h) := (hG.mul hg).smul 2
  have hrs := leadingRadial_localShell ha hU hb hh hop
  have hzs := axialLeading_localShell ha hU hb hh
  funext i
  fin_cases i
  · change barMoment 0 (leadingRadial o base h) n p = -(defects o base m W n p 0)
    rw [barMoment_slow_on hrslow 0 n hp]
    calc
      _ = ∫ R, (2 * slowSlice base.angular n p R / R) * slowSlice h.angular n p R := by
        apply integral_congr_ae
        filter_upwards [] with R
        simp only [slowSlice, leadingRadial, Operators.invRadius, hop.radius_eq,
          Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul, div_eq_mul_inv]
        ring
      _ = _ := hrows.2.2.1
  · change barMoment 2 (thetaLeading base h) n p = -(defects o base m W n p 1)
    rw [barMoment_slow_on htslow 2 n hp]
    exact hrows.2.2.2.1
  · change barMoment 1 (axialLeading base h) n p - (1 / 2) * barMoment 2
        (leadingRadial o base h) n p =
        -(defects o base m W n p 2)
    rw [barMoment_slow_on hzslow 1 n hp, barMoment_slow_on hrslow 2 n hp]
    calc
      _ = ∫ R, R ^ (1 : ℕ) * slowSlice (axialLeading base h) n p R -
          (1 / 2) * (R ^ (2 : ℕ) * slowSlice (leadingRadial o base h) n p R) := by
        rw [integral_sub (hzs.sliceIntegrable 1 n hp)
            ((hrs.sliceIntegrable 2 n hp).const_mul (1 / 2)),
          integral_const_mul]
      _ = ∫ R, 2 * R * slowSlice base.axial n p R * slowSlice h.axial n p R -
          R * slowSlice base.angular n p R * slowSlice h.angular n p R := by
        apply integral_congr_ae
        filter_upwards [] with R
        simp only [slowSlice, axialLeading, leadingRadial, Operators.invRadius, hop.radius_eq,
          Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_one]
        by_cases hr : R = 0
        · simp [hr]
        · field_simp
      _ = _ := hrows.2.2.2.2

/-! ## The constructed rank source and the variable gauge -/

/-- A zero-mass slow source removes the variable gauge cutoff: the variable-gauge stream potential
is the fixed stream potential at the local gauge endpoints. -/
private theorem slow_gaugePotential_eq_scaledPrimitive {a b d M : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (ell : P → ℝ) (v : Plane) (f : ℝ × P → ℝ)
    (p : Point P) (hl : 0 < ell p.2.1)
    (hf : ContDiff ℝ ∞ (fun R ↦ f (R, p.2.1)))
    (hs : support (fun R ↦ f (R, p.2.1)) ⊆ Icc (ell p.2.1 * a) (ell p.2.1 * b))
    (hm : (∫ R, R * f (R, p.2.1)) = 0) :
    VariableGaugeMean.streamPotential d a b M ell v (MeanRankUpdate.slowLift f) p =
      MeanRankUpdate.scaledPrimitive (fun R ↦ f (R, p.2.1)) p.1 := by
  rw [VariableGaugeMean.streamPotential_eq_fixed]
  exact MeanRankUpdate.slow_streamPotential_eq_scaledPrimitive_slice (M := M)
    (mul_pos hl ha) (mul_lt_mul_of_pos_left hab hl) hd v f p hf hs hm

/-- The desired axial increment of the rank stage is smooth along each radial slice. -/
private theorem rankDesired_slice_smooth (r : CorrectionState.RankData P)
    (c : CorrectionState.Context (Point P)) (u : CorrectionState.State (Point P)) (n : ℕ) (x : P) :
    ContDiff ℝ ∞ (fun R ↦ CorrectionState.rankDesiredAxial r c u n (R, x)) :=
  MeanRankUpdate.desiredAxialIncrement_smooth r.lambda (r.coefficient n x) r.inner r.outer
    (r.length n x) (r.velocity n x) (CorrectionState.debt c u n x)

/-- Primitive rank data and the base patch model, restricted to the
open physical slow domain.  Invertibility, masses, and rows are conclusions. -/
structure RankGeometry (g : VariableGaugeMean.GaugeData P) (r : CorrectionState.RankData P)
    (U : Set P) (c : CorrectionState.Context (Point P))
        (u : CorrectionState.State (Point P)) : Prop where
  /-- The inner radius of the primitive gauge annulus is positive. -/
  primitive_inner_pos : 0 < g.radial.inner
  /-- The radial gauge exponent is positive. -/
  exponent_pos : 0 < g.radial.exponent
  /-- The rank background exponent is positive. -/
  lambda_pos : 0 < r.lambda
  /-- The inner rank-patch radius is positive. -/
  inner_pos : 0 < r.inner
  /-- The rank patch has strictly ordered inner and outer radii. -/
  inner_lt_outer : r.inner < r.outer
  /-- The rank background coefficient is nonzero on the parameter domain. -/
  coefficient_ne : ∀ n x, x ∈ U → r.coefficient n x ≠ 0
  /-- The rank-patch length scale is positive on the parameter domain. -/
  length_pos : ∀ n x, x ∈ U → 0 < r.length n x
  /-- The rank velocity parameter is nonzero on the parameter domain. -/
  velocity_ne : ∀ n x, x ∈ U → r.velocity n x ≠ 0
  /-- The rank background coefficient is smooth at every stage. -/
  coefficient_smooth : ∀ n, ContDiffOn ℝ ∞ (r.coefficient n) U
  /-- The rank-patch length scale is smooth at every stage. -/
  length_smooth : ∀ n, ContDiffOn ℝ ∞ (r.length n) U
  /-- The rank velocity parameter is smooth at every stage. -/
  velocity_smooth : ∀ n, ContDiffOn ℝ ∞ (r.velocity n) U
  /-- The moment debt of the current state is smooth at every stage. -/
  debt_smooth : ∀ n, ContDiffOn ℝ ∞ (CorrectionState.debt c u n) U
  /-- The primitive gauge length is positive on the parameter domain. -/
  gauge_length_pos : ∀ n x, x ∈ U → 0 < g.length n x
  /-- The rank patch begins no earlier than the inner edge of the primitive gauge annulus. -/
  gauge_left : ∀ n x, x ∈ U → g.length n x * g.radial.inner ≤ r.length n x * r.inner
  /-- The rank patch ends no later than the outer edge of the primitive gauge annulus. -/
  gauge_right : ∀ n x, x ∈ U → r.length n x * r.outer ≤ g.length n x * g.radial.outer
  /-- The base angular velocity equals the rank background on the open rank patch. -/
  angular_model : ∀ n x, x ∈ U → ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
    c.base.angular n (R, (x, 0)) =
      MeanRankUpdate.background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x) R
  /-- The base axial velocity vanishes on the open rank patch. -/
  axial_model : ∀ n x, x ∈ U → ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
    c.base.axial n (R, (x, 0)) = 0

namespace RankGeometry

variable {g : VariableGaugeMean.GaugeData P} {r : CorrectionState.RankData P} {U : Set P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (hg : RankGeometry g r U c u)

include hg

/-- The slow lift of the angular rank increment is smooth on the local slow domain. -/
theorem angular_lift_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n))
      (PhysicalMeanDomain.slowDomain U) :=
  (MeanRankUpdate.angularFamily_contDiffOn r.lambda r.inner r.outer
    (hg.length_smooth n) (hg.velocity_smooth n) (hg.coefficient_smooth n) (hg.debt_smooth n)
    (fun x hx ↦ (hg.length_pos n x hx).ne') (hg.velocity_ne n) (hg.coefficient_ne n)).comp
    (contDiffOn_fst.prodMk contDiffOn_snd.fst)
    (fun _ hp ↦ ⟨mem_univ _, hp⟩)

/-- The slow lift of the desired axial increment is smooth on the local slow domain. -/
theorem desired_lift_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n))
      (PhysicalMeanDomain.slowDomain U) :=
  (MeanRankUpdate.desiredAxialFamily_contDiffOn r.lambda r.inner r.outer
    (hg.length_smooth n) (hg.velocity_smooth n) (hg.coefficient_smooth n) (hg.debt_smooth n)
    (fun x hx ↦ (hg.length_pos n x hx).ne') (hg.velocity_ne n) (hg.coefficient_ne n)).comp
    (contDiffOn_fst.prodMk contDiffOn_snd.fst)
    (fun _ hp ↦ ⟨mem_univ _, hp⟩)

/-- Each radial slice of the desired axial increment is supported in the rank band. -/
theorem desired_slice_support (n : ℕ) {x : P} (hx : x ∈ U) {lo hi : ℝ}
    (hlo : lo ≤ r.length n x * r.inner) (hhi : r.length n x * r.outer ≤ hi) :
    support (fun R ↦ CorrectionState.rankDesiredAxial r c u n (R, x)) ⊆ Icc lo hi := by
  intro R hR
  change MeanRankUpdate.desiredAxialIncrement r.lambda (r.coefficient n x) r.inner r.outer
    (r.length n x) (r.velocity n x) (CorrectionState.debt c u n x) R ≠ 0 at hR
  have h := MeanRankUpdate.desiredAxialIncrement_tsupport r.lambda (r.coefficient n x)
    r.inner r.outer (r.velocity n x) (hg.length_pos n x hx) hg.inner_lt_outer
    (CorrectionState.debt c u n x) (subset_tsupport _ hR)
  exact ⟨hlo.trans h.1.le, h.2.le.trans hhi⟩

/-- The desired axial increment is supported in any band containing the rank band. -/
private theorem desired_supported {a b : ℝ}
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b) (n : ℕ) :
    PhysicalMeanDomain.SupportedOn a b U
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) := by
  intro p hp hn
  exact hg.desired_slice_support n hp (hleft n _ hp) (hright n _ hp) hn

/-- The angular rank increment is supported in any band containing the rank band. -/
private theorem angular_supported {a b : ℝ}
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b) (n : ℕ) :
    PhysicalMeanDomain.SupportedOn a b U
      (MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)) := by
  intro p hp hn
  change MeanRankUpdate.angularIncrement r.lambda (r.coefficient n p.2.1) r.inner r.outer
    (r.length n p.2.1) (r.velocity n p.2.1) (CorrectionState.debt c u n p.2.1) p.1 ≠ 0 at hn
  have h := MeanRankUpdate.angularIncrement_tsupport r.lambda (r.coefficient n p.2.1)
    r.inner r.outer (r.velocity n p.2.1) (hg.length_pos n p.2.1 hp) hg.inner_lt_outer
    (CorrectionState.debt c u n p.2.1) (subset_tsupport _ hn)
  exact ⟨(hleft n _ hp).trans h.1.le, h.2.le.trans (hright n _ hp)⟩

/-- The desired axial increment has zero weighted mass on every slice. -/
private theorem desired_mass_zero (n : ℕ) {x : P} (hx : x ∈ U) :
    (∫ R, R * CorrectionState.rankDesiredAxial r c u n (R, x)) = 0 :=
  (CorrectionState.rank_model_rows r c u n x hg.lambda_pos (hg.coefficient_ne n x hx)
    hg.inner_pos hg.inner_lt_outer (hg.length_pos n x hx) (hg.velocity_ne n x hx)).2.1

/-- The rank potential is the scaled zero-axis primitive of the desired increment. -/
private theorem potential_eq_scaledPrimitive (n : ℕ) {p : Point P} (hp : p.2.1 ∈ U) :
    VariableGaugeMean.rankPotential g r c u n p =
      MeanRankUpdate.scaledPrimitive
          (fun R ↦ CorrectionState.rankDesiredAxial r c u n (R, p.2.1)) p.1 := by
  exact slow_gaugePotential_eq_scaledPrimitive (M := g.radial.frequency n)
    hg.primitive_inner_pos g.radial.inner_lt_outer
    hg.exponent_pos (g.length n) g.radial.radialDirection
        (CorrectionState.rankDesiredAxial r c u n) p
    (hg.gauge_length_pos n _ hp)
    (rankDesired_slice_smooth r c u n p.2.1)
    (hg.desired_slice_support n hp (hg.gauge_left n _ hp) (hg.gauge_right n _ hp))
    (hg.desired_mass_zero n hp)

/-- The rank potential equals the fixed-gauge stream potential on the band `[a, b]`. -/
private theorem potential_eq_fixed {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (n : ℕ) {p : Point P} (hp : p.2.1 ∈ U) :
    VariableGaugeMean.rankPotential g r c u n p =
      PressureStream.streamPotential g.radial.exponent a b (g.radial.frequency n)
        ((0 : P), g.radial.radialDirection)
        (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) p := by
  rw [hg.potential_eq_scaledPrimitive n hp]
  exact (MeanRankUpdate.slow_streamPotential_eq_scaledPrimitive_slice (M := g.radial.frequency n)
    ha hab hg.exponent_pos g.radial.radialDirection (CorrectionState.rankDesiredAxial r c u n) p
    (rankDesired_slice_smooth r c u n p.2.1)
    (hg.desired_slice_support n hp (hleft n _ hp) (hright n _ hp)) (hg.desired_mass_zero n hp)).symm

variable [FiniteDimensional ℝ P]

/-- The rank potential is a local shell field. -/
theorem potential_localShell {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b) :
    LocalShell a b U (VariableGaugeMean.rankPotential g r c u) := by
  constructor
  · intro n
    exact (PhysicalMeanDomain.streamPotential_contDiffOn (M := g.radial.frequency n)
      ha hab hg.exponent_pos g.radial.radialDirection hU (hg.desired_lift_smooth n)
      (hg.desired_supported hleft hright n)).congr
        (fun p hp ↦ hg.potential_eq_fixed ha hab hleft hright n hp)
  · intro n p hp hn
    rw [hg.potential_eq_fixed ha hab hleft hright n hp] at hn
    exact ((PhysicalMeanDomain.streamPotential_fiberLocal g.radial.exponent
        a b (g.radial.frequency n)
      g.radial.radialDirection).supportedOn
        (fun _ hf hs ↦ PressureStream.streamPotential_supported ha hab hg.exponent_pos _ hf hs)
        hU (hg.desired_lift_smooth n) (hg.desired_supported hleft hright n)) p hp hn

/-- The variable-gauge axial stream is the desired rank source. -/
private theorem axial_exact {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (n : ℕ) {p : Point P} (hp : p.2.1 ∈ U) :
    (VariableGaugeMean.rankIncrementState g r axial c u).axial n p =
      CorrectionState.rankDesiredAxial r c u n (p.1, p.2.1) := by
  have he : VariableGaugeMean.rankPotential g r c u n =ᶠ[𝓝 p]
      PressureStream.streamPotential g.radial.exponent a b (g.radial.frequency n)
        ((0 : P), g.radial.radialDirection)
        (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) := by
    filter_upwards [(PhysicalMeanDomain.slowDomain_open hU).mem_nhds hp] with z hz
    exact hg.potential_eq_fixed ha hab hleft hright n hz
  have hF := PhysicalMeanDomain.streamPotential_contDiffOn (M := g.radial.frequency n)
    ha hab hg.exponent_pos g.radial.radialDirection hU (hg.desired_lift_smooth n)
    (hg.desired_supported hleft hright n)
  have h := MeanRankUpdate.slow_streamGamma_eq_desired_slice
      (M := g.radial.frequency n) ha hab hg.exponent_pos
    g.radial.radialDirection (CorrectionState.rankDesiredAxial r c u n) p
    (rankDesired_slice_smooth r c u n p.2.1)
    (hg.desired_slice_support n hp (hleft n _ hp) (hright n _ hp))
    (hg.desired_mass_zero n hp)
    ((hF.contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hp)).differentiableAt
        (by simp))
  simpa only [VariableGaugeMean.rankIncrementState,
      PressureStream.streamGamma, PressureStream.graphDr,
    PressureStream.divideRadius, he.fderiv_eq, he.self_of_nhds] using h

end RankGeometry

/-- The stream beta field is linear in the stream direction. -/
theorem streamBeta_smul (a : ℝ) (w : P × Plane) (F : Point P → ℝ) :
    PressureStream.streamBeta (a • w) F = fun p ↦ a * PressureStream.streamBeta w F p := by
  funext p
  have he : ((0 : ℝ), a • w) = a • ((0 : ℝ), w) := by simp
  simp only [PressureStream.streamBeta, PressureStream.graphDz, he, map_smul, smul_eq_mul]
  ring

/-- The rank stage leaves the covariance unchanged. -/
theorem rankStage_covariance (g : VariableGaugeMean.GaugeData P) (r : CorrectionState.RankData P)
    (axial : P × Plane) (c : CorrectionState.Context (Point P))
    (u : CorrectionState.State (Point P)) :
    (VariableGaugeMean.rankStageState g r axial c u).covariance = u.covariance := by
  funext i j
  change CorrectionState.bilinearCovariance (u.oscillation + 0) (u.oscillation + 0) i j = _
  rw [add_zero]
  rfl

/-- The angular rank increment is slow. -/
theorem rank_angular_slow (g : VariableGaugeMean.GaugeData P) (r : CorrectionState.RankData P)
    (axial : P × Plane) (U : Set P) (c : CorrectionState.Context (Point P))
    (u : CorrectionState.State (Point P)) :
    IsSlowOn U (VariableGaugeMean.rankIncrementState g r axial c u).angular :=
  fun _ _ _ _ _ ↦ rfl

namespace RankGeometry

variable [FiniteDimensional ℝ P]
  {g : VariableGaugeMean.GaugeData P} {r : CorrectionState.RankData P} {U : Set P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (hg : RankGeometry g r U c u)

include hg

/-- The rank increment is a local triple. -/
theorem increment_localTriple {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) :
    LocalTriple a b U (VariableGaugeMean.rankIncrementState g r axial c u) := by
  have hp := hg.potential_localShell ha hab hU hleft hright
  constructor
  · have hr := ((hp.directional hU (0, axial)).neg).band_mul c.operators.epsilon
    simpa only [VariableGaugeMean.rankIncrementState, streamBeta_smul,
      PressureStream.streamBeta, PressureStream.graphDz, Pi.neg_apply] using hr
  · exact ⟨hg.angular_lift_smooth, hg.angular_supported hleft hright⟩
  · constructor
    · intro n
      exact (hg.desired_lift_smooth n).congr
        (fun p hp ↦ hg.axial_exact ha hab hU hleft hright axial n hp)
    · intro n p hp hn
      rw [hg.axial_exact ha hab hU hleft hright axial n hp] at hn
      exact hg.desired_supported hleft hright n p hp hn

/-- The axial rank increment is slow. -/
theorem axial_slow {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) :
    IsSlowOn U (VariableGaugeMean.rankIncrementState g r axial c u).axial := by
  intro n R p hp Y
  change (VariableGaugeMean.rankIncrementState g r axial c u).axial n (R, (p, Y)) =
    (VariableGaugeMean.rankIncrementState g r axial c u).axial n (R, (p, 0))
  rw [hg.axial_exact ha hab hU hleft hright axial n hp,
    hg.axial_exact ha hab hU hleft hright axial n hp]

/-- Each slice of the rank increment solves the five moment rows (8.25). -/
private theorem fiveRows {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (n : ℕ) {x : P} (hx : x ∈ U) :
    FiveRowRank.FiveRows (slowSlice c.base.angular n x) (slowSlice c.base.axial n x)
      (CorrectionState.debt c u n x)
      (slowSlice (VariableGaugeMean.rankIncrementState g r axial c u).angular n x)
      (slowSlice (VariableGaugeMean.rankIncrementState g r axial c u).axial n x) := by
  have hax : slowSlice (VariableGaugeMean.rankIncrementState g r axial c u).axial n x =
      fun R ↦ CorrectionState.rankDesiredAxial r c u n (R, x) := by
    funext R
    exact hg.axial_exact ha hab hU hleft hright axial n hx
  rw [hax]
  exact CorrectionState.rank_rows_on_patch r c u n x 0 hg.lambda_pos (hg.coefficient_ne n x hx)
    hg.inner_pos hg.inner_lt_outer (hg.length_pos n x hx) (hg.velocity_ne n x hx)
    (hg.angular_model n x hx) (hg.axial_model n x hx)

/-- The rank increment's linear rows cancel the current defects. -/
private theorem solved_rows {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (hop : LocalOperators U c.operators)
    (hb : SmoothTriple (positiveDomain U) c.base)
    (hV : IsSlowOn U c.base.angular) (hG : IsSlowOn U c.base.axial)
    (n : ℕ) {x : P} (hx : x ∈ U) :
    linearRows c.operators c.base (VariableGaugeMean.rankIncrementState g r axial c u) n x =
      -CorrectionState.debt c u n x :=
  linearRows_eq_neg_of_fiveRows_on ha hU hop hb
      (hg.increment_localTriple ha hab hU hleft hright axial)
    hV hG (rank_angular_slow g r axial U c u) (hg.axial_slow ha hab hU hleft hright axial)
    u.covariance n hx (hg.fiveRows ha hab hU hleft hright axial n hx)

/-- The rank stage preserves the two velocity moments of Lemma 8.7. -/
theorem preserve_masses {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (hm : LocalTriple a b U u.mean)
    (n : ℕ) {x : P} (hx : x ∈ U) :
    CorrectionState.radialMoment 2
        (VariableGaugeMean.rankStageState g r axial c u).mean.angular n x =
        CorrectionState.radialMoment 2 u.mean.angular n x ∧
      CorrectionState.radialMoment 1
          (VariableGaugeMean.rankStageState g r axial c u).mean.axial n x =
        CorrectionState.radialMoment 1 u.mean.axial n x := by
  have hh := hg.increment_localTriple ha hab hU hleft hright axial
  have hrows := hg.fiveRows ha hab hU hleft hright axial n hx
  have hv : barMoment 2 (VariableGaugeMean.rankIncrementState g r axial c u).angular n x = 0 := by
    rw [barMoment_slow_on (rank_angular_slow g r axial U c u) 2 n hx]
    exact hrows.1
  have hz : barMoment 1 (VariableGaugeMean.rankIncrementState g r axial c u).axial n x = 0 := by
    rw [barMoment_slow_on (hg.axial_slow ha hab hU hleft hright axial) 1 n hx]
    simpa only [pow_one] using hrows.2.1
  change barMoment 2
      (u.mean.angular + (VariableGaugeMean.rankIncrementState g r axial c u).angular) n x = _ ∧
    barMoment 1 (u.mean.axial + (VariableGaugeMean.rankIncrementState g r axial c u).axial) n x = _
  rw [barMoment_add_on hU hm.angular hh.angular 2 n hx,
    barMoment_add_on hU hm.axial hh.axial 1 n hx, hv, hz]
  exact ⟨add_zero _, add_zero _⟩

/-- After the rank stage the debt equals the remainders of (8.27). -/
theorem debt_eq_remainders {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (hop : LocalOperators U c.operators)
    (hb : SmoothTriple (positiveDomain U) c.base) (hm : LocalTriple a b U u.mean)
    (hW : ∀ i j, LocalShell a b U (u.covariance i j))
    (hV : IsSlowOn U c.base.angular) (hG : IsSlowOn U c.base.axial)
    (n : ℕ) {x : P} (hx : x ∈ U) :
    CorrectionState.debt c (VariableGaugeMean.rankStageState g r axial c u) n x =
      remainders c.operators c.base u.mean
          (VariableGaugeMean.rankIncrementState g r axial c u) u.covariance n x := by
  rw [← defects_eq_stateDebt, rankStage_covariance]
  exact defects_after_solved_rows_on ha hU hop hb hm
      (hg.increment_localTriple ha hab hU hleft hright axial)
    u.covariance hW n hx (hg.solved_rows ha hab hU hleft hright axial hop hb hV hG n hx)

end RankGeometry

section ConstructedBounds

variable [FiniteDimensional ℝ P]
  {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
  (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
  (U : Set P) (hU : IsOpen U)
  {g : VariableGaugeMean.GaugeData P} {r : CorrectionState.RankData P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (hg : RankGeometry g r U c u)
  (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
  (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
  (axial : P × Plane) {H : ℝ}

include ha hab hcL hcR hg hleft hright in
/-- The rank potential inherits the mean class of the desired axial increment. -/
theorem RankGeometry.potential_class
    (hsource : MeanClass
        (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n))) :
    MeanClass (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (VariableGaugeMean.rankPotential g r c u) := by
  have h := PhysicalMeanDomain.meanClass_streamPotential ha hab hg.exponent_pos hcL hcR
    ε L hε hεone hL U hU hg.desired_lift_smooth (hg.desired_supported hleft hright) hsource
    g.radial.frequency (fun _ ↦ g.radial.radialDirection)
  apply class_congr h
  intro n p hp
  exact hg.potential_eq_fixed ha hab hleft hright n hp.2

include ha hab hcL hcR hg hleft hright in
/-- The extra epsilon in the radial stream yields `M_(H+1)`.
Both source classes refer to the already constructed rank inverse. -/
theorem RankGeometry.increment_bounds
    (hangular : MeanClass
        (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)))
    (haxial : MeanClass
        (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)))
    (heps : BandBound
        (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) 1
      c.operators.epsilon) :
    IncrementBounds (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (VariableGaugeMean.rankIncrementState g r axial c u) := by
  have hp := RankGeometry.potential_class ha hab hcL hcR ε L hε hεone hL U hU hg hleft hright haxial
  have hb : MeanClass
      (PhysicalMeanDomain.localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) H
      (fun n ↦ PressureStream.streamBeta axial (VariableGaugeMean.rankPotential g r c u n)) := by
    have he := (hp.directional (0, axial)).map (-ContinuousLinearMap.id ℝ ℝ)
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply] at he ⊢
    exact he
  constructor
  · simpa only [VariableGaugeMean.rankIncrementState, streamBeta_smul,
        smul_eq_mul] using hb.band_smul heps
  · exact hangular
  · apply class_congr haxial
    intro n p hp
    exact hg.axial_exact ha hab hU hleft hright axial n hp.2

end ConstructedBounds

/-! ## Support retained in the reserved moving patch -/

/-- Derivatives retain the moving support when its length is continuous on
the open slow domain. No global continuation of the length is needed. -/
private theorem supportedGauge_directional {a b : ℝ} {ell : P → ℝ} {U : Set P}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : Point P → ℝ}
    (hs : VariableGaugeMean.SupportedGauge a b ell U f) (v : Point P) :
    VariableGaugeMean.SupportedGauge a b ell U (fun p ↦ fderiv ℝ f p v) := by
  classical
  intro p hp hn
  by_contra hr
  let F : Point P → ℝ × ℝ × ℝ := fun z ↦ (z.1, (ell z.2.1 * a, ell z.2.1 * b))
  have he : ContinuousAt (fun z : Point P ↦ ell z.2.1) p :=
    (hell.continuousAt (hU.mem_nhds hp)).comp (f := fun z : Point P ↦ z.2.1)
      continuous_snd.fst.continuousAt
  have hF : ContinuousAt F p := ContinuousAt.prodMk continuousAt_fst
    (ContinuousAt.prodMk (he.mul continuousAt_const) (he.mul continuousAt_const))
  let O : Set (ℝ × ℝ × ℝ) := {q | q.1 < q.2.1 ∨ q.2.2 < q.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_fst continuous_snd.fst).union
      (isOpen_lt continuous_snd.snd continuous_fst)
  have hFp : F p ∈ O := by grind
  have hzero : f =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(PhysicalMeanDomain.slowDomain_open hU).mem_nhds hp,
      hF.eventually (hO.mem_nhds hFp)] with z hz hzo
    by_contra hf
    have hsz := hs z hz hf
    rcases hzo with hlo | hhi
    · exact (not_lt_of_ge hsz.1) hlo
    · exact (not_lt_of_ge hsz.2) hhi
  exact hn (by change fderiv ℝ f p v = 0; rw [hzero.fderiv_eq]; simp)

namespace RankGeometry

variable {g : VariableGaugeMean.GaugeData P} {r : CorrectionState.RankData P} {U : Set P}
  {c : CorrectionState.Context (Point P)} {u : CorrectionState.State (Point P)}
  (hg : RankGeometry g r U c u)

include hg

/-- The desired axial increment is supported in the variable gauge band. -/
theorem desired_supportedGauge (n : ℕ) :
    VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) := by
  intro p hp hn
  exact hg.desired_slice_support n hp le_rfl le_rfl hn

/-- The angular rank increment is supported in the variable gauge band. -/
theorem angular_supportedGauge (axial : P × Plane) (n : ℕ) :
    VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
      ((VariableGaugeMean.rankIncrementState g r axial c u).angular n) := by
  intro p hp hn
  have h := MeanRankUpdate.angularIncrement_tsupport r.lambda (r.coefficient n p.2.1)
    r.inner r.outer (r.velocity n p.2.1) (hg.length_pos n p.2.1 hp) hg.inner_lt_outer
    (CorrectionState.debt c u n p.2.1) (subset_tsupport _ hn)
  exact ⟨h.1.le, h.2.le⟩

/-- The zero weighted mass prevents the primitive from spreading beyond
the reserved rank patch. -/
theorem potential_supportedGauge (n : ℕ) :
    VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
      (VariableGaugeMean.rankPotential g r c u n) := by
  intro p hp hn
  by_contra hr
  apply hn
  rw [hg.potential_eq_scaledPrimitive n hp]
  have hsupport := MeanRankUpdate.desiredAxialIncrement_tsupport r.lambda (r.coefficient n p.2.1)
    r.inner r.outer (r.velocity n p.2.1) (hg.length_pos n p.2.1 hp) hg.inner_lt_outer
    (CorrectionState.debt c u n p.2.1)
  exact MeanRankUpdate.scaledPrimitive_zero_of_support
    (mul_pos (hg.length_pos n p.2.1 hp) hg.inner_pos)
    (mul_lt_mul_of_pos_left hg.inner_lt_outer (hg.length_pos n p.2.1 hp))
    hsupport (hg.desired_mass_zero n hp) (fun hi ↦ hr ⟨hi.1.le, hi.2.le⟩)

variable [FiniteDimensional ℝ P]

/-- All three rank components retain the same reserved moving
support, including the radial derivative of the stream potential. -/
theorem increment_supportedGauge {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hleft : ∀ n x, x ∈ U → a ≤ r.length n x * r.inner)
    (hright : ∀ n x, x ∈ U → r.length n x * r.outer ≤ b)
    (axial : P × Plane) (n : ℕ) :
    VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
        ((VariableGaugeMean.rankIncrementState g r axial c u).radial n) ∧
      VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
        ((VariableGaugeMean.rankIncrementState g r axial c u).angular n) ∧
      VariableGaugeMean.SupportedGauge r.inner r.outer (r.length n) U
        ((VariableGaugeMean.rankIncrementState g r axial c u).axial n) := by
  refine ⟨fun p hp hn ↦ supportedGauge_directional hU (hg.length_smooth n).continuousOn
    (hg.potential_supportedGauge n) ((0 : ℝ), c.operators.epsilon n • axial) p hp
    (neg_ne_zero.mp hn), hg.angular_supportedGauge axial n, ?_⟩
  intro p hp hn
  rw [hg.axial_exact ha hab hU hleft hright axial n hp] at hn
  exact hg.desired_supportedGauge n p hp hn

end RankGeometry

end NavierStokes.LocalRankDefect
