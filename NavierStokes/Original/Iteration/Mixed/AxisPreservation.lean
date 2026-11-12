/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.LocalCopyBounds
import NavierStokes.Original.Iteration.Diagonal.DirectAngular
import NavierStokes.Iteration.Mixed.AxisValue
import NavierStokes.Mean.Gauge.Potential.Tail

/-!
# Axis preservation for the mixed physical diagonal

In Step 1 of the proof of Proposition 9.9 every correction representative
vanishes near the axis, so the summed field near the axis is the fixed
background. This holds for the mixed diagonal: wave copy sums, mean
stream potentials and direct angular velocities all have zero germs on the
axis, by their support geometry alone. The support hypotheses may hold on
a proper open subdomain such as `t < 1` and `physicalQ h < qbig`. Near the
origin the diagonal therefore agrees with the base, and its velocity grows
at `(t, 0)` as `t → 1` whenever the curl of the base does.

## Main definitions

* `CopyPotential`: the data of one vector-valued copy sum.
* `AngularSupport`: an angular scalar with its inner support radius.
* `PotentialStage`: one potential increment.
* `localDomain`: the domain `t < 1`, `physicalQ h < qbig`.

## Main results

* `CopyPotential.zero_germ`, `AngularSupport.zero_germ`, `PotentialStage.zero_germ`: zero
  germs on the axis.
* `origin_eventually_localDomain`: the origin lies in the local domain for `t` near `1`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Steps 1 and 2: every representative vanishes near the axis, so the
  sum (9.21) agrees there with the base.
-/

noncomputable section

namespace NavierStokes.MixedAxisPreservation

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

universe u

/-! ## Copy sums vanish near the axis -/

/-- A copy sum with the support data has a zero germ at every preterminal point of the axis. -/
private theorem copy_sum_zero_germ {H : ℕ} {K : Type*}
    {f : PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z : ℝ} {gap : ℕ}
    (hf : LocalPhysicalCopyBounds.SupportData f a b h r0 Z gap)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h < 1 / 2) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    f.sum a h r0 =ᶠ[𝓝 w] fun _ ↦ 0 := by
  classical
  obtain ⟨s, _, hsum⟩ := hf.sum_locally_finite hh hh1 hw
  have hz (I : PhysicalWaveSum.WaveIndex H) :
      f.periodized a h r0 I =ᶠ[𝓝 w] fun _ ↦ 0 := by
    apply hf.periodized_zero_off_annulus I
    intro hm
    apply PhysicalGraphBounds.annulus_axisFree ha hm
    simp only [PhysicalGraphBounds.scaledRadial, _root_.smul_apply,
      haxis, smul_zero]
  have hfinite : ∀ᶠ y in 𝓝 w, ∀ I ∈ s, f.periodized a h r0 I y = 0 :=
    (eventually_all_finset s).2 (fun I _ ↦ hz I)
  filter_upwards [hsum, hfinite] with y hy hzero
  rw [hy]
  exact Finset.sum_eq_zero hzero

/-- A vector copy sum with the support data has a zero germ at every preterminal point of the axis.
-/
private theorem copy_vector_zero_germ {H : ℕ} {K : Type*}
    {f : Fin 3 → PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z : ℝ} {gap : ℕ}
    (hf : ∀ i, LocalPhysicalCopyBounds.SupportData (f i) a b h r0 Z gap)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h < 1 / 2) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    PhysicalCopyBounds.vectorSum f a h r0 =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hz : ∀ᶠ y in 𝓝 w, ∀ i : Fin 3, (f i).sum a h r0 y = 0 :=
    (Filter.eventually_all).2 (fun i ↦ copy_sum_zero_germ (hf i) ha hh hh1 hw haxis)
  filter_upwards [hz] with y hy
  simp only [PhysicalCopyBounds.vectorSum, hy, map_zero, Finset.sum_const_zero]

/-- Primitive data for one vector-valued copy sum. -/
structure CopyPotential (h : ℝ) where
  /-- The index type of the copies. -/
  Copy : Type u
  /-- The number of harmonics of each copy family. -/
  harmonics : ℕ
  /-- The copy family of each vector component. -/
  family : Fin 3 → PhysicalCopyBounds.CopyFamily harmonics Copy
  /-- The inner radius of the support annulus. -/
  inner : ℝ
  /-- The outer radius of the support annulus. -/
  outer : ℝ
  /-- The width of each carrier in the `η` coordinate. -/
  width : ℝ
  /-- The bound on the axial and temporal coordinates of the support. -/
  axialRadius : ℝ
  /-- The bound on the index gaps of the copy families. -/
  gap : ℕ
  /-- The common inner support radius is positive. -/
  inner_pos : 0 < inner
  /-- Each copy family meets the physical support, gap and integer-phase conditions. -/
  support : ∀ i, LocalPhysicalCopyBounds.SupportData (family i)
    inner outer h width axialRadius gap

/-- The velocity of a copy potential: the sum of its copy vector fields. -/
noncomputable def CopyPotential.field {h : ℝ} (p : CopyPotential.{u} h) : VelocityField :=
  PhysicalCopyBounds.vectorSum p.family p.inner h p.width

/-- A copy potential has a zero germ at every preterminal point of the axis. -/
theorem CopyPotential.zero_germ {h : ℝ} (p : CopyPotential.{u} h)
    (hh : 0 < h) (hh1 : h < 1 / 2) {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    p.field =ᶠ[𝓝 w] fun _ ↦ 0 :=
  copy_vector_zero_germ p.support p.inner_pos hh hh1 hw haxis

/-! ## Local primitive support of the mean terms -/

/-- An angular scalar that vanishes on `Ω` below a positive inner radius, depending
continuously on the slow point. -/
structure AngularSupport (Ω : Set SpaceTime) where
  /-- The angular scalar. -/
  scalar : DirectAngularDiagonal.Coefficient
  /-- The inner support radius at each slow point. -/
  inner : DirectAngularDiagonal.Slow → ℝ
  /-- The inner support radius is continuous in the annular slow coordinates. -/
  inner_continuous : ContinuousOn (fun w ↦ inner (DirectAngularDiagonal.slowPoint w)) Ω
  /-- The inner support radius is positive on the annular coordinate domain. -/
  inner_pos : ∀ w ∈ Ω, 0 < inner (DirectAngularDiagonal.slowPoint w)
  /-- The scalar field vanishes strictly inside the inner radius on that domain. -/
  vanishes : ∀ w ∈ Ω, AnnularEndpoint.radius w < inner (DirectAngularDiagonal.slowPoint w) →
    scalar (DirectAngularDiagonal.cylPoint w) = 0

/-- The direct angular velocity of angular support data. -/
noncomputable def AngularSupport.field {Ω : Set SpaceTime} (D : AngularSupport Ω) : VelocityField :=
  DirectAngularDiagonal.angularField D.scalar

/-- The support data of an `AngularData` restricted to a subdomain `Ω` of its physical domain. -/
noncomputable def AngularSupport.ofAngularData {U : Set DirectAngularDiagonal.Slow}
    (D : DirectAngularDiagonal.AngularData U) {Ω : Set SpaceTime}
    (hΩ : Ω ⊆ DirectAngularDiagonal.physicalDomain U) : AngularSupport Ω where
  scalar := D.scalar
  inner := D.inner
  inner_continuous := D.inner_continuous.comp
    DirectAngularDiagonal.slowPoint_smooth.continuous.continuousOn hΩ
  inner_pos _ hw := D.inner_pos _ (hΩ hw)
  vanishes w hw hr := D.vanishes _ (hΩ hw) (AnnularEndpoint.radius_nonneg w) hr

/-- Direct angular support data have a zero germ on the axis. -/
theorem AngularSupport.zero_germ {Ω : Set SpaceTime} (D : AngularSupport Ω)
    (hΩ : IsOpen Ω) {w : SpaceTime} (hw : w ∈ Ω)
    (haxis : AnnularEndpoint.radius w = 0) :
    D.field =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hi := D.inner_continuous.continuousAt (hΩ.mem_nhds hw)
  have hlt : AnnularEndpoint.radius w < D.inner (DirectAngularDiagonal.slowPoint w) :=
    haxis ▸ D.inner_pos w hw
  filter_upwards [hΩ.mem_nhds hw,
    (AnnularEndpoint.radius_continuous.continuousAt.sub hi).eventually
      (gt_mem_nhds (sub_neg.mpr hlt))] with y hy hsmall
  have hz := D.vanishes y hy (sub_neg.mp hsmall)
  simp only [AngularSupport.field, DirectAngularDiagonal.angularField, hz,
    mul_zero, zero_smul, add_zero]

/-- A point whose radial projection is zero has radius zero. -/
theorem radius_zero_of_axis {w : SpaceTime}
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    AnnularEndpoint.radius w = 0 := by
  simp [AnnularEndpoint.radius, haxis, PolarCharts.radius]

/-- One potential increment: finitely many copy-vector sums and finitely many azimuthal mean
stream potentials. -/
structure PotentialStage (h : ℝ) (Ω : Set SpaceTime) where
  /-- The number of copy-vector sums. -/
  waveCount : ℕ
  /-- The copy-vector sums. -/
  waves : Fin waveCount → CopyPotential.{u} h
  /-- The number of mean stream potentials. -/
  streamCount : ℕ
  /-- The angular scalars of the mean stream potentials. -/
  streams : Fin streamCount → AngularSupport Ω

/-- The velocity of a potential stage: its wave copy sums plus its stream fields. -/
noncomputable def PotentialStage.field {h : ℝ} {Ω : Set SpaceTime}
    (p : PotentialStage.{u} h Ω) : VelocityField :=
  fun w ↦ (∑ i : Fin p.waveCount, (p.waves i).field w) +
    ∑ i : Fin p.streamCount, (p.streams i).field w

/-- A potential stage has a zero germ at every preterminal point of the axis in its domain. -/
theorem PotentialStage.zero_germ {h : ℝ} {Ω : Set SpaceTime}
    (p : PotentialStage.{u} h Ω) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hΩ : IsOpen Ω) {w : SpaceTime} (hw : w ∈ Ω)
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    p.field =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hcopy : ∀ᶠ y in 𝓝 w, ∀ i : Fin p.waveCount, (p.waves i).field y = 0 :=
    (Filter.eventually_all).2 (fun i ↦ (p.waves i).zero_germ hh hh1 ht haxis)
  have hstream : ∀ᶠ y in 𝓝 w, ∀ i : Fin p.streamCount, (p.streams i).field y = 0 :=
    (Filter.eventually_all).2 (fun i ↦ (p.streams i).zero_germ hΩ hw (radius_zero_of_axis haxis))
  filter_upwards [hcopy, hstream] with y hy hs
  simp only [PotentialStage.field, hy, hs, Finset.sum_const_zero, add_zero]

/-! ## The two diagonal sums -/

/-- The radial projection of a point on the axis is zero. -/
theorem radialProjection_origin (t : ℝ) :
    PhysicalGraphBounds.radialProjection (t, (0 : ℝ^3)) = 0 := by rfl

/-! ## The small-similarity-parameter domain -/

/-- The local domain `t < 1`, `physicalQ h < qbig`. -/
noncomputable def localDomain (h qbig : ℝ) : Set SpaceTime :=
  {w | w.1 < 1 ∧ PhysicalWaveSum.physicalQ h w < qbig}

/-- The local domain is open. -/
theorem localDomain_open {h : ℝ} (qbig : ℝ) :
    IsOpen (localDomain h qbig) := by
  by_cases hc : 0 < h ∧ h < 1 / 2
  · apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact Filter.inter_mem (PhysicalWaveSum.preterminal_open.mem_nhds hw.1)
      ((PhysicalWaveSum.physicalQ_smoothAt hc.1 hc.2 hw.1).continuousAt (gt_mem_nhds hw.2))
  · -- Outside `0 < h < 1/2`, `q ≡ 1`: the domain is `{t < 1}` or empty.
    have he : localDomain h qbig = PhysicalWaveSum.preterminal ∩ {_w | 1 < qbig} := by
      ext w
      simp [localDomain, PhysicalWaveSum.physicalQ_eq_one_of_not hc, PhysicalWaveSum.preterminal]
    rw [he]
    exact PhysicalWaveSum.preterminal_open.inter isOpen_const

/-- The origin lies in the local domain for all times close to `1` from below. -/
theorem origin_eventually_localDomain {h qbig : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, (t, (0 : ℝ^3)) ∈ localDomain h qbig := by
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1),
    (AxisPreservation.physicalQ_origin_tendsto hh hh1).eventually (gt_mem_nhds hqbig)] with t ht hq
  exact ⟨ht, hq⟩

end NavierStokes.MixedAxisPreservation
