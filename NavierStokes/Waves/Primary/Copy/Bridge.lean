/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Waves.Primary.Dynamics.ODE
public import NavierStokes.Torus.CommonCover.Solve

/-!
# The reconstructed forced solution is the copy solve

The primary pulse of Section 7.2 of the paper solves the linear ODE of
Proposition 7.2 along each copy path. Two constructions of this solution
agree: the frame ODE of `PrimaryODE`, reindexed along the native transverse
coordinate of each copy, and the anchored solve of the common cover. The
physical source is evaluated on the lifted earlier path. Uniqueness for the
linear ODE identifies the two solutions from their common zero entry value,
and on the open copy interior all their jets agree. The last section
discharges the continuity inputs from smooth frame data.

## Main definitions

* `reindex`, `copyFrame`: frame data reindexed along a copy.
* `FrameMatchesAt`, `Inputs`: the matching and continuity inputs.
* `reconstructedPath`, `reparamCopy`: the reconstructed and rescaled solutions.

## Main results

* `reconstructedPath_eq_anchoredSolve`: the two solutions agree.
* `reparamCopy_iteratedFDeriv_eq`: all jets agree on the copy interior.
* `inputs_of_smooth_frame`: smooth frame data supply the inputs.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.2, Step 3: the solution along the path (6.21) and its descent by
  uniqueness from zero initial data.
-/

public section

open NavierStokes.PrimaryODE (State)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.PrimaryCopyBridge

open Set Filter
open scoped Topology ContDiff InnerProductSpace

/-! ## Exact reindexing of primitive frame data -/

/-- Reindex frame data along a map `φ` of the parameter, keeping the time variable. -/
noncomputable def reindex {P Q : Type} (d : PrimaryODE.FrameData P) (φ : Q → P) :
    PrimaryODE.FrameData Q where
  beta z := d.beta (φ z.1, z.2)
  betaDot z := d.betaDot (φ z.1, z.2)
  rho z := d.rho (φ z.1, z.2)
  rhoDot z := d.rhoDot (φ z.1, z.2)
  rotation z := d.rotation (φ z.1, z.2)
  F z := d.F (φ z.1, z.2)
  shear z := d.shear (φ z.1, z.2)
  frame z := d.frame (φ z.1, z.2)
  eigenvalue z := d.eigenvalue (φ z.1, z.2)
  eigenvector z := d.eigenvector (φ z.1, z.2)
  eigenRate z := d.eigenRate (φ z.1, z.2)
  viscosity z := d.viscosity (φ z.1, z.2)

/-- If the frame data satisfy the kinematic identities at `φ q` on `I`, the reindexed data
satisfy them at `q` on `I`. -/
theorem reindex_kinematics {P Q : Type} (d : PrimaryODE.FrameData P) (φ : Q → P)
    {q : Q} {I : Set ℝ} (h : d.Kinematics (φ q) I) : (reindex d φ).Kinematics q I := by
  exact ⟨h.beta_ne_zero, h.eigenvector_ne_zero, h.beta_deriv, h.rho_deriv,
    h.eigenvector_deriv, h.frameK_deriv, h.frameN_deriv⟩

/-- The parameter of a copy: the slow point together with the native transverse coordinate
of the copy. -/
noncomputable def copyParameter {P : Type} (g : CommonCoverSolve.Geometry)
    (k : Frequency) (q : P × Plane) : P × ℝ := (q.1, (g.coordinates k q.2).1)

/-- The frame data reindexed along the copy parameter. -/
noncomputable def copyFrame {P : Type} (d : PrimaryODE.FrameData (P × ℝ))
    (g : CommonCoverSolve.Geometry) (k : Frequency) : PrimaryODE.FrameData (P × Plane) :=
  reindex d (copyParameter g k)

/-- The physical source evaluated on the lifted copy path. -/
noncomputable def copySource {P : Type} (f : P × Plane → ℝ^3)
    (g : CommonCoverSolve.Geometry) (k : Frequency) (z : (P × Plane) × ℝ) : ℝ^3 :=
  f (z.1.1, g.path k z.1.2 z.2)

/-! ## The native tangent data can be built directly from the frame -/

/-- The base action `MovingFrameODE.baseAction F g` as a continuous linear map. -/
noncomputable def baseOperator (F : ℝ) (g : State) : ℝ^3 →L[ℝ] ℝ^3 :=
  MovingFrameODE.packCLM.comp
    (((-2 * F) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).prod
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).smulRight
        ((2 * F) • MovingFrameODE.unitTheta + g)))

/-- `baseOperator F g` acts as the base action `MovingFrameODE.baseAction F g`. -/
@[simp] theorem baseOperator_apply (F : ℝ) (g : State) (x : ℝ^3) :
    baseOperator F g x = MovingFrameODE.baseAction F g x := by rfl

/-- Regroup `(p, (x, v))` as `((p, x), v)`. -/
noncomputable def nativePoint {P : Type} (z : P × Plane) : (P × ℝ) × ℝ :=
  ((z.1, z.2.1), z.2.2)

/-- The tangent data of the common-cover solve built directly from the frame. -/
noncomputable def frameTangentData {P : Type} (d : PrimaryODE.FrameData (P × ℝ))
    (j : ℤ) (f : P × Plane → ℝ^3) : CommonCoverSolve.TangentData P ℝ^3 where
  normal z := d.normal (nativePoint z)
  normalDot z := d.normalMotion (nativePoint z)
  action z := baseOperator (d.F (nativePoint z)) (d.shear (nativePoint z))
  damping z := d.damping j (nativePoint z)
  source := f

/-- The tangent data agree with the frame on the interval `I`: normal, normal motion, action and
damping. Only input fields are compared. -/
structure FrameMatchesAt {P : Type} (d : PrimaryODE.FrameData (P × ℝ))
    (t : CommonCoverSolve.TangentData P ℝ^3) (j : ℤ) (q : P × ℝ) (I : Set ℝ) : Prop where
  /-- The ambient and modal normal vectors agree throughout the interval. -/
  normal : ∀ v ∈ I, t.normal (q.1, (q.2, v)) = d.normal (q, v)
  /-- The ambient normal derivative agrees with the modal normal-motion field. -/
  normalMotion : ∀ v ∈ I, t.normalDot (q.1, (q.2, v)) = d.normalMotion (q, v)
  /-- The ambient action equals the modal moving-frame action throughout the interval. -/
  action : ∀ v ∈ I, ∀ x : ℝ^3,
    t.action (q.1, (q.2, v)) x = MovingFrameODE.baseAction (d.F (q, v)) (d.shear (q, v)) x
  /-- The ambient and modal damping coefficients agree throughout the interval. -/
  damping : ∀ v ∈ I, t.damping (q.1, (q.2, v)) = d.damping j (q, v)

/-! ## Uniqueness with continuity only along the finite copy paths -/

section PathUniqueness

variable {P V H : Type} [NormedAddCommGroup P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

/-- The anchored solve satisfies the linear ODE along each copy path. -/
theorem anchoredSolve_hasDerivAt_along
    (d : CommonCoverSolve.LinearData P V H) (g : CommonCoverSolve.Geometry)
    (hab : a ≤ b) (k : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (d.coefficientAlong g k) (Ω ×ˢ Icc a b))
    (hf : ContinuousOn (d.forcingAlong g k) (Ω ×ˢ Icc a b))
    {q : P × Plane} (hq : q ∈ Ω) {v : ℝ} (hv : v ∈ Icc a b) :
    HasDerivAt (d.anchoredSolve g hab k q)
      (d.coefficientAlong g k (q, v) (d.anchoredSolve g hab k q v) +
          d.forcingAlong g k (q, v)) v := by
  have hAc := CompactSmoothFamily.slice_continuous hA hq
  have hfc := CompactSmoothFamily.slice_continuous hf hq
  have hd := ParametricODE.solutionExtension_hasDerivAt hab
    (d.coefficientPath g k q) 0 (d.forcingPath g k q) ⟨v, hv⟩
  unfold CommonCoverSolve.LinearData.anchoredSolve
  simpa only [CommonCoverSolve.LinearData.anchoredSolve,
    CommonCoverSolve.LinearData.coefficientPath, CommonCoverSolve.LinearData.forcingPath,
    CompactSmoothFamily.family_apply (Icc a b) _ _ hAc,
    CompactSmoothFamily.family_apply (Icc a b) _ _ hfc] using hd

end PathUniqueness

section Bridge

variable {P : Type} [NormedAddCommGroup P]
  (d : PrimaryODE.FrameData (P × ℝ)) (t : CommonCoverSolve.TangentData P ℝ^3)
  (j : ℤ) (g : CommonCoverSolve.Geometry) (k : Frequency) {a b : ℝ}

/-- Continuity of the modal and ambient ODE inputs on the finite copy paths, the frame
kinematics, and compatibility of the tangent data with the frame. -/
structure Inputs (Ω : Set (P × Plane)) (a b : ℝ) : Prop where
  /-- The modal ODE coefficient is continuous on the closed time cylinder. -/
  modal_coefficient : ContinuousOn ((copyFrame d g k).coefficient j) (Ω ×ˢ Icc a b)
  /-- The modal ODE forcing is continuous on the closed time cylinder. -/
  modal_forcing : ContinuousOn ((copyFrame d g k).forcing (copySource t.source g k)) (Ω ×ˢ Icc a b)
  /-- The ambient ODE coefficient is continuous on the closed time cylinder. -/
  ambient_coefficient : ContinuousOn (t.linearData.coefficientAlong g k) (Ω ×ˢ Icc a b)
  /-- The ambient ODE forcing is continuous on the closed time cylinder. -/
  ambient_forcing : ContinuousOn (t.linearData.forcingAlong g k) (Ω ×ˢ Icc a b)
  /-- The modal frame satisfies its kinematic identities along each parameter curve. -/
  kinematics : ∀ q ∈ Ω, d.Kinematics (copyParameter g k q) (Icc a b)
  /-- The ambient and modal frames match along each parameter curve. -/
  compatibility : ∀ q ∈ Ω, FrameMatchesAt d t j (copyParameter g k q) (Icc a b)

/-- The ambient solution of the reindexed frame ODE with zero entry value and the copy source. -/
noncomputable def reconstructedPath (hab : a ≤ b) (q : P × Plane) : ℝ → ℝ^3 :=
  PrimaryODE.ambientSolution hab (copyFrame d g k) j (fun _ ↦ 0) (copySource t.source g k) q

omit [NormedAddCommGroup P] in
/-- When the frame matches, the right side of the common-cover ODE is the projected right side of
the frame ODE. -/
private theorem linear_rhs_eq_projected {q : P × Plane} {v : ℝ} {I : Set ℝ}
    (hm : FrameMatchesAt d t j (copyParameter g k q) I) (hv : v ∈ I) (x : ℝ^3) :
    t.linearData.coefficientAlong g k (q, v) x + t.linearData.forcingAlong g k (q, v) =
      TangentProjection.projectedRhs ((copyFrame d g k).normal (q, v))
        ((copyFrame d g k).normalMotion (q, v)) x
        (MovingFrameODE.baseAction ((copyFrame d g k).F (q, v))
          ((copyFrame d g k).shear (q, v)) x)
        (copySource t.source g k (q, v)) ((copyFrame d g k).damping j (q, v)) := by
  simp only [CommonCoverSolve.LinearData.coefficientAlong, CommonCoverSolve.LinearData.forcingAlong,
    CommonCoverSolve.TangentData.linearData, CommonCoverSolve.negativeTangentProjection_apply,
    ← sub_eq_add_neg, TangentODE.projectedOperator_apply]
  change TangentProjection.projectedRhs
    (t.normal ((copyParameter g k q).1, ((copyParameter g k q).2, v)))
    (t.normalDot ((copyParameter g k q).1, ((copyParameter g k q).2, v))) x
    (t.action ((copyParameter g k q).1, ((copyParameter g k q).2, v)) x)
    (copySource t.source g k (q, v))
    (t.damping ((copyParameter g k q).1, ((copyParameter g k q).2, v))) = _
  rw [hm.normal v hv, hm.normalMotion v hv, hm.action v hv x, hm.damping v hv]
  rfl

/-- Equality on the closed interval follows from the forced equation
and the common zero initial value, with no ambient energy estimate. -/
theorem reconstructedPath_eq_anchoredSolve (hab : a ≤ b) {Ω : Set (P × Plane)}
    (h : Inputs d t j g k Ω a b) {q : P × Plane} (hq : q ∈ Ω) :
    EqOn (reconstructedPath d t j g k hab q) (t.linearData.anchoredSolve g hab k q) (Icc a b) := by
  refine TangentODE.linear_solution_unique hab (fun v ↦ t.linearData.coefficientAlong g k (q, v))
    (fun v ↦ t.linearData.forcingAlong g k (q, v))
    (h.ambient_coefficient.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv ↦ ⟨hq, hv⟩)) (fun v hv ↦ ?_)
    (fun v hv ↦ anchoredSolve_hasDerivAt_along t.linearData g hab k h.ambient_coefficient
      h.ambient_forcing hq hv) ?_
  · rw [linear_rhs_eq_projected d t j g k (h.compatibility q hq) hv]
    exact PrimaryODE.ambientSolution_hasDerivAt hab (copyFrame d g k) j (fun _ ↦ 0)
      (copySource t.source g k) h.modal_coefficient h.modal_forcing hq
      (reindex_kinematics d (copyParameter g k) (h.kinematics q hq)) hv
  · rw [t.linearData.anchoredSolve_initial]
    unfold reconstructedPath PrimaryODE.ambientSolution
    rw [PrimaryODE.solution_initial]
    ext i
    fin_cases i <;>
      simp [PrimaryODE.FrameData.ambient, MovingFrameODE.tangent, MovingFrameODE.pack]

/-- The reconstructed path stays orthogonal to the normal. -/
theorem reconstructedPath_tangent (hab : a ≤ b) {Ω : Set (P × Plane)}
    (h : Inputs d t j g k Ω a b) {q : P × Plane} (hq : q ∈ Ω)
    {v : ℝ} (hv : v ∈ Icc a b) :
    ⟪t.normal (q.1, ((g.coordinates k q.2).1, v)), reconstructedPath d t j g k hab q v⟫_ℝ = 0 := by
  change ⟪t.normal ((copyParameter g k q).1, ((copyParameter g k q).2, v)), _⟫_ℝ = 0
  rw [(h.compatibility q hq).normal v hv]
  exact (copyFrame d g k).ambient_tangent _ _

/-! The smooth endpoint-rescaled modal representative used by the jet
estimates is the copy solve. -/

/-- The ambient lift of the endpoint-rescaled modal solution. -/
noncomputable def reparamPath (a : ℝ) (z : (P × Plane) × ℝ) : ℝ^3 :=
  (copyFrame d g k).ambient z
    (JointODE.reparamSolution a ((copyFrame d g k).coefficient j) (fun _ ↦ 0)
      ((copyFrame d g k).forcing (copySource t.source g k)) z)

/-- The rescaled modal path evaluated at the current time of the copy. -/
noncomputable def reparamCopy (a : ℝ) (q : P × Plane) : ℝ^3 :=
  reparamPath d t j g k a (q, (g.coordinates k q.2).2)

/-- On the copy domain, the rescaled copy is the copy solve. -/
theorem reparamCopy_eq_copySolve (hab : a ≤ b) {Ω : Set (P × Plane)}
    (h : Inputs d t j g k Ω a b) {q : P × Plane} (hq : q ∈ Ω)
    (hv : (g.coordinates k q.2).2 ∈ Icc a b) :
    reparamCopy d t j g k a q = t.linearData.copySolve g hab k q := by
  have hz : (q, (g.coordinates k q.2).2) ∈ Ω ×ˢ Icc a b := ⟨hq, hv⟩
  unfold reparamCopy reparamPath
  rw [JointODE.reparamSolution_eq_volterraSolution hab _ _ _ h.modal_coefficient h.modal_forcing hz]
  exact reconstructedPath_eq_anchoredSolve d t j g k hab h hq hv

/-! ## Local identity of all joint derivatives -/

variable [NormedSpace ℝ P]

/-- The time coordinate of the copy at a point. -/
noncomputable def currentTime (q : P × Plane) : ℝ := (g.coordinates k q.2).2

/-- The open part of `Ω` where the current time lies in `(a, b)`. -/
noncomputable def copyInterior (Ω : Set (P × Plane)) (a b : ℝ) : Set (P × Plane) :=
  Ω ∩ (currentTime (P := P) g k) ⁻¹' Ioo a b

/-- On the copy interior, all jets of the rescaled modal copy equal those of the copy solve, so
modal jet bounds transfer to the common-cover output. -/
theorem reparamCopy_iteratedFDeriv_eq (hab : a ≤ b) {Ω : Set (P × Plane)}
    (hΩ : IsOpen Ω) (h : Inputs d t j g k Ω a b) {q : P × Plane}
    (hq : q ∈ copyInterior g k Ω a b) (n : ℕ) :
    iteratedFDeriv ℝ n (reparamCopy d t j g k a) q =
      iteratedFDeriv ℝ n (t.linearData.copySolve g hab k) q := by
  have hopen : IsOpen (copyInterior g k Ω a b) := hΩ.inter (isOpen_Ioo.preimage
    ((g.coordinates_contDiff k).comp contDiff_snd).snd.continuous)
  have he := EqOn.iteratedFDerivWithin (𝕜 := ℝ) (fun q (hq : q ∈ copyInterior g k Ω a b) ↦
    reparamCopy_eq_copySolve d t j g k hab h hq.1 ⟨hq.2.1.le, hq.2.2.le⟩) n hq
  simpa only [iteratedFDerivWithin_of_isOpen _ hopen hq] using he

end Bridge

/-! ## Smooth primitive data discharge the continuity requirements -/

/-- The base operator as a continuous linear function of `(F, g)`. -/
noncomputable def baseOperatorFamily : (ℝ × State) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) := by
  refine LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ baseOperator z.1 z.2
      map_add' := ?_
      map_smul' := ?_ } <;>
  · intro z w
    ext x i
    fin_cases i <;>
      simp [baseOperator_apply, MovingFrameODE.baseAction,
          MovingFrameODE.pack, MovingFrameODE.tail] <;>
      ring

/-- `baseOperatorFamily (F, g)` is `baseOperator F g`. -/
@[simp] theorem baseOperatorFamily_apply (z : ℝ × State) :
    baseOperatorFamily z = baseOperator z.1 z.2 := by rfl

/-- The projected operator is continuous where its inputs are and the normal does not vanish. -/
theorem projectedOperator_continuousOn {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set X} {n nd : X → H} {A : X → H →L[ℝ] H} {δ : X → ℝ}
    (hn : ContinuousOn n S) (hnd : ContinuousOn nd S) (hA : ContinuousOn A S)
    (hδ : ContinuousOn δ S) (hne : ∀ z ∈ S, n z ≠ 0) :
    ContinuousOn (fun z ↦ TangentODE.projectedOperator (n z) (nd z) (A z) (δ z)) S := by
  have hlin : ContinuousOn (fun z ↦ (innerSL ℝ (n z)).comp (A z) - innerSL ℝ (nd z)) S :=
    (((innerSL ℝ).continuous.comp_continuousOn hn).clm_comp hA).sub
      ((innerSL ℝ).continuous.comp_continuousOn hnd)
  have hv : ContinuousOn (fun z ↦ (⟪n z, n z⟫_ℝ)⁻¹ • n z) S :=
    ((hn.inner hn).inv₀ (fun z hz ↦ inner_self_ne_zero.mpr (hne z hz))).smul hn
  have ho : ContinuousOn (fun z ↦
      ((innerSL ℝ (n z)).comp (A z) - innerSL ℝ (nd z)).smulRight
        ((⟪n z, n z⟫_ℝ)⁻¹ • n z)) S :=
    isBoundedBilinearMap_smulRight.continuous.comp_continuousOn (hlin.prodMk hv)
  exact (hA.neg.add ho).sub (hδ.smul continuousOn_const)

section SmoothFrame

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {d : PrimaryODE.FrameData Q} {S : Set (Q × ℝ)}

/-- The moving normal of frame data that are smooth on `S` is continuous on `S`. -/
theorem frame_normal_continuousOn (h : d.SmoothOn S) : ContinuousOn d.normal S :=
  MovingFrameODE.packCLM.continuous.comp_continuousOn
    ((h.beta.continuousOn.mul h.rho.continuousOn).prodMk
      (h.beta.continuousOn.smul (h.frame 0).continuousOn))

/-- Smooth frame data have continuous normal motion. -/
theorem frame_normalMotion_continuousOn (h : d.SmoothOn S) : ContinuousOn d.normalMotion S :=
  MovingFrameODE.packCLM.continuous.comp_continuousOn
    (((h.betaDot.continuousOn.mul h.rho.continuousOn).add
      (h.beta.continuousOn.mul h.rhoDot.continuousOn)).prodMk
      ((h.betaDot.continuousOn.smul (h.frame 0).continuousOn).add
        ((h.beta.continuousOn.mul h.rotation.continuousOn).smul (h.frame 1).continuousOn)))

/-- Smooth frame data give a continuous base operator. -/
theorem frame_baseOperator_continuousOn (h : d.SmoothOn S) :
    ContinuousOn (fun z ↦ baseOperator (d.F z) (d.shear z)) S := by
  have hc : ContinuousOn (fun z ↦ baseOperatorFamily (d.F z, d.shear z)) S :=
    baseOperatorFamily.continuous.comp_continuousOn (h.F.continuousOn.prodMk h.shear.continuousOn)
  simpa only [baseOperatorFamily_apply] using hc

end SmoothFrame

/-- Reindexing along a smooth map preserves smoothness of the frame data. -/
theorem reindex_smoothOn {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (d : PrimaryODE.FrameData P) (φ : Q → P)
    {S : Set (P × ℝ)} {Ω : Set (Q × ℝ)} (hd : d.SmoothOn S)
    (hφ : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ (φ z.1, z.2)) Ω)
    (hmap : MapsTo (fun z : Q × ℝ ↦ (φ z.1, z.2)) Ω S) :
    (reindex d φ).SmoothOn Ω := by
  exact ⟨hd.beta.comp hφ hmap, hd.betaDot.comp hφ hmap, hd.rho.comp hφ hmap,
    hd.rhoDot.comp hφ hmap, hd.rotation.comp hφ hmap, hd.F.comp hφ hmap,
    hd.shear.comp hφ hmap, fun i ↦ (hd.frame i).comp hφ hmap,
    hd.eigenvalue.comp hφ hmap, hd.eigenvector.comp hφ hmap,
    hd.eigenRate.comp hφ hmap, hd.viscosity.comp hφ hmap,
    fun z hz ↦ hd.eigenvector_ne_zero _ (hmap hz)⟩

section CanonicalInputs

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (d : PrimaryODE.FrameData (P × ℝ)) (g : CommonCoverSolve.Geometry) (k : Frequency)

/-- The copy source is smooth when the physical source is smooth along the copy paths. -/
theorem copySource_contDiffOn {f : P × Plane → ℝ^3} {S : Set (P × Plane)}
    {Ω : Set ((P × Plane) × ℝ)} (hf : ContDiffOn ℝ ∞ f S)
    (hmap : MapsTo (fun z : (P × Plane) × ℝ ↦ (z.1.1, g.path k z.1.2 z.2)) Ω S) :
    ContDiffOn ℝ ∞ (copySource f g k) Ω :=
  hf.comp (g.pathArgument_contDiff k).contDiffOn hmap

/-- For the concrete tangent datum built from the moving frame, no matching
or ambient continuity obligation is left over: smooth inputs and the
frame kinematics imply every bridge hypothesis. -/
theorem inputs_of_smooth_frame (j : ℤ) (f : P × Plane → ℝ^3)
    {Ω : Set (P × Plane)} {a b : ℝ}
    (hd : (copyFrame d g k).SmoothOn (Ω ×ˢ Icc a b))
    (hf : ContDiffOn ℝ ∞ (copySource f g k) (Ω ×ˢ Icc a b))
    (hk : ∀ q ∈ Ω, d.Kinematics (copyParameter g k q) (Icc a b)) :
    Inputs d (frameTangentData d j f) j g k Ω a b := by
  have hn : ContinuousOn (copyFrame d g k).normal (Ω ×ˢ Icc a b) := frame_normal_continuousOn hd
  have hnd : ContinuousOn (copyFrame d g k).normalMotion (Ω ×ˢ Icc a b) :=
    frame_normalMotion_continuousOn hd
  have hn0 : ∀ z ∈ Ω ×ˢ Icc a b, (copyFrame d g k).normal z ≠ 0 := by
    intro z hz
    exact MovingFrameODE.normal_ne_zero _ ((hk z.1 hz.1).beta_ne_zero z.2 hz.2)
  refine ⟨(hd.coefficient j).continuousOn, (hd.forcing hf).continuousOn, ?_, ?_, hk,
    fun q _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  · change ContinuousOn (fun z ↦ TangentODE.projectedOperator ((copyFrame d g k).normal z)
      ((copyFrame d g k).normalMotion z)
      (baseOperator ((copyFrame d g k).F z) ((copyFrame d g k).shear z))
      ((copyFrame d g k).damping j z)) (Ω ×ˢ Icc a b)
    exact projectedOperator_continuousOn hn hnd (frame_baseOperator_continuousOn hd)
      (continuousOn_const.mul hd.viscosity.continuousOn) hn0
  · change ContinuousOn (fun z ↦ CommonCoverSolve.negativeTangentProjection
      ((copyFrame d g k).normal z) (copySource f g k z)) (Ω ×ˢ Icc a b)
    simp only [CommonCoverSolve.negativeTangentProjection_apply, TangentProjection.tangentProj]
    exact (hf.continuousOn.fun_sub (((hn.inner hf.continuousOn).div (hn.inner hn)
      (fun z hz ↦ inner_self_ne_zero.mpr (hn0 z hz))).fun_smul hn)).fun_neg

end CanonicalInputs

end NavierStokes.PrimaryCopyBridge
