/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Primary.Bounds.PulseBounds
import NavierStokes.Waves.Native.Copy.AngularInvariance
import NavierStokes.Waves.Primary.Copy.Bridge
import CAS.CEGA

/-!
# Particular waves from the forced copy-path solve

Bounds for the particular inverse of Proposition 7.2 in the paper, computed copy by copy on
the common torus of §6.3. The estimates apply to the Volterra solution itself. Endpoint
rescaling bounds the full joint derivatives, so neither a fixed-time to joint-smoothness
inference nor an assumed output class is used. The source envelope stays explicit along the
whole integration path. The pressure coefficient is the projected pressure (7.13), and the last
sections derive the principal cancellation and the tangency of the copy solve from the modal
ODE.

## Main definitions

* `copyPressure`, `projectedPressure`: the pressure coefficient `i q / frequency` of (7.13).
* `copyVelocity`: the copy solve as a complex vector.
* `frameForcingLinear`: the source projection in the moving frame.

## Main results

* `principal_eq_neg_source_of_projected`: the projected equation gives the principal
  cancellation.
* `copySolve_jet_bound_from_modal`, `copySolve_contDiffOn_from_modal`: jets and smoothness of
  the copy solve from the modal ODE.
* `copyVelocity_tangent_of_modal`: tangency of the copy solve.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.2: the solution and pressure (7.13), the bounds on each copy, the equation (7.5)
  and the tangency `n_Φ · t_m = 0`.
-/

noncomputable section

namespace NavierStokes.ParticularWaveBounds

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace BigOperators
open PrimaryPulseBounds

section AffineEvaluation

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Relative version of the affine higher chain rule. The affine map need
not be bounded at order zero, and `f` need only be smooth on its open domain. -/
theorem norm_jet_comp_affine {U : Set F} (hU : IsOpen U) {f : F → G}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (c : F) {x : E}
    (hx : c + L x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (c + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (c + L x)‖ * ‖L‖ ^ j := by
  let V := (fun y : F ↦ c + y) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hft : ContDiffOn ℝ ∞ (fun y : F ↦ f (c + y)) V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ hy ↦ hy)
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_left] using
    JetBounds.norm_jet_comp_linear hV hft L hx j

end AffineEvaluation

section CopyEquation

open CommonCoverSolve TorusInverse

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Direction of increasing native slot time in common coordinates. -/
noncomputable def slotDirection (g : Geometry) : Plane :=
  (coverPower g.gap).symm (g.basis (0, 1))

/-- The copy path moves with unit speed in the slot direction. -/
private theorem path_hasDerivAt (g : Geometry) (k : Frequency) (Y : Plane) (s : ℝ) :
    HasDerivAt (g.path k Y) (slotDirection g) s := by
  have he : g.path k Y = fun t ↦ Y + (t - (g.coordinates k Y).2) • slotDirection g := by
    funext t
    rw [g.path_eq_shift]
    simp only [slotDirection, map_smul]
  rw [he]
  simpa only [one_smul, id_eq] using
    (((hasDerivAt_id s).sub_const (g.coordinates k Y).2).smul_const (slotDirection g)).const_add Y

/-- The pressure coefficient is constructed from the solved tangent field,
the normal motion, and the source at the current common point. -/
noncomputable def copyPressureReal (t : TangentData P H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (p : P × Plane) : ℝ :=
  TangentProjection.pressureCoefficient (t.normal (nativePoint g k p))
    (t.normalDot (nativePoint g k p)) (t.linearData.copySolve g hab k p)
    (t.action (nativePoint g k p) (t.linearData.copySolve g hab k p)) (t.source p)

/-- The complex pressure coefficient `i q / frequency` of the copy solve. -/
noncomputable def copyPressure (t : TangentData P H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (frequency : ℝ) (p : P × Plane) : ℂ :=
  Complex.I * (copyPressureReal t g hab k p : ℂ) / (frequency : ℂ)

end CopyEquation

section PrincipalCancellation

open HarmonicCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projected pressure coefficient (7.13), `i q / frequency`, of a velocity
field `u`. -/
noncomputable def projectedPressure (frequency : ℝ)
    (N Ndot u action source : E → ℝ^3) (x : E) : ℂ :=
  Complex.I * (TangentProjection.pressureCoefficient
    (N x) (Ndot x) (u x) (action x) (source x) : ℂ) / (frequency : ℂ)

/-- The projected directional equation implies the exact principal
PDE cancellation. It works with any initial value and therefore also with
the nonzero homogeneous primary seed. -/
theorem principal_eq_neg_source_of_projected
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (u Ndot action source : E → ℝ^3) {x : E}
    (hu : DifferentiableAt ℝ u x)
    (hdu : along Vf u x = TangentProjection.projectedRhs
      (phaseNormal R Vr Vθ Vz Φ x) (Ndot x) (u x) (action x) (source x)
      (ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2))
    (haction : CurlClassBounds.complexify (action x) =
      LinearWaveResidual.shear R F G Vr (fun y ↦ CurlClassBounds.complexify (u y)) x) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz Vf Φ
      (fun y ↦ CurlClassBounds.complexify (u y))
      (projectedPressure frequency (phaseNormal R Vr Vθ Vz Φ) Ndot u action source) x =
      -CurlClassBounds.complexify (source x) := by
  let N := phaseNormal R Vr Vθ Vz Φ x
  let c := TangentProjection.pressureCoefficient N (Ndot x) (u x) (action x) (source x)
  have hb := TangentProjection.pressure_cancellation N (Ndot x) (u x) (action x)
    (source x) (ε * frequency ^ 2 * ‖N‖ ^ 2)
  rw [← hdu] at hb
  have hp := TangentProjection.complex_pressure_sign (c : ℂ) (frequency : ℂ)
    (Complex.ofReal_ne_zero.mpr hfrequency)
  ext i
  have hi := congrArg (fun v ↦ CurlClassBounds.complexify v i) hb
  simp only [ CurlClassBounds.complexify_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg] at hi
  have hd := LinearWaveResidual.along_map
    ((Complex.ofRealCLM).comp (EuclideanSpace.proj i)) Vf hu
  have ha := congrFun haction i
  change (action x i : ℂ) = _ at ha
  change along Vf (fun y ↦ (u y i : ℂ)) x = _ at hd
  simp only [LinearWaveResidual.principal, CurlClassBounds.complexify_apply, Pi.neg_apply]
  rw [hd, ← ha]
  have hp' : phaseFactor frequency * (N i : ℂ) *
      projectedPressure frequency (phaseNormal R Vr Vθ Vz Φ) Ndot u action source x =
      -(c : ℂ) * (N i : ℂ) := by
    calc
      _ = ((Complex.I * (frequency : ℂ)) * (Complex.I * (c : ℂ) / (frequency : ℂ))) *
          (N i : ℂ) := by
        simp only [phaseFactor, projectedPressure, N, c]
        ring
      _ = _ := by rw [hp]
  change _ + _ + _ + phaseFactor frequency * (N i : ℂ) * _ = _
  rw [hp']
  simp only [Complex.ofReal_mul, sub_eq_add_neg, neg_mul, c, N] at hi ⊢
  exact hi

end PrincipalCancellation

section CopyWave

open CommonCoverSolve TorusInverse HarmonicCalculus WeightedClasses

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The copy solve, viewed as a complex vector. -/
noncomputable def copyVelocity (t : TangentData P ℝ^3) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) (p : P × Plane) : ComplexVector :=
  CurlClassBounds.complexify (t.linearData.copySolve g hab k p)

/-- The complex normal component of a real vector is its real inner product with
the normal. -/
theorem normalDot_complexify (N a : ℝ^3) :
    normalDot N (CurlClassBounds.complexify a) = (⟪N, a⟫_ℝ : ℂ) := by
  simp [normalDot, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

end CopyWave

section ModalConstruction

open PrimaryODE

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The explicit source projection in the two-dimensional moving frame. -/
noncomputable def frameForcingLinear (d : FrameData Q)
    (z : Q × ℝ) : ℝ^3 →L[ℝ] PrimaryODE.State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f ↦ d.forcing (fun _ ↦ f) z
    map_add' := by
      intro f g
      ext i
      fin_cases i <;>
        simp [FrameData.forcing, FrameData.forceX, FrameData.forceY, inner_add_right,
          MovingFrameODE.tail_add] <;> ring
    map_smul' := by
      intro c f
      ext i
      fin_cases i <;>
        simp [FrameData.forcing, FrameData.forceX, FrameData.forceY,
          inner_smul_right, MovingFrameODE.tail_smul] <;> ring }

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The frame forcing map applied to `f z` is the frame forcing of `f`. -/
@[simp] theorem frameForcingLinear_apply (d : FrameData Q) (f : Q × ℝ → ℝ^3)
    (z : Q × ℝ) :
    frameForcingLinear d z (f z) = d.forcing f z := rfl

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The frame forcing is the combination of its coordinate columns. -/
theorem forcing_eq_columns (d : FrameData Q) (f : Q × ℝ → ℝ^3) (z : Q × ℝ) :
    d.forcing f z = ∑ i : Fin 3, f z i •
      d.forcing (fun _ ↦ ProblemStatement.coordinateVector i) z := by
  have hsum : (∑ i : Fin 3, f z i • ProblemStatement.coordinateVector i) = f z := by
    ext j
    fin_cases j <;> simp [ProblemStatement.coordinateVector, Fin.sum_univ_three]
  have hh := congrArg (frameForcingLinear d z) hsum
  simp only [map_sum, map_smul, frameForcingLinear_apply] at hh
  exact hh.symm

end ModalConstruction

section ModalJetTransfer

open PrimaryODE

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The constant `2^N (‖π₀‖ + ‖π₁‖)` of the order `N` ambient jet bound. -/
noncomputable def ambientJetConstant (N : ℕ) : ℝ :=
  2 ^ N * (‖(EuclideanSpace.proj (0 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ +
    ‖(EuclideanSpace.proj (1 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖)

/-- Finite full-jet bound for reconstruction, suitable for a source
majorant whose edge exponent depends on the derivative order. -/
private theorem ambient_jet_bound (d : FrameData Q) {T : Set (Q × ℝ)} (hT : IsOpen T)
    {u : Q × ℝ → PrimaryODE.State} (hu : ContDiffOn ℝ ∞ u T)
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn d i) T)
    {x : Q × ℝ} (hx : x ∈ T) {A B : ℝ} {N j : ℕ} (hj : j ≤ N)
    (huj : ∀ k ≤ N, ‖iteratedFDeriv ℝ k u x‖ ≤ A)
    (hcj : ∀ i : Fin 2, ∀ k ≤ N, ‖iteratedFDeriv ℝ k (synthesisColumn d i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y ↦ d.ambient y (u y)) x‖ ≤ ambientJetConstant N * A * B := by
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y ↦ u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hcompj (i : Fin 2) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k (fun y ↦ u y i) x‖ ≤
          ‖(EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ)‖ * A := by
    change ‖iteratedFDeriv ℝ k ((EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ) ∘ u) x‖ ≤ _
    rw [(EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).iteratedFDeriv_comp_left
        (hu.contDiffAt (hT.mem_nhds hx)) (by simp)]
    exact ((EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).norm_compContinuousMultilinearMap_le
        _).trans
      (mul_le_mul_of_nonneg_left (huj k hk) (norm_nonneg _))
  have hb (i : Fin 2) := Core.norm_iteratedFDeriv_smul_le_of_bounds
    ((hcomp i).contDiffAt (hT.mem_nhds hx)) ((hc i).contDiffAt (hT.mem_nhds hx))
    (Core.natCast_le_infty j) hj (hcompj i) (hcj i)
  have he : (fun y ↦ d.ambient y (u y)) = fun y ↦
      u y 0 • synthesisColumn d 0 y + u y 1 • synthesisColumn d 1 y := by
    funext y
    exact ambient_eq_synthesis d y (u y)
  rw [he]
  change ‖iteratedFDeriv ℝ j ((fun y ↦ u y 0 • synthesisColumn d 0 y) +
    (fun y ↦ u y 1 • synthesisColumn d 1 y)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (f := fun y ↦ u y 0 • synthesisColumn d 0 y)
    (g := fun y ↦ u y 1 • synthesisColumn d 1 y)
    (((hcomp 0).smul (hc 0)).contDiffAt (hT.mem_nhds hx) |>.of_le (by simp))
    (((hcomp 1).smul (hc 1)).contDiffAt (hT.mem_nhds hx) |>.of_le (by simp))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun y ↦ u y 0 • synthesisColumn d 0 y) x‖ +
        ‖iteratedFDeriv ℝ j (fun y ↦ u y 1 • synthesisColumn d 1 y) x‖ := norm_add_le _ _
    _ ≤ 2 ^ N * (‖(EuclideanSpace.proj (0 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ * A) * B +
        2 ^ N * (‖(EuclideanSpace.proj (1 : Fin 2) : PrimaryODE.State →L[ℝ] ℝ)‖ * A) * B :=
          add_le_add (hb 0) (hb 1)
    _ = _ := by unfold ambientJetConstant; ring

end ModalJetTransfer

section ModalCopy

open CommonCoverSolve TorusInverse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Full current-copy derivatives from the modal ODE and frame
reconstruction. The reference-energy hypothesis concerns the two-dimensional modal coefficient,
never the ambient projected operator. -/
theorem copySolve_jet_bound_from_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ℝ^3)
    (harmonic : ℤ) (g : Geometry) (copy : Frequency)
    {L S K μ w : ℝ} (hL : 0 < L) (hS : 1 ≤ S) (hK : 1 ≤ K) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
    (hslot : L ≤ K * S) (hExp : Real.exp (μ * L) ≤ K)
    (Ω : Set (P × Plane)) (I : Set ℝ) (hΩ : IsOpen Ω) (hI : IsOpen I) (hLI : Icc 0 L ⊆ I)
    (bridge : PrimaryCopyBridge.Inputs d t harmonic g copy Ω 0 L)
    (hA : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (Ω ×ˢ I))
    (hf : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).forcing
      (PrimaryCopyBridge.copySource t.source g copy)) (Ω ×ˢ I))
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i)
      (Ω ×ˢ I))
    (W rate : ℝ → ℝ) (hW : ∀ v, 0 < W v) (hdW : ∀ v, HasDerivAt W (rate v * W v) v)
    {p : P × Plane} (hp : p ∈ Ω) (heta : (g.coordinates copy p.2).2 ∈ Ioo 0 L)
    (henergy : ∀ v ∈ Icc 0 L, ∀ x : PrimaryODE.State,
      ⟪x, (PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic (p, v) x⟫_ℝ ≤
        (rate v + μ) * ‖x‖ ^ 2)
    (m N : ℕ)
    (hAj : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (p, v)‖ ≤
        K * S ^ m)
    (hfj : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame d g copy).forcing
        (PrimaryCopyBridge.copySource t.source g copy)) (p, v)‖ ≤ w * K * S ^ m * W v)
    (hcj : ∀ i : Fin 2, ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i) (p, v)‖ ≤
        K * S ^ m)
    (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (t.linearData.copySolve g hL.le copy) p‖ ≤
      ambientJetConstant N *
        (w * ((2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3) ^ (N + 1) *
          S ^ ((m + 2) * (N + 1)) * W (g.coordinates copy p.2).2) *
        (K * S ^ m) * CommonCoverClass.argumentCost g ^ j := by
  let frame := PrimaryCopyBridge.copyFrame d g copy
  let A := frame.coefficient harmonic
  let f := frame.forcing (PrimaryCopyBridge.copySource t.source g copy)
  let u := JointODE.reparamSolution 0 A (fun _ ↦ 0) f
  let T := Ω ×ˢ Ioo 0 L
  have hT : IsOpen T := hΩ.prod isOpen_Ioo
  have hus : ContDiffOn ℝ ∞ u T := by
    intro z hz
    exact (JointODE.reparamSolution_contDiffAt Ω I hΩ hI hLI A (fun _ ↦ 0) f hA contDiffOn_const hf
      ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).contDiffWithinAt
  have hcols (i : Fin 2) : ContDiffOn ℝ ∞ (synthesisColumn frame i) T :=
    (hc i).mono (prod_mono Subset.rfl (fun _ hv ↦ hLI ⟨hv.1.le, hv.2.le⟩))
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y ↦ u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hus
  have hps : ContDiffOn ℝ ∞ (PrimaryCopyBridge.reparamPath d t harmonic g copy 0) T := by
    apply (((hcomp 0).smul (hcols 0)).add ((hcomp 1).smul (hcols 1))).congr
    intro z _
    exact ambient_eq_synthesis frame z (u z)
  let B := (2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (hK.trans (le_rescaleConstant N K)))
  let M := w * B ^ (N + 1) * S ^ ((m + 2) * (N + 1)) * W (g.coordinates copy p.2).2
  have hM : 0 ≤ M := by have := hW (g.coordinates copy p.2).2; dsimp [M]; positivity
  have huj : ∀ k ≤ N, ‖iteratedFDeriv ℝ k u (p, (g.coordinates copy p.2).2)‖ ≤ M := by
    intro k hk
    have hh := joint_jet_bound hS hK hμ hw hslot hExp Ω I hΩ hI hLI A hA W rate hW hdW
      0 (by rwa [norm_zero]) f hf hp ⟨heta.1.le, heta.2.le⟩ henergy m N hAj hfj k hk
    simp only [smul_zero] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (hW _).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB (Nat.add_le_add_right hk 1)) hw)
      (pow_le_pow_right₀ hS (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)))
      (pow_nonneg (zero_le_one.trans hS) _) (by positivity)
  have hamb :=
    ambient_jet_bound frame hT hus hcols (show (p, (g.coordinates copy p.2).2) ∈ T from ⟨hp, heta⟩)
    hj huj (fun i k hk ↦ hcj i k hk _ ⟨heta.1.le, heta.2.le⟩)
  have haff := norm_jet_comp_affine hT hps (CommonCoverClass.currentLinear P g)
    (CommonCoverClass.currentArgument (P := P) g copy 0)
    (by rw [← CommonCoverClass.currentArgument_affine]; exact ⟨hp, heta⟩) j
  simp_rw [← CommonCoverClass.currentArgument_affine] at haff
  have he := PrimaryCopyBridge.reparamCopy_iteratedFDeriv_eq d t harmonic g copy hL.le hΩ bridge
    (show p ∈ PrimaryCopyBridge.copyInterior g copy Ω 0 L from ⟨hp, heta⟩) j
  rw [← he]
  apply haff.trans
  exact mul_le_mul hamb
    (pow_le_pow_left₀ (norm_nonneg _) (CommonCoverClass.norm_currentLinear_le (P := P) g) j)
    (pow_nonneg (norm_nonneg _) _) (by unfold ambientJetConstant; positivity)

end ModalCopy

section ModalControl

open CommonCoverSolve TorusInverse WeightedClasses

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness of the copy solve from local modal data on a
neighborhood of the finite integration interval. -/
theorem copySolve_contDiffOn_from_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ℝ^3)
    (harmonic : ℤ) (g : Geometry) (copy : Frequency)
    {L : ℝ} (hL : 0 < L) {Ω : Set (P × Plane)} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hLI : Icc 0 L ⊆ I)
    (bridge : PrimaryCopyBridge.Inputs d t harmonic g copy Ω 0 L)
    (hA : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).coefficient harmonic) (Ω ×ˢ I))
    (hf : ContDiffOn ℝ ∞ ((PrimaryCopyBridge.copyFrame d g copy).forcing
      (PrimaryCopyBridge.copySource t.source g copy)) (Ω ×ˢ I))
    (hc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (synthesisColumn (PrimaryCopyBridge.copyFrame d g copy) i)
      (Ω ×ˢ I))
    (heta : ∀ p ∈ Ω, (g.coordinates copy p.2).2 ∈ Ioo 0 L) :
    ContDiffOn ℝ ∞ (t.linearData.copySolve g hL.le copy) Ω := by
  let frame := PrimaryCopyBridge.copyFrame d g copy
  let u := JointODE.reparamSolution 0 (frame.coefficient harmonic) (fun _ ↦ 0)
    (frame.forcing (PrimaryCopyBridge.copySource t.source g copy))
  let T := Ω ×ˢ Ioo 0 L
  have hus : ContDiffOn ℝ ∞ u T := by
    intro z hz
    exact (JointODE.reparamSolution_contDiffAt Ω I hΩ hI hLI _ _ _ hA contDiffOn_const hf
      ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).contDiffWithinAt
  have hcols (i : Fin 2) : ContDiffOn ℝ ∞ (synthesisColumn frame i) T :=
    (hc i).mono (prod_mono Subset.rfl (fun _ hv ↦ hLI ⟨hv.1.le, hv.2.le⟩))
  have hcomp (i : Fin 2) : ContDiffOn ℝ ∞ (fun y ↦ u y i) T :=
    (EuclideanSpace.proj i : PrimaryODE.State →L[ℝ] ℝ).contDiff.comp_contDiffOn hus
  have hpath : ContDiffOn ℝ ∞ (PrimaryCopyBridge.reparamPath d t harmonic g copy 0) T := by
    apply (((hcomp 0).smul (hcols 0)).add ((hcomp 1).smul (hcols 1))).congr
    intro z _
    exact ambient_eq_synthesis frame z (u z)
  have hcurrent : ContDiff ℝ ∞ (CommonCoverClass.currentArgument (P := P) g copy) := by
    simpa only [← CommonCoverClass.currentArgument_affine] using
      (contDiff_const.add (CommonCoverClass.currentLinear P g).contDiff :
        ContDiff ℝ ∞ (fun p ↦ CommonCoverClass.currentArgument (P := P) g copy 0 +
          CommonCoverClass.currentLinear P g p))
  have hh := hpath.comp hcurrent.contDiffOn (fun p hp ↦ ⟨hp, heta p hp⟩)
  apply hh.congr
  intro p hp
  exact (PrimaryCopyBridge.reparamCopy_eq_copySolve d t harmonic g copy hL.le bridge hp
    ⟨(heta p hp).1.le, (heta p hp).2.le⟩).symm

end ModalControl

section LocalCopyEquation

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P V H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local version of the copy derivative identity. Continuity is required
only on the finite paths, and joint differentiability can be supplied
by the modal reconstruction theorem. -/
private theorem along_copySolve_of_path (d : LinearData P V H) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (d.coefficientAlong g k) (Ω ×ˢ Icc a b))
    (hf : ContinuousOn (d.forcingAlong g k) (Ω ×ˢ Icc a b))
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates k Y).2 ∈ Icc a b)
    (hcopy : DifferentiableAt ℝ (d.copySolve g hab k) (p, Y)) :
    along (fun _ ↦ ((0 : P), slotDirection g)) (d.copySolve g hab k) (p, Y) =
      d.coefficient (p, g.coordinates k Y) (d.copySolve g hab k (p, Y)) +
        d.forcingMap (p, g.coordinates k Y) (d.source (p, Y)) := by
  let v := (g.coordinates k Y).2
  have hpath : HasDerivAt (fun s ↦ (p, g.path k Y s)) ((0 : P), slotDirection g) v :=
    (hasDerivAt_const v p).prodMk (path_hasDerivAt g k Y v)
  have hc : HasFDerivAt (d.copySolve g hab k)
      (fderiv ℝ (d.copySolve g hab k) (p, Y)) (p, g.path k Y v) := by
    simpa only [v, g.path_current] using hcopy.hasFDerivAt
  have hd : HasDerivAt (fun s ↦ d.copySolve g hab k (p, g.path k Y s))
      (fderiv ℝ (d.copySolve g hab k) (p, Y) ((0 : P), slotDirection g)) v :=
    HasFDerivAt.comp_hasDerivAt (l := d.copySolve g hab k)
      (l' := fderiv ℝ (d.copySolve g hab k) (p, Y))
      (f := fun s ↦ (p, g.path k Y s)) v hc hpath
  have hs := PrimaryCopyBridge.anchoredSolve_hasDerivAt_along d g hab k hA hf hp heta
  have hs' : HasDerivAt (fun s ↦ d.copySolve g hab k (p, g.path k Y s))
      (d.coefficientAlong g k ((p, Y), v) (d.anchoredSolve g hab k (p, Y) v) +
        d.forcingAlong g k ((p, Y), v)) v := by
    simpa only [LinearData.copySolve_path] using hs
  simpa only [along, LinearData.coefficientAlong, LinearData.forcingAlong,
    LinearData.copySolve, v, g.path_current, Prod.mk.eta] using hd.unique hs'

/-- Principal cancellation using only continuity along finite paths and
the local derivative of the copy solve. -/
theorem copySolve_principal_of_path (t : TangentData P ℝ^3) (g : Geometry)
    {a b : ℝ} (hab : a ≤ b) (k : Frequency) {Ω : Set (P × Plane)}
    (hA : ContinuousOn (t.linearData.coefficientAlong g k) (Ω ×ˢ Icc a b))
    (hf : ContinuousOn (t.linearData.forcingAlong g k) (Ω ×ˢ Icc a b))
    (ε frequency : ℝ) (hfrequency : frequency ≠ 0)
    (R F G Φ : P × Plane → ℝ) (Vr Vθ Vz : P × Plane → P × Plane)
    (p : P) (Y : Plane) (hp : (p, Y) ∈ Ω) (heta : (g.coordinates k Y).2 ∈ Icc a b)
    (hu : DifferentiableAt ℝ (t.linearData.copySolve g hab k) (p, Y))
    (hN : phaseNormal R Vr Vθ Vz Φ (p, Y) = t.normal (p, g.coordinates k Y))
    (hδ : t.damping (p, g.coordinates k Y) =
      ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2)
    (hK : CurlClassBounds.complexify
        (t.action (p, g.coordinates k Y) (t.linearData.copySolve g hab k (p, Y))) =
      LinearWaveResidual.shear R F G Vr (copyVelocity t g hab k) (p, Y)) :
    LinearWaveResidual.principal ε frequency R F G Vr Vθ Vz
      (fun _ ↦ ((0 : P), slotDirection g)) Φ (copyVelocity t g hab k)
      (copyPressure t g hab k frequency) (p, Y) =
        -CurlClassBounds.complexify (t.source (p, Y)) := by
  have hd := along_copySolve_of_path t.linearData g hab k hA hf p Y hp heta hu
  simp only [TangentData.linearData, negativeTangentProjection_apply,
    ← sub_eq_add_neg, TangentODE.projectedOperator_apply] at hd
  have hdu : along (fun _ ↦ ((0 : P), slotDirection g)) (t.linearData.copySolve g hab k) (p, Y) =
      TangentProjection.projectedRhs (phaseNormal R Vr Vθ Vz Φ (p, Y))
        (t.normalDot (p, g.coordinates k Y)) (t.linearData.copySolve g hab k (p, Y))
        (t.action (p, g.coordinates k Y) (t.linearData.copySolve g hab k (p, Y)))
        (t.source (p, Y)) (ε * frequency ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ (p, Y)‖ ^ 2) := by
    rw [← hδ, hN]
    exact hd
  have hh := principal_eq_neg_source_of_projected ε frequency hfrequency R F G Φ Vr Vθ Vz
    (fun _ ↦ ((0 : P), slotDirection g)) (t.linearData.copySolve g hab k)
    (fun z ↦ t.normalDot (nativePoint g k z))
    (fun z ↦ t.action (nativePoint g k z) (t.linearData.copySolve g hab k z)) t.source hu hdu hK
  ext i
  have hi := congrFun hh i
  simp only [LinearWaveResidual.principal, projectedPressure, copyPressure, copyPressureReal,
    copyVelocity, nativePoint, hN, Pi.neg_apply] at hi ⊢
  exact hi

end LocalCopyEquation

section ModalTangency

open CommonCoverSolve TorusInverse HarmonicCalculus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Tangency of the copy solve follows from frame reconstruction
and uniqueness, including at both endpoints of the finite path. -/
theorem copyVelocity_tangent_of_modal
    (d : PrimaryODE.FrameData (P × ℝ)) (t : TangentData P ℝ^3)
    (harmonic : ℤ) (g : Geometry) (k : Frequency) {a b : ℝ} (hab : a ≤ b)
    {Ω : Set (P × Plane)} (bridge : PrimaryCopyBridge.Inputs d t harmonic g k Ω a b)
    {p : P × Plane} (hp : p ∈ Ω) (heta : (g.coordinates k p.2).2 ∈ Icc a b) :
    normalDot (t.normal (nativePoint g k p)) (copyVelocity t g hab k p) = 0 := by
  have ht := PrimaryCopyBridge.reconstructedPath_tangent d t harmonic g k hab bridge hp heta
  rw [PrimaryCopyBridge.reconstructedPath_eq_anchoredSolve d t harmonic g k hab bridge hp
    heta] at ht
  rw [copyVelocity, normalDot_complexify]
  have hr : ⟪t.normal (nativePoint g k p), t.linearData.copySolve g hab k p⟫_ℝ = 0 := by cas
  rw [hr, Complex.ofReal_zero]

end ModalTangency

end NavierStokes.ParticularWaveBounds
