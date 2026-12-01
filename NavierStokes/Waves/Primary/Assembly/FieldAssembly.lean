/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Primary.Bounds.PulseBounds
import NavierStokes.Waves.Bounds.Linear
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Assembly of the primary tangent field

The native vector pulse, its integer periodization and covering, and its
complex harmonic use the same `PairData` as the covariance calculation.
The exact curl correction remains a separate field. The pulses are those
of Lemma 7.4 in the paper, and the curl correction is the one of
Section 7.4 and Lemma 7.7.

## Main definitions

* `nativeVector`, `coveredVector`: the placed and covered vector pulse.
* `SourcePair`: the primitive data of a signed pair of ODE pulses.
* `pairData`, `sourceMatrix`: the slot pair data and covariance matrix of a source pair.

## Main results

* `sourceMatrix_eq`: the source matrix is the covariance of the pair data.
* `slotAmplitude_eq`, `slotVelocity_eq`: the source-pair amplitude and velocity
  agree with those of the pair data.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.3: the fields `b±` built from the pulses of Lemma 7.4 and the wave `W₀` of
  equation (7.24), with the physical factors of (7.35).
-/

noncomputable section

namespace NavierStokes.PrimaryFieldAssembly

open Set Function PartitionedCovariance HarmonicCalculus
open scoped BigOperators Topology

/-- Velocity vectors in the three native components (radial and two tangential). -/
abbrev Vector := Fin 3 → ℝ
/-- The three components of one native pulse. -/
noncomputable def pulseVector (P : Pulse) (r : ℝ) (z : Plane) : Vector :=
  Fin.cases (P.radialProfile r z) (fun i ↦ P.tangentProfile r i z)

/-- A vector field has compact support when each component does. -/
private theorem compact_vector {f : Plane → Vector}
    (hf : ∀ i, HasCompactSupport (fun z ↦ f z i)) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_iUnion (fun i ↦ (hf i).isCompact))
  intro z hz
  funext i
  by_contra hi
  apply hz
  exact mem_iUnion.mpr ⟨i, subset_tsupport (fun z ↦ f z i) hi⟩

variable {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}

/-- The vector is placed at the signed slot center, with exactly the
native chart and transverse stretch used in `PairData.rawRadial`. -/
noncomputable def nativeVector {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) : Plane → Vector :=
  TorusAverages.nativeField (TorusAverages.slotChart vr vt hdet)
    (slotCenter h (signedLabel U j))
    (TorusAverages.transverseStretch (P.ci j) sys.radius
      (pulseVector (P.pulses j) sys.radius))

/-- The native vector of a slot has compact support. -/
private theorem nativeVector_compact {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) :
    HasCompactSupport (nativeVector P hdet j) := by
  apply compact_vector
  intro i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact P.rawRadial_compact hdet j
  · exact P.rawTangent_compact hdet j k

/-- Evaluation commutes with the lattice sum because its support is
finite at the evaluation point. -/
private theorem periodize_apply {f : Plane → Vector} (hf : HasCompactSupport f)
    (Y : Plane) (i : Fin 3) :
    TorusAverages.periodize f Y i =
      TorusAverages.periodize (fun z ↦ f z i) Y := by
  obtain ⟨s, hs⟩ := TorusAverages.finite_translates_on_ball hf ‖Y‖
  have hv : TorusAverages.periodize f Y =
      ∑ k ∈ s, f (TorusAverages.latticePoint k + Y) :=
    tsum_eq_sum (hs Y le_rfl)
  have hi : TorusAverages.periodize (fun z ↦ f z i) Y =
      ∑ k ∈ s, f (TorusAverages.latticePoint k + Y) i := by
    apply tsum_eq_sum
    intro k hk
    change f (TorusAverages.latticePoint k + Y) i = 0
    rw [hs Y le_rfl k hk]
    rfl
  rw [hv, hi]
  simp only [Finset.sum_apply]

/-- The covering is the same integer linear map as the slot construction. -/
noncomputable def coveredVector {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) (Y : Plane) : Vector :=
  TorusAverages.periodize (nativeVector P hdet j)
    ((SlotGeometry.cover ^ SlotColoring.nativeIndex h U.1) Y)

/-- The radial component of the covered vector is the covered raw radial field. -/
@[simp] theorem coveredVector_zero {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) (Y : Plane) :
    coveredVector P hdet j Y 0 =
      covered (SlotColoring.nativeIndex h U.1) (P.rawRadial hdet j) Y := by
  unfold coveredVector covered
  rw [periodize_apply (nativeVector_compact P hdet j), cover_power_eq_iterate]
  rfl

/-- The tangential components of the covered vector are the covered raw tangential fields. -/
@[simp] theorem coveredVector_succ {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) (Y : Plane) (i : Fin 2) :
    coveredVector P hdet j Y i.succ =
      covered (SlotColoring.nativeIndex h U.1) (P.rawTangent hdet j i) Y := by
  unfold coveredVector covered
  rw [periodize_apply (nativeVector_compact P hdet j), cover_power_eq_iterate]
  rfl

/-- The square roots, signed-label mask, and physical outer factor are
explicit; no fresh choice of amplitudes is made when assembling the field. -/
noncomputable def slotAmplitude {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) : ComplexVector :=
  fun i ↦ ((outer * amplitude ε (mask D U q x) P.matrix T j *
    coveredVector P hdet j Y i : ℝ) : ℂ)

/-- The phase `mⱼ θ + φⱼ(Y)` of slot `j`, with integer mode `mⱼ`. -/
noncomputable def slotPhase {U : UnsignedLabel} (P : PairData sys U)
    (j : Fin 2) (z : Plane × ℝ) : ℝ := (P.modes j : ℝ) * z.2 + P.phases j z.1

/-- Real part of the complex harmonic carrying the periodized vector
pulse. Frequency one here records the full phase. -/
noncomputable def slotVelocity {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) (θ : ℝ) : Vector :=
  fun i ↦ (vectorMode 1 (slotPhase P j)
    (fun z ↦ slotAmplitude P hdet outer ε T q x j z.1) (Y, θ) i).re

/-- The slot velocity is the outer factor times the slot amplitude, the covered vector and the
cosine of the slot phase. -/
private theorem slotVelocity_formula {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) (θ : ℝ) (i : Fin 3) :
    slotVelocity P hdet outer ε T q x j Y θ i =
      outer * amplitude ε (mask D U q x) P.matrix T j *
        coveredVector P hdet j Y i * Real.cos ((P.modes j : ℝ) * θ + P.phases j Y) := by
  simp [slotVelocity, slotAmplitude, slotPhase, vectorMode, mode, carrier, phaseFactor,
    Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- The radial component of the slot velocity is the radial wave. -/
@[simp] theorem slotVelocity_zero {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) (θ : ℝ) :
    slotVelocity P hdet outer ε T q x j Y θ 0 =
      P.radialWave hdet outer ε T q x j Y θ := by
  rw [slotVelocity_formula, coveredVector_zero]
  rfl

/-- The tangential components of the slot velocity are the tangential waves. -/
@[simp] theorem slotVelocity_succ {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) (θ : ℝ) (i : Fin 2) :
    slotVelocity P hdet outer ε T q x j Y θ i.succ =
      P.tangentWave hdet outer ε T q x j i Y θ := by
  rw [slotVelocity_formula, coveredVector_succ]
  rfl

/-! ## Canonical source data: ODE pulses and the same matrix -/

section Source

open PrimaryPulseBounds

variable {Q : Type} [NormedAddCommGroup Q]

/-- Primitive data for a signed pair of ODE pulses: the frames, parameters, slot
lengths, stretches, modes and phases from which `pairData` builds the pulses. -/
structure SourcePair (Q : Type) [NormedAddCommGroup Q]
    {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) (U : UnsignedLabel) where
  /-- The parameter set on which the frame coefficients are continuous. -/
  domain : Set Q
  /-- The parameter at which the two pulses are solved. -/
  point : Q
  /-- The reference point belongs to the frame domain. -/
  point_mem : point ∈ domain
  /-- The moving-frame data of each member of the pair. -/
  frame : Fin 2 → PrimaryODE.FrameData Q
  /-- The growth rate `λ` of each member. -/
  lam : Fin 2 → ℝ
  /-- The schedule magnitude `u` of each member. -/
  rate : Fin 2 → ℝ
  /-- The slot length `L` of each member. -/
  length : Fin 2 → ℝ
  /-- Each member of the source pair has positive interval length. -/
  length_pos : ∀ j, 0 < length j
  /-- Each frame coefficient is continuous on its domain and interval. -/
  coefficient_continuous : ∀ j,
    ContinuousOn ((frame j).coefficient 1) (domain ×ˢ Icc 0 (length j))
  /-- Each frame satisfies the kinematic identities at the reference point. -/
  kinematics : ∀ j, (frame j).Kinematics point (Icc 0 (length j))
  /-- The transverse stretch of each member. -/
  stretch : Vec2
  /-- Each member has positive transverse stretch. -/
  stretch_pos : ∀ j, 0 < stretch j
  /-- Each frame interval fits the system radius after division by transverse stretch. -/
  fits : ∀ j, length j ≤ 2 * sys.radius / stretch j
  /-- The nonzero angular mode of each member. -/
  mode : Fin 2 → ℤ
  /-- Each source has nonzero angular mode. -/
  mode_ne : ∀ j, mode j ≠ 0
  /-- The phase of each member, as a function on the plane. -/
  phase : Fin 2 → Plane → ℝ

namespace SourcePair

variable {U : UnsignedLabel} (A : SourcePair Q sys U)

/-- The slot pair data built from the canonical ODE pulses of a source pair. -/
noncomputable def pairData : PairData sys U where
  pulses := fun j ↦ canonicalPrimaryPulse (A.frame j) (A.lam j) (A.rate j)
    (A.length_pos j) A.domain (A.coefficient_continuous j) A.point A.point_mem (A.kinematics j)
  ci := A.stretch
  ci_pos := A.stretch_pos
  fits := by
    intro j t ht
    have hmem : t ∈ Icc 0 (A.length j) := by
      by_contra hn
      exact ht (slotCutoff_eq_zero_of_notMem_Icc (A.length_pos j) hn)
    exact ⟨hmem.1, hmem.2.trans (A.fits j)⟩
  modes := A.mode
  modes_ne := A.mode_ne
  phases := A.phase

/-- The matrix is computed directly from the normalized ODE fundamentals,
with the exact determinant, transverse scale, and slot-length prefactor. -/
noncomputable def sourceMatrix : Mat2 :=
  primaryCovariance
    (fun j (_ : Unit) ↦ nativePrefactor vr vt sys.radius * A.stretch j * A.length j)
    (fun j _ ↦ A.frame j) (fun j _ ↦ A.lam j) (fun j _ ↦ A.rate j)
    (fun j _ ↦ A.length j) () A.point

/-- The source matrix is the covariance matrix of the assembled pair data. -/
theorem sourceMatrix_eq : A.sourceMatrix = A.pairData.matrix := by
  exact primaryCovariance_eq_canonicalPairMatrix _ _ _ _ _ () A.domain A.point A.point_mem
    A.length_pos A.coefficient_continuous A.kinematics vr vt sys.radius A.stretch
    (fun _ ↦ rfl)

/-- The pulse vector of the assembled pair is the local primary profile of the ODE frame. -/
private theorem pulseVector_eq (j : Fin 2) (z : Plane) :
    pulseVector (A.pairData.pulses j) sys.radius z =
      fun i ↦ localPrimaryProfile (A.frame j) (A.lam j) (A.rate j)
        (A.length j) sys.radius A.point z i := by
  funext i
  rw [localPrimaryProfile_apply (A.frame j) (A.lam j) (A.rate j) sys.radius (A.length_pos j)
    A.domain (A.coefficient_continuous j) A.point A.point_mem (A.kinematics j) z i]
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- The source vector is evaluated from `cutoffPulse`, rather than from
arbitrarily supplied radial and tangent component functions. -/
noncomputable def nativeSource (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (j : Fin 2) : Plane → Vector :=
  TorusAverages.nativeField (TorusAverages.slotChart vr vt hdet)
    (slotCenter h (signedLabel U j))
    (TorusAverages.transverseStretch (A.stretch j) sys.radius
      (fun z i ↦ localPrimaryProfile (A.frame j) (A.lam j) (A.rate j)
        (A.length j) sys.radius A.point z i))

/-- The native complex coefficient has the inverse-square-root
amplitude and a single local Gaussian cutoff. -/
noncomputable def nativeCoefficient (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position)
    (j : Fin 2) (Y : Plane) : ComplexVector :=
  fun i ↦ ((outer * amplitude ε (mask D U q x) A.sourceMatrix T j *
    A.nativeSource hdet j Y i : ℝ) : ℂ)

/-- The periodized complex amplitude of slot `j`, pulled back along the integer covering. -/
noncomputable def slotAmplitude (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position)
    (j : Fin 2) (Y : Plane) : ComplexVector :=
  TorusAverages.periodize (A.nativeCoefficient hdet outer ε T q x j)
    ((SlotGeometry.cover ^ SlotColoring.nativeIndex h U.1) Y)

end SourcePair

/-- Periodization commutes with scaling a real vector field and viewing it as complex. -/
private theorem periodize_scaled_real_vector {f : Plane → Vector}
    (hf : HasCompactSupport f) (c : ℝ) (Y : Plane) (i : Fin 3) :
    TorusAverages.periodize (fun z ↦ fun j ↦ ((c * f z j : ℝ) : ℂ)) Y i =
      ((c * TorusAverages.periodize f Y i : ℝ) : ℂ) := by
  obtain ⟨s, hs⟩ := TorusAverages.finite_translates_on_ball hf ‖Y‖
  have hreal : TorusAverages.periodize f Y =
      ∑ k ∈ s, f (TorusAverages.latticePoint k + Y) := tsum_eq_sum (hs Y le_rfl)
  have hcomplex : TorusAverages.periodize (fun z ↦ fun j ↦ ((c * f z j : ℝ) : ℂ)) Y =
      ∑ k ∈ s, fun j ↦ ((c * f (TorusAverages.latticePoint k + Y) j : ℝ) : ℂ) := by
    apply tsum_eq_sum
    intro k hk
    funext j
    simp [hs Y le_rfl k hk]
  rw [hreal, hcomplex]
  simp [Finset.sum_apply, Finset.mul_sum]

namespace SourcePair

variable {U : UnsignedLabel} (A : SourcePair Q sys U)

/-- The periodized complex coefficient equals the coefficient used
in the radial/tangent covariance assembly. -/
theorem slotAmplitude_eq (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) :
    A.slotAmplitude hdet outer ε T q x j Y =
      PrimaryFieldAssembly.slotAmplitude A.pairData hdet outer ε T q x j Y := by
  unfold slotAmplitude nativeCoefficient
  have hsrc : A.nativeSource hdet j = nativeVector A.pairData hdet j := by
    funext Y
    exact (A.pulseVector_eq j _).symm
  rw [A.sourceMatrix_eq, hsrc]
  funext i
  exact periodize_scaled_real_vector (nativeVector_compact A.pairData hdet j) _ _ i

/-- The physical velocity of slot `j`: the real part of the vector mode with the periodized
amplitude and the slot phase. -/
noncomputable def slotVelocity (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position)
    (j : Fin 2) (Y : Plane) (θ : ℝ) : Vector :=
  fun i ↦ (vectorMode 1 (slotPhase A.pairData j)
    (fun z ↦ A.slotAmplitude hdet outer ε T q x j z.1) (Y, θ) i).re

/-- The source-pair velocity agrees with the slot velocity of its pair data. -/
theorem slotVelocity_eq (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position)
    (j : Fin 2) (Y : Plane) (θ : ℝ) :
    A.slotVelocity hdet outer ε T q x j Y θ =
      PrimaryFieldAssembly.slotVelocity A.pairData hdet outer ε T q x j Y θ := by
  unfold slotVelocity PrimaryFieldAssembly.slotVelocity
  simp only [A.slotAmplitude_eq]

end SourcePair

end Source

/-! ## Explicit conversion from chart velocity to physical velocity -/

/-- The slot velocity is linear in the outer factor. -/
theorem slotVelocity_outer_scale {U : UnsignedLabel} (P : PairData sys U)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (outer ε : ℝ) (T : Vec2)
    (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) (Y : Plane) (θ : ℝ) :
    slotVelocity P hdet outer ε T q x j Y θ = outer • slotVelocity P hdet 1 ε T q x j Y θ := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, slotVelocity_formula]
  ring

end NavierStokes.PrimaryFieldAssembly
