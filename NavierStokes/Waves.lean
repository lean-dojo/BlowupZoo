/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.Patches.SquaredPartition
public import NavierStokes.Torus.Averages
import NavierStokes.Waves.Phase.Estimates
public import NavierStokes.Torus

/-!
# Section 7: oscillatory realization and correction of the residual stress

Section 7 of the paper builds the waves whose averaged quadratic products carry the leading
stress `T₀`, and the two linear inverses that later corrections use. §7.1 constructs the phase
`Φ` and a frame orthogonal to its gradient (Lemma 7.1). §7.2 solves the pulse equation with zero
data and a harmonic source and finds the homogeneous pulses (Proposition 7.2, Corollary 7.3,
Lemma 7.4); §7.3 chooses positive amplitudes with `C(W₀) = εT_{0,*}` and defines the signed
covariance inverse `L` (Propositions 7.5 and 7.6); and §7.4 takes exact curls and keeps the
cutoff tails and the covariance remainder (Lemma 7.7, (7.40), Corollary 7.8). Section 8 starts
from (7.26) and the inverse of Proposition 7.2, and `L` realizes the covariance targets of its
Corollary 8.5. In Section 9, Proposition 9.5 cancels the leading stress with Proposition 7.5,
and each cycle of Proposition 9.6 uses Proposition 7.2, the signed increments (7.31), Lemma 7.7
and Corollary 7.8.

## How it works

We choose the phase so that it follows transport by the background to leading order, and we
write each harmonic amplitude in a moving frame orthogonal to the phase gradient. Along each
pulse path the linearized equation then becomes a two-by-two system with one growing and one
decaying mode. As shear tilts the wave vector along the path, the growth rate falls and the
viscous rate rises; the net rate changes sign at the middle of the pulse interval, so the
solution grows, peaks and decays inside a Gaussian envelope and is exponentially small near both
ends. A source bounded by this envelope has a zero-data response with the same envelope, up to
polynomial factors in `S*`, and this inverse removes every later nonzero harmonic. In each slow
box two pulses with different phase gradients give the two columns of a covariance matrix. The
target lies inside the cone they span, so the squared amplitudes are positive; distinct labels
occupy disjoint rectangles of the auxiliary torus, so the total covariance is the sum of these
two-by-two solutions. Linearizing at the fixed amplitudes gives increments of either sign, so
later stress requests are met by one linear map. Finally we take curls of vector potentials,
which makes every wave exactly divergence-free: the extra velocity terms carry the factor
`1/(km)`, which gains half a power of `ε`, and enter the covariance remainder, while the
exponentially small cutoff tails are kept in the residual.

## Main definitions

* `Pulse`, `nativePulse`: a pulse (a compactly supported envelope with radial and tangent
  profiles) and its placement in the slot chart along `v_r, v_t`.
* `wave`, `doubleAverage`: a periodized profile times an angular cosine, and the average over
  the angle and the torus.
* `SlotSystem`: slots of one radius around the rational color centers, each injective on the
  torus quotient, with disjoint lifted supports for adjacent labels; `exists_slotSystem` builds
  one from Lemma 6.1.
* `PairData`, `pairMatrix`: the two pulses of one unsigned label, and the matrix `H` whose
  columns are their covariance columns (7.27).
* `amplitude`: the amplitude `√ε a_σ` of (7.24) times the slow cutoff.

## Main results

§7.1, the phase and the moving frame:

* `PhaseEstimates.phaseNormal_estimates`: the first estimate of (7.9) for the phase normal, on a
  slow box of diameter `S*^{-3}`.
* `MovingFrameODE.modal_equations_iff`, `MovingFrameODE.modal_errors_le`: the change to the
  eigenbasis of the frame, which gives (7.10), with explicit bounds on the four modal errors.

§7.2, the pulse equation:

* `PrimaryODE.solution_hasDerivAt`: the solution of the two-dimensional frame equation (7.17)
  with given initial data and source.
* `PrimaryODE.FrameData.energy_bound`: the energy inequality
  `⟨w, A_m w⟩ ≤ (λ - d_ref + C/S*) |w|²` for the matrix `A_m` of (7.17), for every `m ≠ 0`, the
  input of the value bound (7.19).
* `ParticularWaveBounds.copySolve_jet_bound_from_modal`: the derivative bounds (7.14) of the
  zero-data solve on one rectangle copy.
* `SelectedParticularControl.scaled_selected_copy_energy`: the modal energy bound after the affine
  parameter map and clock change, one bound for all harmonics `j ≠ 0` as in Corollary 7.3.
* `GaussianEnvelope.reference_gaussian_bounds`: the two-sided Gaussian bounds (7.16).
* `PrimaryODE.primary_bounds`: Lemma 7.4, the homogeneous pulse with `cP ≤ x ≤ CP` and the
  ratio `y/x` of (7.21).

§7.3, covariance and its linearization:

* `TorusAverages.primary_covariance_average`, `Pulse.wave_covariance`: the covariance column
  (7.27) of one pulse in a slot that injects into the torus.
* `SlotSystem.wave_cross_zero`: masked waves on the slots of distinct active labels have vanishing
  products, so only diagonal terms survive the average.
* `PrimaryTargetBounds.compact_model_data`: the strict cone for the model covariance on a
  compact parameter set.
* `SmoothCovariance.reconstruct_amplitudes`: on the strict cone the squared amplitudes solve
  `H y = T`, as in (7.24).
* `PairData.diagonal_covariance`, `PairData.diagonal_pair_reconstruct`: Steps 1 and 3 of the
  proof of Proposition 7.5; one slow box carries `outer² ε T` times the squared slow cutoff, (7.26).
* `physical_mask_tail_sum_sq`: the squared slow cutoffs sum to one, the identity behind (7.30).
* `SignedCovariance.cross_reconstruct`: the identity `H (2a ⊙ δa) = R` behind (7.34).
* `SignedCopyBounds.NativeCovariance.increment_jets`: the increments `δa` of (7.31) keep the
  weight `√ζ`, as in (7.33).
* `LocalSignedRequest.normalizedRequest_class`, `LocalSignedRequest.fullRequest_class`: the signed
  request of Proposition 7.6 lies in the mean class of exponent `α - 1` when the residuals lie in
  that of exponent `α`, also after the lift to the angle.

§7.4, exact curls and remainders:

* `CurlClassBounds.cylindricalCurl_vectorPotential`: (7.38), the curl of the potential is the
  prescribed harmonic plus the remainder `r_m`.
* `CurlClassBounds.divergence_curl_zero`: the normalized curl is exactly divergence-free.
* `CurlClassBounds.harmonic_inverse_bandBound`: the factor `1/(km)` gains half a power of `ε`,
  uniformly in `m ≠ 0`.
* `GaussianTailFlat.gaussian_beats_Q_power`: Gaussian tails are smaller than every power of `Q`,
  which makes the cutoff terms of (7.40) flat.
* `LabelSumBounds.signedRemainder_exact`, `LabelSumBounds.SignedFamily.remainder_sum_mem`:
  Corollary 7.8, the expansion (7.41) and a class bound for its remainder, uniform over the
  active labels.

## Layout

§7.1:

* `NavierStokes.Waves.Phase`: the estimates (7.9) for the phase normal, polynomial jets of the
  phase geometry, the moving frame with the eigenbasis of (7.10), and the rescaling of normal,
  clock and amplitude in the pulse equation.

§7.2:

* `NavierStokes.Waves.Particular`: the zero-data inverse of Proposition 7.2 on rectangle copies,
  its modal inputs, with one energy bound for all nonzero harmonics as in Corollary 7.3, and the
  particular waves on the common torus and in the band charts.
* `NavierStokes.Waves.Primary`: the homogeneous pulses of Lemma 7.4 and their weighted bounds,
  the primary covariance and target of Proposition 7.5, the assembled primary field, and its
  initial residual classes.
* `NavierStokes.Waves.Gaussian`: source envelopes along the paths (6.21), and the slot cutoff
  errors of (7.40), flat by the Gaussian bound (7.16).

Rectangle copies, used throughout:

* `NavierStokes.Waves.Periodic`: lattice sums of native copies and their class bounds, a periodic
  phase that keeps the native clock, the support of the source of a copy solve, and the Euclidean
  periodization of Corollary 10.6.
* `NavierStokes.Waves.Native`: principal equations on native cells, angular invariance of the
  copy coefficients, copy solves under a change of common cover, extension across band
  boundaries, positive lift-time localization of copy amplitudes, and Cartesian source classes.

§7.3:

* `NavierStokes.Waves.Physical`: physical waves on common covers, label sums with the constant
  `2250`, the covariance of the wave curl, naturality of the lifted residual, and signed quotient
  waves with their primary data.
* `NavierStokes.Waves.Signed`: the signed covariance update (7.31) and (7.34), the reference
  controls of a prepared primary family (Proposition 7.5), the request of Proposition 7.6 built
  from the radial primitives of §8.2, and the constructed signed wave increments.
* `NavierStokes.Waves.Extension`: smooth zero extension across the two moving radial edges, for
  the amplitudes of Propositions 7.5 and 7.6.

§7.4:

* `NavierStokes.Waves.Curl`: the normalized curl (7.37) of a vector potential, the decomposition
  (7.38), its zero divergence and the half-power gain of `1/(km)`, and the Euclidean inner
  product in coordinates.
* `NavierStokes.Waves.Bounds`: weighted bounds for the linear wave remainder and for nonlinear
  wave interactions, as in Proposition 9.1 and Lemma 9.2, and the angular covariance of real
  harmonic fields.

## Implementation notes

Step 2 of the proof of Proposition 7.5 solves the reference system explicitly and perturbs it.
We test positivity instead by the signs of the two Cramer areas (`SmoothCovariance.StrictCone`):
`PrimaryTargetBounds` compares each pulse column with a model column and places the target in
this cone for every model on a compact parameter set, and compactness gives uniform constants
and one perturbation radius (`SmoothCovariance.compact_perturbation_stability`). The identities
of `PartitionedCovariance` hold for any continuous, compactly supported pulse profiles placed in
the slots; `NavierStokes.Actual` and `NavierStokes.Iteration` apply them to the constructed
pulse pairs, and `NavierStokes.Actual` sums them into (7.30).

For Corollary 7.8 we bound the three remainder terms of (7.41) together, in one mean class whose
exponent is at most each of the three exponents of (7.42). The class `W_{α+1/2-κ_s}` of the curl
remainder `r_m` of Lemma 7.7 is proved with the localized bounds of Section 9, in
`LocalizedWaveBounds.InputBounds.curlCorrection_class`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 7.1 to 7.4: Lemmas 7.1, 7.4 and 7.7, Propositions 7.2, 7.5 and 7.6 and Corollaries 7.3
  and 7.8, with the covariance (7.26) of the wave (7.24) in Proposition 7.5 and its sum (7.30) over
  the slow boxes.
* A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class of
  exact solutions of the Navier–Stokes equations*, Proc. R. Soc. Lond. A 406 (1986), no. 1830,
  13–26, [doi:10.1098/rspa.1986.0061](https://doi.org/10.1098/rspa.1986.0061).
  Exact finite-amplitude waves on affine background flows, a precedent for the waves of Section 7 of
  OpenAI's paper.
* A. Lifschitz and E. Hameiri, *Local stability conditions in fluid dynamics*,
  Phys. Fluids A 3 (1991), no. 11, 2644–2651,
  [doi:10.1063/1.858153](https://doi.org/10.1063/1.858153).
  The WKB method for rapidly oscillating data, whose wavevectors and velocity polarizations are
  transported along the flow; a precedent for the phases and polarizations of Sections 7.1 and 7.2
  of OpenAI's paper.
* S. Friedlander and M. M. Vishik, *Instability criteria for the flow of an inviscid incompressible
  fluid*, Phys. Rev. Lett. 66 (1991), no. 17, 2204–2206,
  [doi:10.1103/PhysRevLett.66.2204](https://doi.org/10.1103/PhysRevLett.66.2204).
  A lower bound on the growth rate of small perturbations of a steady ideal flow, and local
  instability criteria from it; the same precedent, with Lifschitz and Hameiri.
* S. Leibovich and K. Stewartson, *A sufficient condition for the instability of columnar vortices*,
  J. Fluid Mech. 126 (1983), 335–356,
  [doi:10.1017/S0022112083000191](https://doi.org/10.1017/S0022112083000191).
  A sufficient condition for the instability of columnar vortices, by asymptotics at large azimuthal
  wavenumber: a centrifugal-instability criterion, a further precedent for the wave dynamics.
* P. Billant and F. Gallaire, *Generalized Rayleigh criterion for non-axisymmetric centrifugal
  instabilities*, J. Fluid Mech. 542 (2005), 365–379,
  [doi:10.1017/S0022112005006464](https://doi.org/10.1017/S0022112005006464).
  The Rayleigh criterion for centrifugal instability generalized to non-axisymmetric disturbances,
  by WKB asymptotics at large axial wavenumber: a precedent of the same kind.
* P. Billant and F. Gallaire, *A unified criterion for the centrifugal instabilities of vortices
  and swirling jets*, J. Fluid Mech. 734 (2013), 5–35,
  [doi:10.1017/jfm.2013.460](https://doi.org/10.1017/jfm.2013.460).
  A criterion from asymptotics at large total wavenumber that recovers those of Leibovich
  and Stewartson and of Billant and Gallaire (2005), and so another precedent of this kind.
* N. K. Singh and S. Sridhar, *Plane shearing waves of arbitrary form: exact solutions of the
  Navier–Stokes equations*, Eur. Phys. J. Plus 132 (2017), no. 9, 403,
  [doi:10.1140/epjp/i2017-11659-5](https://doi.org/10.1140/epjp/i2017-11659-5);
  [arXiv:1101.5507v2](https://arxiv.org/abs/1101.5507v2).
  Exact solutions of the Navier–Stokes equations in a linear shear flow, built from Kelvin modes:
  exact viscous shearing waves, a precedent for the wave dynamics.
* S. Daneri and L. Székelyhidi Jr., *Non-uniqueness and h-principle for Hölder-continuous weak
  solutions of the Euler equations*, Arch. Ration. Mech. Anal. 224 (2017), no. 2, 471–514,
  [doi:10.1007/s00205-017-1081-8](https://doi.org/10.1007/s00205-017-1081-8);
  [arXiv:1603.09714v3](https://arxiv.org/abs/1603.09714v3).
  Wild initial data for the Euler equations, built from stationary perturbation profiles that
  recover arbitrary Reynolds stresses: oscillations that realize a prescribed stress, the precedent
  for the covariance of Section 7.3 of OpenAI's paper.
-/

public section

noncomputable section

namespace NavierStokes.PartitionedCovariance

open Set Function Filter MeasureTheory Matrix
open scoped BigOperators Topology ContDiff

/-- The transverse cutoff of half-width `r`. -/
noncomputable def cutoff (r : ℝ) : ℝ → ℝ := SquaredPartition.gridMask r 0

/-- The cutoff is continuous. -/
private theorem continuous_cutoff (r : ℝ) : Continuous (cutoff r) :=
  (SquaredPartition.gridMask_smooth r 0).continuous

/-- The cutoff has compact support. -/
private theorem hasCompactSupport_cutoff {r : ℝ} (hr : 0 < r) : HasCompactSupport (cutoff r) :=
  SquaredPartition.gridMask_compactSupport r hr 0

/-- The cutoff is nonzero exactly on `(-r, r)`. -/
theorem cutoff_support {r : ℝ} (hr : 0 < r) : support (cutoff r) = Ioo (-r) r := by
  simpa [cutoff] using SquaredPartition.gridMask_support r hr (0 : ℤ)

/-- The squared cutoff has positive integral. -/
private theorem integral_cutoff_sq_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ ξ : ℝ, cutoff r ξ ^ 2 := by
  have hc : HasCompactSupport (fun ξ ↦ cutoff r ξ ^ 2) := by
    apply (hasCompactSupport_cutoff hr).mono
    intro ξ hξ hz
    exact hξ (by simp [hz])
  have hi : Integrable (fun ξ ↦ cutoff r ξ ^ 2) :=
    ((continuous_cutoff r).pow 2).integrable_of_hasCompactSupport hc
  apply (integral_pos_iff_support_of_nonneg (fun ξ ↦ sq_nonneg (cutoff r ξ)) hi).mpr
  have hs : support (fun ξ ↦ cutoff r ξ ^ 2) = Ioo (-r) r := by
    ext ξ
    rw [← cutoff_support hr]
    simp only [mem_support, ne_eq, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)]
  rw [hs]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))

/-- The Jacobian and cutoff factor that multiplies each pulse column in the
native covariance. -/
noncomputable def nativePrefactor (vr vt : Plane) (r : ℝ) : ℝ :=
  (|vr.1 * vt.2 - vr.2 * vt.1| / 2) * ∫ ξ : ℝ, cutoff r ξ ^ 2

/-- The native prefactor is positive for independent slot directions. -/
theorem nativePrefactor_pos {vr vt : Plane} {r : ℝ}
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (hr : 0 < r) :
    0 < nativePrefactor vr vt r :=
  mul_pos (div_pos (abs_pos.mpr hdet) (by norm_num)) (integral_cutoff_sq_pos hr)

/-- A pulse: an envelope `ψ` with compact support, a radial profile `x`
and a tangent profile `t`, all continuous. -/
structure Pulse where
  /-- The compactly supported envelope. -/
  ψ : ℝ → ℝ
  /-- The radial profile. -/
  x : ℝ → ℝ
  /-- The tangent profile in the angular-axial plane. -/
  t : ℝ → Vec2
  /-- The pulse envelope is continuous. -/
  ψ_continuous : Continuous ψ
  /-- The radial pulse profile is continuous. -/
  x_continuous : Continuous x
  /-- The tangent pulse profile is continuous. -/
  t_continuous : Continuous t
  /-- The pulse envelope has compact support. -/
  ψ_compact : HasCompactSupport ψ

/-- The covariance column of a pulse at transverse speed `ci`. -/
noncomputable def Pulse.column (P : Pulse) (ci : ℝ) : Vec2 :=
  PulseCovariance.pulseColumn ci P.ψ P.x P.t

/-- The radial velocity profile of a pulse, cut off transversally. -/
noncomputable def Pulse.radialProfile (P : Pulse) (r : ℝ) (z : Plane) : ℝ :=
  cutoff r z.1 * P.ψ z.2 * P.x z.2

/-- The tangent velocity profile of a pulse, cut off transversally. -/
noncomputable def Pulse.tangentProfile (P : Pulse) (r : ℝ) (i : Fin 2) (z : Plane) : ℝ :=
  cutoff r z.1 * P.ψ z.2 * P.t z.2 i

/-- A profile placed in the slot chart around `center` and stretched by `ci`. -/
noncomputable def nativePulse (vr vt center : Plane) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (ci r : ℝ) (f : Plane → ℝ) : Plane → ℝ :=
  TorusAverages.nativeField (TorusAverages.slotChart vr vt hdet) center
    (TorusAverages.transverseStretch ci r f)

/-- The periodization of `f` composed with `n` torus coverings. -/
noncomputable def covered (n : ℕ) (f : Plane → ℝ) (Y : Plane) : ℝ :=
  TorusAverages.periodize f (TorusAverages.covering^[n] Y)

/-- A wave: amplitude times covered profile times an angular cosine. -/
noncomputable def wave (amplitude : ℝ) (n : ℕ) (f : Plane → ℝ) (mode : ℤ)
    (phase : Plane → ℝ) (Y : Plane) (θ : ℝ) : ℝ :=
  amplitude * covered n f Y * Real.cos ((mode : ℝ) * θ + phase Y)

/-- The angular mean followed by the torus average. -/
noncomputable def doubleAverage (f : Plane → ℝ → ℝ) : ℝ :=
  TorusAverages.squareAverage (fun Y ↦ SmoothLoop.angularMean (f Y))

/-- Constants leave the double average. -/
theorem doubleAverage_const_mul (a : ℝ) (f : Plane → ℝ → ℝ) :
    doubleAverage (fun Y θ ↦ a * f Y θ) = a * doubleAverage f := by
  simp only [doubleAverage, SmoothLoop.angularMean_const_mul]
  exact TorusAverages.squareAverage_const_mul a _

/-- The product of the radial and tangent profiles is the torus pulse profile. -/
private theorem Pulse.profile_product (P : Pulse) (r : ℝ) (i : Fin 2) :
    (fun z ↦ P.radialProfile r z * P.tangentProfile r i z) =
      TorusAverages.pulseProfile (cutoff r) P.ψ P.x P.t i := by
  funext z
  unfold Pulse.radialProfile Pulse.tangentProfile TorusAverages.pulseProfile
  ring

/-- The covariance column (7.27) of one pulse placed in a slot `S` that injects into the torus:
for `0 < ci`, `0 < r` and a nonzero angular mode, the double average of the product of the radial
wave and the `i`-th tangent wave is `a ^ 2 * nativePrefactor vr vt r * P.column ci i`. -/
theorem Pulse.wave_covariance (P : Pulse) (vr vt center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (ci r : ℝ) (hci : 0 < ci) (hr : 0 < r)
    (S : Set Plane) (hS : InjOn TorusAverages.quotientPoint S)
    (hR : support (nativePulse vr vt center hdet ci r (P.radialProfile r)) ⊆ S)
    (hT : ∀ i, support (nativePulse vr vt center hdet ci r (P.tangentProfile r i)) ⊆ S)
    (a : ℝ) (n : ℕ) (phase : Plane → ℝ) (mode : ℤ) (hmode : mode ≠ 0) (i : Fin 2) :
    doubleAverage (fun Y θ ↦
      wave a n (nativePulse vr vt center hdet ci r (P.radialProfile r)) mode phase Y θ *
      wave a n (nativePulse vr vt center hdet ci r (P.tangentProfile r i)) mode phase Y θ) =
      a ^ 2 * nativePrefactor vr vt r * P.column ci i := by
  have hp (Y : Plane) :
      covered n (nativePulse vr vt center hdet ci r (P.radialProfile r)) Y *
        covered n (nativePulse vr vt center hdet ci r (P.tangentProfile r i)) Y =
      covered n (nativePulse vr vt center hdet ci r
        (TorusAverages.pulseProfile (cutoff r) P.ψ P.x P.t i)) Y := by
    unfold covered
    rw [TorusAverages.periodize_mul_of_injective_support hS hR (hT i), ← P.profile_product]
    rfl
  have heq : (fun Y θ ↦
      wave a n (nativePulse vr vt center hdet ci r (P.radialProfile r)) mode phase Y θ *
      wave a n (nativePulse vr vt center hdet ci r (P.tangentProfile r i)) mode phase Y θ) =
      fun Y θ ↦ a ^ 2 * (covered n (nativePulse vr vt center hdet ci r
        (TorusAverages.pulseProfile (cutoff r) P.ψ P.x P.t i)) Y *
          Real.cos ((mode : ℝ) * θ + phase Y) ^ 2) := by
    funext Y θ
    unfold wave
    rw [← hp]
    ring
  have havg := TorusAverages.primary_covariance_average vr vt center hdet ci r hci
    (continuous_cutoff r) P.ψ_continuous P.x_continuous P.t_continuous
    (hasCompactSupport_cutoff hr) P.ψ_compact i n phase mode hmode
  change doubleAverage _ = nativePrefactor vr vt r * P.column ci i at havg
  rw [heq, doubleAverage_const_mul, mul_assoc]
  exact congrArg (a ^ 2 * ·) havg

/-! ## The rational slot system and vanishing cross-label products -/

/-- Powers of the slot covering are iterates of the torus covering. -/
theorem cover_power_eq_iterate (n : ℕ) (Y : Plane) :
    (SlotGeometry.cover ^ n) Y = TorusAverages.covering^[n] Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      simp only [SlotGeometry.cover_apply, TorusAverages.covering]

/-- Lattice translates are equal on the torus. -/
theorem torusEq_lattice_add (k : TorusInverse.Frequency) (z : Plane) :
    SlotGeometry.TorusEq z (TorusAverages.latticePoint k + z) := by
  refine ⟨⟨-k.1, ?_⟩, ⟨-k.2, ?_⟩⟩ <;>
    simp [TorusAverages.latticePoint]

/-- Points with equal quotient images are torus-equivalent. -/
theorem quotient_eq_torusEq {x y : Plane}
    (h : TorusAverages.quotientPoint x = TorusAverages.quotientPoint y) :
    SlotGeometry.TorusEq x y := by
  have h1 : ((x.1 - y.1 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrArg Prod.fst h)
  have h2 : ((x.2 - y.2 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrArg Prod.snd h)
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · simpa only [zsmul_eq_mul, mul_one, Prod.fst_sub] using ha
  · simpa only [zsmul_eq_mul, mul_one, Prod.snd_sub] using hb

/-- The covered profile is supported in the lifted support of its slot. -/
theorem covered_support {f : Plane → ℝ} {S : Set Plane} (hf : support f ⊆ S) (n : ℕ) :
    support (covered n f) ⊆ SlotGeometry.liftedSupport n S := by
  intro Y hY
  have hsome : ∃ k : TorusInverse.Frequency,
      f (TorusAverages.latticePoint k + TorusAverages.covering^[n] Y) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hY (by simp [covered, TorusAverages.periodize, hnone])
  obtain ⟨k, hk⟩ := hsome
  refine ⟨TorusAverages.latticePoint k + TorusAverages.covering^[n] Y, hf hk, ?_⟩
  rw [cover_power_eq_iterate]
  exact torusEq_lattice_add k _

/-- The rational center of the slot with label `L`. -/
noncomputable def slotCenter (h : ℝ) (L : SlotColoring.Label) : Plane :=
  SlotGeometry.center (Fintype.card SlotColoring.Palette) (SlotColoring.nativeGap h)
    (SlotColoring.color L)

/-- The oriented rectangle of size `2r` around the slot center. -/
noncomputable def slotSet (h r : ℝ) (vr vt : Plane) (L : SlotColoring.Label) : Set Plane :=
  SlotGeometry.orientedRectangle (slotCenter h L) vr vt (2 * r)

/-- Slots of a common radius around the rational centers, each injective
on the torus quotient, with adjacent labels in disjoint lifted supports.
`exists_slotSystem` constructs one. -/
structure SlotSystem (D h : ℝ) (vr vt : Plane) where
  /-- The common radius `r`: each slot is the oriented rectangle of size `2 r`. -/
  radius : ℝ
  /-- The common slot radius is positive. -/
  radius_pos : 0 < radius
  /-- The torus quotient is injective on every slot rectangle. -/
  injective : ∀ L, InjOn TorusAverages.quotientPoint (slotSet h radius vr vt L)
  /-- Adjacent labels have disjoint lifted slot supports. -/
  disjoint : ∀ L M, SlotColoring.Adj D L M →
    Disjoint
      (SlotGeometry.liftedSupport (SlotColoring.nativeIndex h L.1) (slotSet h radius vr vt L))
      (SlotGeometry.liftedSupport (SlotColoring.nativeIndex h M.1) (slotSet h radius vr vt M))

/-- A slot system exists for every pair of directions. -/
theorem exists_slotSystem (D h : ℝ) (hh : 0 ≤ h) (vr vt : Plane) :
    Nonempty (SlotSystem D h vr vt) := by
  obtain ⟨r, hr, hsep, hinj⟩ := SlotGeometry.exists_oriented_slots
    (Fintype.card SlotColoring.Palette) (SlotColoring.nativeGap h) vr vt
  refine ⟨⟨r, hr, ?_, ?_⟩⟩
  · intro L x hx y hy hxy
    exact hinj 0 (Nat.zero_le _) (SlotColoring.color L) x hx y hy
      (by simpa using quotient_eq_torusEq hxy)
  · intro L M hLM
    have hc := SlotColoring.color_proper D hLM
    have hd := SlotColoring.nativeIndex_gap h hh hLM.left_positive hLM.right_positive
      hLM.left_level_le hLM.right_level_le
    rcases le_total (SlotColoring.nativeIndex h L.1) (SlotColoring.nativeIndex h M.1) with hle | hle
    · have he := hsep (SlotColoring.nativeIndex h L.1)
        (SlotColoring.nativeIndex h M.1 - SlotColoring.nativeIndex h L.1)
        (by omega) (SlotColoring.color L) (SlotColoring.color M) (Or.inr hc)
      have hsum : SlotColoring.nativeIndex h L.1 +
          (SlotColoring.nativeIndex h M.1 - SlotColoring.nativeIndex h L.1) =
          SlotColoring.nativeIndex h M.1 := by omega
      simpa only [hsum, slotSet, slotCenter] using he
    · have he := hsep (SlotColoring.nativeIndex h M.1)
        (SlotColoring.nativeIndex h L.1 - SlotColoring.nativeIndex h M.1)
        (by omega) (SlotColoring.color M) (SlotColoring.color L) (Or.inr hc.symm)
      have hsum : SlotColoring.nativeIndex h M.1 +
          (SlotColoring.nativeIndex h L.1 - SlotColoring.nativeIndex h M.1) =
          SlotColoring.nativeIndex h L.1 := by omega
      simpa only [hsum, slotSet, slotCenter] using he.symm

/-- The native cutoffs fit inside the padded rectangles used by the slot
construction. Only support of the transverse cutoff is required. -/
theorem native_cutoff_support (vr vt center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) {ci r : ℝ} (hci : 0 < ci) (hr : 0 < r)
    {ψ f : ℝ → ℝ} (hψ : support ψ ⊆ Icc 0 (2 * r / ci)) :
    support (nativePulse vr vt center hdet ci r (fun z ↦ cutoff r z.1 * ψ z.2 * f z.2)) ⊆
      SlotGeometry.orientedRectangle center vr vt (2 * r) := by
  intro z hz
  let w := (TorusAverages.slotChart vr vt hdet).symm (z - center)
  let v := (w.2 + r) / ci
  have hp : (cutoff r w.1 * ψ v) * f v ≠ 0 := hz
  have hχ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).1
  have hψv := hψ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  have hξ : |w.1| ≤ 2 * r := by
    have hm : w.1 ∈ support (cutoff r) := hχ
    rw [cutoff_support hr] at hm
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  have hη : |w.2| ≤ 2 * r := by
    have hl : 0 ≤ w.2 + r := by simpa only [zero_mul] using (le_div_iff₀ hci).mp hψv.1
    have hu : w.2 + r ≤ 2 * r := (div_le_div_iff_of_pos_right hci).mp hψv.2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨w.1, w.2, hξ, hη, ?_⟩
  have hw := (TorusAverages.slotChart vr vt hdet).apply_symm_apply (z - center)
  change TorusAverages.slotChart vr vt hdet w = z - center at hw
  rw [TorusAverages.slotChart_apply] at hw
  calc
    z = center + (z - center) := by abel
    _ = center + w.1 • vr + w.2 • vt := by
      rw [← hw]
      abel

/-- The physical mask of a label: dyadic scale mask times slow position mask. -/
@[expose] noncomputable def physicalMask (D : ℝ) (L : SlotColoring.Label) (q : ℝ)
    (x : SlotColoring.Position) : ℝ :=
  SquaredPartition.dyadicMask (L.1 : ℤ) q * SquaredPartition.physicalSlowMask D L.1 L.2.1 x

/-! ## Pulse columns and the positive inverse solve -/

/-- The two by two pulse matrix of a pair of pulses. -/
noncomputable def pairMatrix (vr vt : Plane) (r : ℝ) (ci : Vec2) (P : Fin 2 → Pulse) : Mat2 :=
  fun i j ↦ nativePrefactor vr vt r * (P j).column (ci j) i

/-- The wave amplitude: `√ε` times the square-root cone weight times the mask. -/
noncomputable def amplitude (ε mask : ℝ) (H : Mat2) (T : Vec2) (j : Fin 2) : ℝ :=
  Real.sqrt ε * SmoothCovariance.amplitudes H T j * mask

/-! ## Finite sums of the velocity components -/

/-- The angular mean is additive over finite sums. -/
private theorem angularMean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    SmoothLoop.angularMean (fun θ ↦ ∑ a ∈ s, f a θ) =
      ∑ a ∈ s, SmoothLoop.angularMean (f a) := by
  unfold SmoothLoop.angularMean
  rw [intervalIntegral.integral_finsetSum (fun a ha ↦ (hf a ha).intervalIntegrable _ _)]
  exact Finset.sum_div _ _ _

/-- The double average is additive over finite sums. -/
theorem doubleAverage_sum {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ → ℝ)
    (hθ : ∀ a ∈ s, ∀ Y, Continuous (f a Y))
    (hY : ∀ a ∈ s, Continuous (fun Y ↦ SmoothLoop.angularMean (f a Y))) :
    doubleAverage (fun Y θ ↦ ∑ a ∈ s, f a Y θ) = ∑ a ∈ s, doubleAverage (f a) := by
  unfold doubleAverage
  simp_rw [angularMean_sum s _ (fun a ha ↦ hθ a ha _)]
  have hsum := continuous_finsetSum s hY
  rw [TorusAverages.squareAverage_eq_setIntegral hsum]
  have hi (a) (ha : a ∈ s) : IntegrableOn (fun Y ↦ SmoothLoop.angularMean (f a Y))
      TorusAverages.fundamentalSquare := by
    exact ((hY a ha).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  rw [MeasureTheory.integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro a ha
  exact (TorusAverages.squareAverage_eq_setIntegral (hY a ha)).symm

/-- A product of two sums with vanishing cross terms is the diagonal sum. -/
theorem sum_product_diagonal {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hcross : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a * g b = 0) :
    (∑ a ∈ s, f a) * (∑ a ∈ s, g a) = ∑ a ∈ s, f a * g a := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_eq_single a
    (fun b hb hba ↦ hcross a ha b hb hba.symm) fun h ↦ (h ha).elim

/-- Native placement preserves continuity. -/
private theorem continuous_nativePulse (vr vt center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) {ci r : ℝ} (hci : ci ≠ 0)
    {f : Plane → ℝ} (hf : Continuous f) : Continuous (nativePulse vr vt center hdet ci r f) :=
  TorusAverages.nativeField_continuous _ _ (TorusAverages.transverseStretch_continuous ci r hci hf)

/-- Native placement preserves compact support. -/
private theorem hasCompactSupport_nativePulse (vr vt center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) {ci r : ℝ} (hci : ci ≠ 0)
    {f : Plane → ℝ} (hf : HasCompactSupport f) : HasCompactSupport
        (nativePulse vr vt center hdet ci r f) :=
  TorusAverages.nativeField_hasCompactSupport _ _
      (TorusAverages.transverseStretch_hasCompactSupport ci r hci hf)

/-- The covered profile of a continuous compactly supported function is continuous. -/
private theorem covered_continuous {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (n : ℕ) :
    Continuous (covered n f) :=
  (TorusAverages.periodize_continuous hf hc).comp (TorusAverages.covering_continuous.iterate n)

/-- A wave is continuous in the angle. -/
theorem wave_continuous_theta (a : ℝ) (n : ℕ) (f : Plane → ℝ) (mode : ℤ)
    (phase : Plane → ℝ) (Y : Plane) : Continuous (wave a n f mode phase Y) :=
  continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))

/-- The angular mean of a wave product is continuous on the torus. -/
theorem angularMean_wave_product_continuous (a : ℝ) (n : ℕ) {f g : Plane → ℝ}
    (hf : Continuous f) (hcf : HasCompactSupport f) (hg : Continuous g) (hcg : HasCompactSupport g)
    (mode : ℤ) (hmode : mode ≠ 0) (phase : Plane → ℝ) :
    Continuous (fun Y ↦ SmoothLoop.angularMean
      (fun θ ↦ wave a n f mode phase Y θ * wave a n g mode phase Y θ)) := by
  have hmean (Y : Plane) :
      SmoothLoop.angularMean (fun θ ↦ wave a n f mode phase Y θ * wave a n g mode phase Y θ) =
        (a ^ 2 * covered n f Y * covered n g Y) * (1 / 2) := by
    have heq : (fun θ ↦ wave a n f mode phase Y θ * wave a n g mode phase Y θ) =
        fun θ ↦ (a ^ 2 * covered n f Y * covered n g Y) *
          Real.cos ((mode : ℝ) * θ + phase Y) ^ 2 := by
      funext θ
      unfold wave
      ring
    rw [heq, SmoothLoop.angularMean_const_mul, TorusAverages.angularMean_cos_sq_harmonic mode hmode]
  simp_rw [hmean]
  exact ((continuous_const.mul (covered_continuous hf hcf n)).mul
    (covered_continuous hg hcg n)).mul continuous_const

/-- Waves of distinct active labels whose amplitudes carry the slow cutoffs of their labels at a
common point `x` and whose profiles are supported on their slots have vanishing products. -/
theorem SlotSystem.wave_cross_zero {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt)
    {L M : SlotColoring.Label} (hL : 1 ≤ L.1) (hM : 1 ≤ M.1) (hne : L ≠ M)
    {f g : Plane → ℝ} (hf : support f ⊆ slotSet h sys.radius vr vt L)
    (hg : support g ⊆ slotSet h sys.radius vr vt M) {q : ℝ} (hq : 0 < q)
    (x : SlotColoring.Position) (Y : Plane) (θ a b : ℝ) (modeL modeM : ℤ)
    (phaseL phaseM : Plane → ℝ) :
    wave (a * physicalMask D L q x) (SlotColoring.nativeIndex h L.1) f modeL phaseL Y θ *
      wave (b * physicalMask D M q x) (SlotColoring.nativeIndex h M.1) g modeM phaseM Y θ = 0 := by
  have hz : (physicalMask D L q x * covered (SlotColoring.nativeIndex h L.1) f Y) *
      (physicalMask D M q x * covered (SlotColoring.nativeIndex h M.1) g Y) = 0 := by
    by_cases hmL : physicalMask D L q x = 0
    · simp [hmL]
    by_cases hmM : physicalMask D M q x = 0
    · simp [hmM]
    have hadj : SlotColoring.Adj D L M := by
      obtain ⟨hdL, hsL⟩ := mul_ne_zero_iff.mp hmL
      obtain ⟨hdM, hsM⟩ := mul_ne_zero_iff.mp hmM
      have hl : SquaredPartition.logCoordinate q ∈
          support (SquaredPartition.lineMask (L.1 : ℤ)) := by
        rwa [SquaredPartition.dyadicMask_eq_line _ hq] at hdL
      have hm : SquaredPartition.logCoordinate q ∈
          support (SquaredPartition.lineMask (M.1 : ℤ)) := by
        rwa [SquaredPartition.dyadicMask_eq_line _ hq] at hdM
      rw [SquaredPartition.lineMask_support] at hl hm
      simp only [Int.cast_natCast] at hl hm
      have hLM : L.1 ≤ M.1 + 4 := by exact_mod_cast (by linarith [hl.1, hm.2] : (L.1 : ℝ) ≤ M.1 + 4)
      have hML : M.1 ≤ L.1 + 4 := by exact_mod_cast (by linarith [hm.1, hl.2] : (M.1 : ℝ) ≤ L.1 + 4)
      exact ⟨hL, hM, hne, hLM, hML, x,
        SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox D hL L.2.1 L.2.2
          (subset_tsupport _ hsL),
        SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox D hM M.2.1 M.2.2
          (subset_tsupport _ hsM)⟩
    have hdis := sys.disjoint L M hadj
    by_cases hfY : covered (SlotColoring.nativeIndex h L.1) f Y = 0
    · simp [hfY]
    have hgY : covered (SlotColoring.nativeIndex h M.1) g Y = 0 := by
      by_contra hneY
      exact Set.disjoint_left.mp hdis (covered_support hf _ hfY) (covered_support hg _ hneY)
    simp [hgY]
  unfold wave
  calc
    _ = (a * b * Real.cos ((modeL : ℝ) * θ + phaseL Y) *
          Real.cos ((modeM : ℝ) * θ + phaseM Y)) *
        ((physicalMask D L q x * covered (SlotColoring.nativeIndex h L.1) f Y) *
          (physicalMask D M q x * covered (SlotColoring.nativeIndex h M.1) g Y)) := by ring
    _ = 0 := by rw [hz, mul_zero]

/-- A label without its sign bit: scale level and grid cell. -/
abbrev UnsignedLabel := ℕ × SlotColoring.Grid

/-- The signed label of member `j` of a pair. -/
@[expose] noncomputable def signedLabel (U : UnsignedLabel) (j : Fin 2) : SlotColoring.Label :=
  (U.1, U.2, if j = 0 then false else true)

/-- The two members of a pair have distinct labels. -/
theorem signedLabel_injective (U : UnsignedLabel) : Function.Injective (signedLabel U) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [signedLabel]

/-- The physical mask shared by the two members of a pair. -/
@[expose]
noncomputable def mask (D : ℝ) (U : UnsignedLabel) (q : ℝ) (x : SlotColoring.Position) : ℝ :=
  physicalMask D (signedLabel U 0) q x

/-- The data of a pulse pair on one unsigned label: pulses, transverse speeds
fitting the slot, nonzero angular modes and phases. -/
structure PairData {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) (U : UnsignedLabel) where
  /-- The two pulses of the pair. -/
  pulses : Fin 2 → Pulse
  /-- The transverse speed of each pulse. -/
  ci : Vec2
  /-- Both transverse pulse speeds are positive. -/
  ci_pos : ∀ j, 0 < ci j
  /-- Each envelope support fits in its assigned slot-time interval. -/
  fits : ∀ j, support (pulses j).ψ ⊆ Icc 0 (2 * sys.radius / ci j)
  /-- The nonzero angular mode of each pulse. -/
  modes : Fin 2 → ℤ
  /-- Both angular pulse modes are nonzero. -/
  modes_ne : ∀ j, modes j ≠ 0
  /-- The phase of each pulse, as a function on the plane. -/
  phases : Fin 2 → Plane → ℝ

/-- The pulse matrix of the pair. -/
noncomputable def PairData.matrix {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel}
    (P : PairData sys U) : Mat2 := pairMatrix vr vt sys.radius P.ci P.pulses

/-- The radial profile of member `j` placed in its slot. -/
noncomputable def PairData.rawRadial {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel}
    (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) : Plane → ℝ :=
  nativePulse vr vt (slotCenter h (signedLabel U j)) hdet (P.ci j) sys.radius
    ((P.pulses j).radialProfile sys.radius)

/-- The tangent profile of member `j` placed in its slot. -/
noncomputable def PairData.rawTangent {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel}
    (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j i : Fin 2) : Plane → ℝ :=
  nativePulse vr vt (slotCenter h (signedLabel U j)) hdet (P.ci j) sys.radius
    ((P.pulses j).tangentProfile sys.radius i)

/-- The placed radial profile lies in its slot. -/
theorem PairData.rawRadial_support {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) :
    support (P.rawRadial hdet j) ⊆ slotSet h sys.radius vr vt (signedLabel U j) :=
  native_cutoff_support vr vt _ hdet (P.ci_pos j) sys.radius_pos (P.fits j)

/-- The placed tangent profile lies in its slot. -/
theorem PairData.rawTangent_support {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j i : Fin 2) :
    support (P.rawTangent hdet j i) ⊆ slotSet h sys.radius vr vt (signedLabel U j) :=
  native_cutoff_support vr vt (slotCenter h (signedLabel U j)) hdet
    (ψ := (P.pulses j).ψ) (f := fun v ↦ (P.pulses j).t v i)
    (P.ci_pos j) sys.radius_pos (P.fits j)

/-- The placed radial profile is continuous. -/
theorem PairData.rawRadial_continuous {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) :
    Continuous (P.rawRadial hdet j) :=
  continuous_nativePulse vr vt _ hdet (P.ci_pos j).ne' <|
    (((continuous_cutoff _).comp continuous_fst).mul
      ((P.pulses j).ψ_continuous.comp continuous_snd)).mul
        ((P.pulses j).x_continuous.comp continuous_snd)

/-- The placed tangent profile is continuous. -/
theorem PairData.rawTangent_continuous {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j i : Fin 2) :
    Continuous (P.rawTangent hdet j i) :=
  continuous_nativePulse vr vt _ hdet (P.ci_pos j).ne' <|
    (((continuous_cutoff _).comp continuous_fst).mul
      ((P.pulses j).ψ_continuous.comp continuous_snd)).mul
        (((continuous_apply i).comp (P.pulses j).t_continuous).comp continuous_snd)

/-- The placed radial profile has compact support. -/
theorem PairData.rawRadial_compact {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j : Fin 2) :
    HasCompactSupport (P.rawRadial hdet j) := by
  have h := TorusAverages.productProfile_hasCompactSupport (hasCompactSupport_cutoff sys.radius_pos)
    ((P.pulses j).ψ_compact.mul_right (f' := (P.pulses j).x))
  simp only [Pi.mul_apply, ← mul_assoc] at h
  exact hasCompactSupport_nativePulse vr vt _ hdet (P.ci_pos j).ne' h

/-- The placed tangent profile has compact support. -/
theorem PairData.rawTangent_compact {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (j i : Fin 2) :
    HasCompactSupport (P.rawTangent hdet j i) := by
  have h := TorusAverages.productProfile_hasCompactSupport (hasCompactSupport_cutoff sys.radius_pos)
    ((P.pulses j).ψ_compact.mul_right (f' := fun v ↦ (P.pulses j).t v i))
  simp only [Pi.mul_apply, ← mul_assoc] at h
  exact hasCompactSupport_nativePulse vr vt _ hdet (P.ci_pos j).ne' h

/-- The radial wave of member `j` with outer scale, viscosity and target. -/
noncomputable def PairData.radialWave {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel}
    (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j : Fin 2) : Plane → ℝ → ℝ :=
  wave (outer * amplitude ε (mask D U q x) P.matrix T j)
    (SlotColoring.nativeIndex h U.1) (P.rawRadial hdet j) (P.modes j) (P.phases j)

/-- The tangent wave of member `j` with outer scale, viscosity and target. -/
noncomputable def PairData.tangentWave {D h : ℝ} {vr vt : Plane}
    {sys : SlotSystem D h vr vt} {U : UnsignedLabel}
    (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j i : Fin 2) : Plane → ℝ → ℝ :=
  wave (outer * amplitude ε (mask D U q x) P.matrix T j)
    (SlotColoring.nativeIndex h U.1) (P.rawTangent hdet j i) (P.modes j) (P.phases j)

/-- Step 1 of the proof of Proposition 7.5 for member `j` of a pair: the double average of the
product of its radial wave and `i`-th tangent wave is its squared amplitude times the entry
`H i j` of the pair matrix. -/
theorem PairData.diagonal_covariance {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (T : Vec2) (q : ℝ) (x : SlotColoring.Position) (j i : Fin 2) :
    doubleAverage (fun Y θ ↦ P.radialWave hdet outer ε T q x j Y θ *
      P.tangentWave hdet outer ε T q x j i Y θ) =
      (outer * amplitude ε (mask D U q x) P.matrix T j) ^ 2 * P.matrix i j := by
  have h := (P.pulses j).wave_covariance vr vt (slotCenter h (signedLabel U j)) hdet
    (P.ci j) sys.radius (P.ci_pos j) sys.radius_pos
    (slotSet h sys.radius vr vt (signedLabel U j)) (sys.injective _)
    (P.rawRadial_support hdet j) (fun i ↦ P.rawTangent_support hdet j i)
    (outer * amplitude ε (mask D U q x) P.matrix T j)
    (SlotColoring.nativeIndex h U.1) (P.phases j) (P.modes j) (P.modes_ne j) i
  simpa only [PairData.radialWave, PairData.tangentWave, PairData.rawRadial, PairData.rawTangent,
    PairData.matrix, pairMatrix, mul_assoc] using h

/-- Step 3 of the proof of Proposition 7.5 on one label: for `ε ≥ 0` and a target `T` in the
strict cone of the pair matrix, the double averages of the radial wave times the `i`-th tangent
wave, summed over the two members, are `outer² ε η² T_i`, where `η` is the label's mask. This is
(7.26) times `η²` and `outer²`; with `outer = Q^{-A}` it is one term of (7.30). -/
theorem PairData.diagonal_pair_reconstruct {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt}
    {U : UnsignedLabel} (P : PairData sys U) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (outer ε : ℝ) (hε : 0 ≤ ε) {T : Vec2} (hcone : SmoothCovariance.StrictCone P.matrix T)
    (q : ℝ) (x : SlotColoring.Position) (i : Fin 2) :
    (∑ j : Fin 2, doubleAverage (fun Y θ ↦ P.radialWave hdet outer ε T q x j Y θ *
      P.tangentWave hdet outer ε T q x j i Y θ)) =
      outer ^ 2 * ε * mask D U q x ^ 2 * T i := by
  simp_rw [P.diagonal_covariance, mul_pow]
  simp_rw [mul_assoc]
  have hw : (∑ j : Fin 2, amplitude ε (mask D U q x) P.matrix T j ^ 2 * P.matrix i j) =
      ε * mask D U q x ^ 2 * T i := by
    have hrec := congrFun (SmoothCovariance.reconstruct_amplitudes hcone) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrec
    simp only [Fin.sum_univ_two, amplitude, mul_pow, Real.sq_sqrt hε]
    linear_combination ε * mask D U q x ^ 2 * hrec
  rw [← Finset.mul_sum, hw]
  ring

/-! ## The physical partition and the physical covariance scale -/

/-- Shift a label by `N` scale levels. -/
noncomputable def tailLabel (N : ℕ) (U : UnsignedLabel) : UnsignedLabel := (U.1 + N, U.2)

/-- The shift is injective. -/
theorem tailLabel_injective (N : ℕ) : Function.Injective (tailLabel N) := by
  intro U V h
  apply Prod.ext
  · exact Nat.add_right_cancel (congrArg Prod.fst h)
  · simpa only [tailLabel] using congrArg (fun z : UnsignedLabel ↦ z.2) h

/-- Only finitely many shifted masks are active at a point. -/
theorem finite_active_masks (D : ℝ) (N : ℕ) {q : ℝ} (hq : 0 < q) (x : SlotColoring.Position) :
    (support (fun U : UnsignedLabel ↦ mask D (tailLabel N U) q x)).Finite := by
  have hloc : LocallyFinite fun U : UnsignedLabel ↦
      support (fun z : Ioi (0 : ℝ) × SlotColoring.Position ↦ mask D U z.1 z.2) := by
    have hn : LocallyFinite fun n : ℕ ↦
        support (fun q : Ioi (0 : ℝ) ↦ SquaredPartition.dyadicMask (n : ℤ) q) :=
      SquaredPartition.dyadicMask_locallyFinite.comp_injective Int.ofNat_injective
    have ho := hn.preimage_continuous
      (continuous_fst : Continuous (Prod.fst : Ioi (0 : ℝ) × SlotColoring.Position → Ioi (0 : ℝ)))
    have hi (n : ℕ) : LocallyFinite fun k : SlotColoring.Grid ↦
        (Prod.snd : Ioi (0 : ℝ) × SlotColoring.Position → SlotColoring.Position) ⁻¹'
          support (SquaredPartition.physicalSlowMask D n k) :=
      (SquaredPartition.physicalSlowMask_locallyFinite D n).preimage_continuous continuous_snd
    have hh := SquaredPartition.locallyFinite_pair_inter ho hi
    convert! hh using 1
    funext U
    ext z
    simp only [mem_support, mask, physicalMask, signedLabel, mul_ne_zero_iff,
        mem_inter_iff, mem_preimage]
  exact (hloc.point_finite (⟨q, hq⟩, x)).preimage (tailLabel_injective N).injOn

/-- The squared masks `η_β²` of the labels at levels at least `N` sum to one at every point when
`0 < q ≤ Q N`: the partition `∑ η_β² = 1` used in (7.30). -/
theorem physical_mask_tail_sum_sq (D : ℝ) (N : ℕ) {q : ℝ} (hq : 0 < q)
    (hqN : q ≤ ChartScales.Q N) (x : SlotColoring.Position) :
    (∑ᶠ U : UnsignedLabel, mask D (tailLabel N U) q x ^ 2) = 1 := by
  have hf : (support (fun U : UnsignedLabel ↦ mask D (tailLabel N U) q x ^ 2)).Finite := by
    apply (finite_active_masks D N hq x).subset
    intro U hU hz
    exact hU (by simp [hz])
  rw [finsum_curry _ hf]
  have hrow (n : ℕ) :
      (∑ᶠ k : SlotColoring.Grid, mask D (tailLabel N (n, k)) q x ^ 2) =
        SquaredPartition.dyadicMask ((n + N : ℕ) : ℤ) q ^ 2 := by
    simp only [mask, physicalMask, signedLabel, tailLabel, mul_pow]
    rw [← mul_finsum _ _, SquaredPartition.physicalSlowMask_sum_sq, mul_one]
  simp_rw [hrow]
  exact SquaredPartition.dyadicMask_tail_sum_sq N hq hqN

/-- A chosen slot system. -/
noncomputable def constructedSlotSystem (D h : ℝ) (hh : 0 ≤ h)
    (vr vt : Plane) : SlotSystem D h vr vt :=
  Classical.choice (exists_slotSystem D h hh vr vt)

/-! ## Instantiation by the pulse and rounding interfaces -/

/-- The carrier frequency is nonzero. -/
theorem carrierFrequency_ne_zero (h : ℝ) (n : ℕ) : (ChartScales.carrier h n : ℝ) ≠ 0 :=
  (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h n)).ne'

end NavierStokes.PartitionedCovariance
