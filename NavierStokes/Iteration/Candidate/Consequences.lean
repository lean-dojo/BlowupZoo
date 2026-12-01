/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Candidate.MaximalLifespan
import NavierStokes.Analysis.Periodic.Sobolev
import NavierStokes.Iteration.Candidate.ForceDecay
import NavierStokes.Iteration.Candidate.FromLimits
import NavierStokes.Iteration.Mixed.PeriodicAssembly

/-!
# Consequences of the candidate fields

Decay and growth statements enter the proofs of Theorem 1.1 (Section 10.4) and Corollary 10.6
(Section 10.5). A smooth spatially periodic field with a uniform zero tail in time has arbitrary
polynomial decay in every space-time derivative. Derivatives at the initial time are taken within
the future half-space, and for globally smooth fields they agree with ordinary derivatives,
including at time zero. Growth of the speed along one trajectory gives divergence of the `H³`
norm.

## Main definitions

* `futureJet`: the one-sided space-time jet on the future half-space.
* `PeriodicCandidate`: the activated periodic fields of the mixed assembly with a smooth force,
  the candidate properties, `H³` blow-up, polynomial decay of the force and its boundary jets.

## Main results

* `futureJet_decay`: polynomial decay of the jets.
* `mixed_exists_force_with_consequences`: the force of the mixed assembly with its
  consequences.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1: the growth (10.21) and the embedding `H³ ↪ L∞`; the proof of
  Corollary 10.6: the decay of the periodic force.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  The decay condition (9) on a periodic force.
-/

noncomputable section

namespace NavierStokes.CandidateConsequences

open Set Filter Function ProblemStatement
open scoped ContDiff Topology BigOperators Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The future half-space `[0, ∞) × ℝ³` has unique derivatives. -/
private theorem future_uniqueDiff : UniqueDiffOn ℝ futureDomain :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- The physical full spacetime jet, including its one-sided value at time zero. -/
noncomputable def futureJet (f : SpaceTime → E) (m : ℕ) :=
  iteratedFDerivWithin ℝ m f futureDomain

/-- The one-sided jets of a field smooth on the future half-space are continuous there. -/
private theorem futureJet_continuous {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f futureDomain) (m : ℕ) :
    ContinuousOn (futureJet f m) futureDomain :=
  hf.continuousOn_iteratedFDerivWithin (by simp) future_uniqueDiff

/-- Spatial translation preserves the future half-space. -/
private theorem future_spatial_translate (e : ℝ^3) :
    ((0, e) : SpaceTime) +ᵥ futureDomain = futureDomain := by
  ext z
  change z ∈ (fun w : SpaceTime ↦ (0, e) + w) '' futureDomain ↔ z ∈ futureDomain
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [futureDomain, mem_prod, mem_Ici, mem_univ, and_true,
      Prod.fst_add, Prod.fst_zero, zero_add] using hw
  · intro hz
    refine ⟨z - (0, e), ?_, ?_⟩
    · simpa only [futureDomain, mem_prod, mem_Ici, mem_univ, and_true,
        Prod.fst_sub, sub_zero] using hz
    · simpa only [add_comm] using sub_add_cancel z ((0, e) : SpaceTime)

/-- One-sided jets of a spatially periodic field are spatially periodic. -/
private theorem futureJet_periodic {f : SpaceTime → E}
    (hp : UnitSpatialPeriodsOn (Ici (0 : ℝ)) f) (m : ℕ) :
    UnitSpatialPeriodsOn (Ici (0 : ℝ)) (futureJet f m) := by
  intro t ht x i
  have he : EqOn (fun z : SpaceTime ↦ f (z + (0, coordinateVector i))) f futureDomain := by
    rintro ⟨s, y⟩ hz
    simpa only [Prod.mk_add_mk, add_zero] using hp s hz.1 y i
  have hc := iteratedFDerivWithin_congr (𝕜 := ℝ) he
    (show (t, x) ∈ futureDomain from ⟨ht, mem_univ _⟩) m
  have hs := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := f)
    (s := futureDomain) m (0, coordinateVector i) (t, x)
  rw [future_spatial_translate] at hs
  simpa only [futureJet, Prod.mk_add_mk, add_zero] using hs.symm.trans hc

/-- At a point where the field is smooth, the one-sided jet is the full derivative. -/
private theorem futureJet_eq_full {f : SpaceTime → E} {t : ℝ} (ht : 0 ≤ t) (x : ℝ^3)
    (m : ℕ) (hf : ContDiffAt ℝ ∞ f (t, x)) :
    futureJet f m (t, x) = iteratedFDeriv ℝ m f (t, x) :=
  iteratedFDerivWithin_eq_iteratedFDeriv future_uniqueDiff (hf.of_le (by simp))
    ⟨ht, mem_univ _⟩

/-- At positive times, the one-sided jet of a field smooth on the future half-space is the full
derivative. -/
private theorem futureJet_eq_full_of_pos {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f futureDomain) {t : ℝ} (ht : 0 < t) (x : ℝ^3) (m : ℕ) :
    futureJet f m (t, x) = iteratedFDeriv ℝ m f (t, x) :=
  futureJet_eq_full ht.le x m
    (hf.contDiffAt (prod_mem_nhds (Ici_mem_nhds ht) univ_mem))

/-- A field smooth and spatially periodic on the future half-space, vanishing from some time
`T` on, has one-sided jets bounded by `C (1 + t)^{-K}` for every `K ≥ 0`. -/
theorem futureJet_decay {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f futureDomain)
    (hp : UnitSpatialPeriodsOn (Ici (0 : ℝ)) f)
    (hs : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : ℝ^3, f (t, x) = 0)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3,
      ‖futureJet f m (t, x)‖ ≤ C * (1 + t) ^ (-K) := by
  obtain ⟨T, hT, hzero⟩ := hs
  obtain ⟨M, hM, hb⟩ := MaximalLifespan.periodic_bound_on_slab
    ((futureJet_continuous hf m).mono
      (show Icc (0 : ℝ) (T + 1) ×ˢ (univ : Set ℝ^3) ⊆ futureDomain from
        fun _ hz ↦ ⟨hz.1.1, hz.2⟩))
    (fun t ht x i ↦ futureJet_periodic hp m t ht.1 x i)
  let C : ℝ := M * (1 + (T + 1)) ^ K
  have hbase : 0 < 1 + (T + 1) := by linarith
  have hC : 0 < C := mul_pos hM (Real.rpow_pos_of_pos hbase K)
  refine ⟨C, hC, ?_⟩
  intro t ht x
  by_cases hsmall : t ≤ T + 1
  · have hpow : (1 + (T + 1)) ^ (-K) ≤ (1 + t) ^ (-K) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hK)
    have hcancel : C * (1 + (T + 1)) ^ (-K) = M := by
      dsimp [C]
      rw [mul_assoc, ← Real.rpow_add hbase]
      simp
    calc
      ‖futureJet f m (t, x)‖ ≤ M := hb t ⟨ht, hsmall⟩ x
      _ = C * (1 + (T + 1)) ^ (-K) := hcancel.symm
      _ ≤ C * (1 + t) ^ (-K) := mul_le_mul_of_nonneg_left hpow hC.le
  · have htpos : 0 < t := by linarith
    rw [futureJet_eq_full_of_pos hf htpos x m,
      CompactForceDecay.iteratedFDeriv_eq_zero_after hzero m (by linarith : T < t) x, norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)

/-- A smooth spatially periodic field with a uniform zero tail has arbitrary
polynomial decay in every full spacetime derivative. The half-space has unique
derivatives at its boundary, so the same estimate holds at time zero. -/
private theorem iteratedFDeriv_decay {f : SpaceTime → E} (hf : ContDiff ℝ ∞ f)
    (hp : UnitSpatialPeriodsOn (Ici (0 : ℝ)) f)
    (hs : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : ℝ^3, f (t, x) = 0)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3,
      ‖iteratedFDeriv ℝ m f (t, x)‖ ≤ C * (1 + t) ^ (-K) := by
  obtain ⟨C, hC, hb⟩ := futureJet_decay hf.contDiffOn hp hs m K hK
  refine ⟨C, hC, ?_⟩
  intro t ht x
  rw [← futureJet_eq_full ht x m hf.contDiffAt]
  exact hb t ht x

/-- Coordinate evaluations have operator norm at most one, so every ordered
mixed derivative of every velocity component shares the tensor's decay constant. -/
private theorem mixed_derivative_decay {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (hp : UnitSpatialPeriodsOn (Ici (0 : ℝ)) f) (hs : CompactFutureTimeSupport f)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3,
      ∀ directions : Fin m → Fin 4, ∀ j : Fin 3,
        |(iteratedFDeriv ℝ m f (t, x)
          (fun i ↦ CompactForceDecay.spacetimeCoordinate (directions i))) j| ≤
            C * (1 + t) ^ (-K) := by
  obtain ⟨C, hC, hb⟩ := iteratedFDeriv_decay hf hp hs m K hK
  exact ⟨C, hC, fun t ht x directions j ↦
    (CompactForceDecay.mixed_component_le_full f m (t, x) directions j).trans (hb t ht x)⟩

/-- If the speed along one trajectory tends to infinity as `t ↑ 1`, so does the
`H³` norm of the velocity. -/
private theorem h3_tendsto_of_speed_tendsto {u : VelocityField} {p : PressureField}
    {f : VelocityField} (h : CandidateProperties u p f) (x : ℝ → ℝ^3)
    (hx : Tendsto (fun t ↦ ‖u (t, x t)‖) (𝓝[<] (1 : ℝ)) atTop) :
    Tendsto (fun t ↦ PeriodicSobolev.derivativeH3Norm (fun y ↦ u (t, y)))
      (𝓝[<] (1 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hpre : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  filter_upwards [hx.eventually (eventually_ge_atTop (Real.sqrt 8 * M)), hpos, hpre]
    with t hlarge ht ht1
  have hslice := h.velocity_smooth.contDiff_prodMk_right ⟨ht.le, ht1⟩
  have hb := PeriodicSobolev.norm_le_sqrt_eight_derivativeH3Norm hslice
    (h.velocity_periodic t ⟨ht.le, ht1⟩) (x t)
  exact le_of_mul_le_mul_left (hlarge.trans hb) (by positivity)

/-- Blow-up of the axis speed of the mixed assembly passes to the activated periodic velocity. -/
private theorem mixed_activated_speed_tendsto {A v : VelocityField}
    (haxis : Tendsto (fun t : ℝ ↦ ‖MixedPeriodicAssembly.velocity A v (t, 0)‖)
      (𝓝[<] (1 : ℝ)) atTop) :
    Tendsto (fun t : ℝ ↦ ‖TimeLocalization.activatedVelocity
      (MixedPeriodicAssembly.periodicVelocity A v) (t, 0)‖) (𝓝[<] (1 : ℝ)) atTop := by
  have he : (fun t : ℝ ↦ ‖TimeLocalization.activatedVelocity
      (MixedPeriodicAssembly.periodicVelocity A v) (t, 0)‖) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun t : ℝ ↦ ‖MixedPeriodicAssembly.velocity A v (t, 0)‖) := by
    filter_upwards [show Ioi (3 / 4 : ℝ) ∈ 𝓝[<] (1 : ℝ) from
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))] with t ht
    rw [TimeLocalization.activatedVelocity_eq_late _ ht.le,
      MixedPeriodicAssembly.periodicVelocity_origin]
  exact haxis.congr' he.symm

/-- The periodic candidate built from the fields `A`, `v`, `p` of the mixed assembly and their
extensions away from `q = 0`, with force `F`: the time-activated periodic velocity and pressure
satisfy `CandidateProperties` with force `F`, the force is globally smooth, the `H³` norm of the
velocity tends to infinity as `t ↑ 1`, every derivative of the force decays faster than any power
of `1 + t`, and the jets of the force at `t = 1` are the boundary limits of the three fields. -/
structure PeriodicCandidate (A v : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A) (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p) (F : VelocityField) : Prop where
  /-- The activated periodic fields satisfy `CandidateProperties` with force `F`. -/
  properties : CandidateProperties (TimeLocalization.activatedVelocity
      (MixedPeriodicAssembly.periodicVelocity A v))
    (TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure p)) F
  /-- The force is globally smooth. -/
  smooth : ContDiff ℝ ∞ F
  /-- The `H³` norm of the activated velocity tends to infinity as `t ↑ 1`. -/
  h3_tendsto : Tendsto (fun t ↦ PeriodicSobolev.derivativeH3Norm (fun x ↦
      TimeLocalization.activatedVelocity (MixedPeriodicAssembly.periodicVelocity A v) (t, x)))
    (𝓝[<] (1 : ℝ)) atTop
  /-- Every derivative of the force decays faster than any power of `1 + t`. -/
  derivative_decay : ∀ m : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3, ∀ directions : Fin m → Fin 4, ∀ j : Fin 3,
      |(iteratedFDeriv ℝ m F (t, x)
        (fun i ↦ CompactForceDecay.spacetimeCoordinate (directions i))) j| ≤
          C * (1 + t) ^ (-K)
  /-- The jets of the force at `t = 1` are the boundary limits of the three fields. -/
  boundary_jets : ∀ n : ℕ, ∀ x : ℝ^3, iteratedFDeriv ℝ n F (1, x) =
    MixedPeriodicAssembly.boundaryLimits A v p eA ev ep x n

/-- The mixed assembly produces a force for which the activated periodic fields form a
`PeriodicCandidate`. Maximal lifespan and nontriviality follow from `CandidateProperties` through
`MaximalLifespan.candidate_is_maximal`. -/
theorem mixed_exists_force_with_consequences {A v : VelocityField} {p : PressureField}
    (hA : ContDiffOn ℝ ∞ A (SpacetimeEndpoint.openPast 1))
    (hv : ContDiffOn ℝ ∞ v (SpacetimeEndpoint.openPast 1))
    (hp : ContDiffOn ℝ ∞ p (SpacetimeEndpoint.openPast 1))
    (hd : ∀ t < 1, ∀ x, spatialDivergence (SpatialLocalization.cutPotential v) t x = 0)
    (hz : JointResidualLimits.VanishingJointJets (MixedPeriodicAssembly.originalResidual A v p))
    (eA : JointResidualLimits.AwayExtensions A)
    (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p)
    (haxis : Tendsto (fun t : ℝ ↦ ‖MixedPeriodicAssembly.velocity A v (t, 0)‖)
      (𝓝[<] (1 : ℝ)) atTop) :
    ∃ F : VelocityField, PeriodicCandidate A v p eA ev ep F := by
  obtain ⟨F, hc, hF, hjet⟩ :=
    MixedPeriodicAssembly.exists_candidate_force hA hv hp hd hz eA ev ep haxis
  exact ⟨F, hc, hF,
    h3_tendsto_of_speed_tendsto hc (fun _ ↦ 0) (mixed_activated_speed_tendsto haxis),
    mixed_derivative_decay hF hc.force_periodic hc.force_time_support, hjet⟩

end NavierStokes.CandidateConsequences
