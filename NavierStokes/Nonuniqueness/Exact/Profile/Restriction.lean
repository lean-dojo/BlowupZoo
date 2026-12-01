/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Correction.BallForms
public import PDE.Analysis.Operator.FiniteRankNorms
public import PDE.Fluid.NavierStokes.Stationary.Trilinear
public import PDE.Spaces.Sobolev.Calculus.Divergence.FirstOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.OrderRestriction

/-!
# The ball problems of Proposition 1 from whole-space fields

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.3 (pp. 34-38). The
map (4.27) is posed on the balls `B_R(0)`. Its data `Q ψ̄ⱼ`, `φ̄ⱼ`, `rⱼ` of (4.13) and the
residual `E_U` are fields on `ℝ³`.

## Motivation

`Profile.exists_profilePerturbation` takes the data of Section 4.3 as a structure
`Profile.BallProblems`, with one set of objects on every ball `B(0, ρ)`. Which whole-space fields
are enough to build this structure, for every candidate and every number of fields?

## The idea

The data are fields on `ℝ³`: `qⱼ` and the right sides `fⱼ` are in `L²`, and `φ̄ⱼ` is in `H¹`.
A class of `Lᵖ(ℝ³)` is a class of `Lᵖ(B)` on every ball `B`, with the same representative. A
function of `H¹(ℝ³)` is a function of `H¹(B)`, with the same weak derivatives. So `qⱼ`, `fⱼ`,
`φ̄ⱼ` and `∇φ̄ⱼ` restrict to every ball. `H¹(ℝ³)` is contained in `L⁴(ℝ³)`, so the restriction of
`φ̄ⱼ` is an `L⁴` field of the ball, and `w ↦ w + ∑ⱼ ⟨qⱼ, w⟩ φ̄ⱼ` maps the `L⁴` fields of the ball
to themselves. The restriction of `φ̄ⱼ` is divergence-free in `H¹(B)`. Hence the advecting field
`u + G^U u` is divergence-free in `H¹(B)`, which gives the cancellation (4.28). A bound of
`∇φ̄ⱼ` puts its restriction in `L^∞`. A residual `E_U` that is square integrable on the ball
gives the load. Nothing here depends on the candidate or on the number of fields.

## Main results

* `Fields` (a structure, for every finite index type): the whole-space data.
* `Fields.ballProblems` (all data): the structure `BallProblems` of every `Fields`, with all
  its identities proved.
* `Fields.ballProblems_q`, `Fields.ballProblems_Φ`, `Fields.ballProblems_f`,
  `Fields.ballProblems_G` (all data): the whole-space part and the map `G^U` are those of the
  data.
* `Fields.abs_ballProblems_load_le`, `Fields.gram_ballProblems_qB_le`,
  `Fields.norm_l2MatrixTransport_gradTop_le`, `Fields.norm_sq_l2MatrixTransport_gradTop_φB_le`
  (all data): the hypotheses (4.65), (4.84), (4.86) and (4.85) of
  `Profile.exists_profilePerturbation` on every ball, from the bounds in the whole space.
* `Fields.exists_profilePerturbation` (all data with the stated bounds): Proposition 1 with
  `C = 2 (1 + Θ_φ) / a`, with every bound except (4.23) stated in the whole space.
* `finiteRankReconstruction`, `finiteRankGradient`, `finiteRankForm`, `finiteRankAdvecting`
  and `ballLoad`, with their evaluations (all families of fields on a ball, all finite index
  types): the maps and forms of (4.26), (4.27) and (4.29) on a ball.
* `SobolevSpace.GraphSpace.wkpCoordinateCLM_restrictCLM` (all measurable subdomains, orders and
  exponents) and `NavierStokes.Stationary.negativeDivergence_restrictCLM` (all dimensions, all
  measurable sets): restriction commutes with weak derivatives and keeps a zero divergence.

## Relations

The restrictions are `restrictDerivLp`, `restrictCLM` and `Stationary.l4CLM` of PDEAtlas, and
`Lp.restrictCoordinates` for the right sides. From level 8 the file uses `ballL4Inclusion`,
`isFiniteMeasure_domainMeasure_ball`, `piLpExponentInclusion_solenoidalL4Embedding` and
`euclideanTupleIsometry_solenoidalMassCoordinates`. The maps on a ball generalize
`NavierStokes.Nonuniqueness.ballAdvectingField`, `ballCorrectionGradient`, `profileForm` and
`ballResidualLoad`, which are written for nineteen fields of one candidate.
`marchBallProblems` builds the same structure for that candidate from pointwise formulas.
`Fields.ballProblems` is an input of `Profile.exists_correction`,
`Profile.exists_profilePerturbation` and `Profile.exists_correction_refined`.

## What stays open

The hypothesis (4.23) of `Fields.exists_profilePerturbation` in terms of the whole-space fields: it
is a statement about the form of each ball, to be proved from (4.5) and Lemma 3. The
restriction of `Ū` to the balls is part of the data. It is not constructed here from a locally
Lipschitz `Ū`. The instance of `Fields` for the November data is `November.profileFields`
(`Exact/Candidates/ProfilePerturbation.lean`). `marchBallProblems` is not shown to be
`Fields.ballProblems` of some data.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

set_option linter.missingDocs true

/-! ### General lemmas: restriction to a subdomain

These two lemmas are candidates for PDEAtlas. They are stated in its namespaces. -/

namespace SobolevSpace.GraphSpace

/-- Restriction to a measurable subdomain commutes with every coordinate projection of a
Sobolev function: the weak derivative of index `a` of the restriction is the restriction of the
weak derivative of index `a`. `wkpBaseCoordinateCLM_restrictCLM` is the case of the base
coordinate. -/
theorem wkpCoordinateCLM_restrictCLM {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω Ωbig : Set (ℝ^n)}
    (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ Ωbig) (a : DerivIndex n k) (U : W^{k,p}(Ωbig)) :
    wkpCoordinateCLM a (restrictCLM hΩ hsub U) = restrictDerivLp hsub (wkpCoordinateCLM a U) :=
  restrictAmbient_apply hsub (U : WkpAmbientOn n k p Ωbig) a

end SobolevSpace.GraphSpace

namespace NavierStokes.Stationary

/-- The restrictions to a measurable set `Ω` of the components of a whole-space `H¹` velocity
with zero weak divergence form an `H¹` field of `Ω` with zero weak divergence. -/
theorem negativeDivergence_restrictCLM {n : ℕ} {Ω : Set (ℝ^n)} (hΩ : MeasurableSet Ω)
    {Φ : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))} (hΦ : divergenceCLM Φ = 0) :
    negativeDivergence
      (fun i ↦ restrictCLM (k := 1) (p := 2) hΩ (subset_univ Ω) (Φ i)) = 0 := by
  have h : negativeDivergence
      (fun i ↦ restrictCLM (k := 1) (p := 2) hΩ (subset_univ Ω) (Φ i)) =
        -restrictDerivLp (subset_univ Ω) (divergenceCLM Φ) := by
    rw [divergenceCLM_apply, map_sum]
    simp only [negativeDivergence, wkpCoordinateCLM_restrictCLM]
  rw [h, hΦ, map_zero, neg_zero]

end NavierStokes.Stationary

namespace NavierStokes.Nonuniqueness.Exact.Profile

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-! ### General lemmas: pairings and finite-rank maps on a ball

The maps of level 8 (`ballCapturePairing`, `ballPairing`, `ballAdvectingField`,
`ballCorrectionGradient`, `profileForm`, `ballResidualLoad`) for arbitrary families of fields
on the ball `B(0, ρ)`, indexed by a finite type. -/

section Ball

variable {F : Type*} [Fintype F]

/-- The pairing `w ↦ ⟨g, w⟩` of an `L²` field `g` of the ball `B(0, ρ)` with the `L⁴` fields of
the ball. The ball has finite measure, so an `L⁴` field is an `L²` field. -/
def ballL4Pairing (ρ : ℝ)
    (g : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ] ℝ :=
  haveI := isFiniteMeasure_domainMeasure_ball ρ
  (innerSL ℝ g).comp (Lp.piLpExponentInclusion (by norm_num : (2 : ℝ≥0∞) ≤ 4) (Fin 3))

/-- On the `L⁴` realization of a solenoidal field `u` the pairing `ballL4Pairing` is the `L²`
pairing with the mass coordinates of `u`. -/
theorem ballL4Pairing_solenoidalL4Embedding (ρ : ℝ)
    (g : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))) (u : Vb ρ) :
    ballL4Pairing ρ g (solenoidalL4Embedding (ballL4Inclusion ρ) u) =
      ⟪g, solenoidalMassCoordinates u⟫ := by
  have h := piLpExponentInclusion_solenoidalL4Embedding ρ u
  simp only [ballL4Pairing, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [h]

/-- The pairing `v ↦ ∫_{B(0,ρ)} ⟨e, v⟩` of an `L²` field `e` of the ball with the solenoidal
zero-boundary fields of the ball. -/
def ballFieldPairing (ρ : ℝ)
    (e : Lp (ℝ^3) 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ))) :
    StrongDual ℝ (Vb ρ) :=
  (innerSL ℝ e).comp
    ((ZeroBoundaryVectorSpace.toLp (n := 3) (m := 3) (Ω := Metric.ball (0 : ℝ^3) ρ)).comp
      (ZeroBoundaryVectorSpace.divergence (n := 3)
        (Ω := Metric.ball (0 : ℝ^3) ρ)).ker.subtypeL)

/-- The pairing `ballFieldPairing` with a solenoidal field is the `L²` inner product on the
ball. -/
theorem ballFieldPairing_apply (ρ : ℝ)
    (e : Lp (ℝ^3) 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ)))
    (v : Vb ρ) :
    ballFieldPairing ρ e v =
      ⟪e, ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))⟫ :=
  rfl

/-- The pairing `ballFieldPairing` with the field assembled from the scalar `L²` coordinates
`g` is the pairing of `g` with the mass coordinates. -/
theorem ballFieldPairing_euclideanTupleIsometry (ρ : ℝ)
    (g : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))) (u : Vb ρ) :
    ballFieldPairing ρ (Lp.euclideanTupleIsometry g) u =
      ⟪g, solenoidalMassCoordinates u⟫ := by
  rw [ballFieldPairing_apply, ← euclideanTupleIsometry_solenoidalMassCoordinates ρ u]
  exact LinearIsometryEquiv.inner_map_map Lp.euclideanTupleIsometry g
    (solenoidalMassCoordinates u)

/-- The pairing `ballFieldPairing` with the class of a function `e` that is square integrable
on the ball is the integral of `⟨e, v⟩` over the ball. -/
theorem ballFieldPairing_toLp (ρ : ℝ) {e : ℝ^3 → ℝ^3}
    (he : MemLp e 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ)))
    (v : Vb ρ) :
    ballFieldPairing ρ (he.toLp e) v = ∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪e x,
      (ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫ := by
  rw [ballFieldPairing_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he.coeFn_toLp] with x hx
  rw [hx]

/-- The load `v ↦ -∫_{B(0,ρ)} ⟨e, v⟩` on the solenoidal fields of the ball, for a function `e`
that is square integrable on the ball. -/
def ballLoad (ρ : ℝ) {e : ℝ^3 → ℝ^3}
    (he : MemLp e 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ))) :
    StrongDual ℝ (Vb ρ) :=
  -ballFieldPairing ρ (he.toLp e)

/-- Evaluation of the load `ballLoad`. -/
theorem ballLoad_apply (ρ : ℝ) {e : ℝ^3 → ℝ^3}
    (he : MemLp e 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ)))
    (v : Vb ρ) :
    ballLoad ρ he v = -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪e x,
      (ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫ := by
  rw [ballLoad, neg_apply, ballFieldPairing_toLp]

/-- The map `w ↦ w + ∑ⱼ ⟨qⱼ, w⟩ φⱼ` on the `L⁴` fields of the ball, for `L²` fields `qⱼ` and
`L⁴` fields `φⱼ` of the ball. It sends the realization of `U₁` to `U₁ + G^U U₁` (4.26). -/
def finiteRankReconstruction (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) :=
  ContinuousLinearMap.id ℝ _ + ∑ j, (ballL4Pairing ρ (q j)).smulRight (φ j)

/-- Evaluation of the reconstruction `finiteRankReconstruction`. -/
theorem finiteRankReconstruction_apply (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)))
    (w : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))) :
    finiteRankReconstruction ρ q φ w = w + ∑ j, ballL4Pairing ρ (q j) w • φ j := by
  simp only [finiteRankReconstruction, add_apply, ContinuousLinearMap.id_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply]

/-- The reconstruction of the `L⁴` realization of a solenoidal field `u` is
`u + ∑ⱼ ⟨qⱼ, u⟩ gⱼ` almost everywhere on the ball, when the `L⁴` fields `φⱼ` represent the
functions `gⱼ`. -/
theorem finiteRankReconstruction_solenoidalL4Embedding_ae (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)))
    (g : F → ℝ^3 → ℝ^3)
    (hφ : ∀ j i, (φ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ g j x i)
    (u : Vb ρ) (i : Fin 3) :
    (finiteRankReconstruction ρ q φ (solenoidalL4Embedding (ballL4Inclusion ρ) u) i :
      ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * g j x i := by
  rw [finiteRankReconstruction_apply]
  simp only [ballL4Pairing_solenoidalL4Embedding, PiLp.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply]
  have hJ : solenoidalL4Embedding (ballL4Inclusion ρ) u i =
      ballL4Inclusion ρ ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i) := rfl
  rw [hJ]
  filter_upwards [Lp.coeFn_add
      (ballL4Inclusion ρ ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i))
      (∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • φ j i),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ ⟪q j, solenoidalMassCoordinates u⟫ • φ j i,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪q j, solenoidalMassCoordinates u⟫ (φ j i),
    ae_all_iff.mpr fun j ↦ hφ j i,
    h10L4Inclusion_ae (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball
      ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i)] with x hadd hsum hsmul hφx hJx
  rw [hadd, Pi.add_apply, hsum, ballL4Inclusion, hJx]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφx j, smul_eq_mul]

/-- The field `u + ∑ⱼ ⟨qⱼ, u⟩ φⱼ` in the mass coordinates is `u + ∑ⱼ ⟨qⱼ, u⟩ gⱼ` almost
everywhere on the ball, when the `L²` fields `φⱼ` represent the functions `gⱼ`. -/
theorem solenoidalMassCoordinates_add_sum_smul_ae (ρ : ℝ)
    (q φ : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (g : F → ℝ^3 → ℝ^3)
    (hφ : ∀ j i, (φ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ g j x i)
    (u : Vb ρ) (i : Fin 3) :
    ((solenoidalMassCoordinates u + ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • φ j) i :
      ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * g j x i := by
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    solenoidalMassCoordinates_apply]
  filter_upwards [Lp.coeFn_add (baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i))
      (∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • φ j i),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ ⟪q j, solenoidalMassCoordinates u⟫ • φ j i,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪q j, solenoidalMassCoordinates u⟫ (φ j i),
    ae_all_iff.mpr fun j ↦ hφ j i] with x hadd hsum hsmul hφx
  rw [hadd, Pi.add_apply, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφx j, smul_eq_mul]

/-- The map `w ↦ ∑ⱼ ⟨qⱼ, w⟩ Dⱼ` from the `L⁴` fields of the ball to `L²` matrices, for `L²`
fields `qⱼ` and `L²` matrices `Dⱼ` of the ball. It sends the realization of `U₁` to
`∇(G^U U₁)`. -/
def finiteRankGradient (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (D₂ : F → PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
  ∑ j, (ballL4Pairing ρ (q j)).smulRight (D₂ j)

/-- Evaluation of the map `finiteRankGradient`. -/
theorem finiteRankGradient_apply (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (D₂ : F → PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (w : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))) :
    finiteRankGradient ρ q D₂ w = ∑ j, ballL4Pairing ρ (q j) w • D₂ j := by
  simp only [finiteRankGradient, sum_apply, ContinuousLinearMap.smulRight_apply]

/-- On the `L⁴` realization of a solenoidal field `u` the map `finiteRankGradient` is
`∑ⱼ ⟨qⱼ, u⟩ Dⱼ`, with the pairings taken with the mass coordinates of `u`. -/
theorem finiteRankGradient_solenoidalL4Embedding (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (D₂ : F → PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (u : Vb ρ) :
    finiteRankGradient ρ q D₂ (solenoidalL4Embedding (ballL4Inclusion ρ) u) =
      ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • D₂ j := by
  rw [finiteRankGradient_apply]
  simp only [ballL4Pairing_solenoidalL4Embedding]

/-- The bilinear form `(u, v) ↦ ⟨L u, v⟩ + ∑ⱼ ⟨qⱼ, u⟩ ⟨fⱼ, v⟩` on the solenoidal fields of the
ball. Here `⟨L u, v⟩` is the principal similarity form of the background `b` without
compensation, and `qⱼ`, `fⱼ` are `L²` fields of the ball. This is the form (4.29) without its
transport term. -/
def finiteRankForm (ρ : ℝ) (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (q f : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))) :
    (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ) :=
  (similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b 0).bilinearComp
      (ZeroBoundaryVectorSpace.divergence (n := 3)
        (Ω := Metric.ball (0 : ℝ^3) ρ)).ker.subtypeL
      (ZeroBoundaryVectorSpace.divergence (n := 3)
        (Ω := Metric.ball (0 : ℝ^3) ρ)).ker.subtypeL +
    ∑ j, (ballFieldPairing ρ (Lp.euclideanTupleIsometry (q j))).smulRight
      (ballFieldPairing ρ (Lp.euclideanTupleIsometry (f j)))

/-- Evaluation of the form `finiteRankForm`. -/
theorem finiteRankForm_apply (ρ : ℝ) (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (q f : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (u v : Vb ρ) :
    finiteRankForm ρ b q f u v =
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * ⟪f j, solenoidalMassCoordinates v⟫ := by
  have h : finiteRankForm ρ b q f u v =
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        (∑ j, (ballFieldPairing ρ (Lp.euclideanTupleIsometry (q j))).smulRight
          (ballFieldPairing ρ (Lp.euclideanTupleIsometry (f j)))) u v :=
    rfl
  rw [h, sum_apply, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ballFieldPairing_euclideanTupleIsometry]

/-- The advecting field `u + ∑ⱼ ⟨qⱼ, u⟩ φⱼ` as an `H¹` field of the ball, for `L²` fields `qⱼ`
and `H¹` fields `φⱼ` of the ball. -/
def finiteRankAdvecting (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → Fin 3 → H¹(Metric.ball (0 : ℝ^3) ρ)) (u : Vb ρ) (i : Fin 3) :
    H¹(Metric.ball (0 : ℝ^3) ρ) :=
  ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(Metric.ball (0 : ℝ^3) ρ)) +
    ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • φ j i

/-- The advecting field `finiteRankAdvecting` is `u + ∑ⱼ ⟨qⱼ, u⟩ gⱼ` almost everywhere on the
ball, when the `H¹` fields `φⱼ` represent the functions `gⱼ`. -/
theorem finiteRankAdvecting_base_ae (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → Fin 3 → H¹(Metric.ball (0 : ℝ^3) ρ)) (g : F → ℝ^3 → ℝ^3)
    (hφ : ∀ j i, (wkpBaseCoordinateCLM (φ j i) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ g j x i)
    (u : Vb ρ) (i : Fin 3) :
    (wkpBaseCoordinateCLM (finiteRankAdvecting ρ q φ u i) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦
        baseCoordCLM ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i) x +
          ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * g j x i := by
  simp only [finiteRankAdvecting, map_add, map_sum, map_smul]
  filter_upwards [Lp.coeFn_add (wkpBaseCoordinateCLM
      ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(Metric.ball (0 : ℝ^3) ρ)))
      (∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • wkpBaseCoordinateCLM (φ j i)),
    Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
      ⟪q j, solenoidalMassCoordinates u⟫ • wkpBaseCoordinateCLM (φ j i),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul ⟪q j, solenoidalMassCoordinates u⟫
      (wkpBaseCoordinateCLM (φ j i)),
    ae_all_iff.mpr fun j ↦ hφ j i] with x hadd hsum hsmul hφx
  rw [hadd, Pi.add_apply, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, hφx j, smul_eq_mul]

/-- The advecting field `finiteRankAdvecting` is divergence-free when the fields `φⱼ` are. This
gives the cancellation (4.28). -/
theorem negativeDivergence_finiteRankAdvecting (ρ : ℝ)
    (q : F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)))
    (φ : F → Fin 3 → H¹(Metric.ball (0 : ℝ^3) ρ))
    (hφ : ∀ j, negativeDivergence (φ j) = 0) (u : Vb ρ) :
    negativeDivergence (finiteRankAdvecting ρ q φ u) = 0 := by
  have hu : negativeDivergence (fun i ↦
      ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(Metric.ball (0 : ℝ^3) ρ))) = 0 := by
    change -(∑ i, derivCoordCLM i ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i)) = 0
    rw [← ZeroBoundaryVectorSpace.divergence_apply]
    simpa only [neg_zero] using congrArg Neg.neg
      (show ZeroBoundaryVectorSpace.divergence (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) = 0
        from u.property)
  have hsplit : negativeDivergence (finiteRankAdvecting ρ q φ u) = negativeDivergence (fun i ↦
      ((u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) i : H¹(Metric.ball (0 : ℝ^3) ρ))) +
        ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ • negativeDivergence (φ j) := by
    simp only [finiteRankAdvecting, negativeDivergence, map_add, map_sum, map_smul,
      Finset.sum_add_distrib, neg_add, Finset.smul_sum, smul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [hsplit, hu, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hφ j, smul_zero]

end Ball

/-! ### The whole-space data and their restrictions to the balls -/

/-- **The whole-space data of Section 4.3**, from which the ball problems of Proposition 1 are
built: the family `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ 1_Ω` in `L²(ℝ³)³`, the fields `φ̄ⱼ ∈ H¹(ℝ³)³` and the right
sides `fⱼ = Q ψ̄ⱼ + rⱼ ∈ L²(ℝ³)³` of (4.13), a bound of each `∇φ̄ⱼ`, the restriction of `Ū` to
every ball `B(0, ρ)`, `ρ ≥ ρ₀`, and the residual `E_U`, square integrable on every ball.

The index type `F` is any finite type. The bound of `∇φ̄ⱼ` is asked on `ℝ³`, as the bound
(4.86) needs it. The restriction of `Ū` is data, as in `BallProblems`. -/
structure Fields (F : Type*) [Fintype F] (Ubar EU : ℝ^3 → ℝ^3) (ρ₀ : ℝ) where
  /-- The fields `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ`, extended by zero from `Ω`, in `L²(ℝ³)³`. -/
  q : F → M
  /-- The fields `φ̄ⱼ ∈ H¹(ℝ³)³` of (4.13). -/
  Φ : F → H
  /-- The right sides `Q ψ̄ⱼ + rⱼ` of (4.13). -/
  f : F → ℝ^3 → ℝ^3
  /-- The right sides are square integrable. -/
  f_memLp : ∀ j, MemLp (f j) 2 (volume : Measure (ℝ^3))
  /-- The fields `φ̄ⱼ` are divergence-free (p. 34). -/
  divergenceFree : ∀ j, Stationary.divergenceCLM (Φ j) = 0
  /-- The fields `φ̄ⱼ` are in the even axisymmetric class. -/
  even : ∀ j, Φ j ∈ evenSectorH1
  /-- **(4.13)**: `L^U φ̄ⱼ = Π(Q ψ̄ⱼ + rⱼ)`, tested with the even divergence-free test fields. -/
  inverseField_eq : ∀ j φ, IsSolenoidalTestField φ → IsEvenAxisymmetric φ →
    ∫ x, ⟪Stationary.representative (Φ j) x, profileAdjoint Ubar φ x⟫ = ∫ x, ⟪f j x, φ x⟫
  /-- The weak gradient of each `φ̄ⱼ` is essentially bounded. -/
  gradient_bound : ∀ j, ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
    |Stationary.gradientRepresentative (Φ j) x k i| ≤ C
  /-- The restriction of `Ū` to the ball, in `W^{1,∞}`. -/
  background : ∀ ρ : ℝ, Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ)
  /-- The restriction represents `Ū`. -/
  background_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ i,
    (((background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (baseIndex 3 1) : DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
        (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Ubar x i
  /-- `div Ū = 0` on the ball. -/
  background_div : ∀ ρ, ρ₀ ≤ ρ →
    ∑ i, (background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0
  /-- The residual `E_U` is square integrable on every ball. -/
  residual_memLp : ∀ ρ : ℝ,
    MemLp EU 2 ((volume : Measure (ℝ^3)).restrict (Metric.ball (0 : ℝ^3) ρ))

namespace Fields

variable {F : Type*} [Fintype F] {Ubar EU : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- The restrictions of the `qⱼ` to the ball `B(0, ρ)`. -/
def qB (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
  ContinuousLinearMap.piLpMap 2
    (fun _ : Fin 3 ↦ restrictDerivLp (n := 3) (p := 2) (subset_univ (Metric.ball (0 : ℝ^3) ρ)))
    (D.q j)

/-- `qB` represents `q` on the ball. -/
theorem qB_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (i : Fin 3) :
    (D.qB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      (D.q j i : ℝ^3 → ℝ) := by
  rw [qB, ContinuousLinearMap.piLpMap_apply]
  exact restrictDerivLp_apply_ae (subset_univ (Metric.ball (0 : ℝ^3) ρ)) (D.q j i)

/-- The restrictions of the `φ̄ⱼ` to the ball `B(0, ρ)`, in `L²`. -/
def φB (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
  ContinuousLinearMap.piLpMap 2
    (fun _ : Fin 3 ↦ restrictDerivLp (n := 3) (p := 2) (subset_univ (Metric.ball (0 : ℝ^3) ρ)))
    (Stationary.massCLM (D.Φ j))

/-- `φB` represents `φ̄` on the ball. -/
theorem φB_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (i : Fin 3) :
    (D.φB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ Stationary.representative (D.Φ j) x i := by
  rw [φB, ContinuousLinearMap.piLpMap_apply]
  filter_upwards [restrictDerivLp_apply_ae (subset_univ (Metric.ball (0 : ℝ^3) ρ))
    (Stationary.massCLM (D.Φ j) i)] with x hx
  exact hx.trans (Stationary.representative_apply (D.Φ j) x i).symm

/-- The restrictions of the `φ̄ⱼ` to the ball `B(0, ρ)`, in `L⁴`. They exist because `H¹(ℝ³)`
is contained in `L⁴(ℝ³)`. -/
def φB4 (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) :=
  ContinuousLinearMap.piLpMap 2
    (fun _ : Fin 3 ↦ restrictDerivLp (n := 3) (p := 4) (subset_univ (Metric.ball (0 : ℝ^3) ρ)))
    (Stationary.l4CLM (D.Φ j))

/-- `φB4` represents `φ̄` on the ball. -/
theorem φB4_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (i : Fin 3) :
    (D.φB4 ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ Stationary.representative (D.Φ j) x i := by
  rw [φB4, ContinuousLinearMap.piLpMap_apply]
  filter_upwards [restrictDerivLp_apply_ae (subset_univ (Metric.ball (0 : ℝ^3) ρ))
      (Stationary.l4CLM (D.Φ j) i),
    ae_restrict_of_ae (Stationary.l4CLM_apply_ae (D.Φ j))] with x h1 h2
  exact h1.trans (h2 i)

/-- The restrictions of the `fⱼ` to the ball `B(0, ρ)`. -/
def fB (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
  Lp.restrictCoordinates (Metric.ball (0 : ℝ^3) ρ) ((D.f_memLp j).toLp (D.f j))

/-- `fB` represents `f` on the ball. -/
theorem fB_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (i : Fin 3) :
    (D.fB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ D.f j x i := by
  filter_upwards [Lp.restrictCoordinates_apply_ae (Metric.ball (0 : ℝ^3) ρ)
      ((D.f_memLp j).toLp (D.f j)) i,
    ae_restrict_of_ae (D.f_memLp j).coeFn_toLp] with x h1 h2
  rw [fB, h1, h2]

/-- The restrictions of the `∇φ̄ⱼ` to the ball `B(0, ρ)`, in `L²`: the entry `(k, i)` is
`∂ᵢ φ̄ⱼₖ`. -/
def gradB (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ)) :=
  WithLp.toLp 2 fun ki ↦ restrictDerivLp (n := 3) (p := 2)
    (subset_univ (Metric.ball (0 : ℝ^3) ρ)) (Stationary.gradientCLM (D.Φ j) ki.1 ki.2)

/-- `gradB` represents `∇φ̄` on the ball. -/
theorem gradB_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (ki : Fin 3 × Fin 3) :
    (D.gradB ρ j ki : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ Stationary.gradientRepresentative (D.Φ j) x ki.1 ki.2 := by
  filter_upwards [restrictDerivLp_apply_ae (subset_univ (Metric.ball (0 : ℝ^3) ρ))
    (Stationary.gradientCLM (D.Φ j) ki.1 ki.2)] with x hx
  exact hx

/-- The weak gradient entries of the `φ̄ⱼ` are essentially bounded on the ball `B(0, ρ)`. -/
theorem memLp_top_gradient (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (k i : Fin 3) :
    MemLp (fun x ↦ Stationary.gradientRepresentative (D.Φ j) x k i) ∞
      (domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)) := by
  obtain ⟨C, hC⟩ := D.gradient_bound j
  refine memLp_top_of_bound
    (Stationary.memLp_gradientRepresentative (D.Φ j) k i).aestronglyMeasurable.restrict C ?_
  filter_upwards [ae_restrict_of_ae hC] with x hx
  exact (Real.norm_eq_abs _).trans_le (hx k i)

/-- The restrictions of the `∇φ̄ⱼ` to the ball `B(0, ρ)`, in `L^∞`: the entry `(k, i)` is
`∂ᵢ φ̄ⱼₖ`. -/
def gradTop (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) :=
  WithLp.toLp 2 fun ki ↦ (D.memLp_top_gradient ρ j ki.1 ki.2).toLp
    fun x ↦ Stationary.gradientRepresentative (D.Φ j) x ki.1 ki.2

/-- `gradTop` represents `∇φ̄` on the ball. -/
theorem gradTop_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (ki : Fin 3 × Fin 3) :
    (D.gradTop ρ j ki : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      fun x ↦ Stationary.gradientRepresentative (D.Φ j) x ki.1 ki.2 :=
  (D.memLp_top_gradient ρ j ki.1 ki.2).coeFn_toLp

/-- The restriction of the field `φ̄ⱼ` to the ball `B(0, ρ)`, component by component, as `H¹`
functions of the ball. -/
def fieldH1 (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) : Fin 3 → H¹(Metric.ball (0 : ℝ^3) ρ) :=
  fun i ↦ restrictCLM (k := 1) (p := 2) measurableSet_ball
    (subset_univ (Metric.ball (0 : ℝ^3) ρ)) (D.Φ j i)

/-- The base coordinate of `fieldH1` represents `φ̄` on the ball. -/
theorem fieldH1_base_ae (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) (i : Fin 3) :
    (wkpBaseCoordinateCLM (D.fieldH1 ρ j i) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
        fun x ↦ Stationary.representative (D.Φ j) x i := by
  filter_upwards [restrictCLM_apply_ae (k := 1) (p := 2) measurableSet_ball
    (subset_univ (Metric.ball (0 : ℝ^3) ρ)) (D.Φ j i) (baseIndex 3 1)] with x hx
  exact hx

/-- The restrictions of the `φ̄ⱼ` are divergence-free on the ball. -/
theorem negativeDivergence_fieldH1 (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) :
    negativeDivergence (D.fieldH1 ρ j) = 0 :=
  Stationary.negativeDivergence_restrictCLM (Ω := Metric.ball (0 : ℝ^3) ρ) measurableSet_ball
    (D.divergenceFree j)

/-! ### The ball problems -/

/-- **The ball problems of Section 4.3 from whole-space data** (all data). On every ball
`B(0, ρ)` the fields `qⱼ`, `φ̄ⱼ`, `∇φ̄ⱼ`, `fⱼ` are the restrictions of the whole-space fields, the
inclusion into `L⁴` is `ballL4Inclusion`, the maps `w ↦ w + G^U w` and `w ↦ ∇(G^U w)` are
`finiteRankReconstruction` and `finiteRankGradient`, the form is `finiteRankForm`, the
advecting field is `finiteRankAdvecting` and the load is `ballLoad`. The identities of these
objects hold on every ball and for every solenoidal field, not only for `ρ ≥ ρ₀` and in the
even sector. Only the two identities of the background use `ρ ≥ ρ₀`. -/
def ballProblems (D : Fields F Ubar EU ρ₀) : BallProblems F Ubar EU ρ₀ where
  q := D.q
  Φ := D.Φ
  f := D.f
  divergenceFree := D.divergenceFree
  even := D.even
  inverseField_eq := D.inverseField_eq
  background := D.background
  background_ae := D.background_ae
  background_div := D.background_div
  inclusion := ballL4Inclusion
  inclusion_ae := fun _ _ ↦ h10L4Inclusion_ae (by norm_num) (by norm_num) Metric.isOpen_ball
    Metric.isBounded_ball
  inclusion_injective := fun _ _ ↦ h10L4Inclusion_injective (by norm_num) (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball
  inclusion_compact := fun _ _ ↦ h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num)
    Metric.isOpen_ball Metric.isBounded_ball
  reconstruction := fun ρ ↦ finiteRankReconstruction ρ (D.qB ρ) (D.φB4 ρ)
  correctionGradient := fun ρ ↦ finiteRankGradient ρ (D.qB ρ) (D.gradB ρ)
  profileForm := fun ρ ↦ finiteRankForm ρ (D.background ρ) (D.qB ρ) (D.fB ρ)
  qB := D.qB
  φB := D.φB
  fB := D.fB
  gradB := D.gradB
  gradTop := D.gradTop
  qB_ae := fun ρ _ j i ↦ D.qB_ae ρ j i
  φB_ae := fun ρ _ j i ↦ D.φB_ae ρ j i
  gradB_ae := fun ρ _ j k i ↦ D.gradB_ae ρ j (k, i)
  fB_ae := fun ρ _ j i ↦ D.fB_ae ρ j i
  gradTop_ae := fun ρ _ j ki ↦ (D.gradB_ae ρ j ki).trans (D.gradTop_ae ρ j ki).symm
  reconstruction_ae := fun ρ _ u _ i ↦
    (finiteRankReconstruction_solenoidalL4Embedding_ae ρ (D.qB ρ) (D.φB4 ρ)
      (fun j ↦ Stationary.representative (D.Φ j)) (D.φB4_ae ρ) u i).trans
      (solenoidalMassCoordinates_add_sum_smul_ae ρ (D.qB ρ) (D.φB ρ)
        (fun j ↦ Stationary.representative (D.Φ j)) (D.φB_ae ρ) u i).symm
  correctionGradient_eq := fun ρ _ u _ ↦
    finiteRankGradient_solenoidalL4Embedding ρ (D.qB ρ) (D.gradB ρ) u
  profileForm_eq := fun ρ _ u v ↦
    finiteRankForm_apply ρ (D.background ρ) (D.qB ρ) (D.fB ρ) u v
  advecting := fun ρ ↦ finiteRankAdvecting ρ (D.qB ρ) (D.fieldH1 ρ)
  advecting_ae := fun ρ _ u _ i ↦
    (finiteRankReconstruction_solenoidalL4Embedding_ae ρ (D.qB ρ) (D.φB4 ρ)
      (fun j ↦ Stationary.representative (D.Φ j)) (D.φB4_ae ρ) u i).trans
      (finiteRankAdvecting_base_ae ρ (D.qB ρ) (D.fieldH1 ρ)
        (fun j ↦ Stationary.representative (D.Φ j)) (D.fieldH1_base_ae ρ) u i).symm
  advecting_div := fun ρ _ u _ ↦
    negativeDivergence_finiteRankAdvecting ρ (D.qB ρ) (D.fieldH1 ρ)
      (D.negativeDivergence_fieldH1 ρ) u
  load := fun ρ ↦ ballLoad ρ (D.residual_memLp ρ)
  load_eq := fun ρ _ v ↦ ballLoad_apply ρ (D.residual_memLp ρ) v

/-- The fields `qⱼ` of the ball problems are those of the data. -/
theorem ballProblems_q (D : Fields F Ubar EU ρ₀) : D.ballProblems.q = D.q :=
  rfl

/-- The fields `φ̄ⱼ` of the ball problems are those of the data. -/
theorem ballProblems_Φ (D : Fields F Ubar EU ρ₀) : D.ballProblems.Φ = D.Φ :=
  rfl

/-- The right sides `fⱼ` of the ball problems are those of the data. -/
theorem ballProblems_f (D : Fields F Ubar EU ρ₀) : D.ballProblems.f = D.f :=
  rfl

/-- The map `G^U` of the ball problems is the finite-rank correction of the data. -/
theorem ballProblems_G (D : Fields F Ubar EU ρ₀) :
    D.ballProblems.G = finiteRankCorrection D.q D.Φ :=
  rfl

/-- The fields `qⱼ` of the ball problems on a ball are the restrictions `qB`. -/
theorem ballProblems_qB (D : Fields F Ubar EU ρ₀) : D.ballProblems.qB = D.qB :=
  rfl

/-- The fields `φ̄ⱼ` of the ball problems on a ball are the restrictions `φB`. -/
theorem ballProblems_φB (D : Fields F Ubar EU ρ₀) : D.ballProblems.φB = D.φB :=
  rfl

/-- The bounded gradients of the ball problems on a ball are the restrictions `gradTop`. -/
theorem ballProblems_gradTop (D : Fields F Ubar EU ρ₀) :
    D.ballProblems.gradTop = D.gradTop :=
  rfl

/-- **(4.65) on every ball from the bound of the residual in the whole space.** If
`‖E_U‖_{L²(ℝ³)} ≤ ε_U`, the load of the ball problems satisfies `|⟨E_U, v⟩_{B(0,ρ)}| ≤ ε_U ‖v‖₂`
on every ball. -/
theorem abs_ballProblems_load_le (D : Fields F Ubar EU ρ₀) {εU : ℝ}
    (hEU : MemLp EU 2 (volume : Measure (ℝ^3)))
    (hε : (eLpNorm EU 2 (volume : Measure (ℝ^3))).toReal ≤ εU) (ρ : ℝ) (v : Vb ρ) :
    |D.ballProblems.load ρ v| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ := by
  change |ballLoad ρ (D.residual_memLp ρ) v| ≤ _
  rw [ballLoad, neg_apply, abs_neg, ballFieldPairing_apply]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono hEU.eLpNorm_ne_top
    (eLpNorm_mono_measure EU Measure.restrict_le_self)).trans hε

/-- **(4.84) on every ball from the whole space.** A bound `Θ_Q` of the Gram matrix of the
fields `qⱼ` in `L²(ℝ³)` is a bound of the Gram matrix of their restrictions to every ball:
restriction to the ball does not increase the `L²` norm of a combination `∑ⱼ cⱼ qⱼ`. -/
theorem gram_ballProblems_qB_le (D : Fields F Ubar EU ρ₀) {ΘQ : ℝ}
    (h484 : ∀ c : F → ℝ, c ⬝ᵥ (Matrix.gram ℝ D.q) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2) (ρ : ℝ)
    (c : F → ℝ) : c ⬝ᵥ (Matrix.gram ℝ (D.ballProblems.qB ρ)) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2 := by
  refine le_trans ?_ (h484 c)
  change c ⬝ᵥ (Matrix.gram ℝ (D.qB ρ)) *ᵥ c ≤ _
  rw [← PDE.Analysis.Operator.norm_sq_sum_smul_eq_gram,
    ← PDE.Analysis.Operator.norm_sq_sum_smul_eq_gram]
  have hR : ∑ j, c j • D.qB ρ j = ContinuousLinearMap.piLpMap 2
      (fun _ : Fin 3 ↦ restrictDerivLp (n := 3) (p := 2)
        (subset_univ (Metric.ball (0 : ℝ^3) ρ))) (∑ j, c j • D.q j) := by
    simp only [map_sum, map_smul]
    rfl
  rw [hR, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ContinuousLinearMap.piLpMap_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictDerivLp_le _ _) 2

/-- **(4.86) on every ball from the whole space.** If the weak gradient of `φ̄ⱼ` has Frobenius
norm at most `A` almost everywhere, the transport by its restriction to a ball has operator
norm at most `A` on `L²`. -/
theorem norm_l2MatrixTransport_gradTop_le (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (j : F) {A : ℝ}
    (hA : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative (D.Φ j) x k i ^ 2) ≤ A) :
    ‖ContinuousLinearMap.l2MatrixTransport (D.gradTop ρ j)‖ ≤ A := by
  have hA0 : 0 ≤ A := by
    obtain ⟨x, hx⟩ := hA.exists
    exact (Real.sqrt_nonneg _).trans hx
  apply ContinuousLinearMap.norm_l2MatrixTransport_le_of_ae_sum_sq_le _ hA0
  filter_upwards [ae_all_iff.mpr fun ki ↦ D.gradTop_ae ρ j ki, ae_restrict_of_ae hA]
    with x hx hAx v
  calc ∑ k, (∑ i, D.gradTop ρ j (k, i) x * v i) ^ 2
      = ∑ k, (∑ i, Stationary.gradientRepresentative (D.Φ j) x k i * v i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx (k, i)]
    _ ≤ ∑ k, (∑ i, Stationary.gradientRepresentative (D.Φ j) x k i ^ 2) * ∑ i, v i ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k, ∑ i, Stationary.gradientRepresentative (D.Φ j) x k i ^ 2) * ∑ i, v i ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ A ^ 2 * ∑ i, v i ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mp hAx).2
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- The interaction density `|φ̄ᵢ · ∇φ̄ⱼ|²` of two of the fields is integrable on `ℝ³`: the
gradient of `φ̄ⱼ` is bounded and `φ̄ᵢ` is square integrable. -/
theorem integrable_interaction (D : Fields F Ubar EU ρ₀) (i j : F) :
    Integrable (fun x ↦ ∑ k, (∑ l, Stationary.gradientRepresentative (D.Φ j) x k l *
      Stationary.representative (D.Φ i) x l) ^ 2) (volume : Measure (ℝ^3)) := by
  obtain ⟨C, hC⟩ := D.gradient_bound j
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hr (l : Fin 3) : MemLp (fun x ↦ Stationary.representative (D.Φ i) x l) 2
      (volume : Measure (ℝ^3)) := (Stationary.memLp_representative (D.Φ i)).eval_piLp l
  have hprod (l : Fin 3) : MemLp (fun x ↦ Stationary.gradientRepresentative (D.Φ j) x k l *
      Stationary.representative (D.Φ i) x l) 2 (volume : Measure (ℝ^3)) := by
    refine (hr l).of_le_mul (c := C)
      ((Stationary.memLp_gradientRepresentative (D.Φ j) k l).aestronglyMeasurable.mul
        (hr l).aestronglyMeasurable) ?_
    filter_upwards [hC] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx k l) (norm_nonneg _)
  exact (memLp_finsetSum _ fun l _ ↦ hprod l).integrable_sq

/-- **(4.85) on every ball from the whole space.** The interaction `‖φ̄ᵢ · ∇φ̄ⱼ‖²` of the
restrictions to a ball is at most its value on `ℝ³`. -/
theorem norm_sq_l2MatrixTransport_gradTop_φB_le (D : Fields F Ubar EU ρ₀) (ρ : ℝ) (i j : F) :
    ‖ContinuousLinearMap.l2MatrixTransport (D.gradTop ρ j) (D.φB ρ i)‖ ^ 2 ≤
      ∫ x, ∑ k, (∑ l, Stationary.gradientRepresentative (D.Φ j) x k l *
        Stationary.representative (D.Φ i) x l) ^ 2 := by
  rw [ContinuousLinearMap.norm_l2MatrixTransport_apply_sq]
  have hcongr : (fun x ↦ ∑ k, (∑ l, D.gradTop ρ j (k, l) x * D.φB ρ i l x) ^ 2)
      =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)] fun x ↦
        ∑ k, (∑ l, Stationary.gradientRepresentative (D.Φ j) x k l *
          Stationary.representative (D.Φ i) x l) ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun ki ↦ D.gradTop_ae ρ j ki,
      ae_all_iff.mpr fun l ↦ D.φB_ae ρ i l] with x hx hφ
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hx (k, l), hφ l]
  rw [integral_congr_ae hcongr]
  exact setIntegral_le_integral (D.integrable_interaction i j)
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Proposition 1 (Exact self-similar profile) from whole-space fields**, p. 6, with the
constant `C = 2 (1 + Θ_φ) / a`. For the data `D`, under Assumption 6, with the weak residual
equation of `Ū`, the coercivity (4.23) on the balls, and the bounds stated in the whole space:
`‖E_U‖_{L²} ≤ ε_U` (4.65), the Gram bound `Θ_Q` of the `qⱼ` (4.84), Frobenius bounds `Aⱼ` of
the `∇φ̄ⱼ` with `∑ⱼ Aⱼ² ≤ G²` (4.86), `∑ᵢⱼ ‖φ̄ᵢ · ∇φ̄ⱼ‖² ≤ I²` (4.85) and the bound `Θ_φ` of `G^U`
(4.79), there is a divergence-free `U ∈ H¹(ℝ³)³` that satisfies (1.16), with
`‖U‖_{L²} ≤ 2 (1 + Θ_φ) / a · ε_U`.

This is `Profile.exists_profilePerturbation` for the ball problems `D.ballProblems`; the bounds pass
to every ball because restriction does not increase them. -/
theorem exists_profilePerturbation (D : Fields F Ubar EU ρ₀) (hUbar : IsEvenAxisymmetric Ubar)
    (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b Θφ : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            D.ballProblems.profileForm ρ u u)
    (hEU : MemLp EU 2 (volume : Measure (ℝ^3)))
    (h465 : (eLpNorm EU 2 (volume : Measure (ℝ^3))).toReal ≤ εU)
    (h484 : ∀ c : F → ℝ, c ⬝ᵥ (Matrix.gram ℝ D.q) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    {A : F → ℝ} (hA : ∀ j, ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative (D.Φ j) x k i ^ 2) ≤ A j)
    (h486 : ∑ j, A j ^ 2 ≤ G ^ 2)
    (h485 : ∑ i, ∑ j, ∫ x, ∑ k, (∑ l, Stationary.gradientRepresentative (D.Φ j) x k l *
      Stationary.representative (D.Φ i) x l) ^ 2 ≤ I ^ 2)
    (hΘφ : 0 ≤ Θφ)
    (h479 : ∀ w : H, ‖Stationary.massCLM (finiteRankCorrection D.q D.Φ w)‖ ≤
      Θφ * ‖Stationary.massCLM w‖) :
    ∃ U : H, ProfilePerturbation Ubar EU εU (2 * (1 + Θφ) / a) U :=
  Profile.exists_profilePerturbation D.ballProblems hUbar hUbarm hUbar2 hres h6 hεU hΘQ hG hI h423
    (fun ρ _ v _ ↦ D.abs_ballProblems_load_le hEU h465 ρ v)
    (fun ρ _ c ↦ D.gram_ballProblems_qB_le h484 ρ c)
    (fun ρ _ ↦ (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (D.norm_l2MatrixTransport_gradTop_le ρ j (hA j)) 2).trans h486)
    (fun ρ _ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      D.norm_sq_l2MatrixTransport_gradTop_φB_le ρ i j).trans h485)
    hΘφ h479

end Fields

end NavierStokes.Nonuniqueness.Exact.Profile
