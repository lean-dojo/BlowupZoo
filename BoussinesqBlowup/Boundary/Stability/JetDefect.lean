/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.PoissonErrorSplit
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.Fluid.Boussinesq.VorticityStream.OriginJetProducts
import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
import BoussinesqBlowup.Boundary.FiniteRank.ModeJets
import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The near-origin defect of the modified system

## Motivation

When the equation of the energy component `W₁` is written in the form (5.104), a near-origin
correction `κᵢ f_{χ,i}` is left over. Why is it zero? This module proves the Taylor identities at
the origin that give `κ = 0` (step 4 of the outline, the bootstrap: the estimates of the forcing
use the form (5.104) without the correction; question `bb-steps`).

## The idea

`FrozenProfile.Spec.modifiedSystem_eq` writes the main equation of `W₁` in the form (5.104) up to
the near-origin correction `κᵢ f_{χ,i}`, with the jet defect
`κᵢ = (U_x(0) - c_ω(W)) D²ᵢWᵢ(0) - D²ᵢR_ε̄,ᵢ(0) + D²ᵢIIᵢ(0) - D²ᵢF̄ᵢ(0)` (`jetDefect`). Chen and
Hou, Part I, Section 5.8, show that it vanishes. This module proves the identities behind that.

The main equation and the form (5.104) both carry near-origin corrections: multiples of the
profiles `f_{χ,i}` by second-order jets at the origin, `D² = (∂_xy, ∂_xy, ∂_xx)`. The main equation
removes the jet `c_ω(W) D²W(0) + D²F̄(0)` of the nonlinearity and the residual; (5.104) removes
the jets `U_x(0) D²W(0)`, `D²II(0)` and `D²R_ε̄(0)` of the modified nonlinearity, of the local
residual and of the Poisson-error term. The defect `κᵢ` is the difference of the two corrections.
Every value at the origin is a limit from the open upper half-plane, and four Taylor identities at
the origin make `κ` zero.

* The strain of the stream function of the perturbation is `c_ω(W)`, so
  `U_x(0) = c_ω(W) + u_x(ε̄)(0)` (`streamStrain_perturbationStream`; Part I (5.67), (5.94)).
* The energy component `W₁` has no second-order jet at the origin, so `D²W(0) = D²Ŵ₂(0)`
  (`PerturbationState.originJet_add_eq_of_tendsto`).
* **Jets of the bilinear operator.** For a stream function `ψ` that is `C⁴` up to the boundary,
  odd in `x₁` and zero on the boundary, the velocity `u(ψ)` satisfies `u(0) = 0`,
  `∇u(0) = u_x(0) diag(1, -1)`, so for every state `G` that is `C³` up to the boundary with
  `G(0) = 0` and `∇G(0) = 0`, `D²ᵢ B_op,i(u(ψ), G)(0) = u_x(0) D²ᵢGᵢ(0)`
  (`originJet_velocityTerm`). No symmetry of `G` is needed. Applied to the Poisson-error stream
  it gives `D²R_ε̄(0) = u_x(ε̄)(0) D²Ŵ₂(0)` (`originJet_poissonErrorTerm`). For the combined stream
  it is the jet identity that the paper uses after (5.100b).
* **The local residual.** If the ranges `F̄ᵢ = B_op(modeᵢ, W̄)` of the velocity modes vanish to
  third order at the origin and the mode fields are `C²` up to the boundary, then
  `D²II(0) = D²F̄(0)` (`originJet_localResidualRaw`): the difference
  `F̄ - II = B_op(u_A(ε̄₁), W̄)` vanishes to third order by the cubic vanishing of `ε̄₁` (Part II
  (C.19)) and is `C²` up to the boundary.

By the first two identities the first term of `κᵢ` is `u_x(ε̄)(0) D²ᵢŴ₂,ᵢ(0)`; the third identity
cancels it against the second term, and the fourth cancels the last two terms.

## Main results

* `originJet_velocityTerm`: `D²ᵢ B_op,i(u(ψ), G)(0) = u_x(0) D²ᵢGᵢ(0)` (all stream functions `C⁴`
  up to the boundary, odd in `x₁` and zero on the boundary; all states `C³` up to the boundary
  that vanish with their first derivatives at the origin).
* `FrozenProfile.Spec.originJet_poissonErrorTerm`: `D²R_ε̄(0) = u_x(ε̄)(0) D²Ŵ₂(0)` (all profiles
  with `P.Spec`, all such states `Ŵ₂`).
* `FrozenProfile.Spec.originJet_localResidualRaw`: `D²II(0) = D²F̄(0)` (all profiles with
  `P.Spec`, all velocity approximations with `VelocityApproximation.IsRegular`).
* `FrozenProfile.Spec.originJet_modeRange_eq_zero`: `D²F̄ᵢ(0) = 0` for the range of each mode
  (the same scope).
* `FrozenProfile.Spec.velocityTerm_isBigO`: `B_op(U, W̄) = O(|x|³)` at the origin from the open
  upper half-plane (all profiles with `P.Spec`, all fields `U` that are `O(|x|³)` in the places
  of `ũ, ṽ` and `O(|x|²)` in the places of `ũ_x, ũ_y, ṽ_x`).
* `PerturbationState.originJet_add_eq_of_tendsto`: the jets of `W₁ + W₂` are those of `W₂` when
  the second derivatives of `W₁` tend to zero at the origin (all states `W₁` that are `C²` on the
  open upper half-plane and `W₂` that are `C²` up to the boundary).
* `FrozenProfile.Spec.streamStrain_perturbationStream`: the strain of the stream function of the
  perturbation is `c_ω(ω - ω̄)` (all profiles with `P.Spec`; all time slices whose vorticity is
  `C³`, odd and of bounded support, with a `C²` half-plane stream function).
* `FrozenProfile.Spec.jetDefect_eq_zero_of_jets`: `κ = 0` (all profiles with `P.Spec`, all
  velocity approximations with `VelocityApproximation.IsRegular`, all perturbations `W` and
  finite-rank parts `W₂` with the hypotheses on the strain, the jets and `W₂`).
  `FrozenProfile.Spec.jetDefect_eq_zero_of_split` is its corollary for `W = W₁ + Ŵ₂`, with the
  hypothesis on the jets replaced by the vanishing of the second derivatives of `W₁` at the
  origin.

## Relations

The defect `FrozenProfile.jetDefect` and the algebraic statement `FrozenProfile.jetDefect_eq_zero`
(the defect vanishes under the four identities) are in `Stability/ModifiedSystem.lean`. The
bilinear operator `velocityTerm` and `streamStrain` are defined in `Interfaces/Velocity.lean`, the
jets `PerturbationState.originJet` in `Interfaces/Perturbation.lean`, and
`FrozenProfile.poissonErrorTerm` and `FrozenProfile.localResidualRaw` in
`Interfaces/LocalResidual.lean`. The proofs use the second-order Leibniz rule at the origin
`Boussinesq.IsSmoothToBoundary.tendsto_partialDeriv_partialDeriv_mul` of PDEAtlas,
`FrozenProfile.Spec.velocityTerms_isBigO` (`FiniteRank/ModeJets.lean`),
`FrozenProfile.Spec.vanishesToOrder_poissonErrorRemainder` (`Stability/PoissonErrorSplit.lean`),
`FrozenProfile.Spec.residual_eq_localResidualRaw_add` (`Stability/ModifiedSystem.lean`) and
`strainAtOrigin_perturbation_omega` (`FiniteRank/JetEvolution.lean`).

`SplitHistory.IsSplit.isSplitState` (`Stability/SplitState.lean`) uses
`FrozenProfile.Spec.jetDefect_eq_zero_of_split`,
`FrozenProfile.Spec.streamStrain_perturbationStream` and
`PerturbationState.originJet_add_eq_of_tendsto`, with the vanishing jets of `W₁` from
`tendsto_iteratedFDeriv_finiteRankRemainder` (`FiniteRank/JetEvolution.lean`); the estimates of
the forcing read `κ = 0` from the split state (`IsSplitState.jetDefect`).
`Stability/NonlinearTables.lean` uses `FrozenProfile.Spec.isJetStream_poissonErrorStream`. For 3D
Euler, `EulerBlowup/Boundary/Stability/ForcingComparison.lean` uses
`FrozenProfile.Spec.jetDefect_eq_zero_of_jets`, `EulerBlowup/Boundary/Stability/ResidualJets.lean`
uses `PerturbationState.originJet_add_eq_of_tendsto`, and
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses
`FrozenProfile.Spec.isJetStream_poissonErrorStream`. The three jet identities
`originJet_velocityTerm`, `FrozenProfile.Spec.originJet_poissonErrorTerm` and
`FrozenProfile.Spec.originJet_localResidualRaw` are used only in this module.

## What stays open

The regularity of the velocity approximation at the origin is the hypothesis
`VelocityApproximation.IsRegular` here; for the data of the bundle it is proved
(`FiniteRankData.Spec.approximation`, `Stability/VelocityModes.lean`). That `W₁` has no
second-order jet at the origin and that `Ŵ₂` is `C³` up to the boundary and vanishes to second
order are hypotheses here; along a split they are proved in `FiniteRank/JetEvolution.lean` and
`Stability/SplitState.lean`. The jet identity is applied to the Poisson-error stream only: the
modified nonlinearity `FrozenProfile.modifiedNonlinearTerm` is defined with the jet
`U_x(0) D²W(0)`, so the identity for the combined stream is not needed.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics IncompressibleFlow PDE PDE.Common
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-! ### Limits of second derivatives of sums and products -/

section Calculus

variable {f g : ℝ^2 → ℝ}

private theorem tendsto_pp_add (hf : Boussinesq.IsSmoothToBoundary 2 f)
    (hg : Boussinesq.IsSmoothToBoundary 2 g) (a b : Fin 2) {A B : ℝ}
    (h1 : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A))
    (h2 : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 B)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x + g x))) (𝓝[upperHalfPlane] 0) (𝓝 (A + B)) :=
  (h1.add h2).congr' (eventuallyEq_nhdsWithin_of_eqOn
    (eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane hf.contDiffOn hg.contDiffOn b
      a).symm)

private theorem tendsto_pp_sub (hf : Boussinesq.IsSmoothToBoundary 2 f)
    (hg : Boussinesq.IsSmoothToBoundary 2 g) (a b : Fin 2) {A B : ℝ}
    (h1 : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A))
    (h2 : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 B)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x - g x))) (𝓝[upperHalfPlane] 0) (𝓝 (A - B)) :=
  (h1.sub h2).congr' (eventuallyEq_nhdsWithin_of_eqOn
    (eqOn_partialDeriv_partialDeriv_sub isOpen_upperHalfPlane hf.contDiffOn hg.contDiffOn b
      a).symm)

private theorem tendsto_pp_neg (a b : Fin 2) {A : ℝ}
    (h : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ -f x))) (𝓝[upperHalfPlane] 0) (𝓝 (-A)) := by
  rw [partialDeriv_neg_fun, partialDeriv_neg_fun]
  exact h.neg

private theorem tendsto_pp_const_mul (c : ℝ) (a b : Fin 2) {A : ℝ}
    (h : Tendsto (∂[b] (∂[a] f)) (𝓝[upperHalfPlane] 0) (𝓝 A)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ c * f x))) (𝓝[upperHalfPlane] 0) (𝓝 (c * A)) := by
  rw [partialDeriv_partialDeriv_const_mul]
  exact h.const_mul c

/-- The jets of a product `f g` with `f(0) = g(0) = 0`: only the cross terms survive. -/
private theorem tendsto_pp_mul_cross (hf : Boussinesq.IsSmoothToBoundary 2 f)
    (hg : Boussinesq.IsSmoothToBoundary 2 g) (a b : Fin 2) {fa fb ga gb : ℝ}
    (hf0 : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hfa : Tendsto (∂[a] f) (𝓝[upperHalfPlane] 0) (𝓝 fa))
    (hfb : Tendsto (∂[b] f) (𝓝[upperHalfPlane] 0) (𝓝 fb))
    (hg0 : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hga : Tendsto (∂[a] g) (𝓝[upperHalfPlane] 0) (𝓝 ga))
    (hgb : Tendsto (∂[b] g) (𝓝[upperHalfPlane] 0) (𝓝 gb)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x * g x))) (𝓝[upperHalfPlane] 0) (𝓝 (fa * gb + fb * ga)) := by
  obtain ⟨L, hL⟩ := hf.exists_tendsto [b, a] (by simp)
  obtain ⟨M, hM⟩ := hg.exists_tendsto [b, a] (by simp)
  have h := hf.tendsto_partialDeriv_partialDeriv_mul hg a b hf0 hfa hfb hL hg0 hga hgb hM
  simpa using h

/-- The jets of a product `f g` where `g` vanishes to second order:
`∂_b∂_a(fg)(0) = f(0) g_ab(0)`. -/
private theorem tendsto_pp_mul_value (hf : Boussinesq.IsSmoothToBoundary 2 f)
    (hg : Boussinesq.IsSmoothToBoundary 2 g) (a b : Fin 2) {f₀ gab : ℝ}
    (hf0 : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 f₀))
    (hg0 : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hga : Tendsto (∂[a] g) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hgb : Tendsto (∂[b] g) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hgab : Tendsto (∂[b] (∂[a] g)) (𝓝[upperHalfPlane] 0) (𝓝 gab)) :
    Tendsto (∂[b] (∂[a] (fun x ↦ f x * g x))) (𝓝[upperHalfPlane] 0) (𝓝 (f₀ * gab)) := by
  obtain ⟨L, hL⟩ := hf.exists_tendsto [b, a] (by simp)
  obtain ⟨fa, hfa⟩ := hf.exists_tendsto [a] (by simp)
  obtain ⟨fb, hfb⟩ := hf.exists_tendsto [b] (by simp)
  have h := hf.tendsto_partialDeriv_partialDeriv_mul hg a b hf0 hfa hfb hL hg0 hga hgb hgab
  simpa using h

end Calculus

/-! ### The jets of `B_op(u(ψ), G)` -/

/-- **The jet identity for the bilinear operator** after Part I (5.100b): for a stream function `ψ`
that is `C⁴` up to the boundary, odd in `x₁` and zero on the boundary, and a state `G` whose
components are `C³` up to the boundary with zero values and first derivatives at the origin,
`D²ᵢ B_op,i(u(ψ), G)(0) = u_x(0) D²ᵢGᵢ(0)` with `D² = (∂_xy, ∂_xy, ∂_xx)`. Proof: expand the
second derivatives of the products at the origin. The state `G` and its first derivatives vanish
there; the velocity of `ψ` vanishes there and its gradient is `diag(u_x(0), -u_x(0))`, because
`ψ` is odd in `x₁` and zero on the boundary. What remains in each component is
`u_x(0) D²ᵢGᵢ(0)`. -/
theorem originJet_velocityTerm {ψ : ℝ^2 → ℝ} (hψ : Boussinesq.IsJetStream ψ)
    {G : PerturbationState} (hG : ∀ j, Boussinesq.IsSmoothToBoundary 3 (G.component j))
    (hG0 : ∀ j, Tendsto (G.component j) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hG1 : ∀ j (a : Fin 2), Tendsto (∂[a] (G.component j)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (k : Fin 3) :
    (velocityTerm (streamVelocity ψ) (streamStrain ψ) G).originJet k =
      streamStrain ψ * G.originJet k := by
  set c := streamStrain ψ with hc
  have hH : ∀ x ∈ upperHalfPlane, {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x := fun x hx ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  -- the stream function and its velocity at the origin
  have sψ := hψ.smooth
  have s1 : Boussinesq.IsSmoothToBoundary 3 (∂[1] ψ) := sψ.partialDeriv 1
  have s0 : Boussinesq.IsSmoothToBoundary 3 (∂[0] ψ) := sψ.partialDeriv 0
  have su : Boussinesq.IsSmoothToBoundary 2 (fun x ↦ -(∂[1] ψ) x) := (s1.mono (by norm_num)).neg
  have sv : Boussinesq.IsSmoothToBoundary 2 (∂[0] ψ) := s0.mono (by norm_num)
  have sux : Boussinesq.IsSmoothToBoundary 2 (fun x ↦ -(∂[0] (∂[1] ψ)) x) :=
    (s1.partialDeriv 0).neg
  have suy : Boussinesq.IsSmoothToBoundary 2 (fun x ↦ -(∂[1] (∂[1] ψ)) x) :=
    (s1.partialDeriv 1).neg
  have svx : Boussinesq.IsSmoothToBoundary 2 (∂[0] (∂[0] ψ)) := s0.partialDeriv 0
  obtain ⟨m, hm⟩ := hψ.exists_tendsto [0, 1] (by simp)
  change Tendsto (∂[0] (∂[1] ψ)) _ _ at hm
  have hcm : c = -m := by
    rw [hc, streamStrain, mixedDerivAtOrigin, originLimit_eq_of_tendsto hm]
  have hm' : Tendsto (∂[1] (∂[0] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 m) :=
    hm.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (Boussinesq.eqOn_partialDeriv_comm (hψ.contDiffOn.mono
        Boussinesq.upperHalfPlane_subset_closed |>.of_le (by norm_num))).symm)
  have p1 : Tendsto (∂[1] ψ) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    hψ.tendsto_of_parity [1] (by simp) (by decide)
  have p11 : Tendsto (∂[1] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    hψ.tendsto_of_parity [1, 1] (by simp) (by decide)
  have u0 : Tendsto (fun x ↦ -(∂[1] ψ) x) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    simpa using p1.neg
  have u_0 : Tendsto (∂[0] (fun x ↦ -(∂[1] ψ) x)) (𝓝[upperHalfPlane] 0) (𝓝 c) := by
    rw [partialDeriv_neg_fun, hcm]
    exact hm.neg
  have u_1 : Tendsto (∂[1] (fun x ↦ -(∂[1] ψ) x)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    rw [partialDeriv_neg_fun]
    simpa using p11.neg
  have v0 : Tendsto (∂[0] ψ) (𝓝[upperHalfPlane] 0) (𝓝 0) := hψ.tendsto_x
  have v_0 : Tendsto (∂[0] (∂[0] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    hψ.tendsto_of_parity [0, 0] (by simp) (by decide)
  have v_1 : Tendsto (∂[1] (∂[0] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 (-c)) := by
    rw [hcm, neg_neg]
    exact hm'
  have ux0 : Tendsto (fun x ↦ -(∂[0] (∂[1] ψ)) x) (𝓝[upperHalfPlane] 0) (𝓝 c) := by
    rw [hcm]
    exact hm.neg
  have uy0 : Tendsto (fun x ↦ -(∂[1] (∂[1] ψ)) x) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    simpa using p11.neg
  -- the state
  have sG2 : ∀ j, Boussinesq.IsSmoothToBoundary 2 (G.component j) := fun j ↦
    (hG j).mono (by norm_num)
  have sGa : ∀ j (a : Fin 2), Boussinesq.IsSmoothToBoundary 2 (∂[a] (G.component j)) :=
    fun j a ↦ (hG j).partialDeriv a
  have jet : ∀ j (a b : Fin 2), ∃ L, Tendsto (∂[b] (∂[a] (G.component j)))
      (𝓝[upperHalfPlane] 0) (𝓝 L) := fun j a b ↦ (hG j).exists_tendsto [b, a] (by simp)
  have comm : ∀ j, ∀ {L : ℝ}, Tendsto (∂[0] (∂[1] (G.component j))) (𝓝[upperHalfPlane] 0)
      (𝓝 L) → Tendsto (∂[1] (∂[0] (G.component j))) (𝓝[upperHalfPlane] 0) (𝓝 L) :=
    fun j L h ↦ h.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (Boussinesq.eqOn_partialDeriv_comm ((sG2 j).contDiffOn)).symm)
  -- the components on the open half-plane
  have pw : ∀ (f : ℝ^2 → ℝ) (i : Fin 2), EqOn (partialDerivWithin i f {y | 0 ≤ y 1})
      (∂[i] f) upperHalfPlane := fun f i x hx ↦ PDE.partialDerivWithin_of_mem_nhds i (hH x hx)
  fin_cases k
  · -- the vorticity component, `∂_xy`
    change mixedDerivAtOrigin (velocityTerm (streamVelocity ψ) c G).omega =
      c * mixedDerivAtOrigin (G.component 0)
    obtain ⟨J, hJ⟩ := jet 0 1 0
    obtain ⟨J00, hJ00⟩ := jet 0 0 0
    obtain ⟨J11, hJ11⟩ := jet 0 1 1
    have hEq : EqOn (velocityTerm (streamVelocity ψ) c G).omega (fun x ↦
        -((-(∂[1] ψ) x) * (∂[0] (G.component 0)) x + (∂[0] ψ) x * (∂[1] (G.component 0)) x) +
          c * G.component 0 x) upperHalfPlane := fun x hx ↦ by
      obtain ⟨e0, e1, -, -, -⟩ := streamVelocity_eqOn ψ hx
      simp only [velocityTerm, transportTerm, pw _ 0 hx, pw _ 1 hx, e0, e1,
        PerturbationState.component_zero]
    have tA := tendsto_pp_mul_cross su (sGa 0 0) 1 0 u0 u_1 u_0 (hG1 0 0) (comm 0 hJ) hJ00
    have tB := tendsto_pp_mul_cross sv (sGa 0 1) 1 0 v0 v_1 v_0 (hG1 0 1) hJ11 hJ
    have tAB := tendsto_pp_neg 1 0 (tendsto_pp_add (su.mul (sGa 0 0)) (sv.mul (sGa 0 1)) 1 0 tA tB)
    have t := tendsto_pp_add ((su.mul (sGa 0 0)).add (sv.mul (sGa 0 1))).neg
      ((sG2 0).const_mul c) 1 0 tAB (tendsto_pp_const_mul c 1 0 hJ)
    rw [mixedDerivAtOrigin_congr hEq, mixedDerivAtOrigin, originLimit_eq_of_tendsto t,
      mixedDerivAtOrigin, originLimit_eq_of_tendsto hJ]
    ring
  · -- the `η` component, `∂_xy`
    change mixedDerivAtOrigin (velocityTerm (streamVelocity ψ) c G).eta =
      c * mixedDerivAtOrigin (G.component 1)
    obtain ⟨J, hJ⟩ := jet 1 1 0
    obtain ⟨J00, hJ00⟩ := jet 1 0 0
    obtain ⟨J11, hJ11⟩ := jet 1 1 1
    obtain ⟨K, hK⟩ := jet 2 1 0
    have hEq : EqOn (velocityTerm (streamVelocity ψ) c G).eta (fun x ↦
        -((-(∂[1] ψ) x) * (∂[0] (G.component 1)) x + (∂[0] ψ) x * (∂[1] (G.component 1)) x) +
          2 * c * G.component 1 x - (-(∂[0] (∂[1] ψ)) x) * G.component 1 x -
          (∂[0] (∂[0] ψ)) x * G.component 2 x) upperHalfPlane := fun x hx ↦ by
      obtain ⟨e0, e1, e2, -, e4⟩ := streamVelocity_eqOn ψ hx
      simp only [velocityTerm, transportTerm, pw _ 0 hx, pw _ 1 hx, e0, e1, e2, e4,
        PerturbationState.component_one, PerturbationState.component_two]
    have tA := tendsto_pp_mul_cross su (sGa 1 0) 1 0 u0 u_1 u_0 (hG1 1 0) (comm 1 hJ) hJ00
    have tB := tendsto_pp_mul_cross sv (sGa 1 1) 1 0 v0 v_1 v_0 (hG1 1 1) hJ11 hJ
    have sT := ((su.mul (sGa 1 0)).add (sv.mul (sGa 1 1))).neg
    have tT := tendsto_pp_neg 1 0 (tendsto_pp_add (su.mul (sGa 1 0)) (sv.mul (sGa 1 1)) 1 0 tA tB)
    have tS := tendsto_pp_const_mul (2 * c) 1 0 hJ
    have tU := tendsto_pp_mul_value sux (sG2 1) 1 0 ux0 (hG0 1) (hG1 1 1) (hG1 1 0) hJ
    have tV := tendsto_pp_mul_value svx (sG2 2) 1 0 v_0 (hG0 2) (hG1 2 1) (hG1 2 0) hK
    have t := tendsto_pp_sub ((sT.add ((sG2 1).const_mul (2 * c))).sub (sux.mul (sG2 1)))
      (svx.mul (sG2 2)) 1 0 (tendsto_pp_sub (sT.add ((sG2 1).const_mul (2 * c)))
        (sux.mul (sG2 1)) 1 0 (tendsto_pp_add sT ((sG2 1).const_mul (2 * c)) 1 0 tT tS) tU) tV
    rw [mixedDerivAtOrigin_congr hEq, mixedDerivAtOrigin, originLimit_eq_of_tendsto t,
      mixedDerivAtOrigin, originLimit_eq_of_tendsto hJ]
    ring
  · -- the `ξ` component, `∂_xx`
    change xxDerivAtOrigin (velocityTerm (streamVelocity ψ) c G).xi =
      c * xxDerivAtOrigin (G.component 2)
    obtain ⟨J, hJ⟩ := jet 2 0 0
    obtain ⟨K, hK⟩ := jet 2 1 0
    obtain ⟨M, hM⟩ := jet 1 0 0
    have hEq : EqOn (velocityTerm (streamVelocity ψ) c G).xi (fun x ↦
        -((-(∂[1] ψ) x) * (∂[0] (G.component 2)) x + (∂[0] ψ) x * (∂[1] (G.component 2)) x) +
          2 * c * G.component 2 x - (-(∂[1] (∂[1] ψ)) x) * G.component 1 x +
          (-(∂[0] (∂[1] ψ)) x) * G.component 2 x) upperHalfPlane := fun x hx ↦ by
      obtain ⟨e0, e1, e2, e3, -⟩ := streamVelocity_eqOn ψ hx
      simp only [velocityTerm, transportTerm, pw _ 0 hx, pw _ 1 hx, e0, e1, e2, e3,
        PerturbationState.component_one, PerturbationState.component_two]
    have tA := tendsto_pp_mul_cross su (sGa 2 0) 0 0 u0 u_0 u_0 (hG1 2 0) hJ hJ
    have tB := tendsto_pp_mul_cross sv (sGa 2 1) 0 0 v0 v_0 v_0 (hG1 2 1) hK hK
    have sT := ((su.mul (sGa 2 0)).add (sv.mul (sGa 2 1))).neg
    have tT := tendsto_pp_neg 0 0 (tendsto_pp_add (su.mul (sGa 2 0)) (sv.mul (sGa 2 1)) 0 0 tA tB)
    have tS := tendsto_pp_const_mul (2 * c) 0 0 hJ
    have tU := tendsto_pp_mul_value suy (sG2 1) 0 0 uy0 (hG0 1) (hG1 1 0) (hG1 1 0) hM
    have tV := tendsto_pp_mul_value sux (sG2 2) 0 0 ux0 (hG0 2) (hG1 2 0) (hG1 2 0) hJ
    have t := tendsto_pp_add ((sT.add ((sG2 2).const_mul (2 * c))).sub (suy.mul (sG2 1)))
      (sux.mul (sG2 2)) 0 0 (tendsto_pp_sub (sT.add ((sG2 2).const_mul (2 * c)))
        (suy.mul (sG2 1)) 0 0 (tendsto_pp_add sT ((sG2 2).const_mul (2 * c)) 0 0 tT tS) tU) tV
    rw [xxDerivAtOrigin_congr hEq, xxDerivAtOrigin, originLimit_eq_of_tendsto t,
      xxDerivAtOrigin, originLimit_eq_of_tendsto hJ]
    ring

/-! ### Regularity of the bilinear operator up to the boundary -/

/-- If the velocity quantities are `C²` up to the boundary and the state is `C³` up to the
boundary, the components of `B_op(U, G)` are `C²` up to the boundary. -/
theorem isSmoothToBoundary_velocityTerm {U : VelocityComponent → ℝ^2 → ℝ}
    (hU : ∀ f, Boussinesq.IsSmoothToBoundary 2 (U f)) (c : ℝ) {G : PerturbationState}
    (hG : ∀ j, Boussinesq.IsSmoothToBoundary 3 (G.component j)) (j : Fin 3) :
    Boussinesq.IsSmoothToBoundary 2 ((velocityTerm U c G).component j) := by
  have pw : ∀ (f : ℝ^2 → ℝ) (i : Fin 2), EqOn (partialDerivWithin i f {y | 0 ≤ y 1})
      (∂[i] f) upperHalfPlane := fun f i x hx ↦ PDE.partialDerivWithin_of_mem_nhds i
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)
  have sG2 : ∀ j, Boussinesq.IsSmoothToBoundary 2 (G.component j) := fun j ↦
    (hG j).mono (by norm_num)
  have tr : ∀ j, Boussinesq.IsSmoothToBoundary 2
      (fun x ↦ transportTerm (U .u) (U .v) (G.component j) x) := fun j ↦
    (((hU .u).mul ((hG j).partialDeriv 0)).add ((hU .v).mul ((hG j).partialDeriv 1))).congr
      fun x hx ↦ by simp only [transportTerm, pw _ 0 hx, pw _ 1 hx]
  fin_cases j
  · exact ((tr 0).neg.add ((sG2 0).const_mul c)).congr fun x _ ↦ rfl
  · exact ((((tr 1).neg.add ((sG2 1).const_mul (2 * c))).sub ((hU .ux).mul (sG2 1))).sub
      ((hU .vx).mul (sG2 2))).congr fun x _ ↦ rfl
  · exact ((((tr 2).neg.add ((sG2 2).const_mul (2 * c))).sub ((hU .uy).mul (sG2 1))).add
      ((hU .ux).mul (sG2 2))).congr fun x _ ↦ rfl

/-- The second derivatives at the origin of `f = g - h` on the open half-plane are those of `g`
when `h` is `C²` up to the boundary and `o(|x|²)`. -/
private theorem originLimit_pp_eq_of_sub {f g h : ℝ^2 → ℝ} (hg : Boussinesq.IsSmoothToBoundary 2 g)
    (hh : Boussinesq.IsSmoothToBoundary 2 h) (hfgh : EqOn f (fun x ↦ g x - h x) upperHalfPlane)
    (ho : h =o[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 2) (a b : Fin 2) :
    originLimit (∂[b] (∂[a] f)) = originLimit (∂[b] (∂[a] g)) := by
  obtain ⟨L, hL⟩ := hg.exists_tendsto [b, a] (by simp)
  change Tendsto (∂[b] (∂[a] g)) _ _ at hL
  have t := tendsto_pp_sub hg hh a b hL ((hh.tendsto_jets_of_isLittleO ho).2.2 a b)
  rw [sub_zero] at t
  have hU := isOpen_upperHalfPlane
  rw [originLimit_congr (eqOn_partialDeriv hU (eqOn_partialDeriv hU hfgh a) b),
    originLimit_eq_of_tendsto t, originLimit_eq_of_tendsto hL]

/-! ### The jets of a sum -/

namespace PerturbationState

/-- **The jets of the sum** `W₁ + W₂` are those of `W₂` when the second derivatives of `W₁` tend to
zero at the origin (the conclusion of `tendsto_iteratedFDeriv_finiteRankRemainder` for the energy
component) and `W₂` is `C²` up to the boundary: the hypothesis `hJ` of `jetDefect_eq_zero`.
Proof: a second partial derivative is bounded by the norm of the second derivative, so those of
`W₁` tend to zero at the origin; those of `W₂` converge; the jets are limits from the open
half-plane, and the limit of a sum is the sum of the limits. -/
theorem originJet_add_eq_of_tendsto {W₁ W₂ : PerturbationState}
    (hc : ∀ i, ContDiffOn ℝ 2 (W₁.component i) upperHalfPlane)
    (h₁ : ∀ i, Tendsto (iteratedFDeriv ℝ 2 (W₁.component i)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (h₂ : ∀ i, Boussinesq.IsSmoothToBoundary 2 (W₂.component i)) :
    (W₁ + W₂).originJet = W₂.originJet := by
  have key : ∀ (i : Fin 3) (a b : Fin 2), originLimit (∂[b] (∂[a] ((W₁ + W₂).component i))) =
      originLimit (∂[b] (∂[a] (W₂.component i))) := by
    intro i a b
    have t1 : Tendsto (∂[b] (∂[a] (W₁.component i))) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (h₁ i).norm)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [b, a]
        ((hc i).contDiffAt (isOpen_upperHalfPlane.mem_nhds hx))
      exact h
    obtain ⟨L, hL⟩ := (h₂ i).exists_tendsto [b, a] (by simp)
    change Tendsto (∂[b] (∂[a] (W₂.component i))) _ _ at hL
    have hsum := eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane (hc i)
      (h₂ i).contDiffOn b a
    have t := (t1.add hL).congr' (eventuallyEq_nhdsWithin_of_eqOn hsum.symm)
    rw [zero_add] at t
    rw [PerturbationState.add_component]
    exact (originLimit_eq_of_tendsto t).trans (originLimit_eq_of_tendsto hL).symm
  funext k
  fin_cases k
  · exact key 0 1 0
  · exact key 1 1 0
  · exact key 2 0 0

end PerturbationState

/-! ### The Poisson-error stream and `hεJ` -/

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- The stream function `ψ̄ - φ̄^N` of the Poisson error is `C⁴` up to the boundary, odd in `x₁` and
zero on the boundary. -/
theorem isJetStream_poissonErrorStream : Boussinesq.IsJetStream P.poissonErrorStream where
  contDiffOn := hP.poissonErrorStream_contDiffOn
  odd x hx := by
    have h1 := hP.stream.odd x (le_of_lt (show 0 < x 1 from hx))
    have h2 := hP.numericalStream_odd x (le_of_lt (show 0 < x 1 from hx))
    simp only [FrozenProfile.poissonErrorStream, h1, h2]
    ring
  boundary x hx := by
    have hxe : x = horizontalBoundaryPoint (x 0) := by
      ext i
      fin_cases i
      · simp
      · simpa using hx
    rw [hxe]
    simp only [FrozenProfile.poissonErrorStream, hP.stream.boundary,
      hP.numericalStream_boundary, sub_self]

/-- **`D²R_ε̄(0) = u_x(ε̄)(0) D²Ŵ₂(0)`**, the hypothesis `hεJ` of `jetDefect_eq_zero`, for a state
`W₂` whose components are `C³` up to the boundary with zero values and first derivatives at the
origin (Part I, Section 5.8, the term (a) before (5.100)). Proof: `originJet_velocityTerm` for
the stream function `ψ̄ - φ̄^N` of the Poisson error. -/
theorem originJet_poissonErrorTerm {W₂ : PerturbationState}
    (hW : ∀ j, Boussinesq.IsSmoothToBoundary 3 (W₂.component j))
    (h0 : ∀ j, Tendsto (W₂.component j) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (h1 : ∀ j (a : Fin 2), Tendsto (∂[a] (W₂.component j)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (k : Fin 3) :
    (P.poissonErrorTerm W₂).originJet k = streamStrain P.poissonErrorStream * W₂.originJet k :=
  originJet_velocityTerm hP.isJetStream_poissonErrorStream hW h0 h1 k

/-! ### The local residual and `hII` -/

/-- The components of the profile residual `F̄` are `C²` up to the boundary. -/
theorem isSmoothToBoundary_residual (j : Fin 3) :
    Boussinesq.IsSmoothToBoundary 2 (P.residual.component j) := by
  have sψ := hP.isJetStream.smooth
  have sω := hP.oddVorticity.smooth
  have sθ := hP.evenTemperature.smooth
  have s1 : Boussinesq.IsSmoothToBoundary 3 (∂[1] P.streamFunction) := sψ.partialDeriv 1
  have s0 : Boussinesq.IsSmoothToBoundary 3 (∂[0] P.streamFunction) := sψ.partialDeriv 0
  have sη : Boussinesq.IsSmoothToBoundary 3 (∂[0] P.temperature) := sθ.partialDeriv 0
  have sξ : Boussinesq.IsSmoothToBoundary 3 (∂[1] P.temperature) := sθ.partialDeriv 1
  have c0 := Boussinesq.IsSmoothToBoundary.coord (k := 2) 0
  have c1 := Boussinesq.IsSmoothToBoundary.coord (k := 2) 1
  have b0 : Boussinesq.IsSmoothToBoundary 2
      (fun x ↦ P.spatialRate * x 0 - (∂[1] P.streamFunction) x) :=
    (c0.const_mul _).sub (s1.mono (by norm_num))
  have b1 : Boussinesq.IsSmoothToBoundary 2
      (fun x ↦ P.spatialRate * x 1 + (∂[0] P.streamFunction) x) :=
    (c1.const_mul _).add (s0.mono (by norm_num))
  fin_cases j
  · refine ((((sω.mono (by norm_num)).const_mul P.vorticityRate).add (sη.mono (by norm_num))).sub
      ((b0.mul ((sω.partialDeriv 0).mono (by norm_num))).add
        (b1.mul ((sω.partialDeriv 1).mono (by norm_num))))).congr fun x hx ↦ ?_
    change _ = P.vorticityResidual x
    rw [FrozenProfile.Spec.vorticityResidual_eq hx, Boussinesq.rescaledVorticityTendency,
      Boussinesq.advectiveDerivative_rescaled_eq]
  · refine (((((Boussinesq.IsSmoothToBoundary.const
      (P.temperatureRate - P.spatialRate)).add (s1.partialDeriv 0)).mul
      (sη.mono (by norm_num))).sub ((s0.partialDeriv 0).mul (sξ.mono (by norm_num)))).sub
      ((b0.mul (sη.partialDeriv 0)).add (b1.mul (sη.partialDeriv 1)))).congr fun x hx ↦ ?_
    change _ = P.residual.eta x
    rw [hP.eqOn_residual_eta hx, Boussinesq.rescaledEtaTendency_eq]
  · refine (((((Boussinesq.IsSmoothToBoundary.const
      (P.temperatureRate - P.spatialRate)).sub (s0.partialDeriv 1)).mul
      (sξ.mono (by norm_num))).add ((s1.partialDeriv 1).mul (sη.mono (by norm_num)))).sub
      ((b0.mul (sξ.partialDeriv 0)).add (b1.mul (sξ.partialDeriv 1)))).congr fun x hx ↦ ?_
    change _ = P.residual.xi x
    rw [hP.eqOn_residual_xi hx, Boussinesq.rescaledXiTendency_eq]

/-- **The operator `B_op(U, W̄)` vanishes to third order** on the open half-plane at the origin
when the fields `U` in the places of `ũ, ṽ` are `O(|x|³)` and those in the places of
`ũ_x, ũ_y, ṽ_x` are `O(|x|²)` (`velocityTerms_isBigO`, with the derivatives within the closed
half-plane equal to the plain ones on the open half-plane). -/
theorem velocityTerm_isBigO {U : VelocityComponent → ℝ^2 → ℝ}
    (hu : VanishesToOrder 3 (U .u)) (hv : VanishesToOrder 3 (U .v))
    (hux : VanishesToOrder 2 (U .ux)) (huy : VanishesToOrder 2 (U .uy))
    (hvx : VanishesToOrder 2 (U .vx)) (j : Fin 3) :
    (velocityTerm U 0 P.state).component j =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 3 := by
  obtain ⟨Vω, Vη, Vξ⟩ := hP.velocityTerms_isBigO hu hv hux huy hvx
  have pw : ∀ (f : ℝ^2 → ℝ) (i : Fin 2), EqOn (partialDerivWithin i f {y | 0 ≤ y 1})
      (∂[i] f) upperHalfPlane := fun f i x hx ↦ PDE.partialDerivWithin_of_mem_nhds i
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)
  have e0 := eqOn_partialDeriv isOpen_upperHalfPlane P.state_eta_eqOn
  have e1 := eqOn_partialDeriv isOpen_upperHalfPlane P.state_xi_eqOn
  match j with
  | 0 =>
    refine Vω.neg_left.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x hx ↦ ?_)
      EventuallyEq.rfl
    simp only [PerturbationState.component_zero, velocityTerm, transportTerm, pw _ 0 hx,
      pw _ 1 hx, FrozenProfile.state, PerturbationState.ofScalars]
    ring
  | 1 =>
    refine Vη.neg_left.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x hx ↦ ?_)
      EventuallyEq.rfl
    simp only [PerturbationState.component_one, velocityTerm, transportTerm, pw _ 0 hx,
      pw _ 1 hx, e0 0 hx, e0 1 hx, P.state_eta_eqOn hx, P.state_xi_eqOn hx]
    ring
  | 2 =>
    refine Vξ.neg_left.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x hx ↦ ?_)
      EventuallyEq.rfl
    simp only [PerturbationState.component_two, velocityTerm, transportTerm, pw _ 0 hx,
      pw _ 1 hx, e1 0 hx, e1 1 hx, P.state_eta_eqOn hx, P.state_xi_eqOn hx]
    ring

/-- The remainder `B_op(u_A(ε̄₁), W̄)` of the residual vanishes to third order on the open
half-plane when the ranges of the velocity modes do. -/
private theorem velocityTerm_remainder_isBigO (A : VelocityApproximation)
    (hrange : ∀ i j, (P.modeRange A i).component j =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 3)
    (j : Fin 3) :
    (velocityTerm (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0
      P.state).component j =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 3 := by
  set ε₁ := P.poissonErrorRemainder
  set ψ₁ := P.poissonErrorRemainderStream
  have hD : IsDecayingVorticity ε₁ := hP.isDecayingVorticity_poissonErrorRemainder
  have hψ : IsHalfPlaneStream ε₁ ψ₁ := hP.isHalfPlaneStream_poissonErrorRemainder
  have h3 := hP.vanishesToOrder_poissonErrorRemainder
  have h2x := hP.vanishesToOrder_partialDerivWithin_poissonErrorRemainder
  have h2 : VanishesToOrder 2 ε₁ :=
    h3.trans ((isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3)).isBigO.mono nhdsWithin_le_nhds)
  have hV := hP.velocityTerm_isBigO
    (hψ.vanishesToOrder_strainFreeVelocity_u_of_decay hD h3)
    (hψ.vanishesToOrder_strainFreeVelocity_v_of_decay hD h3)
    (hψ.vanishesToOrder_strainFreeVelocity_ux_of_decay hD h2x)
    (hψ.vanishesToOrder_strainFreeVelocity_uy_of_decay hD h2x h2)
    (hψ.vanishesToOrder_strainFreeVelocity_vx_of_decay hD h2x) j
  -- the split `B_op(u_A, W̄) = B_op(ũ, W̄) - ∑ aᵢ F̄ᵢ`
  have hrem : A.remainder ε₁ ψ₁ = strainFreeVelocity ψ₁ - A.approx ε₁ := by
    funext f y
    rfl
  have hsplit : velocityTerm (A.remainder ε₁ ψ₁) 0 P.state =
      velocityTerm (strainFreeVelocity ψ₁) 0 P.state -
        ∑ i, A.functional i ε₁ • P.modeRange A i := by
    rw [P.sum_modeRange_eq, hrem]
    have h := velocityTerm_sub_left P.state (strainFreeVelocity ψ₁) (A.approx ε₁) 0 0
    rwa [sub_zero] at h
  have hmodes : (∑ i, A.functional i ε₁ • P.modeRange A i).component j =O[𝓝[upperHalfPlane] 0]
      fun x ↦ ‖x‖ ^ 3 := by
    rw [PerturbationState.sum_component]
    refine IsBigO.sum fun i _ ↦ ?_
    rw [PerturbationState.smul_component]
    exact (hrange i j).const_smul_left _
  rw [hsplit, PerturbationState.sub_component]
  exact hV.sub hmodes

/-- **`D²II(0) = D²F̄(0)`**, the hypothesis `hII` of `jetDefect_eq_zero` (the remark after Part I
(5.101)). The velocity approximation must provide exactly the two properties of
`VelocityApproximation.IsRegular`: the ranges `F̄ᵢ = B_op(modeᵢ, W̄)` of its modes vanish to third
order at the origin (Part I (4.55a), (4.55b); from it `originJet_modeRange_eq_zero` gives the
hypothesis `hrange` of `tendsto_iteratedFDeriv_finiteRankRemainder`), and its mode fields are
`C²` up to the boundary, so that the interior second derivatives of `B_op(u_A(ε̄₁), W̄)`
converge. The rest is the cubic vanishing of `ε̄₁` (Part II (C.19)) and the decaying-data
Biot-Savart law for its stream. Proof: on the open half-plane `F̄ = II + B_op(u_A(ε̄₁), W̄)`;
the second term is `C²` up to the boundary and `O(|x|³)` at the origin,
so its jets of order two vanish. -/
theorem originJet_localResidualRaw (A : VelocityApproximation) (hA : A.IsRegular P) :
    (P.localResidualRaw A).originJet = P.residual.originJet := by
  set ε₁ := P.poissonErrorRemainder
  set ψ₁ := P.poissonErrorRemainderStream
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  set T := velocityTerm (A.remainder ε₁ ψ₁) 0 P.state with hT
  -- `T` is `C²` up to the boundary
  have cψ : ContDiffOn ℝ 4 ψ₁ {x | 0 ≤ x 1} :=
    hP.poissonErrorStream_contDiffOn.add
      (contDiffOn_const.mul (contDiff_poissonCorrector.of_le (by simp)).contDiffOn)
  have d1 : ∀ i : Fin 2, ContDiffOn ℝ 3 (partialDerivWithin i ψ₁ {x | 0 ≤ x 1}) {x | 0 ≤ x 1} :=
    fun i ↦ cψ.partialDerivWithin i hHu (by norm_num)
  have d2 : ∀ i k : Fin 2, ContDiffOn ℝ 2 (partialDerivWithin k (partialDerivWithin i ψ₁
      {x | 0 ≤ x 1}) {x | 0 ≤ x 1}) {x | 0 ≤ x 1} :=
    fun i k ↦ (d1 i).partialDerivWithin k hHu (by norm_num)
  have hsfv : ∀ f, ContDiffOn ℝ 2 (strainFreeVelocity ψ₁ f) {x | 0 ≤ x 1} := by
    have c0 : ContDiffOn ℝ 2 (fun x : ℝ^2 ↦ x 0) {x | 0 ≤ x 1} :=
      (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffOn
    have c1 : ContDiffOn ℝ 2 (fun x : ℝ^2 ↦ x 1) {x | 0 ≤ x 1} :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffOn
    intro f
    cases f
    · exact ((d1 1).of_le (by norm_num)).neg.sub (contDiffOn_const.mul c0)
    · exact ((d1 0).of_le (by norm_num)).add (contDiffOn_const.mul c1)
    · exact (d2 1 0).neg.sub contDiffOn_const
    · exact (d2 1 1).neg
    · exact d2 0 0
  have happ : ∀ f, ContDiffOn ℝ 2 (A.approx ε₁ f) {x | 0 ≤ x 1} := fun f ↦ by
    have h : A.approx ε₁ f = fun x ↦ ∑ i, A.functional i ε₁ * A.mode i f x := rfl
    rw [h]
    exact ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (hA.mode_contDiffOn i f)
  have hTs : ∀ j, Boussinesq.IsSmoothToBoundary 2 (T.component j) :=
    isSmoothToBoundary_velocityTerm (fun f ↦ Boussinesq.IsSmoothToBoundary.of_contDiffOn
      ((hsfv f).sub (happ f))) 0 hP.isSmoothToBoundary_state
  have hTo : ∀ j, T.component j =o[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ 2 := fun j ↦
    (hP.velocityTerm_remainder_isBigO A hA.range_vanishes j).trans_isLittleO
      ((isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3)).mono nhdsWithin_le_nhds)
  have hres : ∀ j, EqOn ((P.localResidualRaw A).component j)
      (fun x ↦ P.residual.component j x - T.component j x) upperHalfPlane := fun j x hx ↦ by
    change _ = P.residual.component j x - T.component j x
    rw [hP.residual_eq_localResidualRaw_add A hP.streamStrain_poissonErrorRemainderStream hx j]
    ring
  have key := fun j ↦ originLimit_pp_eq_of_sub (hP.isSmoothToBoundary_residual j) (hTs j)
    (hres j) (hTo j)
  funext k
  fin_cases k
  · exact key 0 1 0
  · exact key 1 1 0
  · exact key 2 0 0

/-- **The jets of the range of a velocity mode vanish**, `D²F̄ᵢ(0) = 0`, for a velocity
approximation with `VelocityApproximation.IsRegular` (Part I (4.55b), mode by mode). So the
approximate solution of a velocity mode starts with no jets at the origin
(`SpaceTimeCertificates.originJet_solution_zero`). Proof: `F̄ᵢ = B_op(modeᵢ, W̄)` is `C²` up to
the boundary and `O(|x|³)` at the origin, so its second derivatives tend to zero on the open
half-plane. -/
theorem originJet_modeRange_eq_zero {A : VelocityApproximation} (hA : A.IsRegular P)
    (i : Fin A.rank) : (P.modeRange A i).originJet = 0 := by
  have hs : ∀ j, Boussinesq.IsSmoothToBoundary 2 ((P.modeRange A i).component j) := by
    rw [P.modeRange_eq_velocityTerm A i]
    exact isSmoothToBoundary_velocityTerm (fun f ↦ Boussinesq.IsSmoothToBoundary.of_contDiffOn
      (hA.mode_contDiffOn i f)) 0 hP.isSmoothToBoundary_state
  have hq : {x : ℝ^2 | 0 < x 0 ∧ 0 < x 1} ⊆ upperHalfPlane := fun _ hx ↦ hx.2
  have hz := fun j ↦ (hs j).tendsto_jets_of_isLittleO_quadrant
    (((hA.range_vanishes i j).mono (nhdsWithin_mono _ hq)).trans_isLittleO
      ((isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3)).mono nhdsWithin_le_nhds))
  funext k
  fin_cases k
  · exact originLimit_eq_of_tendsto ((hz 0).2.2 1 0)
  · exact originLimit_eq_of_tendsto ((hz 1).2.2 1 0)
  · exact originLimit_eq_of_tendsto ((hz 2).2.2 0 0)

/-! ### The strain of the full perturbation and the jets of `W₁` -/

/-- **The strain of the perturbation stream is `c_ω(ω - ω̄)`**, Part I (5.67) for the actual
perturbation, which gives (5.94) `c̄_ω + c_ω(ω) = c̄_ω^N + U_x(0)`: for a solution whose vorticity
slice is `C³`, odd and of bounded support, with its half-plane stream function `C²`. This is the
hypothesis `hs` of `jetDefect_eq_zero`. Proof: the perturbation stream is the stream of the
solution minus that of the profile, the strain is linear on stream functions that are `C²` up
to the boundary, and each of the two strains is the strain functional of its vorticity. -/
theorem streamStrain_perturbationStream {sol : VorticityStreamFields} {t ρ : ℝ}
    (hωt : ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hodd : IsTangentiallyOdd fun y ↦ sol.vorticity y t)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → sol.vorticity x t = 0)
    (hstream : IsHalfPlaneStream (fun y ↦ sol.vorticity y t) (fun y ↦ sol.streamFunction y t))
    (hψ : ContDiff ℝ 2 fun y ↦ sol.streamFunction y t) :
    streamStrain (perturbationStream P sol t) = strainAtOrigin (perturbation P sol t).omega := by
  rw [strainAtOrigin_perturbation_omega hP hωt hodd hsupp hstream hψ]
  have hsplit : perturbationStream P sol t = ∑ k : Fin 2,
      ![(1 : ℝ), -1] k • ![fun y ↦ sol.streamFunction y t, P.streamFunction] k := by
    funext y
    simp only [perturbationStream, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin 2)), ContDiffOn ℝ 2
      (![fun y ↦ sol.streamFunction y t, P.streamFunction] k) {x | 0 ≤ x 1} := by
    intro k _
    fin_cases k
    · exact hψ.contDiffOn
    · exact hP.streamFunction_regular.of_le (by norm_num)
  have h1 : streamStrain (fun y ↦ sol.streamFunction y t) = tangentialVelocityXAtOrigin sol t := by
    rw [Boussinesq.tangentialVelocityXAtOrigin_eq, streamStrain, mixedDerivAtOrigin]
    exact congrArg Neg.neg (originLimit_eq_of_tendsto
      (Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hψ [0, 1] (by norm_num)))
  obtain ⟨L, hL⟩ := hP.isJetStream.exists_tendsto [0, 1] (by simp)
  change Tendsto (∂[0] (∂[1] P.streamFunction)) _ _ at hL
  have h2 : streamStrain P.streamFunction = originLimit (P.velocityDeriv 0 0) := by
    rw [streamStrain, mixedDerivAtOrigin, originLimit_eq_of_tendsto hL,
      originLimit_congr FrozenProfile.Spec.velocityDeriv_zero_zero,
      originLimit_eq_of_tendsto hL.neg]
  rw [hsplit, streamStrain_sum_smul _ _ _ hc, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul, h1, h2]
  ring

/-! ### The vanishing of the near-origin defect -/

/-- **`κ = 0`** (Part I, Section 5.8) for a perturbation `W` with stream function `ψ` and a
finite-rank part `W₂`: if `u_x(0) = c_ω(W)` for `ψ` (`streamStrain_perturbationStream`), the jets of
`W` are those of `W₂`, `W₂` is `C³` up to the boundary and vanishes to second order, and the
velocity approximation is regular at the origin (`VelocityApproximation.IsRegular`: mode ranges
vanishing to third order, mode fields `C²` up to the boundary), then the jet defect of the modified
system (5.104) vanishes. Proof: `jetDefect_eq_zero` with its four identities, the last two from
`originJet_poissonErrorTerm` and `originJet_localResidualRaw`. -/
theorem jetDefect_eq_zero_of_jets (A : VelocityApproximation) {W W₂ : PerturbationState}
    {ψ : ℝ^2 → ℝ} (hs : streamStrain ψ = strainAtOrigin W.omega)
    (hJ : W.originJet = W₂.originJet)
    (hW₂ : ∀ j, Boussinesq.IsSmoothToBoundary 3 (W₂.component j))
    (h₂ : ∀ j, VanishesToOrder 2 (W₂.component j))
    (hA : A.IsRegular P) :
    P.jetDefect A W W₂ ψ = 0 := by
  have hjets : ∀ j, Tendsto (W₂.component j) (𝓝[upperHalfPlane] 0) (𝓝 0) ∧
      ∀ a, Tendsto (∂[a] (W₂.component j)) (𝓝[upperHalfPlane] 0) (𝓝 0) := fun j ↦
    Boussinesq.IsSmoothToBoundary.tendsto_jets_of_isLittleO_norm ((hW₂ j).mono (m := 1)
      (by norm_num))
      (((h₂ j).mono (nhdsWithin_mono _ upperHalfPlane_subset_closed)).trans_isLittleO
        ((isLittleO_norm_pow_norm_pow (by norm_num : 1 < 2)).mono nhdsWithin_le_nhds |>.congr_right
          (by simp)))
  exact P.jetDefect_eq_zero A W W₂ ψ hs hJ
    (hP.originJet_poissonErrorTerm hW₂ (fun j ↦ (hjets j).1) fun j ↦ (hjets j).2)
    (hP.originJet_localResidualRaw A hA)

/-- **`κ = 0` for the split `W = W₁ + Ŵ₂`** in the form of `modifiedSystem_eq`: as
`jetDefect_eq_zero_of_jets`, with the jets of `W` reduced to those of `Ŵ₂` by the vanishing of the
second derivatives of `W₁` at the origin (`tendsto_iteratedFDeriv_finiteRankRemainder`). Proof:
`jetDefect_eq_zero_of_jets` with `originJet_add_eq_of_tendsto`. -/
theorem jetDefect_eq_zero_of_split (A : VelocityApproximation) {W₁ W₂ : PerturbationState}
    {ψ : ℝ^2 → ℝ} (hs : streamStrain ψ = strainAtOrigin (W₁ + W₂).omega)
    (hc₁ : ∀ i, ContDiffOn ℝ 2 (W₁.component i) upperHalfPlane)
    (h₁ : ∀ i, Tendsto (iteratedFDeriv ℝ 2 (W₁.component i)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hW₂ : ∀ j, Boussinesq.IsSmoothToBoundary 3 (W₂.component j))
    (h₂ : ∀ j, VanishesToOrder 2 (W₂.component j))
    (hA : A.IsRegular P) :
    P.jetDefect A (W₁ + W₂) W₂ ψ = 0 :=
  hP.jetDefect_eq_zero_of_jets A hs
    (PerturbationState.originJet_add_eq_of_tendsto hc₁ h₁ fun i ↦ (hW₂ i).mono (by norm_num)) hW₂
    h₂ hA

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
