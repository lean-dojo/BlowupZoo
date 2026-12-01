/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchySourceAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.LevelBounds
public import Euler.Torus.Hierarchy.PhaseProfileEstimates
public import Euler.Torus.Hierarchy.SourceBounds
public import Euler.Torus.Phase.Source
public import Euler.Torus.Phase.WaveCompletion
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# The sources of a level: their phase average and the sum of their bounds

We average the source `H_p` of a level over the phase, for abstract operators on vector spaces.
`TorusEuler.HierarchyOperators.average_sourceBeforeMean_eq`: for `p ≤ P`, if the linear term,
`(Y_i·d)B_j` and `(B_i·d)Y_j` average to zero, `(B_i·d)B_j` equals its average and
`⟨(C_i·κ) ∂ₛY_j⟩ = ⟨divProduct i j⟩`, `⟨H_p⟩` is the sum over `i+j = p` of
`⟨(Y_i·d)Y_j⟩ + ⟨divProduct i j⟩ + (B_i·d)B_j`. `Euler.Torus.Hierarchy.TwistedSourceCancellation`
proves these hypotheses for twisted profiles, with `divProduct i j = (d·V_i)Y_j`.
`TorusEuler.HierarchyMeasuredLevels.ofProfiles_oscForcing` adds up the bounds of the terms of the
transverse source, and `Euler.Torus.Hierarchy.ConcreteRecurrence` uses it.

## Motivation

The proof of Theorem 5.6 of the paper (Section 5.5) treats the sources (5.25) to (5.28) of a
level in two steps of bookkeeping. For the mean equation it computes the phase average of
`H_p`: after the integration by parts (5.42) in the phase, it is a sum of three kinds of terms
over the pairs of levels `i + j = p`. For the transverse equation it adds the bounds of the
single terms of the source. What do these two steps use? This module carries them out for
abstract operators on real vector spaces, where only linearity and a few identities for the
phase average enter. The bounds of the levels that follow from them make the residual of each
new velocity in the proof of Theorem 1.1 small.

## The idea

At a fixed time and label, a divergence correction `C` and a profile `Y` are functions of the
phase with period one. If `∂ₛ(κ·C) = -div` and `C` has mean zero, an integration by parts over one
period gives `⟨(κ·C) ∂ₛY⟩ = ⟨div Y⟩`: the derivative in the phase passes from `Y` to the weight
`κ·C`. With `C = C_{i-1}` and `div = d·V_{i-1}` this is (5.42).

The source `H_p` is the linear term, plus the label advections `(Z_i·d)Z_j` with `i + j = p`, plus
the advections of the phase `(C_{i-1}·κ) ∂ₛY_j` with `i + j = p + 1` and `i ≥ 2`. In its phase
average the linear term drops out. In `(Z_i·d)Z_j`, with `Z = Y + B`, the two products of a mean
and an oscillation average to zero, and the product of two means is its own average. The
advections of the phase become `⟨(d·V_{i-1})Y_j⟩`, and the shift of the first index by one turns
their pairs into the pairs `i + j = p`. This gives the three sums of the mean source.

The source of the transverse equation is minus the centered `H_p` minus the advections of the
phase by the means. The triangle inequality over its finitely many terms adds the bounds of
the linear term, of the centered label advections and of the two kinds of advections of the
phase. The factor `λ^(3/2)` multiplies the advections of the phase only. A weight that depends on
time only can be moved to either factor of a product, because no derivative in time is taken.

## Main results

* **lemma** `TorusEuler.hierarchy_phaseMean_completion`: for functions `C`, `Y` of the phase with
  period one, `C` continuous with mean zero, `Y` with a continuous derivative, and a continuous
  function `divV` with `∂ₛ(κ·C) = -divV`: the phase mean of `(κ·C) ∂ₛY` equals that of `divV Y`.
  This is (5.42).
* **definition** `TorusEuler.HierarchyOperators.relayAtLevel`: the linear term
  `(∂ₜ + M)C_{p-1} + d𝗽_{p-1}` of the source of level `p`, with the second switching term
  subtracted at `p = 2`.
* **lemma** `TorusEuler.HierarchyOperators.average_sourceBeforeMean_eq`: for all operators and
  profiles and `p ≤ P`: if the linear term has average zero, the products `(Y_i·d)B_j` and
  `(B_i·d)Y_j` have average zero, `(B_i·d)B_j` equals its average, and the average of
  `(C_i·κ) ∂ₛY_j` is that of a given vector `divProduct i j`, then the average of `H_p` is the sum
  over `i + j = p` of `⟨(Y_i·d)Y_j⟩ + ⟨divProduct i j⟩ + (B_i·d)B_j`.
* **lemma** `TorusEuler.HierarchyOperators.centered_labelProduct_eq`: if `(B_i·d)B_j` equals its
  average, then `(Z_i·d)Z_j` minus its average is `f` minus its average, where
  `f = (Y_i·d)Y_j + (Y_i·d)B_j + (B_i·d)Y_j`.
* **lemma** `TorusEuler.HierarchyMeasuredLevels.ofProfiles_oscForcing`: for `2 ≤ p ≤ P`, if the
  linear term has average zero and the linear term, the centered label advections and the two
  kinds of advections of the phase of level `p` have their bounds with the constant `K L`, then
  the entry of the table of norms for the transverse source of level `p` is at most `K L` times
  the sum of these bounds.
* **lemma** `TorusEuler.hierarchy_fastAdvection_timeFactors` and
  `TorusEuler.hierarchy_slowAdvection_timeFactors`: for weights `r`, `q` that depend on time only,
  the advection of `q g` by `r z` is `r q` times the advection of `g` by `z`, for the phase and for
  each label direction.
* **lemma** `TorusEuler.hierarchy_phaseMean_apply_eq_zero`: a continuous linear map applied to a
  continuous function of the phase with mean zero has phase mean zero.

## Relations

The integration by parts is `TorusEuler.phaseMean_fastSource` (`Euler.Torus.Phase.Source`), with
`TorusEuler.waveCorrection_longitudinal_of_mean_zero` (`Euler.Torus.Phase.WaveCompletion`). The
source `TorusEuler.HierarchyOperators.sourceBeforeMean` and the three kinds of products are
defined in `Euler.Torus.Hierarchy.Cancellation`. The pairs `TorusEuler.hierarchyLevelPairs` and the
table `TorusEuler.HierarchyMeasuredLevels.ofProfiles` are in `Euler.Torus.Hierarchy.LevelBounds`.
The shift of the index is `TorusEuler.hierarchy_sum_fast_previous`.

`Euler.Torus.Hierarchy.TwistedSourceCancellation` proves the hypotheses of
`average_sourceBeforeMean_eq` for twisted profiles, with `hierarchy_phaseMean_completion` and
`hierarchy_phaseMean_apply_eq_zero`. `Euler.Torus.Hierarchy.ConcreteRecurrence` uses
`ofProfiles_oscForcing` for the clause `oscForcing` of `TorusEuler.HierarchyNormRecurrence`.
`Euler.Torus.Hierarchy.SlowInteractionEstimates` uses `centered_labelProduct_eq`, and
`Euler.Torus.Hierarchy.TwistedFastSourceBounds` and `Euler.Torus.Hierarchy.TwistedSlowSourceBounds`
use the two identities for the weights. `Euler.Torus.Terminal.HierarchyTime` and
`Euler.Torus.Terminal.HierarchyNonlinearTime` use the same results for the auxiliary theorem.

## What stays open

The module proves no bound for a single term. The four identities for the phase average in
`average_sourceBeforeMean_eq` and the four bounds in `ofProfiles_oscForcing` are hypotheses.
The first are proved in `Euler.Torus.Hierarchy.TwistedSourceCancellation`, the second in
`Euler.Torus.Hierarchy.PhysicalSourceTerms` and `Euler.Torus.Hierarchy.SelectedLinearEstimates`.
The identity (5.42) is stated here at one time and label; for profiles it is
`TorusEuler.HierarchyTwistedProfile.average_phaseAdv_complete`.
-/

@[expose] public section

open scoped InnerProductSpace ContDiff

namespace TorusEuler

section Indices

private theorem mem_hierarchyLevelPairs_iff {P d p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ hierarchyLevelPairs P d p ↔
      (d + 1 ≤ ij.1 ∧ ij.1 ≤ P + 1) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ P + 1) ∧
        ij.1 + ij.2 = p + d := by
  constructor
  · intro hij
    obtain ⟨hbox, hlevel⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hbox
    rw [Finset.mem_Icc] at hi hj
    unfold hierarchyAdvectionLevel at hlevel
    exact ⟨hi, hj, by omega⟩
  · rintro ⟨hi, hj, hsum⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr hj⟩, ?_⟩
    unfold hierarchyAdvectionLevel
    omega

/-- Integrating a completion interaction by parts moves its advecting
index back by one. This changes the fast diagonal to the slow diagonal
with exactly the same second index. For `p ≤ P` and every function `f` of two indices, the sum
of `f (i - 1) j` over the pairs of the advections of the phase of level `p` (`i ≥ 2`,
`i + j = p + 1`) equals the sum of `f i j` over the pairs of the label advections of level `p`
(`i + j = p`). -/
theorem hierarchy_sum_fast_previous {E : Type*} [AddCommMonoid E]
    {P p : ℕ} (hp : p ≤ P) (f : ℕ → ℕ → E) :
    (∑ ij ∈ hierarchyLevelPairs P 1 p, f (ij.1 - 1) ij.2) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p, f ij.1 ij.2 := by
  refine Finset.sum_bij' (fun ij _ => (ij.1 - 1, ij.2))
    (fun ij _ => (ij.1 + 1, ij.2)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    rw [mem_hierarchyLevelPairs_iff] at hij ⊢
    dsimp only
    omega
  · intro ij hij
    rw [mem_hierarchyLevelPairs_iff] at hij ⊢
    dsimp only
    omega
  · intro ij hij
    rw [mem_hierarchyLevelPairs_iff] at hij
    exact Prod.ext (by dsimp only; omega) rfl
  · intro ij _
    exact Prod.ext (Nat.add_sub_cancel _ _) rfl
  · intro ij _
    rfl

end Indices

section Phase

/-- The averaged completion term uses a label divergence and no fast
derivative. The longitudinal derivative condition is the component of
the curl completion equation along the phase covector.

Statement, at a fixed time and label: let `C` and `Y` be functions of the phase with period one,
`C` continuous with phase mean zero, `Y` differentiable with a continuous derivative `Ys`, and
let `divV` be continuous with `∂ₛ(κ·C) = -divV`. Then the phase mean of `(κ·C) Ys` equals the
phase mean of `divV Y`.

With `C = C_{i-1}`, `Y = Y_j` and `divV = d·V_{i-1}` this is (5.42) of the paper: no derivative in
the phase is left in the source of the mean. `average_phaseAdv_complete` applies it to
profiles. The proof identifies `κ·C` with minus the primitive with zero mean of `divV`
(`waveCorrection_longitudinal_of_mean_zero`) and integrates by parts over one period
(`phaseMean_fastSource`). -/
theorem hierarchy_phaseMean_completion (κ : Vec3) (C Y Ys : ℝ → Vec3) (divV : ℝ → ℝ)
    (hC : Continuous C) (hCper : Function.Periodic C 1) (hCmean : phaseMean C = 0)
    (hYper : Function.Periodic Y 1) (hY : ∀ s, HasDerivAt Y (Ys s) s)
    (hYs : Continuous Ys) (hdivV : Continuous divV)
    (hdiv : ∀ s, HasDerivAt (fun r => ⟪κ, C r⟫_ℝ) (-divV s) s) :
    phaseMean (fun s => ⟪κ, C s⟫_ℝ • Ys s) = phaseMean (fun s => divV s • Y s) := by
  simp only [real_inner_comm (C _) κ]
  exact phaseMean_fastSource κ C Y Ys divV hCper hYper hY hYs hdivV
    (fun s => by rw [real_inner_comm]; exact
      waveCorrection_longitudinal_of_mean_zero hdiv hdivV hC hCmean s)

/-- A fixed-label linear operation on a centered oscillation has
vanishing phase average. This applies to its advection of a mean. If `f` is a continuous
function of the phase with phase mean zero and `L` is a continuous linear map, then `L ∘ f` has
phase mean zero. In the source of the mean it gives that the products of one mean and one
oscillation have zero phase average. -/
theorem hierarchy_phaseMean_apply_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : Continuous f) (hm : phaseMean f = 0) :
    phaseMean (fun s => L (f s)) = 0 := by
  rw [phaseMean, L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 1),
    ← phaseMean, hm, map_zero]

end Phase

section TimeWeight

variable {T : Type*}

/-- The time weight of a fast product can be put on either profile.
The phase derivative differentiates the fixed-time slice. For functions `r`, `q` of time and
fields `κ`, `z`, `g` of time and of the point `(a, s)`, with `g` differentiable at each time:
`(κ·(r z)) ∂ₛ(q g) = (r q) ((κ·z) ∂ₛg)`. So in the estimate of an advection of the phase the weight
`1/γ` can be given to either factor, as in (5.39) of the paper.
`Euler.Torus.Hierarchy.TwistedFastSourceBounds` uses it. -/
theorem hierarchy_fastAdvection_timeFactors
    (r q : T → ℝ) (κ z g : T → Vec3 × ℝ → Vec3)
    (hg : ∀ t, Differentiable ℝ (g t)) :
    (fun t x => ⟪κ t x, r t • z t x⟫_ℝ •
      fderiv ℝ (fun y => q t • g t y) x (0, 1)) =
    fun t x => (r t * q t) •
      (⟪κ t x, z t x⟫_ℝ • fderiv ℝ (g t) x (0, 1)) := by
  funext t x
  rw [fderiv_fun_const_smul (hg t x)]
  simp only [inner_smul_right, _root_.smul_apply, smul_smul]
  ring_nf

/-- Time normalization also passes to either profile in each coframe
coordinate of the slow product. For functions `r`, `q` of time, a field `A` of linear maps and
fields `z`, `g`, with `g` differentiable at each time, the `i`-th term `(A (r z))_i ∂_i (q g)` of
the label advection equals `(r q) (A z)_i ∂_i g`, where `∂_i` is the derivative in the `i`-th
label direction. `Euler.Torus.Hierarchy.TwistedSlowSourceBounds` uses it to put the weight on
either factor of a label advection. -/
theorem hierarchy_slowAdvection_timeFactors
    (r q : T → ℝ) (A : T → Vec3 × ℝ → Vec3 →L[ℝ] Vec3)
    (z g : T → Vec3 × ℝ → Vec3) (i : Fin 3) (hg : ∀ t, Differentiable ℝ (g t)) :
    (fun t x => (A t x (r t • z t x)) i •
      fderiv ℝ (fun y => q t • g t y) x (coordinateDirection i, 0)) =
    fun t x => (r t * q t) •
      ((A t x (z t x)) i • fderiv ℝ (g t) x (coordinateDirection i, 0)) := by
  funext t x
  rw [fderiv_fun_const_smul (hg t x), map_smul]
  change (r t * (A t x (z t x)) i) •
      (q t • fderiv ℝ (g t) x (coordinateDirection i, 0)) = _
  simp only [smul_smul]
  ring_nf

end TimeWeight

section Source

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- The linear part of the retained source includes the removal of the
activation derivative at level two. For `p ≥ 2` it is `(∂ₜ + M)C_{p-1} + d𝗽_{p-1}`, the linear term
of the source `H_p` in (5.25) and (5.26) of the paper, with the vector `completionSwitch`
subtracted at `p = 2`. For the switched wave `V_1 = χ̃ A_1` this vector is `χ̃' C[A_1]`, and the
difference is `χ̃ ((∂ₜ + M)C[A_1] + d𝗽[A_1])`, the first term of (5.25). Lemma 5.5 of the paper
bounds this term by the level before. -/
def HierarchyOperators.relayAtLevel (A : HierarchyOperators E Q)
    (u : HierarchyProfiles E Q) (completionSwitch : E) (p : ℕ) : E :=
  A.material (u.C (p - 1)) + A.labelGrad (u.p (p - 1)) -
    (if p = 2 then completionSwitch else 0)

/-- Averaging the actual retained source gives the three slow sums in
Theorem 5.6. The fast average has already been integrated by parts
in `hcompletion`, while `hmixed` contains the two centered slow terms.

Statement: for all operators and profiles on real vector spaces, a level `p ≤ P` and a family
`divProduct i j` of vectors, suppose that the linear term `relayAtLevel` of level `p` has average
zero, that `(Y_i·d)B_j` and `(B_i·d)Y_j` have average zero for all `i`, `j`, that `(B_i·d)B_j`
equals its average, and that the average of `(C_i·κ) ∂ₛY_j` equals the average of
`divProduct i j`. Then the average of `H_p` (`sourceBeforeMean`) is the sum over the pairs
`i + j = p` of `⟨(Y_i·d)Y_j⟩ + ⟨divProduct i j⟩ + (B_i·d)B_j`.

With `divProduct i j = (d·V_i)Y_j` this is the display for the mean source in the proof of
Theorem 5.6 of the paper; `average_sourceBeforeMean_eq_slowProducts` proves the four hypotheses
for twisted profiles. The proof takes the average of each term of `H_p` and shifts the first
index of the advections of the phase with `hierarchy_sum_fast_previous`. -/
theorem HierarchyOperators.average_sourceBeforeMean_eq
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    {P p : ℕ} (hp : p ≤ P) (completionSwitch : E) (divProduct : ℕ → ℕ → E)
    (hrelay : A.average (A.relayAtLevel u completionSwitch p) = 0)
    (hmixed : ∀ i j,
      A.average (A.labelAdv (u.Y i) (u.B j)) = 0 ∧
      A.average (A.labelAdv (u.B i) (u.Y j)) = 0)
    (hmean : ∀ i j, A.average (A.labelAdv (u.B i) (u.B j)) =
      A.labelAdv (u.B i) (u.B j))
    (hcompletion : ∀ i j, A.average (A.phaseAdv (u.C i) (u.Y j)) =
      A.average (divProduct i j)) :
    A.average (A.sourceBeforeMean u P completionSwitch p) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p,
        (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) +
          A.average (divProduct ij.1 ij.2) + A.labelAdv (u.B ij.1) (u.B ij.2)) := by
  change A.average (A.relayAtLevel u completionSwitch p +
    (∑ ij ∈ hierarchyLevelPairs P 0 p, A.labelProduct u ij) +
    (∑ ij ∈ hierarchyLevelPairs P 1 p, A.completionPhaseProduct u ij)) = _
  simp only [map_add, map_sum, hrelay, zero_add, HierarchyOperators.completionPhaseProduct,
    hcompletion]
  rw [hierarchy_sum_fast_previous hp (fun i j => A.average (divProduct i j))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [HierarchyOperators.labelProduct, HierarchyProfiles.Z,
    map_add, LinearMap.add_apply, (hmixed _ _).1, (hmixed _ _).2, hmean, zero_add, add_zero]
  abel

private def centeredProfile (A : HierarchyOperators E Q) : E →ₗ[ℝ] E :=
  LinearMap.id - A.average

private theorem centeredProfile_apply (A : HierarchyOperators E Q) (f : E) :
    centeredProfile A f = f - A.average f := rfl

/-- Phase subtraction discards the mean–mean term before the time weight
is applied. Every remaining product has an oscillatory factor. If `(B_i·d)B_j` equals its
average, then `(Z_i·d)Z_j` minus its average equals `f` minus its average, where
`f = (Y_i·d)Y_j + (Y_i·d)B_j + (B_i·d)Y_j`. The bound for the centered label advections of the
transverse source starts from this formula (`amplitudeSeminorm_centered_labelProduct_le`). -/
theorem HierarchyOperators.centered_labelProduct_eq
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q) (i j : ℕ)
    (hmean : A.average (A.labelAdv (u.B i) (u.B j)) =
      A.labelAdv (u.B i) (u.B j)) :
    A.labelProduct u (i, j) - A.average (A.labelProduct u (i, j)) =
      let f := A.labelAdv (u.Y i) (u.Y j) + A.labelAdv (u.Y i) (u.B j) +
        A.labelAdv (u.B i) (u.Y j)
      f - A.average f := by
  simp only [HierarchyOperators.labelProduct, HierarchyProfiles.Z, map_add,
    LinearMap.add_apply, hmean]
  abel

private theorem hierarchy_seminorm_finset_le {I : Type*}
    (N : Seminorm ℝ E) (s : Finset I) (F : I → E) (b : I → ℝ)
    (hb : ∀ i ∈ s, N (F i) ≤ b i) :
    N (∑ i ∈ s, F i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add N _ _).trans (add_le_add
      (hb _ (Finset.mem_insert_self _ _)) (ih fun j hj => hb _ (Finset.mem_insert_of_mem hj)))

/-- The weighted source bound in the measured recurrence. One
centered slow term and two fast terms occur at each selected pair.
The extra phase-frequency factor applies to the fast terms alone.

Statement: let `2 ≤ p ≤ P`, let `s` be the table `HierarchyMeasuredLevels.ofProfiles` of the norms
of the profiles `u`, and suppose that the linear term of level `p` has average zero. Suppose
that the seminorm `weighted n` of the linear term is at most `K * L * freq⁻¹` times
`s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)`; that of each centered label advection
`(Z_i·d)Z_j` with `i + j = p` at most `K * L * (s.Z (n + 1) i * s.Z (n + 1) j)`; and those of the
centered `(C_{i-1}·κ) ∂ₛY_j` and of `(B_i·κ) ∂ₛY_j` with `i + j = p + 1` at most
`K * L * freq ^ (3/2)` times `s.completion n (i - 1) * s.Y (n + 1) j` and
`s.mean n i * s.Y (n + 1) j`. Then the entry `s.oscSource n p` is at most the sum of these bounds
over the terms of the source.

This is the clause `oscForcing` of `HierarchyNormRecurrence`: the bound for the transverse
source `f_p + f_p^S` in the proof of Theorem 5.6 of the paper.
`FiniteHierarchySolvers.construct_normRecurrence_from_terms` uses it. The proof writes the
source as minus the centered `H_p` minus the advections of the phase by the means, and applies
the triangle inequality to the finite sums. -/
theorem HierarchyMeasuredLevels.ofProfiles_oscForcing
    (A : HierarchyOperators E Q) (u : HierarchyProfiles E Q)
    {P p : ℕ} (hp : p ∈ Finset.Icc 2 P) (n : ℕ)
    (completionSwitch parentResidual : E) {freq L K : ℝ} (hf : 0 ≤ freq)
    (unweighted weighted : ℕ → Seminorm ℝ E) (pressureWeighted : ℕ → Q → ℝ)
    (hq : ∀ m a, 0 ≤ pressureWeighted m a)
    (hrelayMean : A.average (A.relayAtLevel u completionSwitch p) = 0) :
    let s := HierarchyMeasuredLevels.ofProfiles A u P completionSwitch parentResidual freq hf
      (fun m => unweighted m) (fun m => weighted m) pressureWeighted
      (fun m => apply_nonneg (unweighted m)) (fun m => apply_nonneg (weighted m)) hq
    (weighted n (A.relayAtLevel u completionSwitch p) ≤ K * L *
      (freq ^ (-1 : ℝ) * (s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)))) →
    (∀ ij ∈ hierarchyLevelPairs P 0 p,
      weighted n (A.labelProduct u ij - A.average (A.labelProduct u ij)) ≤
        K * L * (s.Z (n + 1) ij.1 * s.Z (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 1 p,
      weighted n (A.completionPhaseProduct u ij - A.average (A.completionPhaseProduct u ij)) ≤
        (K * L * freq ^ (3 / 2 : ℝ)) * (s.completion n (ij.1 - 1) * s.Y (n + 1) ij.2)) →
    (∀ ij ∈ hierarchyLevelPairs P 1 p,
      weighted n (A.meanPhaseProduct u ij) ≤
        (K * L * freq ^ (3 / 2 : ℝ)) * (s.mean n ij.1 * s.Y (n + 1) ij.2)) →
    s.oscSource n p ≤ K * L *
      (freq ^ (-1 : ℝ) * (s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)) +
      (∑ ij ∈ hierarchyLevelPairs P 0 p, s.Z (n + 1) ij.1 * s.Z (n + 1) ij.2) +
      freq ^ (3 / 2 : ℝ) * (∑ ij ∈ hierarchyLevelPairs P 1 p,
        (s.completion n (ij.1 - 1) * s.Y (n + 1) ij.2 +
          s.mean n ij.1 * s.Y (n + 1) ij.2))) := by
  dsimp only
  intro hrelay hslow hfast hmean
  let N := weighted n
  have hp₁ : p ≠ 1 := by have h := (Finset.mem_Icc.mp hp).1; omega
  change (if p = 1 then 0 else N
    (-(A.sourceBeforeMean u P completionSwitch p -
      A.average (A.sourceBeforeMean u P completionSwitch p)) -
      hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u))) ≤ _
  rw [ite_eq_right hp₁, sub_eq_add_neg, ← neg_add, map_neg_eq_map]
  change N ((centeredProfile A)
    (A.relayAtLevel u completionSwitch p +
      (∑ ij ∈ hierarchyLevelPairs P 0 p, A.labelProduct u ij) +
      (∑ ij ∈ hierarchyLevelPairs P 1 p, A.completionPhaseProduct u ij)) +
    (∑ ij ∈ hierarchyLevelPairs P 1 p, A.meanPhaseProduct u ij)) ≤ _
  simp only [map_add, map_sum, centeredProfile_apply, hrelayMean, sub_zero]
  rw [add_assoc (A.relayAtLevel u completionSwitch p + _), ← Finset.sum_add_distrib]
  conv_rhs => rw [mul_add, mul_add]
  apply (map_add_le_add N _ _).trans
  apply add_le_add
  · rw [Finset.mul_sum]
    exact (map_add_le_add N _ _).trans
      (add_le_add hrelay (hierarchy_seminorm_finset_le N _ _ _ hslow))
  · rw [← mul_assoc, Finset.mul_sum]
    apply hierarchy_seminorm_finset_le
    intro ij hij
    rw [mul_add]
    exact (map_add_le_add N _ _).trans (add_le_add (hfast ij hij) (hmean ij hij))

end Source

end TorusEuler
