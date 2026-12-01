/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalHierarchySourceTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.HierarchyNonlinearTime
public import Euler.Torus.Terminal.HierarchyTime

/-!
# The terms of the sources and of the remainder of the expansion, in the time norms

The source terms of the expansion are bounded in the time norms, the mean sources at the time order
`q - 1`. `TorusEuler.HierarchyTwistedProfile.actualMixedMeasuredLevels_sourceTermBounds`: if the
scaled rows of the inverse flow gradient and the scaled wave vector are below their caps and the
relay term and the residual are bounded, `HierarchySourceTermBounds` holds with the constant
`K * L`. The oscillatory profiles must vanish before `t₀`, with `γ ≤ 1`, and the phase average of
the source must have its formula. `Euler.Torus.Terminal.SelectedHierarchyTime` feeds it to the
recurrence between the levels.

## Motivation

The induction over the levels in Theorem 5.6 of the paper needs a bound for each term of the
sources of level `p` ((5.27) and (5.28)) and for each product of the remainder (5.30), in terms
of the norms of the profiles of lower levels. Section 2 of the auxiliary note states, in the
paragraph on the sources and the expansion, that these bounds hold in the norms `J_q` with
time derivatives, when the sources of the means and the residual of the parent are measured in
`J_{q-1}`. Which norm goes on which factor, and with which constants? This module derives the
bounds term by term from the estimates for the advections. They are the input of the
recurrence between the levels in the proof of the auxiliary theorem on terminal smoothness.

## The idea

Every quadratic term is an advection in the labels, a divergence form, or an advection of the
phase, and each has its bound in the time norms with a free choice of the factor that carries
the weight `1/γ` of the seed. For the sources of the means all norms are unweighted and of
time order `q - 1`. An oscillatory profile vanishes before the activation time and `γ ≤ 1`, so
its unweighted norm is at most its weighted norm, and a norm of time order `q - 1` is at most
the norm of order `q`. Hence the table of norms of order `q` bounds these terms. For the
sources of the transverse equation the norms are weighted and of time order `q`, and only the
oscillating part of each product enters. The constants are fixed by two conditions on the
coefficients: the scaled rows of the inverse flow gradient are below a cap that fits into
`K L`, and the scaled wave vector is below `K L λ^(3/2)`. The linear part of the source, the
relay term, and the residual of the parent are taken with their bounds as hypotheses.

## Main results

* **lemma** `HierarchyTwistedProfile.actualMixedMeasuredLevels_sourceTermBounds`: for a family of
  profiles whose oscillatory parts vanish before `t₀`, with `γ ≤ 1`, an inverse flow gradient
  and means that do not depend on the phase, the two conditions on the coefficients at the
  orders up to `H`, the identity for the phase average of the source before the mean, a relay
  term of zero phase average with its bound, and the bound `K L λ^(-5/2)` for the residual in
  `J_{q-1}`: the record `HierarchySourceTermBounds` holds for the table of norms
  `HierarchyMeasuredLevels.ofProfilesWithMeanForce`, with the constant `K L`.
* **lemma** `HierarchyTwistedProfile.actualMixedMeasuredLevels_tailNonlinearBounds`: under the
  conditions on the coefficients at one order `n`, the three kinds of products of the remainder
  are bounded in the unweighted `J_q` at the order `n` by `K L`, or `K L λ^(3/2)` for an
  advection of the phase, times the product of two entries of the table.

## Relations

The estimates for the advections are those of `Euler.Torus.Terminal.HierarchyNonlinearTime`
(`timeJetSeminorm_unweighted_labelAdv_le`,
`timeJetSeminorm_unweighted_slowLabelDivergenceProduct_le`,
`timeJetSeminorm_unweighted_phaseAdv_le`, `timeJetSeminorm_centered_labelProduct_le`,
`timeJetSeminorm_amplitude_centered_phaseAdv_le`, `timeJetSeminorm_amplitude_phaseAdv_le`), with
`timeJetSeminorm_average_le` and `timeJetSeminorm_le_amplitude_of_inactive` of
`Euler.Torus.Terminal.HierarchyLinearTime`. The table of norms is defined in
`Euler.Torus.Terminal.HierarchyTime`, and the record `TorusEuler.HierarchySourceTermBounds` in
`Euler.Torus.Hierarchy.ConcreteRecurrence`. Both lemmas are used in
`Euler.Torus.Terminal.SelectedHierarchyTime`: the first feeds
`FiniteHierarchySolvers.construct_normRecurrence_withMeanForce`, the second
`FiniteHierarchySolvers.remainder_withMeanForce`.

## What stays open

The following are hypotheses: the bounds for the coefficients
(`Euler.Torus.Terminal.ScheduledSourceCoefficients`), the bound for the residual of the parent
(`InductiveEulerStage.OnSlab.residualProfile_unweighted_timeJetSeminorm_le`), the bound for the
relay term (`Euler.Torus.Terminal.SelectedRelayTime`), and the algebraic identity for the phase
average of the source, which holds for the profiles that the expansion builds. The time order
`q - 1` is a natural number: for `q = 0` it is `0`, and the sources of the means are then
measured at the same time order as the means. The note uses the bounds for `q ≥ 1`.
-/

@[expose] public section

open Set Finset

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "Q²(" n ")" => hierarchyQuadraticConstant (Fin 4) n ^ (2 : ℕ)

private theorem time_source_product_le {c d x a y b : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ y) (hyb : y ≤ b) :
    c * x * y ≤ d * (a * b) := by
  rw [mul_assoc]
  exact mul_le_mul hcd (mul_le_mul hxa hyb hy (hx.trans hxa))
    (mul_nonneg hx hy) (hc.trans hcd)

set_option maxHeartbeats 2500000 in
/-- The mixed recurrence uses the original exact source identities, with
the retained mean force measured at time order q−1 and the oscillatory
force measured at time order q. Let `u` be a family of profiles over the operators built from
`G`, `M` and `κ`, with `G` independent of the phase, whose profiles `V_p` and `C_p` vanish before
`t₀`, and let `γ ≤ 1` be continuous and positive on `[t₀, T]`. Let `U` and `W` be the unweighted
and the weighted time norms of order `q`, and `Uf` the unweighted time norm of order `q - 1`.
Assume, for the orders `n` with `n + 1 ≤ H`: the scaled rows of `G` have unweighted time norm at
most `rowCap n` with `2 * (3 * Q(n)² * rowCap n) ≤ K * L`, and `2 * Q(n)²` times the unweighted
time norm of the scaled wave vector is at most `K * L * freq ^ (3 / 2)`. Assume also that the
means equal their phase averages, the identity for the phase average of the source before the
mean at the levels `2` to `P`, that the relay term has zero phase average and its bound in `W`,
and the bound `K * L * freq ^ (-5 / 2)` for the residual in `Uf`. Then `HierarchySourceTermBounds`
holds for the table `HierarchyMeasuredLevels.ofProfilesWithMeanForce`: the three kinds of terms
of the mean source are bounded in `Uf`, and the oscillating parts of the three kinds of terms of
the transverse source in `W`, by `K * L`, times `freq ^ (3 / 2)` for an advection of the phase,
times a product of two entries of the table at the orders `n` or `n + 1`. This is the input on
the sources of the recurrence between the levels in the time norms. The proof applies to each
term the estimate for its advection, with the weight on an oscillatory factor. -/
theorem actualMixedMeasuredLevels_sourceTermBounds (hT : 0 < T) (q : ℕ) (G M : MP) (κ : VP)
    (u : HierarchyProfiles VP SP) (P H : ℕ) (completionSwitch residual : VP)
    {freq L K : ℝ} (hf : 0 ≤ freq) (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (hh : h ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hGphase : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hVzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.V p).val.val.val (t,x) = 0)
    (hCzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.C p).val.val.val (t,x) = 0)
    (rowCap : ℕ → ℝ)
    (hrow : ∀ n, n + 1 ≤ H → ∀ i : Fin 3, timeJetSeminorm hT q
      (unweightedSeminorm False ℓ h n hT) (scaledCoframeRowProfile ℓ G i) ≤ rowCap n)
    (hRowCap : ∀ n, n + 1 ≤ H → 2 * (3 * Q²(n) * rowCap n) ≤ K * L)
    (hFastCap : ∀ n, n + 1 ≤ H →
      (2 * Q²(n)) * timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
        (scaledPhaseCoefficientProfile h κ) ≤ K * L * freq ^ (3 / 2 : ℝ)) :
    let A := twistedHierarchyOperators hT G M κ
    let U : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
    let Uf : ℕ → Seminorm ℝ VP := fun n => timeJetSeminorm hT (q - 1) (unweightedSeminorm False ℓ h n hT)
    let W : ℕ → Seminorm ℝ VP := fun n =>
      timeJetSeminorm hT q (amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγpos)
    let Wp : ℕ → Seminorm ℝ SP := fun n =>
      timeJetSeminorm hT q (amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγpos)
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce A u P completionSwitch residual freq hf U Uf W Wp
    let divProduct := fun i j => slowLabelDivergenceProduct hT G (u.V i) (u.Y j)
    (∀ i, A.average (u.B i) = u.B i) →
    (∀ p ∈ Finset.Icc 2 P, A.average (A.sourceBeforeMean u P completionSwitch p) =
      ∑ ij ∈ hierarchyLevelPairs P 0 p,
        (A.average (A.labelAdv (u.Y ij.1) (u.Y ij.2)) + A.average (divProduct ij.1 ij.2) +
          A.labelAdv (u.B ij.1) (u.B ij.2))) →
    (∀ p ∈ Finset.Icc 2 P, A.average (A.relayAtLevel u completionSwitch p) = 0) →
    (∀ n, n + 1 ≤ H → Uf n residual ≤ K * L * freq ^ hierarchyMeanExponent 2) →
    (∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
      W n (A.relayAtLevel u completionSwitch p) ≤ K * L *
        (freq ^ (-1 : ℝ) * (s.osc (n+1) (p-1) + s.oscSource (n+1) (p-1)))) →
    HierarchySourceTermBounds A u completionSwitch residual divProduct Uf W s freq L K P H (some L) := by
  intro A U Uf W Wp s divProduct hB hExact hCentered hResidual hRelay
  have hYzero (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hl : t < t₀) (x : Vec3 × ℝ) :
      (u.Y i).val.val.val (t,x) = 0 := by
    change (u.V i).val.val.val (t,x) + (u.C (i-1)).val.val.val (t,x) = 0
    rw [hVzero i t ht hl x, hCzero (i-1) t ht hl x, add_zero]
  have hTime (n : ℕ) (f : VP) : Uf n f ≤ U n f :=
    timeJetSeminorm_mono hT (Nat.sub_le q 1) _ f
  have hSlow₀ (n : ℕ) (hn : n + 1 ≤ H) : 0 ≤ 3 * Q²(n) * rowCap n :=
    mul_nonneg (by positivity) ((apply_nonneg _ _).trans (hrow n hn 0))
  have hSlow (n : ℕ) (hn : n + 1 ≤ H) : 3 * Q²(n) * rowCap n ≤ K * L :=
    (le_mul_of_one_le_left (hSlow₀ n hn) (by norm_num)).trans (hRowCap n hn)
  have hrowForce (n : ℕ) (hn : n+1 ≤ H) (i : Fin 3) :
      timeJetSeminorm hT (q-1) (unweightedSeminorm False ℓ h n hT)
        (scaledCoframeRowProfile ℓ G i) ≤ rowCap n :=
    (timeJetSeminorm_mono hT (Nat.sub_le q 1) _ _).trans (hrow n hn i)
  have hYforce (n i : ℕ) : Uf n (u.Y i) ≤ W n (u.Y i) :=
    (hTime n _).trans (timeJetSeminorm_le_amplitude_of_inactive hT q False ℓ h n
      ht₀ htT γ hγ hγpos hγle _ (hYzero i))
  have hVforce (n i : ℕ) : Uf n (u.V i) ≤ s.osc n i := by
    refine ((hTime n _).trans (timeJetSeminorm_le_amplitude_of_inactive hT q False ℓ h n
      ht₀ htT γ hγ hγpos hγle _ (hVzero i))).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg hf (apply_nonneg (Wp n) _))
  have hYForceHere (n i : ℕ) : Uf n (u.Y i) ≤ W (n+1) (u.Y i) :=
    (timeJetSeminorm_unweighted_mono_order hT (q-1) ℓ h (Nat.le_succ n) _).trans (hYforce (n+1) i)
  have hMeanForceHere (n i : ℕ) : Uf n (u.B i) ≤ U (n+1) (u.B i) :=
    (timeJetSeminorm_unweighted_mono_order hT (q-1) ℓ h (Nat.le_succ n) _).trans (hTime (n+1) _)
  have hAverage (n : ℕ) (f : VP) : Uf n (A.average f) ≤ Uf n f :=
    timeJetSeminorm_average_le hT (q-1) ℓ h n G M κ f (Subset.rfl : Icc 0 T ⊆ Icc 0 T)
      (fun _ => 1) (C := 1) (by simp)
  refine ⟨hExact, hCentered, ?_, ?_, ?_, hResidual, hRelay, ?_, ?_, ?_⟩
  -- mean source: the phase average of `(Y_i·𝐝) Y_j`, at the time order `q - 1`
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (hAverage n _).trans ((timeJetSeminorm_unweighted_labelAdv_le hT (q-1) G M κ
      (u.Y i) (u.Y j) ℓ h hℓ n (hrowForce n hn)).trans ?_)
    exact time_source_product_le (hSlow₀ n hn) (hSlow n hn) (apply_nonneg _ _)
      (hYForceHere n i) (apply_nonneg _ _) (hYforce (n+1) j)
  -- mean source: the phase average of the divergence form `(𝐝·V_i) Y_j`
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (hAverage n _).trans ((timeJetSeminorm_unweighted_slowLabelDivergenceProduct_le
      hT (q-1) G (u.V i) (u.Y j) ℓ h hℓ n (hrowForce n hn)).trans ?_)
    exact time_source_product_le (hSlow₀ n hn) (hSlow n hn) (apply_nonneg _ _)
      (hVforce (n+1) i) (apply_nonneg _ _) (hYForceHere n j)
  -- mean source: the product of two means `(B_i·𝐝) B_j`
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (timeJetSeminorm_unweighted_labelAdv_le hT (q-1) G M κ (u.B i) (u.B j)
      ℓ h hℓ n (hrowForce n hn)).trans ?_
    exact time_source_product_le (hSlow₀ n hn) (hSlow n hn) (apply_nonneg _ _)
      (hMeanForceHere n i) (apply_nonneg _ _) (hTime (n+1) _)
  -- transverse source: the oscillating part of `(Z_i·𝐝) Z_j`, weighted, at the time order `q`
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (timeJetSeminorm_centered_labelProduct_le ht₀ htT γ hγ hγpos hT q G M κ
      ℓ h hℓ n (hrow n hn) u i j hγle (hYzero j)
      (average_labelAdv_independent_independent hT G M κ _ _ hGphase (hB i) (hB j))).trans ?_
    exact mul_le_mul_of_nonneg_right (hRowCap n hn)
      (mul_nonneg (s.nonneg _ _).2.2.2.2.2.2 (s.nonneg _ _).2.2.2.2.2.2)
  -- transverse source: the oscillating part of the advection of the phase by a correction
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (timeJetSeminorm_amplitude_centered_phaseAdv_le ht₀ htT γ hγ hγpos hT q G M
      κ (u.C (i-1)) (u.Y j) ℓ h hh n hγle (hCzero (i-1))).trans ?_
    exact time_source_product_le (by positivity) (hFastCap n hn)
      (apply_nonneg _ _) le_rfl (apply_nonneg _ _) le_rfl
  -- transverse source: the advection of the phase by a mean
  · rintro n hn _ _ ⟨i,j⟩ _
    refine (timeJetSeminorm_amplitude_phaseAdv_le ht₀ htT γ hγ hγpos hT q G M
      κ (u.B i) (u.Y j) ℓ h hh n).trans ?_
    have hc : Q²(n) * timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
          (scaledPhaseCoefficientProfile h κ) ≤ K * L * freq ^ (3 / 2 : ℝ) := by
      refine (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
      simpa only [mul_assoc] using hFastCap n hn
    exact time_source_product_le (by positivity) hc (apply_nonneg _ _) le_rfl
      (apply_nonneg _ _) le_rfl


set_option maxHeartbeats 1800000 in
/-- The omitted slow and fast products have the full-slab mixed bound
needed for the actual finite-depth residual. Under the hypotheses on the profiles and on `γ` of
`actualMixedMeasuredLevels_sourceTermBounds`, and the two conditions on the coefficients at one
order `n`, the products that make up the remainder of the expansion of depth `P` are bounded in
the unweighted time norm of order `q` at the order `n`: an advection in the labels
`(Z_i·𝐝) Z_j` by `K * L` times the entries `Z` of the table at the order `n + 1`, an advection of
the phase by a correction by `K * L * freq ^ (3 / 2)` times the entry of the correction at the
order `n` and the entry `Y` at the order `n + 1`, and an advection of the phase by a mean by the
same constant times the entry of the mean and the entry `Y`. These are three of the hypotheses
of `FiniteHierarchySolvers.remainder_withMeanForce`, which bounds the remainder. The proof uses
the unweighted estimates for the advections and that an oscillatory profile, which vanishes
before `t₀`, is at most its weighted norm. -/
theorem actualMixedMeasuredLevels_tailNonlinearBounds (hT : 0 < T) (q n : ℕ)
    (G M : MP) (κ : VP) (u : HierarchyProfiles VP SP) (P : ℕ) (completionSwitch residual : VP)
    {freq L K : ℝ} (hf : 0 ≤ freq) (ℓ h : ℝ) (hℓ : ℓ ≠ 0) (hh : h ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hVzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.V p).val.val.val (t,x) = 0)
    (hCzero : ∀ p, ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, (u.C p).val.val.val (t,x) = 0)
    {rowCap : ℝ}
    (hrow : ∀ i : Fin 3, timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
      (scaledCoframeRowProfile ℓ G i) ≤ rowCap)
    (hRowCap : 2 * (3 * Q²(n) * rowCap) ≤ K * L)
    (hFastCap : (2 * Q²(n)) * timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
      (scaledPhaseCoefficientProfile h κ) ≤ K * L * freq ^ (3 / 2 : ℝ)) :
    let A := twistedHierarchyOperators hT G M κ
    let U : ℕ → Seminorm ℝ VP := fun m => timeJetSeminorm hT q (unweightedSeminorm False ℓ h m hT)
    let Uf : ℕ → Seminorm ℝ VP := fun m => timeJetSeminorm hT (q - 1) (unweightedSeminorm False ℓ h m hT)
    let W : ℕ → Seminorm ℝ VP := fun m =>
      timeJetSeminorm hT q (amplitudeSeminorm False ℓ h m hT ht₀ htT γ hγ hγpos)
    let Wp : ℕ → Seminorm ℝ SP := fun m =>
      timeJetSeminorm hT q (amplitudeSeminorm False ℓ h m hT ht₀ htT γ hγ hγpos)
    let s := HierarchyMeasuredLevels.ofProfilesWithMeanForce A u P completionSwitch residual freq hf U Uf W Wp
    (∀ ij ∈ hierarchyTailPairs P 0,
      U n (A.labelProduct u ij) ≤ K * L * (s.Z (n+1) ij.1 * s.Z (n+1) ij.2)) ∧
    (∀ ij ∈ hierarchyTailPairs P 1,
      U n (A.completionPhaseProduct u ij) ≤ K * L * freq ^ (3 / 2 : ℝ) *
        (s.completion n (ij.1-1) * s.Y (n+1) ij.2)) ∧
    (∀ ij ∈ hierarchyTailPairs P 1,
      U n (A.meanPhaseProduct u ij) ≤ K * L * freq ^ (3 / 2 : ℝ) *
        (s.mean n ij.1 * s.Y (n+1) ij.2)) := by
  intro A U Uf W Wp s
  have hYzero (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hl : t < t₀) (x : Vec3 × ℝ) :
      (u.Y i).val.val.val (t,x) = 0 := by
    change (u.V i).val.val.val (t,x) + (u.C (i-1)).val.val.val (t,x) = 0
    rw [hVzero i t ht hl x, hCzero (i-1) t ht hl x, add_zero]
  -- the unweighted norms of `Y_i`, `C_i` and `Z_i` are at most the entries of the table
  have hY (m i : ℕ) : U m (u.Y i) ≤ s.Y m i :=
    timeJetSeminorm_le_amplitude_of_inactive hT q False ℓ h m ht₀ htT γ hγ hγpos hγle _ (hYzero i)
  have hC (m i : ℕ) : U m (u.C i) ≤ s.completion m i :=
    timeJetSeminorm_le_amplitude_of_inactive hT q False ℓ h m ht₀ htT γ hγ hγpos hγle _ (hCzero i)
  have hZ (m i : ℕ) : U m (u.Z i) ≤ s.Z m i :=
    (map_add_le_add (U m) _ _).trans (add_le_add (hY m i) le_rfl)
  have hZhere (i : ℕ) : U n (u.Z i) ≤ s.Z (n+1) i :=
    (timeJetSeminorm_unweighted_mono_order hT q ℓ h (Nat.le_succ n) _).trans (hZ (n+1) i)
  -- the constants of the two kinds of advection are at most `K * L` and `K * L * freq ^ (3 / 2)`
  have hSlow₀ : 0 ≤ 3 * Q²(n) * rowCap :=
    mul_nonneg (by positivity) ((apply_nonneg _ _).trans (hrow 0))
  have hSlow : 3 * Q²(n) * rowCap ≤ K * L :=
    (le_mul_of_one_le_left hSlow₀ (by norm_num)).trans hRowCap
  let D := Q²(n) * timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT)
    (scaledPhaseCoefficientProfile h κ)
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hD : D ≤ K * L * freq ^ (3 / 2 : ℝ) := by
    refine (le_mul_of_one_le_left hD₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
    simpa only [D, mul_assoc] using hFastCap
  refine ⟨?_, ?_, ?_⟩
  -- an advection in the labels `(Z_i·𝐝) Z_j`
  · rintro ⟨i,j⟩ _
    refine (timeJetSeminorm_unweighted_labelAdv_le hT q G M κ (u.Z i) (u.Z j)
      ℓ h hℓ n hrow).trans ?_
    exact time_source_product_le hSlow₀ hSlow (apply_nonneg _ _) (hZhere i)
      (apply_nonneg _ _) (hZ (n+1) j)
  -- an advection of the phase by a correction `C_{i-1}`
  · rintro ⟨i,j⟩ _
    refine (timeJetSeminorm_unweighted_phaseAdv_le hT q G M κ (u.C (i-1)) (u.Y j)
      ℓ h hh n).trans ?_
    exact time_source_product_le hD₀ hD (apply_nonneg _ _) (hC n (i-1))
      (apply_nonneg _ _) (hY (n+1) j)
  -- an advection of the phase by a mean `B_i`
  · rintro ⟨i,j⟩ _
    refine (timeJetSeminorm_unweighted_phaseAdv_le hT q G M κ (u.B i) (u.Y j)
      ℓ h hh n).trans ?_
    exact time_source_product_le hD₀ hD (apply_nonneg _ _) le_rfl
      (apply_nonneg _ _) (hY (n+1) j)

end

end TorusEuler.HierarchyTwistedProfile
