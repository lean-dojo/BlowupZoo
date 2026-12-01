/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTransverseTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.PhaseTime
public import Euler.Torus.Terminal.TimeJetNorms
public import Euler.Torus.Terminal.TimeLeibniz
public import Euler.Torus.Terminal.TransverseCoefficients

/-!
# The time derivatives of a solution of the transverse equation

A transverse solution `V`, with pressure `𝗽`, is bounded by its source `F` in the norms `J_q` with
time derivatives. `TorusEuler.HierarchyTwistedProfile.TransverseResult.timeJet_bound`: if
`‖V‖ ≤ C₀ ‖F‖` in the weighted norm and the four coefficients are at most `C` in the unweighted
`J_q`, the weighted `J_q(V) + freq J_q(𝗽)` is at most `transverseTimeCost T n q C₀ C` times
`J_q(F)`. The cost is `(1 + 2LC) (1 + TKC)^q (C₀ + 1) + 2LC`, with `K`, `L` the constants of the
product estimate. `Euler.Torus.Terminal.SelectedTransverseTime` applies it to the oscillatory
corrections.

## Motivation

The paper bounds the solution of the transverse equation by its source,
`‖V‖_[n],γ + λ‖𝗽‖_[n],γ ≤ C_n 𝖣^C ‖f‖_[n],γ` (bound (5.21)). The auxiliary note on terminal
smoothness states the same for the time derivatives, in the paragraph on the two inverses in
Section 2: a transverse solution satisfies `Vₜ = -(Id - 2P_κ) M V + (Id - P_κ) f`, an induction
from (5.21) bounds its time derivatives in the norm `J_q` by a constant times `J_q` of the source,
and (5.16) bounds its pressure. How does this induction run, and what is the constant? This
module proves the bound for every solution of the transverse solve, with an explicit constant in
terms of the bound at the time order zero and of a bound for the coefficients of the equation.
The module serves the auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

The weights of `J_q` satisfy `T^(i+1)/(i+1)! ≤ T · Tⁱ/i!`, so
`J_{i+1}(V) ≤ ‖V‖ + T J_i(∂ₜV)`: one more time order costs the norm of the profile and the norm
`J_i` of its time derivative, without any derivative in the label or the phase. The time
derivative of `V` is `A V + B f` with the two coefficient maps of the equation. By the product
estimate in the norms `J_i`, in which the weight `1/γ` stays with `V` and `f` and the coefficients
are measured without weight, `J_i(∂ₜV) ≤ K C (J_i(V) + J_i(f))`, where `C` bounds the coefficients
in `J_q` and `K` is the constant of the product estimate. Hence
`J_{i+1}(V) + J_q(f) ≤ (1 + T K C)(J_i(V) + J_q(f))`, and by induction
`J_q(V) ≤ (1 + T K C)^q (‖V‖ + J_q(f))`. The bound `‖V‖ ≤ C₀ ‖f‖` at the time order zero then gives
`J_q(V) ≤ (1 + T K C)^q (C₀ + 1) J_q(f)`.

The pressure has zero phase average, so its norm is at most twice the norm of its phase
derivative, and this passes to the time derivatives. Since `λ ∂ₛ𝗽 = P V + Q f` with the two
coefficient forms of (5.16), `λ J_q(𝗽) ≤ 2 L C (J_q(V) + J_q(f))`. Adding the two bounds gives the
constant `transverseTimeCost`. The source enters at the same time order as the solution.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.transverseTimeCost`: the constant
  `(1 + 2 L C) (1 + T K C)^q (C₀ + 1) + 2 L C`, where `K` and `L` are the constants of the product
  estimate of order `n` for vector and for scalar values.
* **lemma** `TorusEuler.HierarchyTwistedProfile.terminalWeighted_timeJet_applyField_le`: the
  weighted `J_q` norm of `A f` is at most the constant of the product estimate times the
  unweighted `J_q` norm of the coefficient profile `A` times the weighted `J_q` norm of `f`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_succ_le`:
  `J_{q+1}(f) ≤ N(f) + T J_q(∂ₜf)` for every seminorm `N` and every profile `f`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.terminalProjectedVelocity_timeJet_le`: if
  `∂ₜV = A V + B F` and the coefficient profiles `A`, `B` are at most `C` in the unweighted `J_q`,
  then the weighted `J_q(V)` is at most `(1 + T K C)^q` times the weighted norm of `V` plus the
  weighted `J_q(F)`.
* **family** `TorusEuler.HierarchyTwistedProfile.TransverseResult.timeJet_bound`: for every
  solution of the transverse solve with source `F` and every `freq > 0`, if the weighted norm of
  `V` is at most `C₀` times that of `F` and the four coefficient profiles are at most `C` in the
  unweighted `J_q`, then the weighted `J_q(V)` plus `freq` times the weighted `J_q(𝗽)` is at most
  `transverseTimeCost T n q C₀ C` times the weighted `J_q(F)`.

## Relations

The two equations of the solution are
`TorusEuler.HierarchyTwistedProfile.TransverseResult.velocity_projectedEquation` and
`TorusEuler.HierarchyTwistedProfile.TransverseResult.pressure_normalized_slope`
(`Euler.Torus.Terminal.TransverseCoefficients`). The product estimate in the norms `J_q` is
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_applyField_le`
(`Euler.Torus.Terminal.TimeLeibniz`), on top of
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_bilinear_le`
(`Euler.Torus.Hierarchy.ActualNorms`). The bound of a profile of zero phase average by its phase
derivative is `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_le_phaseDerivative`
(`Euler.Torus.Terminal.PhaseTime`).

`TransverseResult.timeJet_bound` is applied to the oscillatory corrections of the expansion by
`PhysicalApproximationData.selectedTransverse_timeJet_le`
(`Euler.Torus.Terminal.SelectedTransverseTime`), and from there to a scheduled step by
`TorusEuler.ScheduledEulerConstruction.exists_scheduledTransverseTimeBudget`.

## What stays open

The bound at the time order zero and the bounds for the four coefficients are hypotheses. The
first is the estimate (5.21) of the paper, the second is proved in
`Euler.Torus.Terminal.TransverseCoefficientBounds`. The constant grows like `C^(q+1)` with the
bound `C` for the coefficients; on a scheduled step this is a power of the parent frequency.
-/

@[expose] public section

open Set Finset
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

section WeightedProducts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Profile[" E "]" => HierarchyTwistedProfile T k E

/-- The spatial cost of applying a label matrix to a weighted profile. It is the constant of the
product estimate (D.4) of the paper at the order `n` for the product of a profile of linear maps
from `E` to `F` with a profile with values in `E`: the number of words of length at most `n`, times
`2ⁿ`, times twice the norm of the evaluation map. -/
def terminalApplyFieldCost (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) : ℝ :=
  (hierarchyAdmissibleWords (Fin 4) n).card * (2 : ℝ) ^ n *
    (2 * ‖(ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip‖)

/-- The constant of the product estimate is nonnegative. -/
theorem terminalApplyFieldCost_nonneg (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) : 0 ≤ terminalApplyFieldCost E F n := by
  unfold terminalApplyFieldCost
  positivity

variable (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
  {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
  (ℓ h : ℝ) (n : ℕ)

local notation "N[" e "]" => unweightedSeminorm (E := e) (k := k) False ℓ h n hT
local notation "W[" e "]" => amplitudeSeminorm (E := e) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀

/-- The product estimate with the weight on one factor: for a profile `A` of linear maps and a
profile `f`, the weighted norm of order `n` of `A f` is at most `terminalApplyFieldCost E F n` times
the unweighted norm of `A` times the weighted norm of `f`. The weight is `1/γ` on the times
`[t₀, T]`; the coefficient `A` is measured without weight and over all of `[0, T]`. -/
theorem terminalWeighted_applyField_le (A : Profile[E →L[ℝ] F]) (f : Profile[E]) :
    W[F] (applyField A f) ≤ terminalApplyFieldCost E F n * (N[E →L[ℝ] F] A * W[E] f) := by
  have hI : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  obtain ⟨B, hB⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hγ₀
  let W₀ := boundedWeightSeminorm (E := (E →L[ℝ] F)) (k := k) False ℓ h n hT hI
      (fun _ => 1) (B := 1) (by simp)
  have h₀ : W₀ A ≤ N[E →L[ℝ] F] A := by
    exact boundedWeightSeminorm_mono_time False ℓ h n hT hI
      (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) (C := 1) (by simp) A
  let ev : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hN := boundedWeightSeminorm_bilinear_le ev False ℓ h n hT hI
    (fun _ => 1) (fun t => (γ t)⁻¹) (fun t => (γ t)⁻¹)
    (by simp : ∀ t ∈ Icc t₀ T, ‖(1 : ℝ)‖ ≤ 1) hB hB (by simp) A f (applyField A f)
    (fun t ht p => applyField_eval A f ⟨hI ht, mem_univ _⟩)
  have hW : W[F] (applyField A f) ≤ terminalApplyFieldCost E F n * (W₀ A * W[E] f) := by
    refine hN.trans_eq ?_
    change (hierarchyAdmissibleWords (Fin 4) n).card * (2 : ℝ) ^ n *
      (2 * ‖ev‖ * W₀ A * W[E] f) = _
    unfold terminalApplyFieldCost
    dsimp only [ev]
    ring
  exact hW.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (apply_nonneg W[E] f))
    (terminalApplyFieldCost_nonneg E F n))

/-- Factorial weighting preserves the spatial product coefficient at every
time order. The coefficient norm is unweighted and the operand norm retains
its active-slab reciprocal amplitude.

For a profile `A` of linear maps, a profile `f` and every time order `q`, the weighted norm `J_q`
of order `n` of `A f` is at most `terminalApplyFieldCost E F n` times the unweighted norm `J_q` of
`A` times the weighted norm `J_q` of `f`. This is the product estimate that the time bound for the
transverse equation uses for each term of the equation. The proof lifts
`terminalWeighted_applyField_le` to the norms `J_q` by the Leibniz rule in time. -/
theorem terminalWeighted_timeJet_applyField_le (q : ℕ) (A : Profile[E →L[ℝ] F]) (f : Profile[E]) :
    timeJetSeminorm hT q W[F] (applyField A f) ≤
      terminalApplyFieldCost E F n *
        (timeJetSeminorm hT q N[E →L[ℝ] F] A * timeJetSeminorm hT q W[E] f) := by
  exact timeJetSeminorm_applyField_le hT q N[E →L[ℝ] F] W[E] W[F]
    (terminalApplyFieldCost_nonneg E F n)
    (terminalWeighted_applyField_le hT ht₀ htT hγ hγ₀ ℓ h n) A f

end WeightedProducts

section TimeBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `T > 0`, the weight `T^(i+1)/(i+1)!` of the time order `i + 1` is at most `T` times the
weight `Tⁱ/i!` of the time order `i`. -/
theorem terminalTimeJetWeight_succ_le (hT : 0 < T) (i : ℕ) :
    terminalTimeJetWeight T (i + 1) ≤ T * terminalTimeJetWeight T i := by
  have h : terminalTimeJetWeight T (i + 1) * (i + 1 : ℝ) = T * terminalTimeJetWeight T i := by
    have hf : (i.factorial : ℝ) ≠ 0 := by positivity
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    rw [terminalTimeJetWeight, terminalTimeJetWeight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [← h]
  exact le_mul_of_one_le_right (terminalTimeJetWeight_pos hT _).le
    (le_add_of_nonneg_left (Nat.cast_nonneg i))

/-- The next time order costs one differentiated profile, with no spatial
derivative loss and one factor of the slab duration.

For `T > 0`, a seminorm `N` on the profiles on `[0, T]`, a profile `f` and every `q`:
`timeJetSeminorm hT (q + 1) N f ≤ N f + T · timeJetSeminorm hT q N (∂ₜf)`, where `∂ₜf` is the time
derivative of the profile at a fixed label and a fixed phase. It is the step of the induction on
the time order for solutions of an equation that gives `∂ₜf`. The proof separates the term of
order zero and compares the weights of the orders `i + 1` and `i`. -/
theorem timeJetSeminorm_succ_le (hT : 0 < T) (q : ℕ)
    (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT (q + 1) N f ≤ N f + T * timeJetSeminorm hT q N (timeDerivative hT f) := by
  rw [timeJetSeminorm_apply, Finset.sum_range_succ']
  simp only [terminalTimeJetWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, timeJet_zero, one_mul]
  rw [add_comm, timeJetSeminorm_apply, mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [timeJet_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (terminalTimeJetWeight_succ_le hT i) (apply_nonneg N _)

end TimeBootstrap

section ProjectedEquation

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "SP" => HierarchyTwistedProfile T k ℝ

/-- The transverse equation as an identity between profiles: for a solution of the transverse
solve with source `F` and the four coefficient profiles `c`, the time derivative of the velocity
`V` at a fixed label and a fixed phase is `c.velocity` applied to `V` plus `c.source` applied to
`F`. This is equation (5.17) of the paper. -/
theorem TransverseResult.projected_profile {hT : 0 < T} {G M : MP} {κ F : VP}
    (r : TransverseResult hT G M κ F) {d : TransverseCoefficients M κ} {freq : ℝ}
    (c : TransverseTimeCoefficients d freq) :
    timeDerivative hT r.output.V = applyField c.velocity r.output.V + applyField c.source F := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,a,s⟩ hts
  rw [timeDerivative_apply hT _ hts.1]
  simp only [Submodule.coe_add, Pi.add_apply, applyField_eval _ _ hts]
  exact (r.velocity_projectedEquation c t hts.1 a s).derivWithin (uniqueDiffOn_Icc hT t hts.1)

/-- The pressure equation as an identity between profiles: for a solution of the transverse
solve with source `F`, `freq > 0` and the four coefficient profiles `c`, the phase derivative of
`freq` times the pressure is `c.pressureVelocity` applied to `V` plus `c.pressureSource` applied to
`F`. This is equation (5.16) of the paper multiplied by `freq`. -/
theorem TransverseResult.pressure_normalized_profile {hT : 0 < T} {G M : MP} {κ F : VP}
    (r : TransverseResult hT G M κ F) {d : TransverseCoefficients M κ} {freq : ℝ}
    (hf : 0 < freq) (c : TransverseTimeCoefficients d freq) :
    phaseDerivative hT (freq • r.output.p) =
      applyField c.pressureVelocity r.output.V + applyField c.pressureSource F := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,a,s⟩ hts
  rw [phaseDerivative_apply hT _ t hts.1 a s]
  simp only [Submodule.coe_add, Pi.add_apply, applyField_eval _ _ hts]
  exact (r.pressure_normalized_slope hf c t hts.1 a s).deriv

variable (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
  {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
  (ℓ h : ℝ) (n q : ℕ)

local notation "Wv" => amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
local notation "Wp" => amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT γ hγ hγ₀
local notation "N[" e "]" => unweightedSeminorm (E := e) (k := k) False ℓ h n hT
local notation "JV[" i "]" => (timeJetSeminorm hT i Wv)
local notation "JP[" i "]" => (timeJetSeminorm hT i Wp)

/-- The differentiated projected equation costs the amplitude of the
undifferentiated field and the source. The same argument applies to the
uncut leading wave by taking the source to be zero.

Let `V`, `F` be vector profiles and `A`, `B` profiles of linear maps on `[0, T]` with
`∂ₜV = A V + B F`, and let `C ≥ 0` bound the unweighted norms `J_q` of order `n` of `A` and `B`.
Then the weighted norm `J_q` of order `n` of `V` is at most `(1 + T K C)^q` times the sum of the
weighted norm of order `n` of `V`, without time derivatives, and the weighted norm `J_q` of `F`.
Here `K` is `terminalApplyFieldCost Vec3 Vec3 n`.

This is the induction on the time order for the transverse equation. The proof shows by
induction on `i ≤ q` that `J_i(V) + J_q(F) ≤ (1 + T K C)^i (‖V‖ + J_q(F))`: the order `i + 1` costs
the norm of `V` and `T` times `J_i` of `A V + B F`, which the product estimate bounds by
`K C (J_i(V) + J_q(F))`. -/
theorem terminalProjectedVelocity_timeJet_le (V F : VP) (A B : MP) {C : ℝ} (hC : 0 ≤ C)
    (hA : timeJetSeminorm hT q N[Vec3 →L[ℝ] Vec3] A ≤ C)
    (hB : timeJetSeminorm hT q N[Vec3 →L[ℝ] Vec3] B ≤ C)
    (heq : timeDerivative hT V = applyField A V + applyField B F) :
    JV[q] V ≤ (1 + T * terminalApplyFieldCost Vec3 Vec3 n * C) ^ q * (Wv V + JV[q] F) := by
  let K := terminalApplyFieldCost Vec3 Vec3 n
  let d := T * K * C
  let a := Wv V + JV[q] F
  have hK := terminalApplyFieldCost_nonneg Vec3 Vec3 n
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hT.le hK) hC
  have ha : 0 ≤ a := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have h : ∀ i ≤ q, JV[i] V + JV[q] F ≤ (1 + d) ^ i * a := by
    intro i
    induction i with
    | zero => intro _; rw [timeJetSeminorm_zero, pow_zero, one_mul]
    | succ i ih =>
      intro hi
      have hj : i ≤ q := Nat.le_of_succ_le hi
      have hA' := (timeJetSeminorm_mono hT hj _ A).trans hA
      have hB' := (timeJetSeminorm_mono hT hj _ B).trans hB
      have hv := (terminalWeighted_timeJet_applyField_le hT ht₀ htT hγ hγ₀ ℓ h n i A V).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA' (apply_nonneg _ _)) hK)
      have hf := (terminalWeighted_timeJet_applyField_le hT ht₀ htT hγ hγ₀ ℓ h n i B F).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hB' (timeJetSeminorm_mono hT hj Wv F)
          (apply_nonneg _ _) hC) hK)
      have hder : JV[i] (timeDerivative hT V) ≤ K * C * (JV[i] V + JV[q] F) := by
        rw [heq]
        exact ((map_add_le_add (JV[i]) _ _).trans (add_le_add hv hf)).trans_eq (by ring)
      calc
        _ ≤ (Wv V + T * JV[i] (timeDerivative hT V)) + JV[q] F :=
          add_le_add (timeJetSeminorm_succ_le hT i Wv V) le_rfl
        _ ≤ (Wv V + T * (K * C * (JV[i] V + JV[q] F))) + JV[q] F := by gcongr
        _ = a + d * (JV[i] V + JV[q] F) := by dsimp only [a, d]; ring
        _ ≤ (1 + d) ^ i * a + d * ((1 + d) ^ i * a) :=
          add_le_add (le_mul_of_one_le_left ha (one_le_pow₀ (by linarith))) (mul_le_mul_of_nonneg_left (ih hj) hd)
        _ = _ := by rw [pow_succ]; ring
  exact (le_add_of_nonneg_right (apply_nonneg (JV[q]) F)).trans (h q le_rfl)

section

local notation "scalarCost" => terminalApplyFieldCost Vec3 ℝ n
local notation "vectorCost" => terminalApplyFieldCost Vec3 Vec3 n

/-- The fixed-order cost multiplying the differentiated source. It is the constant
`(1 + 2 L C) (1 + T K C)^q (C₀ + 1) + 2 L C` of the time bound for a transverse solve at the time
order `q` and the order `n`, where `C₀` is the constant of the bound without time derivatives, `C`
bounds the four coefficients of the equation, and `K`, `L` are the constants of the product
estimate of order `n` for vector and for scalar values. -/
def transverseTimeCost (T : ℝ) (n q : ℕ) (C₀ C : ℝ) : ℝ :=
  (1 + 2 * terminalApplyFieldCost Vec3 ℝ n * C) *
    ((1 + T * terminalApplyFieldCost Vec3 Vec3 n * C) ^ q * (C₀ + 1)) +
  2 * terminalApplyFieldCost Vec3 ℝ n * C

/-- The concrete transverse inverse at every time order. Only the same
order of the force is needed. The undifferentiated inverse supplies the
base bound and the two normalized pressure coefficients preserve the
inverse factor of the new carrier.

Let `r` be a solution of the transverse solve on `[0, T]` with source `F`, with velocity `V` and
pressure `𝗽`, let `freq > 0`, and let `c` be the four coefficient profiles of the equation for
`freq`. Let `γ` be continuous and positive on `[t₀, T]`. Assume that the weighted norm of order `n`
of `V` is at most `C₀` times that of `F`, and that the four coefficient profiles are at most `C` in
the unweighted norm `J_q` of order `n`; `C₀, C ≥ 0`. Then the weighted norm `J_q` of order `n` of
`V` plus `freq` times that of `𝗽` is at most `transverseTimeCost T n q C₀ C` times the weighted
norm `J_q` of order `n` of `F`.

This is the bound (5.21) of the paper for the time derivatives, as the auxiliary note states it
for a transverse solution, and the time bounds for the oscillatory corrections of the expansion
follow from it. The proof bounds `V` by the induction on the time order for the equation
`∂ₜV = A V + B F`, and the pressure through its phase derivative, which is a linear expression in
`V` and `F` and controls the pressure because its phase average vanishes. -/
theorem TransverseResult.timeJet_bound {G M : MP} {κ F : VP} (r : TransverseResult hT G M κ F)
    {d : TransverseCoefficients M κ} {freq C₀ C : ℝ} (hf : 0 < freq)
    (c : TransverseTimeCoefficients d freq) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hBase : Wv r.output.V ≤ C₀ * Wv F)
    (hA : timeJetSeminorm hT q N[Vec3 →L[ℝ] Vec3] c.velocity ≤ C)
    (hB : timeJetSeminorm hT q N[Vec3 →L[ℝ] Vec3] c.source ≤ C)
    (hP : timeJetSeminorm hT q N[Vec3 →L[ℝ] ℝ] c.pressureVelocity ≤ C)
    (hQ : timeJetSeminorm hT q N[Vec3 →L[ℝ] ℝ] c.pressureSource ≤ C) :
    JV[q] r.output.V + freq * JP[q] r.output.p ≤
      transverseTimeCost T n q C₀ C * JV[q] F := by
  let V := r.output.V
  let p : SP := freq • r.output.p
  let Λ := (1 + T * vectorCost * C) ^ q * (C₀ + 1)
  have hK := terminalApplyFieldCost_nonneg Vec3 ℝ n
  have hγs (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
      phaseMean (fun s => p.val.val.val (t,a,s)) = 0 := by
    change phaseMean (fun s => freq • r.output.p.val.val.val (t,a,s)) = _
    rw [phaseMean_const_smul, r.pressure_mean t ht a, smul_zero]
  -- the velocity, by the induction on the time order and the bound at the order zero
  have hv : JV[q] V ≤ Λ * JV[q] F := by
    refine (terminalProjectedVelocity_timeJet_le hT ht₀ htT hγ hγ₀ ℓ h n q V F c.velocity c.source hC
      hA hB (r.projected_profile c)).trans ?_
    have hZero : Wv F ≤ JV[q] F := by
      simpa only [timeJetSeminorm_zero] using timeJetSeminorm_mono hT (Nat.zero_le q) Wv F
    have hV₀ := hBase.trans (mul_le_mul_of_nonneg_left hZero hC₀)
    have hvCost : 0 ≤ vectorCost := terminalApplyFieldCost_nonneg Vec3 Vec3 n
    calc
      _ ≤ (1 + T * vectorCost * C) ^ q * (C₀ * JV[q] F + JV[q] F) :=
        mul_le_mul_of_nonneg_left (add_le_add hV₀ le_rfl) (by positivity)
      _ = _ := by dsimp only [Λ]; ring
  -- the pressure has zero phase average, so it is bounded by twice its phase derivative
  have hpSlope : JP[q] p ≤ 2 * JP[q] (phaseDerivative hT p) := by
    refine timeJetSeminorm_le_of_jetwise_le hT q Wp Wp (phaseDerivative hT p) p 2 ?_
    intro i _
    rw [timeJet_directionDerivative]
    exact amplitudeSeminorm_le_phaseDerivative hT ht₀ htT hγ hγ₀ ℓ h n (timeJet hT i p)
      (fun t ht a => phaseMean_timeJet_eq_zero hT p hγs i t ht a)
  -- the phase derivative of `freq` times the pressure is `P V + Q F`; the product estimate
  have hpEval := (terminalWeighted_timeJet_applyField_le hT ht₀ htT hγ hγ₀ ℓ h n q
      c.pressureVelocity V).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (apply_nonneg _ _)) hK)
  have hqEval := (terminalWeighted_timeJet_applyField_le hT ht₀ htT hγ hγ₀ ℓ h n q
      c.pressureSource F).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (apply_nonneg _ _)) hK)
  have hp : JP[q] p ≤ 2 * (scalarCost * (C * JV[q] V) + scalarCost * (C * JV[q] F)) := by
    rw [r.pressure_normalized_profile hf c] at hpSlope
    exact hpSlope.trans (mul_le_mul_of_nonneg_left
      ((map_add_le_add (JP[q]) _ _).trans (add_le_add hpEval hqEval)) zero_le_two)
  have hpScale : JP[q] p = freq * JP[q] r.output.p := by
    dsimp only [p]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hf]
  -- add the bound for the velocity and the bound for the pressure
  rw [← hpScale]
  calc
    _ ≤ JV[q] V + 2 * (scalarCost * (C * JV[q] V) + scalarCost * (C * JV[q] F)) :=
      add_le_add le_rfl hp
    _ ≤ Λ * JV[q] F + 2 * (scalarCost * (C * (Λ * JV[q] F)) + scalarCost * (C * JV[q] F)) := by gcongr
    _ = _ := by unfold transverseTimeCost; dsimp only [Λ]; ring

end
end ProjectedEquation

end

end TorusEuler.HierarchyTwistedProfile
