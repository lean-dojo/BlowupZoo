/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledGraphReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.GraphAbsorption
public import Euler.Torus.Terminal.InductiveTerminalSwitchTime
public import Euler.Torus.Terminal.ScheduledGraphScalars
public import Euler.Torus.Terminal.ScheduledParentJets

/-!
# The Eulerian time derivatives of a scheduled step with one power of the parent frequency

Four profile bounds of a scheduled step control the time derivatives of its approximate solution and
residual, up to a power of the parent frequency `μ`.
`TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_selectedProfileGraphTimeBounds`: if
`SelectedProfileGraphTimeBounds n q E M O R W` holds and `terminalGraphReadoutCost ≤ μ`, the power
is `μ^Ψ` with `Ψ = 1 + B*q + max B (q+E)`. By hypothesis `μ^B` bounds the parent, and the inverse
flow and the weight of the wave are bounded too. `Euler.Torus.Terminal.ScheduledGraphFromProfiles`
supplies the profile bounds, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledGraphCoframeBounds` the flow bounds, for
radius exponents at least `7`.

## Motivation

Bound (2.5) of the auxiliary note on terminal smoothness says that the time derivatives of the
approximate solution `V = U + W^♮` of step `j` and of its residual `R_V` satisfy
`‖∂ₜⁱV‖ ≤ λ^(2(n+1)+ψ')` in `C^{n,1/2}` and `‖∂ₜⁱR_V‖ ≤ λ^ψ' λ_{j+1}^(-4)` in `C^{1,1/2}`, and the
first inequality of (2.4) says that the mean part keeps its size `λ^(-5/2)` up to an old-parent
polynomial. How do these bounds follow, for the step of a scheduled construction, from bounds
for its profiles, and which power of the parent frequency `μ` do they carry before it is
absorbed? This module proves them with the factor `μ^Ψ` for an explicit exponent `Ψ`. It serves
the auxiliary theorem on terminal smoothness.

## The idea

The general readout for the expansion over a parent gives the three Eulerian bounds in terms
of the sizes of four profiles, of the bounds for the parent and for the flow, and of two costs
per spatial derivative. For a scheduled step the cost is `D^(a+1)` for the mean part, with
`D = μ⁹` and `a` the radius exponent, and `λ²` for the oscillatory profiles, because
`D^(max a 1 + 1) ≤ λ^(1/2)`. The remainder of the expansion at the depth `P = 6 K` has the size
`λ^(-5/4) λ₊^(-4)`, where `λ₊ = λ^K` is the next frequency. The error of the time cutoff lives on
the short interval after the activation time, where the weight of the wave is at most
`e³ λ₊^(-4)`. This gives the factor `λ₊^(-4)` of the residual. All constants, the factor of the
parent and the cost of extracting time derivatives are bounded together: if one product of
constants is at most `μ`, what remains is the power `μ^Ψ` with
`Ψ = 1 + B q + max B (q + E)`, where `μ^B` bounds the parent and `μ^E` is the loss of the
profile bounds. The powers `λ^(2(m+1+i))` of the spatial rate are bounded by `λ^(2(m+1)+2q)`.

## Main results

* **definition** `TorusEuler.ScheduledEulerConstruction.SelectedProfileGraphTimeBounds`: at the
  step `n` and the time order `q`, with constants `M`, `O`, `R`, `W` and an exponent `E`: in the
  norms with time derivatives at the order `P + q + 1`, the mean part is at most
  `M μ^E λ^(-5/2)` and the remainder at most `R μ^E λ^(-5/4-2P/3)` (unweighted), the oscillatory
  part and the error of the time cutoff at most `O μ^E λ^(-5/4)` and `W μ^E λ^(-5/4)` (weighted).
* **family**
  `TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_selectedProfileGraphTimeBounds`:
  for every scheduled construction and every step `n`: assume `λ₀ ≥ e`,
  `D^(max a 1 + 1) ≤ λ^(1/2)`, the bounds `L * D` for the weighted derivatives of the Jacobian of
  the inverse flow up to the order `P + q + 1`, the bound `TerminalMixedJetBound` for the parent
  velocity with the size `μ^B` and the slope `5`, the bound `γ ≤ e³ λ₊^(-4)` during the time
  cutoff, the four profile bounds above, and `terminalGraphReadoutCost ≤ μ` for the constants
  involved. Then `PolynomialApproximationTimeBounds q Ψ n` holds with
  `Ψ = terminalGraphReadoutPower q B E`, and `PolynomialMeanTimeBound q m Ψ' n` holds for every
  `m ≤ P` with `Ψ' = Ψ + 9 (a + 1) (m + 1 + q)`.
* **family** `TorusEuler.ScheduledEulerConstruction.exists_scheduledGraphCoframeBounds`: there
  are constants `L N ≥ 1` such that for every scheduled construction with radius exponent
  `a ≥ 7`, every step and every `N`, the label derivatives of order `j ≤ N` of the Jacobian of
  the inverse flow of the parent, with the weight `ℓ^j`, are at most `L N * D` on the slab of
  the step.

## Relations

The module applies
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.physicalTimeReadout_of_graphJets`
and the theorem `PhysicalApproximationData.geometricGraphJets_of_physicalTimeNorms` of the same
namespace (`Euler.Torus.Terminal.PhysicalTimeReadout`) to the expansion of the step, and bounds
the constants with `TorusEuler.terminalGraphReadoutScalars_le`
(`Euler.Torus.Terminal.ScheduledGraphScalars`). The switch term vanishes outside the cutoff
interval by `TorusEuler.InductiveEulerTip.SelectedLaterInput.activationSwitch_eq_zero_outside`,
and the length of the slab is bounded by
`TorusEuler.InductiveEulerParameters.terminal_slab_inv_le`. The coframe bounds come from
`TorusEuler.InductiveEulerStage.exists_stageCoefficientCaps`
(`Euler.Torus.Hierarchy.StageCoefficientCaps`). The conclusions are the predicates of
`Euler.Torus.Terminal.GraphAbsorption`. Later use:
`TorusEuler.ScheduledEulerConstruction.polynomialTimeBounds_of_scheduledMixedProfileBounds`
supplies the four profile bounds, and `TorusEuler.auxiliaryTerminalSmoothness` uses the coframe
bounds.

## What stays open

The profile bounds, the bounds for the parent and for the weight during the time cutoff, and
the inequality `terminalGraphReadoutCost ≤ μ` are hypotheses. The factor `μ^Ψ` is still present
in the conclusion; `TorusEuler.ScheduledEulerConstruction.terminalGraphStep_of_parentPowers`
absorbs it into the new frequency for all large steps. The exponent `Ψ` grows with the time
order, as the exponent `ψ'_q` of the note does.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile
open HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

set_option quotPrecheck false

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (n : ℕ)

local notation "Tip" => c.construction.tip n
local notation "Input" => (c.selectedStep n).selected
local notation "Approx" => (c.selectedStep n).selected.approximation
local notation "Schild" => c.construction.slab (n+2)
local notation "μ" => P.frequency (n+1)
local notation "freq" => P.frequency (n+2)
local notation "next" => P.frequency (n+3)
local notation "depth" => P.stepDepth (n+1)
local notation "a" => c.radiusExponent
local notation "D" => μ ^ (9 : ℕ)
local notation "ell" => (c.selectedStep n).selected.radius
local notation "width" => (c.selectedStep n).selected.width
local notation "t₀" => (c.construction.tip n).nextActivation
local notation "I" => Icc (0 : ℝ) Schild
local notation "MeanProfile" => ((Approx).operators.average ((Approx).profiles.velocity depth))
local notation "OscProfile" => ((Approx).profiles.velocity depth - MeanProfile)
local notation "TailProfile" => ((Approx).operators.remainder (Approx).profiles depth)
local notation "SwitchProfile" => ((Approx).leading.leadingSwitch + (Approx).leading.completionSwitch)
local notation "gamma" => (Input).centerWeight

/-- The weighted mixed norms of the exact selected finite hierarchy and
of the two switch sources in the residual. Each coefficient carries the
same old-parent power. In detail, at the step `n` of the construction `c`, with parent
frequency `μ`, new frequency `λ`, depth `P` and the order `N = P + q + 1`: the norm
`timeJetSeminorm` of time order `q` of the mean part of the expansion, in the unweighted norm
of order `N`, is at most `(M * μ ^ E) * λ ^ (-5/2)`; that of the oscillatory part, in the norm
weighted by the amplitude of the wave, is at most `(O * μ ^ E) * λ ^ (-5/4)`; that of the
remainder, unweighted, is at most `(R * μ ^ E)` times `λ` to the power
`hierarchyOscExponent (P + 1)`; and that of the sum of the two switch profiles, weighted, is at
most `(W * μ ^ E) * λ ^ (-5/4)`. These are the bounds for the profiles at the end of the
paragraph on the sources and the expansion in Section 2 of the auxiliary note;
`polynomialTimeBounds_of_selectedProfileGraphTimeBounds` takes them as its hypothesis. -/
def SelectedProfileGraphTimeBounds (q E : ℕ) (M O R W : ℝ) : Prop :=
  let N := depth + q + 1
  let hT := (Input).time_pos
  let h₀ := (Tip).next_activation_nonnegative
  let h₁ := (Input).launch_time_mem.2
  let U := timeJetSeminorm hT q (unweightedSeminorm False ell width N hT)
  let V := timeJetSeminorm hT q (amplitudeSeminorm False ell width N hT h₀ h₁
    gamma (Input).centerWeight_continuous (Input).centerWeight_pos)
  U MeanProfile ≤ (M * μ ^ E) * freq ^ (-5/2 : ℝ) ∧
    V OscProfile ≤ (O * μ ^ E) * freq ^ (-5/4 : ℝ) ∧
    U TailProfile ≤ (R * μ ^ E) * freq ^ hierarchyOscExponent (depth+1) ∧
    V SwitchProfile ≤ (W * μ ^ E) * freq ^ (-5/4 : ℝ)

set_option maxHeartbeats 1500000 in
/-- A uniform fixed-order coframe constant applies to every exact selected
stage on the common schedule. In detail: there are constants `L N ≥ 1` such that for every
scheduled construction with radius exponent at least `7`, every step `n`, every `N`, every time
`t` of the slab of the step and every `j ≤ N`, the derivative of order `j` of the field
`y ↦ D(X_t⁻¹)(X_t(y))`, the Jacobian of the inverse flow of the parent as a function of the
label, has norm at most `L N * μ ^ 9` after multiplication by the `j`-th power of the label
radius of the step. Here `μ` is the frequency of the parent. This is the bound for the
coefficient `(DₐX)⁻¹` of Proposition 5.1 of the paper in the weighted form; the readout
`polynomialTimeBounds_of_selectedProfileGraphTimeBounds` takes it as the hypothesis `hCoframe`,
and `TorusEuler.auxiliaryTerminalSmoothness` supplies it from here. The proof reads the bound
from `InductiveEulerStage.exists_stageCoefficientCaps`. -/
theorem exists_scheduledGraphCoframeBounds :
    ∃ L : ℕ → ℝ, (∀ N, 1 ≤ L N) ∧
      ∀ {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P),
        7 ≤ c.radiusExponent → ∀ n N, let d := (c.selectedStep n).selected
        ∀ t ∈ Icc 0 (c.construction.slab (n+2)), ∀ j ≤ N, ∀ x,
          d.radius ^ j * ‖iteratedFDeriv ℝ j (fun y =>
            fderiv ℝ ((c.construction.tip n).parent.flow t 0)
              ((c.construction.tip n).parent.flow 0 t y)) x‖ ≤ L N * (P.frequency (n+1) ^ (9 : ℕ)) := by
  obtain ⟨C,hC,hCaps⟩ := InductiveEulerStage.exists_stageCoefficientCaps
  refine ⟨InductiveEulerStage.stageCoframeOrderConstant C,
    InductiveEulerStage.stageCoframeOrderConstant_ge_one C hC, ?_⟩
  intro P c ha n N d
  have hμ : 1 ≤ P.frequency (n+1) := one_le_two.trans d.parent_frequency_ge_two
  have hf : 0 < P.frequency (n+2) := zero_lt_one.trans_le d.child_frequency_ge_one
  exact (hCaps d.parent d.time_le_one hμ hf d.launch_time_mem d.label_launch_covector_norm
    c.radiusExponent ha).scaledCoframe N

set_option maxHeartbeats 3200000 in
/-- The actual factorial hierarchy and parent jet bounds on one selected
stage imply the two polynomial graph rows; the full scalar cost is read
from just one entry in the fixed-order schedule. In detail: let `c` be a scheduled construction
and `n` a step, with parent frequency `μ = P.frequency (n + 1)`, new frequency
`λ = P.frequency (n + 2)`, next frequency `λ₊ = P.frequency (n + 3)`, `D = μ ^ 9`, depth
`P.stepDepth (n + 1)` and radius exponent `a`. Assume `P.frequency 0 ≥ e`, `L ≥ 1`, nonnegative
constants `Kparent m`, `M`, `O`, `R`, `W`, the inequality `D ^ (max a 1 + 1) ≤ λ ^ (1/2)`, and
that `terminalGraphReadoutCost` of these constants at the order `depth + q + 1` is at most `μ`
(`hCost`). Assume the bounds `hCoframe` for the Jacobian of the inverse flow, the bound
`hParent` for the time derivatives of the parent velocity with the size `μ ^ B` and the cost
`μ ^ 5` per spatial derivative, the bound `hEnvelope` for the weight of the wave on the
interval of the time cutoff, and the profile bounds `SelectedProfileGraphTimeBounds n q E`.
Then, with `Ψ = terminalGraphReadoutPower q B E`: for all `i ≤ q` and all times of the slab, the
`C^{m,1/2}` norm of `∂ₜⁱV` is at most `μ ^ Ψ * λ ^ (2 * (m + 1) + 2 * q)` for `m ≤ depth`, and the
`C^{1,1/2}` norm of `∂ₜⁱR_V` is at most `μ ^ Ψ * λ ^ (2 * (q + 2)) * λ₊ ^ (-4)`
(`PolynomialApproximationTimeBounds`); and for `m ≤ depth` the `C^{m,1/2}` norm of the time
derivative of order `q` of the mean part is at most `μ ^ (Ψ + 9 * (a + 1) * (m + 1 + q))` times
`λ ^ (-5/2)` (`PolynomialMeanTimeBound`).

These are (2.5) and the first inequality of (2.4) of the auxiliary note with the power `μ ^ Ψ`
in place of the old-parent polynomial.
`polynomialTimeBounds_of_scheduledMixedProfileBounds` supplies the profile bounds. The proof
applies `geometricGraphJets_of_physicalTimeNorms` and `physicalTimeReadout_of_graphJets` to the
expansion of the step, with the cost `D ^ (a + 1)` per spatial derivative for the mean part
and `λ ^ 2` for the oscillatory profiles, and bounds the constants by
`terminalGraphReadoutScalars_le`. -/
theorem polynomialTimeBounds_of_selectedProfileGraphTimeBounds
    {q B E : ℕ} {M O R W L : ℝ} {Kparent : ℕ → ℝ}
    (hBase : Real.exp 1 ≤ P.frequency 0)
    (hL : 1 ≤ L) (hKparent : ∀ m, 0 ≤ Kparent m)
    (hM : 0 ≤ M) (hO : 0 ≤ O) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hOldWave : D ^ (max a 1 + 1) ≤ freq ^ (1 / 2 : ℝ))
    (hCost : terminalGraphReadoutCost q (depth + q + 1) L
      (InductiveEulerStage.stageCoframeOrderConstant Kparent (depth + q + 1)) M O R W ≤ μ)
    (hCoframe : ∀ t ∈ I, ∀ m ≤ depth + q + 1, ∀ x, ell ^ m *
      ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ ((Tip).parent.flow t 0)
        ((Tip).parent.flow 0 t y)) x‖ ≤ L * D)
    (hParent : TerminalMixedJetBound 0 Schild q 5 μ (μ ^ B) Kparent (Tip).parent.velocity)
    (hEnvelope : ∀ t ∈ Icc t₀ (t₀ + 1 / (Input).window.physical.rate),
      gamma t ≤ Real.exp 3 * next ^ (-4 : ℝ))
    (hNorm : c.SelectedProfileGraphTimeBounds n q E M O R W) :
    c.PolynomialApproximationTimeBounds q (terminalGraphReadoutPower q B E) n ∧
      ∀ m ≤ depth, c.PolynomialMeanTimeBound q m
        (terminalGraphReadoutPower q B E + 9*(a+1)*(m+1+q)) n := by
  let d := Input
  let b := Approx
  let N := depth+q+1
  let Cparent := InductiveEulerStage.stageCoframeOrderConstant Kparent N
  -- `S`: the interval of the time cutoff inside the slab; `Γ`: the bound of the weight on it
  let S := Icc t₀ (min Schild (t₀ + 1 / d.window.physical.rate))
  let Γ := Real.exp 3 * next ^ (-4 : ℝ)
  have hFrame : Schild = P.slab (n+2) t₀ := rfl
  have hμ : 1 ≤ μ := one_le_two.trans d.parent_frequency_ge_two
  have hμ₀ : 0 ≤ μ := zero_le_one.trans hμ
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hf : 1 ≤ freq := d.child_frequency_ge_one
  have hf₀ : 0 < freq := zero_lt_one.trans_le hf
  have hNext : next = freq ^ frequencyExponent P.exponentParameter (P.order (n+3)) :=
    P.frequency_step (n+2)
  have hn₀ : 0 ≤ next := hNext ▸ pow_nonneg hf₀.le _
  have hΓ : 0 ≤ Γ := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hn₀ _)
  have hT : 0 < Schild := d.time_pos
  have hT' : 0 < P.slab (n+2) t₀ := hT
  -- the inverse of the length of the slab is at most `μ`
  have hInv : Schild⁻¹ ≤ μ := by
    refine (P.terminal_slab_inv_le hBase (n+1) (Tip).next_activation_nonnegative).trans ?_
    nth_rw 2 [← Real.rpow_one μ]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by norm_num)
  have hBoundS : S ⊆ Icc t₀ Schild := Icc_subset_Icc_right (min_le_left _ _)
  have hGammaS (t : ℝ) (ht : t ∈ S) : gamma t ≤ Γ :=
    hEnvelope t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  -- the switch term vanishes at the times outside `S`
  have hZeroS (t : ℝ) (ht : t ∈ I) (hNot : t ∉ S) (x : Vec3 × ℝ) :
      (SwitchProfile).val.val.val (t,x) = 0 := by
    exact d.activationSwitch_eq_zero_outside ht
      (fun h => hNot ⟨h.1, le_min ht.2 h.2⟩) x.1 x.2
  -- the costs of one spatial derivative: `D ^ (a + 1)` for the mean part, `λ ^ 2` for the rest
  have hWave := terminalWaveSpatialRate_le hf₀ hOldWave
  have hBmean : 1 ≤ D ^ (a+1) := one_le_pow₀ hD
  have hBwave : D ^ (a+1) ≤ freq ^ (2 : ℕ) := by
    calc
      _ ≤ D ^ (max a 1 +1) := pow_le_pow_right₀ hD (Nat.succ_le_succ (le_max_left _ _))
      _ ≤ freq ^ (1/2 : ℝ) := hOldWave
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hcP : 0 ≤ Cparent := zero_le_one.trans (InductiveEulerStage.stageCoframeOrderConstant_ge_one Kparent hKparent N)
  -- the time derivatives of the parent, with the cost `D ^ (a + 1)` per spatial derivative
  have hParents (i : ℕ) (hi : i ≤ q) (m : ℕ) (hm : m ≤ N) (t : ℝ) (ht : t ∈ I) (x : Vec3) :
      ‖iteratedFDeriv ℝ m (slabTimeJet 0 Schild i (Tip).parent.velocity t) x‖ ≤
        (Cparent * μ^B) * (D^(a+1))^m := by
    refine (hParent i hi m t ht x).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right (InductiveEulerStage.le_stageCoframeOrderConstant Kparent hKparent hm) (by positivity))
      ?_ (by positivity) (by positivity)
    rw [← pow_mul D, ← pow_mul μ]
    apply pow_le_pow_right₀ hμ
    have h₁ : 5 ≤ 9*(a+1) := by
      have : 9 ≤ 9*(a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right m h₁
  let Ψ := terminalGraphReadoutPower q B E
  have hCost' : terminalGraphReadoutCost q N L Cparent M O R W ≤ μ := hCost
  have hExp : depth = 6 * frequencyExponent P.exponentParameter (P.order (n+3)) := rfl
  have hDepth : 2 ≤ depth := d.depth_ge_two
  obtain ⟨hMean,hOsc,hTail,hSwitch⟩ := hNorm
  -- from the profile norms to bounds for the Eulerian readings of the four profiles
  obtain ⟨hm,ho,hr,hs⟩ := b.geometricGraphJets_of_physicalTimeNorms
    ((by decide : 1 ≤ 2).trans d.depth_ge_two)
    d.parent.deformationOn.flow d.parent.smooth_velocity (fun t _ => (Tip).parent.periodic_velocity t)
    (Tip).next_activation_nonnegative d.launch_time_mem.2 gamma d.centerWeight_continuous d.centerWeight_pos
    d.centerWeight_le_one (isClosed_tsupport _) d.leading_inactive
    (show IsClosed S from isClosed_Icc) hBoundS hZeroS hΓ hGammaS
    d.regularity.envelope_pos (Real.rpow_pos_of_pos hf₀ _) hD hf hL
    (by positivity) (by positivity) (by positivity) (by positivity) d.radius_inv.le rfl d.carrier_bound
    hCoframe hMean hOsc hTail hSwitch hWave
  -- from these to the time derivatives at a fixed point of the mean part, of `V` and of `R_V`
  have hRead (i : ℕ) (hi : i ≤ q) (m : ℕ) (t : ℝ) (ht : t ∈ I) :=
    b.physicalTimeReadout_of_graphJets d.parent.deformationOn.flow d.parent.smooth_velocity
      (fun t _ => (Tip).parent.periodic_velocity t) hBmean hBwave (by positivity)
      (by unfold materialGraphFactor terminalTimeExtraction; positivity)
      (by unfold materialGraphFactor terminalTimeExtraction; positivity)
      (by unfold materialGraphFactor terminalTimeExtraction; positivity)
      (by unfold materialGraphFactor terminalTimeExtraction; positivity)
      hParents hm ho hr hs (i := i) (m := m) hi ht
  have hCarrierRate (i : ℕ) (hi : i ≤ q) (m : ℕ) :
      (freq ^ (2 : ℕ)) ^ (m+1+i) ≤ freq ^ (2 * ((m : ℝ)+1)+2*q) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hf
    push_cast
    have : (i : ℝ) ≤ q := by exact_mod_cast hi
    linarith
  have hResidualRate (i : ℕ) (hi : i ≤ q) :
      (freq ^ (2 : ℕ)) ^ (2+i) ≤ freq ^ (2 * ((q : ℝ)+2)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hf
    push_cast
    have : (i : ℝ) ≤ q := by exact_mod_cast hi
    linarith
  -- all constants together are at most `μ ^ Ψ`, by the hypothesis `hCost`
  have hScalars (i : ℕ) (hi : i ≤ q) (m : ℕ) (hm : m ≤ N) :=
    terminalGraphReadoutScalars_le (T := Schild) (parentPower := B) (profilePower := E)
      hμ hT hInv hf hL hcP hM hO hR hW hCost' hi hm hExp hNext
  constructor
  -- the approximate solution `V` and its residual `R_V`
  · intro i hi t ht
    constructor
    · intro m hmi
      have hOrder : i + m + 1 ≤ N := by dsimp only [N]; omega
      have hV := ((hRead i hi m t ht).1 hOrder).2.2
      have hS := (hScalars i hi m (by dsimp only [N]; omega)).2.1
      refine hV.trans ((by
        calc
          _ = _ := by dsimp only [N]; rw [hFrame]; ring
          _ ≤ (μ ^ Ψ) * (freq ^ (2 : ℕ)) ^ (m+1+i) :=
            mul_le_mul_of_nonneg_right hS (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (hCarrierRate i hi m) (by positivity)))
    · have hOrder : i + 2 ≤ N := by
        dsimp only [N]
        omega
      have hR := ((hRead i hi 0 t ht).2 hOrder).2
      have hS := (hScalars i hi 0 (Nat.zero_le N)).2.2
      refine hR.trans ((by
        calc
          _ = _ := by dsimp only [N,Γ]; rw [hFrame]; ring
          _ ≤ (μ ^ Ψ * next ^ (-4 : ℝ)) * (freq ^ (2 : ℕ)) ^ (2+i) :=
            mul_le_mul_of_nonneg_right hS (by positivity)
          _ ≤ (μ ^ Ψ * next ^ (-4 : ℝ)) * freq ^ (2 * ((q : ℝ)+2)) :=
            mul_le_mul_of_nonneg_left (hResidualRate i hi) (by positivity)
          _ = _ := by ring))
  -- the mean part: it keeps `λ ^ (-5/2)`, and its spatial derivatives cost powers of `μ` only
  · intro m hmi t ht
    have hOrder : q + m + 1 ≤ N := by dsimp only [N]; omega
    have hMread := ((hRead q le_rfl m t ht).1 hOrder).1
    have hS := (hScalars q le_rfl m (by dsimp only [N]; omega)).1
    refine ⟨hMread.1, hMread.2.trans ?_⟩
    calc
      _ = _ := by dsimp only [N]; rw [hFrame]; ring
      _ ≤ (μ ^ Ψ * freq ^ (-5/2 : ℝ)) * (D^(a+1))^(m+1+q) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by
        simp only [← pow_mul, Nat.mul_assoc]
        rw [mul_right_comm, ← pow_add]
        simp only [Ψ, neg_div]

end

end TorusEuler.ScheduledEulerConstruction
