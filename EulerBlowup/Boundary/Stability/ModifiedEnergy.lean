/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# The modified energy `E_{4,m}` and its inner and outer components

## Motivation

Which energy does the Euler bootstrap control, and why is it not the Boussinesq energy `E₄`?
The truncation of the profile changes two weights of `ξ₁` far from the origin, and the
bootstrap needs the energy as a part inside the circle `|x| = ν/2` and a part outside it. (step
4 of the Euler outline; questions `bb-steps` and `bb-euler`)

## The idea

For 3D Euler the profile `θ̄₀ = χ_ν (m_ν + θ̄)` of Part I (6.64) need not have
`∂_y θ̄₀(0, y) = 0` in the transition `ν ≤ y ≤ 2ν` of the cutoff, so `ξ = θ_y` need not vanish on
the axis there and the weights
`φ₃`, `φ_{g,3}` with the factor `|x₁|^(-1/2)` are replaced beyond `|x| = ν/2` by
`p₆₅ |x|^(1/7)` and `p₉₂ |x|^(α_{g,n})` (Part I (6.74), `modifiedDecayWeight`,
`modifiedGrowWeight`). The energy `E_{4,m}(W₁, W)` of Part I (6.75) is `E₄(W₁, W)` with these two
weights in the two norms of `ξ₁`.

The bootstrap of Section 6.5 treats the two norms of `ξ₁` separately inside and outside
`|x| = ν/2`: inside they are the Boussinesq components, outside Proposition 6.15 controls them by
their values on the circle. This file writes `E_{4,m}` accordingly as the maximum of the sixteen
Boussinesq components on the inner domains (`innerDomain`: the components of `ξ₁` with `φ₃`,
`φ_{g,3}` only on `|x| < ν/2`) and of the two outer components `ξ₁ ρ` with the far weights on
`|x| ≥ ν/2` (`modifiedEnergy₄_eq_max`). On the circle the far weights are below `φ₃` and
`φ_{g,3}` (`farWeight_le`), so the outer components are controlled there by the inner part of the
energy when `ξ₁` is continuous (`ofReal_outer_le_inner`): a point of the circle is a limit of
points inside it.

## Main results

* `modifiedEnergy₄ ν W₁ W` (definition): Part I (6.75); `modifiedEnergy ν f = modifiedEnergy₄ ν f f`
  (`modifiedEnergy_eq_modifiedEnergy₄`), the initial energy `E_in,m` of Theorem 5.
* `farWeight`, `outerScale` (definitions): the far weights `p₆₅ |x|^(1/7)`, `p₉₂ |x|^(α_{g,n})`
  and the couplings `1`, `μ_{g,3}` of the two outer components, with `farWeight_nonneg`,
  `continuous_farWeight` and `outerScale_pos`.
* `innerDomain`, `outerDomain`, `inflowSet` (definitions): the domains of the sixteen inner
  components, the set `|x| ≥ ν/2` of the quadrant and the circle `|x| = ν/2` in the quadrant.
* `innerEnergy`, `outerEnergy` (definitions): the two parts of the energy, with `le_innerEnergy`
  and `le_outerEnergy`.
* `modifiedEnergy₄_eq_max`: `E_{4,m}` is the maximum of its inner and outer parts (all `ν` and
  all states).
* `modifiedDecayWeight_of_lt`, `modifiedDecayWeight_of_le`, `modifiedGrowWeight_of_lt`,
  `modifiedGrowWeight_of_le`: the modified weights are `φ₃`, `φ_{g,3}` inside the circle and the
  far weights outside.
* `farWeight_le`: `p₆₅ |x|^(1/7) ≤ φ₃(x)` and `p₉₂ |x|^(α_{g,n}) ≤ φ_{g,3}(x)` (all points).
* `ofReal_outer_le_inner`: at a point of the inflow set where `ξ₁` is continuous, each outer
  component is at most the inner part of the energy (all `ν` and all states).

## Relations

The modified weights and the initial energy `modifiedEnergy` are defined in
`Interfaces/Statements.lean`. The sixteen components, their couplings and their domains are
those of `EnergyComponent` (`BoussinesqBlowup/Boundary/Analysis/EnergyBootstrap.lean`).

More than forty modules use the definitions. `Bootstrap.lean` and `HolderBound.lean` use
`modifiedEnergy₄_eq_max` and `le_innerEnergy` to treat the energy component by component.
`FarField.lean`, `FarFieldBounds.lean` and `FarFieldCharacteristics.lean` bound the outer
components by their values on the inflow set, and `Bootstrap.lean` bounds these values with
`ofReal_outer_le_inner`. `WallHistory.lean` uses `modifiedEnergy_eq_modifiedEnergy₄` for the
energy at time zero, and `Blowup/InitialData.lean` uses `farWeight_le` to bound the modified
energy of the data by the Boussinesq energy `E₄`.

## What stays open

Nothing in this module: it has definitions and identities. The estimates of the inner and the
outer components are in the modules named above.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.74), (6.75), Proposition 6.15
  and Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal Topology

set_option linter.missingDocs true

/-- The modified energy `E_{4,m}(W₁, W)` of Part I (6.75): the energy `E₄(W₁, W)` with the weights
`φ₃`, `φ_{g,3}` of the two norms of `ξ₁` replaced by `φ_{3,m}`, `φ_{g,3,m}` of (6.74). -/
def modifiedEnergy₄ (ν : ℝ) (W₁ W : PerturbationState) : ℝ≥0∞ :=
  max (max (⨆ i : Fin 2, weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i)))
    (⨆ i : Fin 2, ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
      weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (growWeight (Fin.castLE (by norm_num) i))))
  (max (max (ENNReal.ofReal (√2 / holderCoupling) * weightedNorm W₁.omega axisWeight)
      (max (weightedNorm W₁.xi (modifiedDecayWeight ν))
        (ENNReal.ofReal (growScale 2) * weightedNorm W₁.xi (modifiedGrowWeight ν))))
    (max (⨆ i : Fin 3, ENNReal.ofReal (holderScale i) * weightedHolder i (W₁.component i))
      (scalarEnergy W₁ W)))

/-- The initial energy `E_in,m` of Part I (6.15) is `E_{4,m}(f, f)`. -/
theorem modifiedEnergy_eq_modifiedEnergy₄ (ν : ℝ) (f : PerturbationState) :
    modifiedEnergy ν f = modifiedEnergy₄ ν f f :=
  rfl

/-! ### The far weights -/

/-- The far weights `p₆₅ |x|^(1/7)` and `p₉₂ |x|^(α_{g,n})` of `φ_{3,m}` and `φ_{g,3,m}` beyond
`|x| = ν/2`, Part I (6.74). -/
def farWeight (j : Fin 2) (x : ℝ^2) : ℝ :=
  ![(decayCoeff 2 4 : ℝ) * ‖x‖ ^ (1 / 7 : ℝ), (growCoeff 2 1 : ℝ) * ‖x‖ ^ (growExponent : ℝ)] j

/-- The couplings `1` and `μ_{g,3}` of the two outer components in `E_{4,m}`. -/
def outerScale (j : Fin 2) : ℝ :=
  ![1, (growScale 2 : ℝ)] j

/-- The two couplings `1` and `μ_{g,3}` are positive. -/
theorem outerScale_pos (j : Fin 2) : 0 < outerScale j := by
  fin_cases j <;> norm_num [outerScale, growScale]

/-- The two far weights are nonnegative. -/
theorem farWeight_nonneg (j : Fin 2) (x : ℝ^2) : 0 ≤ farWeight j x := by
  fin_cases j <;> simp only [farWeight, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;>
    exact mul_nonneg (by norm_num [decayCoeff, growCoeff]) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The far weights are continuous: their exponents `1/7` and `α_{g,n}` are positive. -/
theorem continuous_farWeight (j : Fin 2) : Continuous (farWeight j) := by
  have hc : ∀ a : ℝ, 0 ≤ a → Continuous fun x : ℝ^2 ↦ ‖x‖ ^ a := fun a ha ↦
    continuous_norm.rpow_const fun _ ↦ Or.inr ha
  fin_cases j
  · exact continuous_const.mul (hc _ (by norm_num))
  · exact continuous_const.mul (hc _ (by norm_num [growExponent]))

/-- Inside `|x| < ν/2` the weight `φ_{3,m}` is the Boussinesq weight `φ₃`. -/
theorem modifiedDecayWeight_of_lt {ν : ℝ} {x : ℝ^2} (hx : ‖x‖ < ν / 2) :
    modifiedDecayWeight ν x = decayWeight 2 x := by
  simp [modifiedDecayWeight, hx]

/-- From `|x| = ν/2` on the weight `φ_{3,m}` is the far weight `p₆₅ |x|^(1/7)`. -/
theorem modifiedDecayWeight_of_le {ν : ℝ} {x : ℝ^2} (hx : ν / 2 ≤ ‖x‖) :
    modifiedDecayWeight ν x = farWeight 0 x := by
  simp [modifiedDecayWeight, farWeight, not_lt.mpr hx]

/-- Inside `|x| < ν/2` the weight `φ_{g,3,m}` is the Boussinesq weight `φ_{g,3}`. -/
theorem modifiedGrowWeight_of_lt {ν : ℝ} {x : ℝ^2} (hx : ‖x‖ < ν / 2) :
    modifiedGrowWeight ν x = growWeight 2 x := by
  simp [modifiedGrowWeight, hx]

/-- From `|x| = ν/2` on the weight `φ_{g,3,m}` is the far weight `p₉₂ |x|^(α_{g,n})`. -/
theorem modifiedGrowWeight_of_le {ν : ℝ} {x : ℝ^2} (hx : ν / 2 ≤ ‖x‖) :
    modifiedGrowWeight ν x = farWeight 1 x := by
  simp [modifiedGrowWeight, farWeight, not_lt.mpr hx]

/-- The far weights are summands of `φ₃` and `φ_{g,3}`: `p₆₅ |x|^(1/7) ≤ φ₃(x)` and
`p₉₂ |x|^(α_{g,n}) ≤ φ_{g,3}(x)`, so `φ_{3,m} ≤ φ₃` and `φ_{g,3,m} ≤ φ_{g,3}`. -/
theorem farWeight_le (x : ℝ^2) :
    farWeight 0 x ≤ decayWeight 2 x ∧ farWeight 1 x ≤ growWeight 2 x := by
  have hn := norm_nonneg x
  have hc : ∀ k : Fin 5, (0 : ℝ) ≤ decayCoeff 2 k := fun k ↦ by
    fin_cases k <;> norm_num [decayCoeff]
  have hdec : farWeight 0 x ≤ decayWeight 2 x := by
    have hA : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * ∑ k : Fin 3,
        (decayCoeff 2 (Fin.castLE (by norm_num) k) : ℝ) *
          ‖x‖ ^ (decayExponent 2 (Fin.castLE (by norm_num) k) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg hn _))
    have h3 : 0 ≤ (decayCoeff 2 (Fin.natAdd 3 (0 : Fin 2)) : ℝ) *
        ‖x‖ ^ (decayExponent 2 (Fin.natAdd 3 (0 : Fin 2)) : ℝ) :=
      mul_nonneg (hc _) (Real.rpow_nonneg hn _)
    have h4 : (decayCoeff 2 (Fin.natAdd 3 (1 : Fin 2)) : ℝ) *
        ‖x‖ ^ (decayExponent 2 (Fin.natAdd 3 (1 : Fin 2)) : ℝ) = farWeight 0 x := by
      norm_num [decayExponent, Fin.natAdd, farWeight]
    unfold decayWeight
    rw [Fin.sum_univ_two]
    linarith
  refine ⟨hdec, ?_⟩
  have hφ : 0 ≤ decayWeight 2 x := (farWeight_nonneg 0 x).trans hdec
  have h0 : 0 ≤ (growCoeff 2 0 : ℝ) * ‖x‖ ^ (growWeightExponent 2 0 : ℝ) :=
    mul_nonneg (by norm_num [growCoeff]) (Real.rpow_nonneg hn _)
  have h1 : (growCoeff 2 1 : ℝ) * ‖x‖ ^ (growWeightExponent 2 1 : ℝ) = farWeight 1 x := rfl
  unfold growWeight
  rw [Fin.sum_univ_two]
  linarith

/-! ### The inner and outer domains -/

/-- The inner domains of the sixteen components: the domains of the Boussinesq components of
`E₄`, except that the two norms of `ξ₁` (index `2` of the decaying and the growing weights) are
taken only on `|x| < ν/2`, where `φ_{3,m} = φ₃` and `φ_{g,3,m} = φ_{g,3}`. -/
def innerDomain (ν : ℝ) : (c : EnergyComponent) → Set c.Point
  | .decay i => {x | x ∈ quadrant ∧ (i = 2 → ‖x‖ < ν / 2)}
  | .axis => quadrant
  | .holder i => (EnergyComponent.holder i).domain
  | .grow i => {x | x ∈ quadrant ∧ (i = 2 → ‖x‖ < ν / 2)}
  | .scalar _ => univ

/-- The outer domain `ℝ²₊₊ ∩ {|x| ≥ ν/2}` of the two outer components. -/
def outerDomain (ν : ℝ) : Set (ℝ^2) :=
  {x | x ∈ quadrant ∧ ν / 2 ≤ ‖x‖}

/-- The inflow set `ℝ²₊₊ ∩ {|x| = ν/2}` of the outer domain. -/
def inflowSet (ν : ℝ) : Set (ℝ^2) :=
  {x | x ∈ quadrant ∧ ‖x‖ = ν / 2}

/-- The inner domain of each component is contained in the domain of the component. -/
theorem innerDomain_subset (ν : ℝ) (c : EnergyComponent) : innerDomain ν c ⊆ c.domain := by
  cases c with
  | decay i => exact fun _ hx ↦ hx.1
  | axis => exact subset_rfl
  | holder i => exact subset_rfl
  | grow i => exact fun _ hx ↦ hx.1
  | scalar k => exact subset_rfl

/-- The inner part of `E_{4,m}`: the supremum of the sixteen components on their inner domains. -/
def innerEnergy (ν : ℝ) (W₁ W : PerturbationState) : ℝ≥0∞ :=
  ⨆ c : EnergyComponent, ⨆ p ∈ innerDomain ν c, ENNReal.ofReal (c.scale * |c.value W₁ W p|)

/-- The outer part of `E_{4,m}`: the norms of `ξ₁` with the far weights on `|x| ≥ ν/2`. -/
def outerEnergy (ν : ℝ) (W₁ : PerturbationState) : ℝ≥0∞ :=
  ⨆ j : Fin 2, ⨆ x ∈ outerDomain ν, ENNReal.ofReal (outerScale j * |W₁.xi x * farWeight j x|)

/-! ### `E_{4,m}` as the maximum of the inner and outer parts -/

/-- Each inner component is below the inner part of the energy. -/
theorem le_innerEnergy {ν : ℝ} {W₁ W : PerturbationState} (c : EnergyComponent) {p : c.Point}
    (hp : p ∈ innerDomain ν c) :
    ENNReal.ofReal (c.scale * |c.value W₁ W p|) ≤ innerEnergy ν W₁ W :=
  le_iSup_of_le (f := fun c : EnergyComponent ↦ ⨆ p ∈ innerDomain ν c,
    ENNReal.ofReal (c.scale * |c.value W₁ W p|)) c (le_iSup₂_of_le p hp le_rfl)

/-- Each outer component is below the outer part of the energy. -/
theorem le_outerEnergy {ν : ℝ} {W₁ : PerturbationState} (j : Fin 2) {x : ℝ^2}
    (hx : x ∈ outerDomain ν) :
    ENNReal.ofReal (outerScale j * |W₁.xi x * farWeight j x|) ≤ outerEnergy ν W₁ :=
  le_iSup_of_le j (le_iSup₂_of_le x hx le_rfl)

private theorem enorm_mul_eq (f ρ : ℝ^2 → ℝ) (x : ℝ^2) :
    ‖f x * ρ x‖ₑ = ENNReal.ofReal (1 * |f x * ρ x|) := by
  rw [one_mul, Real.eNorm_eq_ofReal_abs]

private theorem ofReal_mul_enorm_eq {μ : ℝ} (hμ : 0 ≤ μ) (f ρ : ℝ^2 → ℝ) (x : ℝ^2) :
    ENNReal.ofReal μ * ‖f x * ρ x‖ₑ = ENNReal.ofReal (μ * |f x * ρ x|) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ]

private theorem scaled_weightedNorm_eq {μ : ℝ} (hμ : 0 ≤ μ) (f ρ : ℝ^2 → ℝ) :
    ENNReal.ofReal μ * weightedNorm f ρ =
      ⨆ x ∈ quadrant, ENNReal.ofReal (μ * |f x * ρ x|) := by
  simp only [weightedNorm, supNormOn, ENNReal.mul_iSup, ofReal_mul_enorm_eq hμ]

/-- **`E_{4,m}` is the maximum of its inner and outer parts.** For every `ν` and every pair of
states, `E_{4,m}(W₁, W)` is the larger of the supremum of the sixteen components on their inner
domains and of the two norms of `ξ₁` with the far weights on `|x| ≥ ν/2`. The bootstrap uses it
to bound the energy component by component: the inner components as for Boussinesq, the outer
ones by Proposition 6.15. Proof: each weighted norm is a supremum over the quadrant, and the two
norms of `ξ₁` are split at `|x| = ν/2`, where the modified weights change from `φ₃`, `φ_{g,3}` to
the far weights. -/
theorem modifiedEnergy₄_eq_max (ν : ℝ) (W₁ W : PerturbationState) :
    modifiedEnergy₄ ν W₁ W = max (innerEnergy ν W₁ W) (outerEnergy ν W₁) := by
  have hτ : (0 : ℝ) ≤ √2 / holderCoupling :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num [holderCoupling])
  have hh (i : Fin 3) : (0 : ℝ) ≤ holderScale i := (EnergyComponent.scale_pos (.holder i)).le
  have hgs (i : Fin 3) : (0 : ℝ) ≤ growScale i := (EnergyComponent.scale_pos (.grow i)).le
  set I := innerEnergy ν W₁ W
  set O := outerEnergy ν W₁
  have hI (c : EnergyComponent) {p : c.Point} (hp : p ∈ innerDomain ν c) :
      ENNReal.ofReal (c.scale * |c.value W₁ W p|) ≤ I :=
    le_innerEnergy c hp
  have hO (j : Fin 2) {x : ℝ^2} (hx : x ∈ outerDomain ν) :
      ENNReal.ofReal (outerScale j * |W₁.xi x * farWeight j x|) ≤ O :=
    le_outerEnergy j hx
  apply le_antisymm
  · -- every term of `E_{4,m}` is below the maximum
    have hdec (i : Fin 2) : weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (decayWeight (Fin.castLE (by norm_num) i)) ≤ I := by
      refine iSup₂_le fun x hx ↦ ?_
      rw [enorm_mul_eq]
      refine hI (.decay (Fin.castLE (by norm_num) i)) ⟨hx, fun h ↦ ?_⟩
      fin_cases i <;> simp_all
    have hgr (i : Fin 2) : ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
        weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
          (growWeight (Fin.castLE (by norm_num) i)) ≤ I := by
      rw [scaled_weightedNorm_eq (hgs _)]
      refine iSup₂_le fun x hx ↦ hI (.grow (Fin.castLE (by norm_num) i)) ⟨hx, fun h ↦ ?_⟩
      fin_cases i <;> simp_all
    have hax : ENNReal.ofReal (√2 / holderCoupling) * weightedNorm W₁.omega axisWeight ≤ I := by
      rw [scaled_weightedNorm_eq hτ]
      exact iSup₂_le fun x hx ↦ hI .axis hx
    have hxi : weightedNorm W₁.xi (modifiedDecayWeight ν) ≤ max I O := by
      refine iSup₂_le fun x hx ↦ ?_
      rw [enorm_mul_eq]
      rcases lt_or_ge ‖x‖ (ν / 2) with h | h
      · rw [modifiedDecayWeight_of_lt h]
        exact le_max_of_le_left (hI (.decay 2) ⟨hx, fun _ ↦ h⟩)
      · rw [modifiedDecayWeight_of_le h]
        exact le_max_of_le_right (hO 0 ⟨hx, h⟩)
    have hxig : ENNReal.ofReal (growScale 2) * weightedNorm W₁.xi (modifiedGrowWeight ν) ≤
        max I O := by
      rw [scaled_weightedNorm_eq (hgs 2)]
      refine iSup₂_le fun x hx ↦ ?_
      rcases lt_or_ge ‖x‖ (ν / 2) with h | h
      · rw [modifiedGrowWeight_of_lt h]
        exact le_max_of_le_left (hI (.grow 2) ⟨hx, fun _ ↦ h⟩)
      · rw [modifiedGrowWeight_of_le h]
        exact le_max_of_le_right (hO 1 ⟨hx, h⟩)
    have hho (i : Fin 3) :
        ENNReal.ofReal (holderScale i) * weightedHolder i (W₁.component i) ≤ I := by
      rw [ofReal_mul_weightedHolder_eq i _ (hh i)]
      exact iSup₂_le fun q hq ↦ hI (.holder i) hq
    have hsc : scalarEnergy W₁ W ≤ I := by
      refine iSup_le fun k ↦ le_trans (le_of_eq ?_) (hI (.scalar k) (p := ()) (mem_univ _))
      simp only [EnergyComponent.scale, EnergyComponent.value]
      congr 1
      ring
    have hIm : I ≤ max I O := le_max_left _ _
    exact max_le (max_le ((iSup_le hdec).trans hIm) ((iSup_le hgr).trans hIm))
      (max_le (max_le (hax.trans hIm) (max_le hxi hxig))
        (max_le ((iSup_le hho).trans hIm) (hsc.trans hIm)))
  · -- every component is below `E_{4,m}`
    set E := modifiedEnergy₄ ν W₁ W
    have hT1 : (⨆ i : Fin 2, weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
        (decayWeight (Fin.castLE (by norm_num) i))) ≤ E :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hT2 : (⨆ i : Fin 2, ENNReal.ofReal (growScale (Fin.castLE (by norm_num) i)) *
        weightedNorm (W₁.component (Fin.castLE (by norm_num) i))
          (growWeight (Fin.castLE (by norm_num) i))) ≤ E :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hT3 : ENNReal.ofReal (√2 / holderCoupling) * weightedNorm W₁.omega axisWeight ≤ E :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hT4 : weightedNorm W₁.xi (modifiedDecayWeight ν) ≤ E :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
        (le_max_right _ _)))
    have hT5 : ENNReal.ofReal (growScale 2) * weightedNorm W₁.xi (modifiedGrowWeight ν) ≤ E :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
        (le_max_right _ _)))
    have hT6 : (⨆ i : Fin 3, ENNReal.ofReal (holderScale i) *
        weightedHolder i (W₁.component i)) ≤ E :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hT7 : scalarEnergy W₁ W ≤ E :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine max_le (iSup_le fun c ↦ iSup₂_le fun p hp ↦ ?_)
      (iSup_le fun j ↦ iSup₂_le fun x hx ↦ ?_)
    · cases c with
      | decay i =>
        obtain ⟨hx, hi⟩ := hp
        simp only [EnergyComponent.scale, EnergyComponent.value]
        fin_cases i
        · have h := le_iSup_of_le (f := fun i : Fin 2 ↦ weightedNorm
            (W₁.component (Fin.castLE (by norm_num) i)) (decayWeight (Fin.castLE (by norm_num) i)))
            0 (le_iSup₂_of_le p hx le_rfl)
          rw [enorm_mul_eq] at h
          exact h.trans hT1
        · have h := le_iSup_of_le (f := fun i : Fin 2 ↦ weightedNorm
            (W₁.component (Fin.castLE (by norm_num) i)) (decayWeight (Fin.castLE (by norm_num) i)))
            1 (le_iSup₂_of_le p hx le_rfl)
          rw [enorm_mul_eq] at h
          exact h.trans hT1
        · have hlt := hi rfl
          have h := le_iSup₂_of_le (f := fun x (_ : x ∈ quadrant) ↦
            ‖W₁.xi x * modifiedDecayWeight ν x‖ₑ) p hx le_rfl
          rw [enorm_mul_eq, modifiedDecayWeight_of_lt hlt] at h
          exact h.trans hT4
      | axis =>
        refine le_trans ?_ hT3
        rw [scaled_weightedNorm_eq hτ]
        exact le_iSup₂_of_le p hp le_rfl
      | holder i =>
        refine le_trans ?_ ((le_iSup_of_le i le_rfl).trans hT6)
        rw [ofReal_mul_weightedHolder_eq i _ (hh i)]
        exact le_iSup₂_of_le p hp le_rfl
      | grow i =>
        obtain ⟨hx, hi⟩ := hp
        simp only [EnergyComponent.scale, EnergyComponent.value]
        fin_cases i
        · refine le_trans ?_ ((le_iSup_of_le 0 le_rfl).trans hT2)
          rw [scaled_weightedNorm_eq (hgs _)]
          exact le_iSup₂_of_le p hx le_rfl
        · refine le_trans ?_ ((le_iSup_of_le 1 le_rfl).trans hT2)
          rw [scaled_weightedNorm_eq (hgs _)]
          exact le_iSup₂_of_le p hx le_rfl
        · have hlt := hi rfl
          refine le_trans ?_ hT5
          rw [scaled_weightedNorm_eq (hgs 2)]
          refine le_iSup₂_of_le p hx (le_of_eq ?_)
          rw [modifiedGrowWeight_of_lt hlt]
          rfl
      | scalar k =>
        refine le_trans (le_of_eq ?_) ((le_iSup_of_le k le_rfl).trans hT7)
        simp only [EnergyComponent.scale, EnergyComponent.value]
        congr 1
        ring
    · fin_cases j
      · have h := le_iSup₂_of_le (f := fun x (_ : x ∈ quadrant) ↦
          ‖W₁.xi x * modifiedDecayWeight ν x‖ₑ) x hx.1 le_rfl
        rw [enorm_mul_eq, modifiedDecayWeight_of_le hx.2] at h
        simpa [outerScale] using h.trans hT4
      · refine le_trans ?_ hT5
        rw [scaled_weightedNorm_eq (hgs 2)]
        refine le_iSup₂_of_le x hx.1 (le_of_eq ?_)
        rw [modifiedGrowWeight_of_le hx.2]
        simp [outerScale]

/-! ### The inflow values -/

/-- The weights `φ₃` and `φ_{g,3}` are continuous on the open quadrant. -/
theorem continuousAt_decayWeight_grow {x : ℝ^2} (hx : x ∈ quadrant) :
    ContinuousAt (decayWeight 2) x ∧ ContinuousAt (growWeight 2) x := by
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  have hn : ‖x‖ ≠ 0 := by
    intro h
    exact hx0 (by simpa using congrArg (fun y : ℝ^2 ↦ y 0) (norm_eq_zero.mp h))
  have hnorm (e : ℝ) : ContinuousAt (fun y : ℝ^2 ↦ ‖y‖ ^ e) x :=
    continuous_norm.continuousAt.rpow_const (Or.inl hn)
  have habs : ContinuousAt (fun y : ℝ^2 ↦ |y 0| ^ (-(1 / 2) : ℝ)) x :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).abs.continuousAt.rpow_const
      (Or.inl (abs_ne_zero.mpr hx0))
  have hdec : ContinuousAt (decayWeight 2) x := by
    unfold decayWeight
    refine (habs.mul (tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul
      (hnorm _))).add (tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul (hnorm _))
  refine ⟨hdec, ?_⟩
  unfold growWeight
  exact hdec.add (tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul (hnorm _))

/-- **The inflow values are controlled by the inner part of the energy.** At a point of the
circle `|x| = ν/2` in the open quadrant where `ξ₁` is continuous, each outer component is at most
the inner part of `E_{4,m}`. It matters because the far-field estimate bounds the outer
components by their values on this circle, where the flow enters the outer domain. Proof: the
far weight is below `φ₃` (`φ_{g,3}`), and the point is a limit of points of the quadrant inside
the circle, where the inner component of `ξ₁` lives. -/
theorem ofReal_outer_le_inner {ν : ℝ} (W₁ W : PerturbationState) {x : ℝ^2}
    (hx : x ∈ inflowSet ν) (hξ : ContinuousAt W₁.xi x) (j : Fin 2) :
    ENNReal.ofReal (outerScale j * |W₁.xi x * farWeight j x|) ≤ innerEnergy ν W₁ W := by
  obtain ⟨hxq, hxν⟩ := hx
  -- the inner components of `ξ₁`, as functions on the plane
  set ρ : ℝ^2 → ℝ := ![decayWeight 2, growWeight 2] j with hρ
  set c : EnergyComponent := ![EnergyComponent.decay 2, EnergyComponent.grow 2] j with hc
  have hρc : ContinuousAt ρ x := by
    fin_cases j
    · exact (continuousAt_decayWeight_grow hxq).1
    · exact (continuousAt_decayWeight_grow hxq).2
  have hfar : |W₁.xi x * farWeight j x| ≤ |W₁.xi x * ρ x| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (farWeight_nonneg j x)]
    fin_cases j
    · exact (farWeight_le x).1.trans (le_abs_self _)
    · exact (farWeight_le x).2.trans (le_abs_self _)
  have hinner : ∀ y ∈ quadrant, ‖y‖ < ν / 2 →
      ENNReal.ofReal (outerScale j * |W₁.xi y * ρ y|) ≤ innerEnergy ν W₁ W := by
    intro y hy hyν
    fin_cases j
    · simpa [outerScale, EnergyComponent.scale, EnergyComponent.value,
        PerturbationState.component, hρ] using
        le_innerEnergy (W := W) (EnergyComponent.decay 2) (p := y) ⟨hy, fun _ ↦ hyν⟩
    · simpa [outerScale, EnergyComponent.scale, EnergyComponent.value,
        PerturbationState.component, hρ] using
        le_innerEnergy (W := W) (EnergyComponent.grow 2) (p := y) ⟨hy, fun _ ↦ hyν⟩
  -- the points `s x`, `s → 1⁻`, lie in the quadrant inside the circle
  have hpath : Tendsto (fun s : ℝ ↦ s • x) (𝓝[<] 1) (𝓝 x) := by
    have h : Continuous fun s : ℝ ↦ s • x := continuous_id.smul continuous_const
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun y ↦ ENNReal.ofReal (outerScale j * |W₁.xi y * ρ y|)) x :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (hξ.mul hρc).abs)
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ENNReal.ofReal (outerScale j * |W₁.xi (s • x) * ρ (s • x)|) ≤
      innerEnergy ν W₁ W := by
    have hpos : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs hs1
    have hν : 0 < ν / 2 := hxν ▸ norm_pos_iff.mpr (fun h ↦ by
      have := hxq.1; simp [h] at this)
    refine hinner (s • x) ⟨?_, ?_⟩ ?_
    · simpa using mul_pos hs hxq.1
    · simpa using mul_pos hs hxq.2
    · rw [norm_smul, Real.norm_of_nonneg hs.le, hxν]
      exact mul_lt_of_lt_one_left hν hs1
  have hlim := le_of_tendsto (hcont.tendsto.comp hpath) hev
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlim
  exact mul_le_mul_of_nonneg_left hfar (outerScale_pos j).le

end Euler.BoundaryBlowup
