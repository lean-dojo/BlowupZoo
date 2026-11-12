/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Sobolev.Words.ValueIdentity
public import Euler.Original.Analysis.Energy.Coordinates.WordCoordinates

/-!
# The differentiated energy forcing

The forcing of a differentiated energy word, made of the source, the transport and the signed
pressure, equals the seven spatial correction terms of the differentiated equation. The
identity is proved first for general sources, then for the coercive projected source, and
finally from the raw-source and pressure field identities, for any equivalent higher
representative of the velocity.

## Main results

* `Euler.EnergyForcingIdentity.forcing_word_telescope`
* `Euler.ProjectedEnergyForcing.projected_forcing_word`
* `Euler.ProjectedForcingFields.forcing_word_of_fields`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.EnergyForcingIdentity

open InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure Euler.SobolevTransport
  Euler.SobolevL2Product Euler.SobolevMetricTransport Euler.GevreyDifferentiatedEquation
  Euler.GevreyCorrectionForcing Euler.EnergyWordCoordinates Euler.GevreyMetricComparison
  Euler.BaseWordMetric Euler.MildTopWord

variable (period : ℝ) [Fact (0 < period)]

/-- The H¹→L² transport depends on the velocity field and not on its Sobolev order. -/
private theorem transportOperator_of_value_eq {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period p) (v : SobolevSpace period q) (huv : value period u = value period v)
    (e : SobolevSpace period 1) : transportOperator period hp κ m u e =
    transportOperator period hq κ m v e := by
  rw [transportOperator_apply, transportOperator_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ scalarProduct_of_value_eq period hp hq
    (velocityComponents κ m i) u v huv (value period (derivativeOperator period 0 i e)))

/-- The metric transport of a concatenated energy word is the top transport of the spatial
telescope. -/
theorem metric_topTransport {s N : ℕ} (hs : 6 ≤ s) (hN : N + 6 ≤ s) (κ : ℝ) (m : ℝ^3)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s + 1))
    (hzu : value period z = value period u) (I : SobolevWord N) (a : BaseWord 6) :
    transportOperator period (by omega : 3 ≤ s) κ m z
      (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega)
          (energyWord I a) v) =
      topTransport period N hN (velocityComponents κ m) u v I a := by
  rw [topTransport_block period hN I a v]
  change _ =
      Euler.TransportL2Bilinear.transportL2Bilinear period (by norm_num : 3 ≤ 7)
      (velocityComponents κ m)
    (restrictOperator period (by omega : 7 ≤ s+1) u) _
  rw [Euler.TransportL2Bilinear.transportL2Bilinear_eq_metric]
  apply transportOperator_of_value_eq period (by omega : 3 ≤ s) (by norm_num : 3 ≤ 7) κ m z _ _ _
  exact hzu

/-- Negating a Sobolev field negates every external/base energy word. -/
private theorem energyValues_neg {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (u : SobolevSpace period s)
    (I : SobolevWord N) (a : BaseWord q) :
    energyValues period q N hN (-u) I a = -energyValues period q N hN u I a := by
  rw [← energyWordOperator_apply, ← energyWordOperator_apply, map_neg]

/-- The source, transport and signed-pressure forcing equals the seven correction terms. -/
theorem forcing_word_telescope {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A)
    (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N + 6 ≤ s) (κ : ℝ) (m : ℝ^3)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s + 1))
    (hzu : value period z = value period u)
    (f p0 p1 : SobolevSpace period s) (I : SobolevWord N) (a : BaseWord 6) :
    word period (-(transportBilinear period hs (velocityComponents κ m) hL u v + f -
      coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1))
      (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega)
            (energyWord I a) v) +
      A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f p0 p1 I a := by
  let raw := transportBilinear period hs (velocityComponents κ m) hL u v + f -
    coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1
  have hn (v' : SobolevSpace period s) :
      word period (-v') (energyLength_le hN I a) (energyWord I a) =
          -energyValues period 6 N hN v' I a :=
    (energyValues_eq_word period 6 N hN I a (-v')).symm.trans
      (energyValues_neg period 6 N hN v' I a)
  have hp : A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      -(A.operator (energyValues period 6 N hN (p0+p1) I a)) :=
    (congrArg A.operator (hn (p0+p1))).trans (map_neg A.operator _)
  have ht := metric_topTransport period hs hN κ m z u v hzu I a
  have he := congrFun (congrFun (correction_differentiated_identity period hs K K0 N hN
    (velocityComponents κ m) hL u v f p0 p1) I) a
  simp only [Pi.sub_apply] at he
  change word period (-raw) (energyLength_le hN I a) (energyWord I a) + _ + _ = _
  rw [hn raw, hp, ht]
  change energyValues period 6 N hN raw I a = _ at he
  rw [he]
  abel

end Euler.EnergyForcingIdentity

end

/-! ### The coercive projected source -/

noncomputable section

namespace Euler.ProjectedEnergyForcing

open InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse
  Euler.SobolevCoefficientPressure Euler.SobolevTransport Euler.EnergyWordCoordinates
  Euler.EnergyForcingIdentity
  Euler.GevreyCorrectionForcing Euler.GevreyDifferentiatedEquation
  Euler.GevreyMetricComparison Euler.BaseWordMetric
  Euler.MildTopWord

variable (period : ℝ) [Fact (0 < period)]

/-- The negative projected source splits into its two pressure solves, with the signs of the
PDE. -/
private theorem projected_negative_split {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (T F : SobolevSpace period s) :
    -(projectedSourceOperator period K κ m c hc hpos (T+F)) =
      -(T+F-coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos F)-
        coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos T)) :=
          by
  let P := pressureSobolevOperator period K κ m c hc hpos
  let G := coefficientSobolevOperator period K
  change -(T+F-G (P (T+F))) = -(T+F-G (P F)-G (P T))
  rw [map_add P T F, map_add G (P T) (P F)]
  abel

/-- The signed pressure is the negative sum of the two component pressure solves. -/
private theorem pressure_negative_split {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (T F : SobolevSpace period s) :
    -(pressureSobolevOperator period K κ m c hc hpos (T+F)) =
      -(pressureSobolevOperator period K κ m c hc hpos F +
          pressureSobolevOperator period K κ m c hc hpos T) := by
  rw [map_add]
  exact congrArg (fun x : SobolevSpace period s ↦ -x) (add_comm _ _)

/-- The coercive projected source and the signed pressure give the seven differentiated
correction terms. -/
private theorem projected_forcing_word {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A)
    (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N + 6 ≤ s) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s + 1))
    (hzu : value period z = value period u)
    (f : SobolevSpace period s) (I : SobolevWord N) (a : BaseWord 6) :
    word period (-(projectedSourceOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f)))
      (energyLength_le hN I a) (energyWord I a) +
      Euler.SobolevMetricTransport.transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega)
            (energyWord I a) v) +
      A.operator (word period (-(pressureSobolevOperator period K κ m c hc hpos
        (transportBilinear period hs (velocityComponents κ m) hL u v+f)))
        (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f)
        (pressureSobolevOperator period K κ m c hc hpos
          (transportBilinear period hs (velocityComponents κ m) hL u v)) I a := by
  let TV := transportBilinear period hs (velocityComponents κ m) hL u v
  let D :=
      wordOperator period
      (⟨⟨energyLength I a, Nat.lt_succ_of_le (energyLength_le hN I a)⟩, energyWord I a⟩ :
        SobolevWord s)
  let Tr := Euler.SobolevMetricTransport.transportOperator period (by omega : 3 ≤ s) κ m z
    (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega)
          (energyWord I a) v)
  have hf := projected_negative_split period K κ m c hc hpos TV f
  have hp := pressure_negative_split period K κ m c hc hpos TV f
  have he := forcing_word_telescope period hs K K0 N hN κ m hL z u v hzu f
    (pressureSobolevOperator period K κ m c hc hpos f)
    (pressureSobolevOperator period K κ m c hc hpos TV) I a
  have hh :=
      congrArg₂ (fun x y : LiftL2 period ↦ x + Tr + A.operator y) (congrArg D hf) (congrArg D hp)
  exact hh.trans he

end Euler.ProjectedEnergyForcing

end

/-! ### From the raw-source and pressure identities -/

noncomputable section

namespace Euler.ProjectedForcingFields

open InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure Euler.SobolevTransport
  Euler.MildTopWord Euler.EnergyWordCoordinates Euler.SobolevWordValueIdentity
  Euler.ProjectedEnergyForcing Euler.GevreyCorrectionForcing Euler.GevreyMetricComparison
  Euler.BaseWordMetric Euler.SobolevMetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- The raw-source and pressure identities determine the differentiated forcing, for any
equivalent higher representative `V` of the velocity. -/
theorem forcing_word_of_fields {s r : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A)
    (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N + 6 ≤ s) (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s + 1)) (V : SobolevSpace period r)
    (hzu : value period z = value period u) (hV : value period V = value period v)
    (f raw F P : SobolevSpace period s)
    (hraw : raw = transportBilinear period hs (velocityComponents κ m) hL u v + f)
    (hF : F = -(projectedSourceOperator period K κ m c hc hpos raw))
    (hP : P = -(pressureSobolevOperator period K κ m c hc hpos raw))
    (I : SobolevWord N) (a : BaseWord 6) (horder : 1 + energyLength I a ≤ r) :
    word period F (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V) +
      A.operator (word period P (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f)
        (pressureSobolevOperator period K κ m c hc hpos
          (transportBilinear period hs (velocityComponents κ m) hL u v)) I a := by
  let D :=
      wordOperator period
      (⟨⟨energyLength I a, Nat.lt_succ_of_le (energyLength_le hN I a)⟩, energyWord I a⟩ :
        SobolevWord s)
  let Tr := transportOperator period (by omega : 3 ≤ s) κ m z
  have hf' :=
      hF.trans
      (congrArg
        (fun x : SobolevSpace period s ↦ -(projectedSourceOperator period K κ m c hc hpos x)) hraw)
  have hp' :=
      hP.trans
      (congrArg
        (fun x : SobolevSpace period s ↦ -(pressureSobolevOperator period K κ m c hc hpos x)) hraw)
  have hblock := boundedWordBlock_of_value_eq period V v hV horder
    (by have := energyLength_le hN I a; omega : 1+energyLength I a ≤ s+1) (energyWord I a)
  have he := congrArg₂ (fun x y : SobolevSpace period s ↦ D x+
    Tr (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V) + A.operator (D y))
        hf' hp'
  have ht := congrArg (fun b : SobolevSpace period 1 ↦
    D (-(projectedSourceOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f)))+Tr b+
    A.operator (D (-(pressureSobolevOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f))))) hblock
  exact he.trans
      (ht.trans (projected_forcing_word period hs K K0 N hN κ m c hc hpos hL z u v hzu f I a))

end Euler.ProjectedForcingFields

end
