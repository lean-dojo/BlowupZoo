/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Field.Bounds.GraphBounds

public import Euler.Analysis.Fields.Tower.JetLp
import Euler.Packets.Field.Sobolev.Basic
public import Euler.Packets.Lifted.Coefficient
import Euler.Analysis.Cylinder.Lifted.Smooth.TimeFieldBounds
import Euler.Analysis.Cylinder.Jets.Lp.Algebra
import CAS.CEGA

/-!
# Weighted bounds for the lifted coefficient

The flow bootstrap of §3.8 needs bounds `B R_bⁿ (n!)²` for the derivative word sums in `L∞` and
`L²` of the transport field `b = (κz, m₀·z)`, with `z = z^a + e`, `B ≤ 2k^{-1/2}` and
`R_b = Pᶜ`. For the approximation alone this is (3.44), `‖b^a‖_ρ ≤ k⁻¹Pᶜ` in the weighted norm
(3.43). The word bounds of the packet give cylinder `L²` bounds on the tensor jets
(`Euler.PacketCylinderField.Field.WordBound.coverTensor_bound`). One fixed radius
`Euler.AllOrderDriftCorrection.liftedInputRadius R ρ` then controls the approximation, its normal
component and the correction together. The normal component `m₀·z^a` of the approximation is of
size `Cₙ/k` because `m·Aₚ = 0` for the transverse coefficients (hypothesis `hN`), and the
correction `e`, of weighted norm at most `Cₑ` (hypothesis `hE`), enters both components of `b`.
The resulting jet and `L²` bounds are
`liftedInputConstant·((C₀+Cₙ)/k+2Cₑ)` times `(liftedInputRadius)ⁿ(n!)²`.

## Main definitions

* `Euler.AllOrderDriftCorrection.liftedInputConstant`: the amplitude factor `1 + C_emb`.
* `Euler.AllOrderDriftCorrection.liftedInputRadius`: the common radius `1 + c(R + ρ⁻¹)`.

## Main results

* `Euler.PacketCylinderField.Field.WordBound.coverTensor_bound`: word bounds give cylinder `L²`
  bounds on the tensor jets.
* `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient_jet_bound`: the sup bound on the
  jets of the lifted coefficient.
* `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient_L2_bound`: the cylinder `L²`
  bound with the same constant and radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

section

/-! Cylinder L² tensor bounds from the ordered-word budgets of the finite packet. The single
coordinate conversion affects only the input radius. -/

noncomputable section


namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Finset Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderSobolevSpace Euler.CylinderJetLp Euler.CylinderCoordinates Euler.JetProductBounds
  Euler.H6Pressure Euler.PacketProfileRecursion Euler.Gevrey

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}
  {G : Field P T raw} {q : ℕ} {R A : ℝ}

/-- A word bound gives the cylinder `L²` bound `A (cR)ⁿ (n!)²` on the `n`th tensor jet, where `c` is
the norm of the coordinate change. -/
theorem WordBound.coverTensor_bound (hG : G.WordBound q R A 0)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    (eLpNorm (tensor P (G.toFieldTower.pointField t) n) 2 (liftMeasure P)).toReal ≤
      A * (‖coordinateEquiv.symm.toContinuousLinearMap‖*R)^n * (n.factorial : ℝ)^2 := by
  let J := toJet P (G.toFieldTower.realization (n+q) t)
  have hl : levelNorm P J n ≤ blockNorm P J q n := by
    have h := single_le_sum (s := range (q+1)) (f := fun r ↦ levelNorm P J (n+r))
      (fun r _ ↦ levelNorm_nonneg J) (show 0 ∈ range (q+1) by simp)
    simpa only [blockNorm, Nat.add_zero] using h
  have hb : levelNorm P J n ≤ A*majorant R 0 n :=
    hl.trans ((G.toFieldTower_blockNorm_le (n+q) q n le_rfl t).trans (hG n))
  apply (G.toFieldTower.coverTensor_norm_le_level (n+q) n (by omega) t).trans
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg _) n)).trans_eq
  simp only [majorant, Nat.add_zero, mul_pow]
  ring

end Euler.PacketCylinderField.Field

end

end

section

/-! One fixed coefficient radius controls both the cover sup norms and the cylinder L² norms of
the corrected lifted velocity. -/

noncomputable section


namespace Euler.AllOrderDriftCorrection

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.LiftedGradientSpace
  Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.LiftedSmoothTimeField
  Euler.LiftedTransportTrace Euler.MetricTransport Euler.CylinderCoordinates
  Euler.CylinderSobolevSpace Euler.SobolevGevreyOperators Euler.CylinderJetLp
  Euler.CylinderCoverDescent
open scoped ContDiff BoundedContinuousFunction

/-- The amplitude factor `1 + C_emb` from the Sobolev embedding in dimension three. -/
def liftedInputConstant (P : ℝ) [Fact (0 < P)] : ℝ := 1 + sobolevEmbeddingConstant P 3

/-- The common radius `1 + c(R + ρ⁻¹)` for the packet and correction jets. -/
@[expose] def liftedInputRadius (R ρ : ℝ) : ℝ :=
  1 + ‖coordinateEquiv.symm.toContinuousLinearMap‖ * (R + ρ⁻¹)

/-- The amplitude factor is at least one. -/
theorem liftedInputConstant_one_le (P : ℝ) [Fact (0 < P)] : 1 ≤ liftedInputConstant P := by
  have h := sobolevEmbeddingConstant_nonneg P 3
  dsimp [liftedInputConstant]
  linarith

/-- The amplitude factor dominates the embedding constant. -/
private theorem liftedInputConstant_embedding_le (P : ℝ) [Fact (0 < P)] :
    sobolevEmbeddingConstant P 3 ≤ liftedInputConstant P := by cas

/-- The common radius is positive. -/
theorem liftedInputRadius_pos (R ρ : ℝ) (hR : 0 ≤ R) (hρ : 0 < ρ) :
    0 < liftedInputRadius R ρ := by cas

/-- The common radius dominates the packet radius `c * R`, where `c` is the norm of the inverse
coordinate change. -/
theorem liftedInputRadius_packet (R ρ : ℝ) (hρ : 0 < ρ) :
    ‖coordinateEquiv.symm.toContinuousLinearMap‖ * R ≤ liftedInputRadius R ρ := by
  have h :=
      mul_nonneg (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap) (inv_nonneg.mpr hρ.le)
  dsimp [liftedInputRadius]
  nlinarith

/-- The common radius dominates the correction radius `cρ⁻¹`. -/
theorem liftedInputRadius_error (R ρ : ℝ) (hR : 0 ≤ R) :
    ‖coordinateEquiv.symm.toContinuousLinearMap‖ * ρ⁻¹ ≤ liftedInputRadius R ρ := by
  have h := mul_nonneg (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap) hR
  dsimp [liftedInputRadius]
  nlinarith

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw : VectorField}

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) :=
    inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

/-- The point field of a mapped packet field is the map applied to the point field. -/
private theorem pointField_map (G : Field P T raw) (L : ℝ^3 →L[ℝ] ℝ^3)
    (t : Icc (0 : ℝ) T) :
    (G.map L).toFieldTower.pointField t = fun q ↦ L (G.toFieldTower.pointField t q) := by
  funext q
  have h : (G.map L).toFieldTower.pointField t (coveringMap P (sectionPoint P q)) =
      L (G.toFieldTower.pointField t (coveringMap P (sectionPoint P q))) := by
    change (G.map L).toFieldTower.pointField t
        ((sectionPoint P q).1, ((sectionPoint P q).2 : AddCircle P)) =
      L (G.toFieldTower.pointField t ((sectionPoint P q).1, ((sectionPoint P q).2 : AddCircle P)))
    rw [(G.map L).toFieldTower_pointField_raw, G.toFieldTower_pointField_raw]
  simpa only [coveringMap_sectionPoint] using h

/-- The jet series of the lifted coefficient is the tensor jet of the transported corrected
field. -/
private theorem Budget.liftedPacketCoefficient_jetSeries (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (n : ℕ) (t : Icc (0 : ℝ) T) :
    (fun q ↦ jetSeries P ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) q n)
        =
      tensor P (fun q ↦ transportDirection A.κ A.direction
        ((B.correctedFieldTower P).pointField t q)) n := by
  have he : ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) =
      fun x ↦ transportDirection A.κ A.direction
          ((B.correctedFieldTower P).pointField t (coveringMap P x)) :=
    funext (B.liftedPacketCoefficient_eq_corrected P G hG t)
  rw [he]
  rfl

/-- Each jet of the lifted coefficient is square integrable on the cylinder. -/
theorem Budget.liftedPacketCoefficient_memLp (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp
        (fun q ↦ jetSeries P ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent)
          q n)
      2 (liftMeasure P) := by
  rw [B.liftedPacketCoefficient_jetSeries P G hG]
  exact tensor_map_memLp P (transportLinear A.κ A.direction) _
    ((B.correctedFieldTower P).pointField_smooth t) n
    ((B.correctedFieldTower P).coverTensor_memLp n t)

/-- Sup bound on the jets of the lifted coefficient:
`liftedInputConstant·((C₀+Cₙ)/k+2Cₑ)·(liftedInputRadius)ⁿ(n!)²`. -/
theorem Budget.liftedPacketCoefficient_jet_bound (G : Field P T raw)
    (k R ρ C0 Cn Ce : ℝ) (hk : 1 ≤ k) (hκ : A.κ = k⁻¹) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hC0 : 0 ≤ C0) (hCn : 0 ≤ Cn) (hCe : 0 ≤ Ce)
    (hG : G.WordBound 6 R C0 0)
    (hN : (G.map (normalComponentMap A.direction)).WordBound 6 R (Cn / k) 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.fieldTower P).realization (n + 6) t) ≤ Ce) (n : ℕ) :
    letI : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
    ‖(B.liftedPacketCoefficient P G).jet n‖ ≤
      (liftedInputConstant P*((C0+Cn)/k+2*Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 :=
          by
  have hK : 0 ≤ liftedInputConstant P := (zero_le_one.trans (liftedInputConstant_one_le P))
  have hk0 : 0 < k := by linarith
  have hA' (j : ℕ) : ‖G.toSmoothTimeField.jet j‖ ≤
      (liftedInputConstant P*C0)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2 :=
    (hG.toSmoothTimeField_jet_bound (by norm_num) j).trans
      (Euler.Gevrey.jet_envelope_mono (mul_nonneg hK hC0)
        (mul_nonneg (norm_nonneg _) hR)
        (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) hC0)
        (liftedInputRadius_packet R ρ hρ) j)
  have hN' (j : ℕ) : ‖(G.toSmoothTimeField.map (normalComponentMap A.direction)).jet j‖ ≤
      ((liftedInputConstant P*Cn)/k)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2 := by
    rw [← G.toSmoothTimeField_map_jet]
    have hn := (hN.toSmoothTimeField_jet_bound (by norm_num) j).trans
      (Euler.Gevrey.jet_envelope_mono (mul_nonneg hK (div_nonneg hCn hk0.le))
        (mul_nonneg (norm_nonneg _) hR)
        (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) (div_nonneg hCn hk0.le))
        (liftedInputRadius_packet R ρ hρ) j)
    simpa only [mul_div_assoc] using hn
  have hE' (j : ℕ) : ‖(B.correctionCoefficient P).jet j‖ ≤
      (liftedInputConstant P*Ce)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2 :=
    ((B.fieldTower P).toSmoothTimeField_jet_weighted j ρ Ce hρ hCe (hE j)).trans
      (Euler.Gevrey.jet_envelope_mono (mul_nonneg hK hCe)
        (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hρ.le))
        (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) hCe)
        (liftedInputRadius_error R ρ hR) j)
  have h := lift_add_inverse_scale_bound G.toSmoothTimeField (B.correctionCoefficient P)
    k hk A.direction hm (liftedInputRadius R ρ) (liftedInputConstant P*C0)
    (liftedInputConstant P*Cn) (liftedInputConstant P*Ce)
    (liftedInputRadius_pos R ρ hR hρ).le (mul_nonneg hK hCe) hA' hN' hE' n
  change ‖(lift (G.toSmoothTimeField.add (B.correctionCoefficient P)) A.κ A.direction).jet n‖ ≤ _
  rw [hκ]
  apply h.trans_eq
  ring

/-- Cylinder `L²` bound on the jets of the lifted coefficient, with the same constant and radius as
the sup bound. -/
theorem Budget.liftedPacketCoefficient_L2_bound (G : Field P T raw)
    (hGfield : A.approximation = G.toFieldTower)
    (k R ρ C0 Cn Ce : ℝ) (hk : 1 ≤ k) (hκ : A.κ = k⁻¹) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hC0 : 0 ≤ C0) (hCn : 0 ≤ Cn) (hCe : 0 ≤ Ce)
    (hG : G.WordBound 6 R C0 0)
    (hN : (G.map (normalComponentMap A.direction)).WordBound 6 R (Cn / k) 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.fieldTower P).realization (n + 6) t) ≤ Ce)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    (eLpNorm (fun q ↦ jetSeries P
      ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) q n) 2
        (liftMeasure P)).toReal ≤
      (liftedInputConstant P*((C0+Cn)/k+2*Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 :=
          by
  have hk0 : 0 < k := by linarith
  have hA' := (hG.coverTensor_bound n t).trans
    (Euler.Gevrey.jet_envelope_mono hC0 (mul_nonneg (norm_nonneg _) hR) le_rfl
      (liftedInputRadius_packet R ρ hρ) n)
  have hN' := (hN.coverTensor_bound n t).trans
    (Euler.Gevrey.jet_envelope_mono (div_nonneg hCn hk0.le) (mul_nonneg (norm_nonneg _) hR) le_rfl
      (liftedInputRadius_packet R ρ hρ) n)
  rw [pointField_map P G (normalComponentMap A.direction) t] at hN'
  have hE' := ((B.fieldTower P).coverTensor_weighted n ρ Ce hρ t (hE n t)).trans
    (Euler.Gevrey.jet_envelope_mono hCe (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hρ.le)) le_rfl
      (liftedInputRadius_error R ρ hR) n)
  rw [B.liftedPacketCoefficient_jetSeries P G hGfield,
    B.correctedFieldTower_eq P, FieldTower.add_pointField, hGfield]
  have h := tensor_transport_add_norm_le P A.κ A.direction
    (G.toFieldTower.pointField t) ((B.fieldTower P).pointField t)
    (G.toFieldTower.pointField_smooth t) ((B.fieldTower P).pointField_smooth t) n
    (G.toFieldTower.coverTensor_memLp n t) ((B.fieldTower P).coverTensor_memLp n t)
  have hb := h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hA' (abs_nonneg A.κ)) hN')
    (mul_le_mul_of_nonneg_left hE' (add_nonneg (abs_nonneg A.κ) (norm_nonneg A.direction))))
  have hki : |A.κ| ≤ 1 := by
    rw [hκ, abs_of_pos (inv_pos.mpr hk0)]
    exact inv_le_one_of_one_le₀ hk
  have hcoef : |A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce ≤ (C0+Cn)/k+2*Ce := by
    have he := mul_le_mul_of_nonneg_right (add_le_add hki hm) hCe
    calc
      _ ≤ |A.κ| * C0+Cn/k+(1+1)*Ce := add_le_add le_rfl he
      _ = _ := by rw [hκ, abs_of_pos (inv_pos.mpr hk0)]; ring
  have hcoef' : |A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce ≤
      liftedInputConstant P*((C0+Cn)/k+2*Ce) :=
    hcoef.trans (by
      have hn : 0 ≤ (C0+Cn)/k+2*Ce := by positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (liftedInputConstant_one_le P) hn)
  apply hb.trans
  calc
    _ = (|A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce) *
        (liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef' (pow_nonneg (liftedInputRadius_pos R ρ hR hρ).le n))
      (sq_nonneg _)

end Euler.AllOrderDriftCorrection

end

end
