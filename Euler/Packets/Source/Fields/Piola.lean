/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.PiolaPair
public import Euler.Packets.Source.Fields.Constraints.MeanZero
import Euler.Packets.Cylinder.Field.Unique

/-!
# Piola pairs of the source packet

A high profile `Aₚ` and its curl corrector `Cₚ` of (3.33) combine to `κᵖAₚ + κᵖ⁺¹Cₚ`. Pulled back by
`F⁻¹`, this pair satisfies the divergence constraint (3.8). Each pulled-back pair is a smooth field
that lies in the divergence-free space at every time. The inputs are the support, zero angular mean
and tangency of the high profile together with a volume-preserving map with derivative `F`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1 to 1.4, 9 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Euler.LiftedGradientSpace Euler.PacketProfileRecursion Euler.LpCylinderPaths
open scoped ContDiff

/-- Evaluating a field after changing its time interval agrees with evaluating the original field at
the same time. -/
theorem Field.changeTime_apply {P T T' : ℝ} [Fact (0 < P)] {raw : VectorField}
    (G : Field P T raw) (h : T = T') (t : Icc (0 : ℝ) T) :
    (G.changeTime h).path ⟨t, by rw [← h]; exact t.property⟩ = G.path t := by
  subst T'
  rfl

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- A time of the mean packet interval viewed in the transverse packet interval. -/
@[expose] def sourceTime (t : Icc (0 : ℝ) M.T) : Icc (0 : ℝ) D.T :=
  ⟨t, by rw [← hT]; exact t.property⟩

/-- The pullback by `F⁻¹` of the grade `p` pair `κᵖAₚ + κᵖ⁺¹Cₚ` of the source recursion, as a smooth
field. -/
def sourcePairField (κ : ℝ) (p : ℕ) :
    Field P M.T (fun z ↦ (sourceOperators M S).inverseFrame z
      (κ^p • (sourceProfiles M S A p).high z +
        κ^(p+1) • (sourceProfiles M S A p).corrector z)) :=
  (sourceCoefficientData M S hT).inverse.multiply
    (((sourceProfileWitness M hT S A p).high.smul (κ^p)).add
      ((sourceProfileWitness M hT S A p).corrector.smul (κ^(p+1))))

/-- For `p ≥ 1` and a smooth volume-preserving map with derivative `F`, the source Piola pair lies
in the divergence-free space at every time. -/
theorem sourcePairField_mem (κ : ℝ) (p : ℕ) (hp : 1 ≤ p) (t : Icc (0 : ℝ) M.T)
    (Ξ : ℝ^3 → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M hT t) x)
    (hdet : ∀ x, (Euler.PacketPiola.operatorMatrix (D.F.field (sourceTime M hT t) x)).det = 1) :
    (sourcePairField M hT S A κ p).path t ∈ divergenceFreeSpace P κ D.m₀ := by
  let W := sourceProfileWitness M hT S A p
  let G := W.high.changeTime hT
  let C := (W.corrector.congr (fun _ _ _ ↦ by rw [source_corrector_eq M S A p hp])).changeTime hT
  let V := piolaPairField D G C κ p
  have hs : G.path (sourceTime M hT t) ∈ Supported P ℝ^3 D.support D.support_measurable :=
    G.supported_of_raw_zero D.support D.support_measurable
      (raw_zero_changeTime hT D.support W.high_zero) _
  have hm : ∀ x, (∫ θ in (0 : ℝ)..P,
      (sourceProfiles M S A p).high (sourceTime M hT t, (x, θ))) = 0 :=
    source_high_mean_zero M hT S A p _
  have ht : ∀ x θ, inner ℝ (D.normalField (sourceTime M hT t, (x, θ)))
      ((sourceProfiles M S A p).high (sourceTime M hT t, (x, θ))) = 0 :=
    source_high_tangent M hT S A p t
  have hV : V.path (sourceTime M hT t) ∈ divergenceFreeSpace P κ D.m₀ :=
    piolaPairField_mem D G C κ p (sourceTime M hT t) Ξ hΞ hF hdet hs hm ht
  let H := sourcePairField M hT S A κ p
  have he : (H.changeTime hT).path = V.path := by
    apply Field.path_eq_of_raw_eq
    intro r x θ
    change D.FInv.field (D.clamp r) x
        (κ^p • (sourceProfiles M S A p).high (r, (x, θ)) +
          κ^(p+1) • D.curlCorrector P (sourceProfiles M S A p).high (r, (x, θ))) =
      D.FInv.field (D.clamp r) x
        (κ^p • (sourceProfiles M S A p).high (r, (x, θ)) +
          κ^(p+1) • (sourceProfiles M S A p).corrector (r, (x, θ)))
    rw [source_corrector_eq M S A p hp]
  have hev : H.path t = V.path (sourceTime M hT t) :=
    (H.changeTime_apply hT t).symm.trans (congrArg (fun q ↦ q (sourceTime M hT t)) he)
  rw [hev]
  exact hV

end Euler.PacketCylinderField
