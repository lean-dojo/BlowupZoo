/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Products.Gevrey.SourceExponent
public import Euler.Packets.Child.Physical.Fields

/-!
# Child particle-map bounds with exponent `10(s+2)`

This is part 2 of Proposition 3.1 of the paper: if the parent particle map satisfies (3.15), the
child map satisfies (3.16), with growth constant `k^{C∗}` and `C∗ = 10(s+2)`. When the parent label
bound, the amplitude and the frequency are at most `k` and the radius is at most `k²`, the child
amplitude is at most `k⁶` and the child radius at most `k⁵`. The sum of the three physical-label
Sobolev block sizes of the child displacement, velocity and acceleration is then at most
`(k^{10(q+2)})^{n+1}(n!)²`. For the physical graph flow, the small powers of `k` in the graph bounds
are first coarsened to amplitude `k` and radius `k²`, using `ℓ⁻¹ ≤ k^{3/4}`.

## Main results

* `amplitude_le_power`: if `K`, `amp ≤ k` and `k ≥ 2 + 45·embeddingCost`, the child amplitude is at
  most `k⁶`
* `radius_le_power`: if `K`, `amp ≤ k`, `rad ≤ k²` and `k ≥ 69`, the child radius is at most `k⁵`
* `source_physical_label_bound`: under the same bounds, the sum of the three child block sizes at
  order `n` is at most `(k^{10(q+2)})^{n+1}(n!)²`, the estimate (3.16)
* `Euler.PhysicalChildFields.coarsen_graph_bounds`: if `ℓ⁻¹ ≤ k^{3/4}`, the graph flow bounds with
  amplitudes `k^{−1/4}`, `k^{1/4}` and radius `ℓ⁻¹k^{5/4}` imply amplitude `k` and radius `k²`
* `Euler.PhysicalChildFields.exists_source_child_fields`: for the physical graph flow with these
  bounds and a parent with label bound `K ≤ k`, there are L² child data at every time whose inner
  map is the forward graph flow and whose three child block sizes satisfy (3.16)

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2: Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ChildParticleFieldBounds.Data

open EulerSmoothLimit Euler.PacketParentLabelBounds Euler.SobolevSourceExponent
  Euler.MeanClassicalWordBounds

variable (G : Data)

/-- If `K`, `amp ≤ k` and `k ≥ 2 + 45·embeddingCost`, the child amplitude is at most `k⁶`. -/
private theorem amplitude_le_power (k : ℝ) (hk1 : 1 ≤ k)
    (hbig : 2 + 45 * embeddingCost ≤ k) (hK : G.K ≤ k) (hM : G.amp ≤ k) :
    G.amplitude ≤ k^6 := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  have hk15 : k ≤ k^5 := by simpa using pow_le_pow_right₀ hk1 (show 1 ≤ 5 by omega)
  have hk35 : k^3 ≤ k^5 := pow_le_pow_right₀ hk1 (by omega)
  have hprod3 : G.K^2*G.amp ≤ k^3 := by
    have h := mul_le_mul (pow_le_pow_left₀ G.K_nonneg hK 2) hM G.amp_nonneg (pow_nonneg hk0 2)
    exact h.trans_eq (by ring)
  have hprod5 : G.K^3*G.amp^2 ≤ k^5 := by
    have h := mul_le_mul (pow_le_pow_left₀ G.K_nonneg hK 3)
      (pow_le_pow_left₀ G.amp_nonneg hM 2) (sq_nonneg G.amp) (pow_nonneg hk0 3)
    exact h.trans_eq (by ring)
  have h3 : 9*embeddingCost*(G.K^2*G.amp) ≤ 9*embeddingCost*k^5 :=
    mul_le_mul_of_nonneg_left (hprod3.trans hk35) (mul_nonneg (by norm_num) embeddingCost_nonneg)
  have h5 : 36*embeddingCost*(G.K^3*G.amp^2) ≤ 36*embeddingCost*k^5 :=
    mul_le_mul_of_nonneg_left hprod5 (mul_nonneg (by norm_num) embeddingCost_nonneg)
  have hs := add_le_add (add_le_add (add_le_add (hK.trans hk15) (hM.trans hk15)) h3) h5
  have he : G.amplitude = G.K+G.amp+9*embeddingCost*(G.K^2*G.amp)+
      36*embeddingCost*(G.K^3*G.amp^2) := by
    unfold amplitude secondAmplitude firstAmplitude
    ring
  calc
    G.amplitude ≤ (2+45*embeddingCost)*k^5 := by rw [he]; nlinarith [hs]
    _ ≤ k*k^5 := mul_le_mul_of_nonneg_right hbig (pow_nonneg hk0 5)
    _ = k^6 := by ring

/-- If `K`, `amp ≤ k`, `rad ≤ k²` and `k ≥ 69`, the child radius is at most `k⁵`. -/
private theorem radius_le_power (k : ℝ) (hk : 69 ≤ k)
    (hK : G.K ≤ k) (hM : G.amp ≤ k) (hR : G.rad ≤ k ^ 2) : G.radius ≤ k^5 := by
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hk2 : (1 : ℝ) ≤ k^2 := one_le_pow₀ hk1
  have hrad : 1+G.rad ≤ 2*k^2 := by linarith
  have hamp : 1+G.amp ≤ 2*k := by linarith
  have h16 : 16*G.K ≤ 16*k := mul_le_mul_of_nonneg_left hK (by norm_num)
  have hm :=
      mul_le_mul hamp h16 (mul_nonneg (by norm_num) G.K_nonneg) (mul_nonneg (by norm_num) hk0)
  have hinner : (1+G.amp)*(16*G.K)+2 ≤ 34*k^2 := by nlinarith [hm]
  have hinner0 : 0 ≤ (1+G.amp)*(16*G.K)+2 := by
    have := G.amp_nonneg
    have := G.K_nonneg
    positivity
  have hprod := mul_le_mul hrad hinner hinner0 (mul_nonneg (by norm_num) (sq_nonneg k))
  have hk24 : k^2 ≤ k^4 := pow_le_pow_right₀ hk1 (by omega)
  have hsum := add_le_add hprod (hR.trans hk24)
  calc
    G.radius ≤ 69*k^4 := by unfold radius compositionRadius; nlinarith [hsum]
    _ ≤ k*k^4 := mul_le_mul_of_nonneg_right hk (pow_nonneg hk0 4)
    _ = k^5 := by ring

/-- Under the same bounds, the sum of the three child block sizes at order `n` is at most
`(k^{10(q+2)})^{n+1}(n!)²`, the estimate (3.16). -/
private theorem source_physical_label_bound (q : ℕ) (k : ℝ) (hk : 69 ≤ k)
    (hbig : 2 + 45 * embeddingCost ≤ k) (hcost : fixedCost q ≤ k)
    (hK : G.K ≤ k) (hM : G.amp ≤ k) (hR : G.rad ≤ k ^ 2) (n : ℕ) :
    classicalBlockSize basisVector q G.childDisplacement.toLp
      G.childDisplacement.translation_contDiff n+
      classicalBlockSize basisVector q G.childVelocity.toLp G.childVelocity.translation_contDiff n+
      classicalBlockSize basisVector q G.childAcceleration.toLp
        G.childAcceleration.translation_contDiff n ≤
        (k^(10*(q+2)))^(n+1)*(n.factorial : ℝ)^2 :=
  source_triple_classical_bound q G.childDisplacement G.childVelocity G.childAcceleration k
    G.amplitude G.radius
    (by linarith) hcost G.amplitude_nonneg G.radius_nonneg
    (G.amplitude_le_power k (by linarith) hbig hK hM) (G.radius_le_power k hk hK hM hR)
    G.childDisplacement_bound G.childVelocity_bound G.childAcceleration_bound n

end Euler.ChildParticleFieldBounds.Data

namespace Euler.PhysicalChildFields

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.PacketParentLabelBounds Euler.Gevrey
  Euler.SmoothBanachFlow Euler.GraphInvariantFlow Euler.MeanClassicalWordBounds
  Euler.SobolevSourceExponent
open scoped ContDiff

/-- If `ℓ⁻¹ ≤ k^{3/4}`, the graph flow bounds with amplitudes `k^{−1/4}`, `k^{1/4}` and radius
`ℓ⁻¹k^{5/4}` imply amplitude `k` and radius `k²`. -/
theorem coarsen_graph_bounds (k ell : ℝ) (hk : 1 ≤ k) (hell : 0 < ell)
    (hi : ell⁻¹ ≤ k ^ (3 / 4 : ℝ)) (A B C : SmoothL2Field ℝ^3)
    (ha : A.HasJetBound (k ^ (-(1 / 2 : ℝ) + 1 / 4)) (ell⁻¹ * k ^ (1 + (1 / 4 : ℝ))))
    (hb : B.HasJetBound (k ^ (-(1 / 2 : ℝ) + 1 / 4)) (ell⁻¹ * k ^ (1 + (1 / 4 : ℝ))))
    (hc : C.HasJetBound (k ^ (1 / 4 : ℝ)) (ell⁻¹ * k ^ (1 + (1 / 4 : ℝ))))
    (has : HasSupBound A.field (k ^ (-(1 / 2 : ℝ) + 1 / 4)) (ell⁻¹ * k ^ (1 + (1 / 4 : ℝ))))
    (hbs : HasSupBound B.field (k ^ (-(1 / 2 : ℝ) + 1 / 4)) (ell⁻¹ * k ^ (1 + (1 / 4 : ℝ)))) :
    A.HasJetBound k (k^2) ∧ B.HasJetBound k (k^2) ∧ C.HasJetBound k (k^2) ∧
      HasSupBound A.field k (k^2) ∧ HasSupBound B.field k (k^2) := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hsmall : k^(-(1/2 : ℝ)+1/4) ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk
      (by norm_num : -(1/2 : ℝ)+1/4 ≤ 1)
  have hlarge : k^(1/4 : ℝ) ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk
        (by norm_num : (1/4 : ℝ) ≤ 1)
  have hr : ell⁻¹*k^(1+(1/4 : ℝ)) ≤ k^2 := by
    calc
      _ ≤ k^(3/4 : ℝ)*k^(1+(1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hk0 _)
      _ = k^2 := by rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hk)]; norm_num
  have hr0 : 0 ≤ ell⁻¹*k^(1+(1/4 : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr hell.le) (Real.rpow_nonneg hk0 _)
  exact ⟨ha.mono (Real.rpow_nonneg hk0 _) hr0 hsmall hr,
    hb.mono (Real.rpow_nonneg hk0 _) hr0 hsmall hr,
    hc.mono (Real.rpow_nonneg hk0 _) hr0 hlarge hr,
    has.mono (Real.rpow_nonneg hk0 _) hr0 hsmall hr,
    hbs.mono (Real.rpow_nonneg hk0 _) hr0 hsmall hr⟩

variable {P T : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P T)
  (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
  (ell : ℝ) (hell : 0 < ell)
  (D V W : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
  (K : ℝ) (hK : 1 ≤ K)
  (hD : ∀ t, HasLabelBound K (D t)) (hV : ∀ t, HasLabelBound K (V t))
    (hW : ∀ t, HasLabelBound K (W t))

include hgraph hK hD hV hW in
/-- For the physical graph flow with these bounds and a parent with label bound `K ≤ k`, there
are L² child data at every time whose inner map is the forward graph flow and whose three
child block sizes satisfy (3.16). -/
theorem exists_source_child_fields (q : ℕ) (hk : 69 ≤ k) (hKk : K ≤ k)
    (hbig : 2 + 45 * embeddingCost ≤ k) (hcost : fixedCost q ≤ k)
    (hb : ∀ t : Icc (0 : ℝ) T,
      (G.displacementField k m ell hell t).HasJetBound k (k^2) ∧
      (G.velocityField k m ell hell t).HasJetBound k (k^2) ∧
      (G.accelerationFieldL2 k m ell hell t).HasJetBound k (k^2) ∧
      HasSupBound (G.displacementField k m ell hell t).field k (k^2) ∧
      HasSupBound (G.velocityField k m ell hell t).field k (k^2)) :
    ∃ E : Icc (0 : ℝ) T → Euler.ChildParticleFieldBounds.Data,
      (∀ t, (E t).parentDisplacement=D t ∧ (E t).parentVelocity=V t ∧ (E t).parentAcceleration=W t ∧
        (E t).displacement=G.displacementField k m ell hell t ∧
        (E t).velocity=G.velocityField k m ell hell t ∧
        (E t).acceleration=G.accelerationFieldL2 k m ell hell t ∧
        (E t).inner=(flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t) ∧
      (∀ t n, classicalBlockSize basisVector q (E t).childDisplacement.toLp
        (E t).childDisplacement.translation_contDiff n+
        classicalBlockSize basisVector q (E t).childVelocity.toLp
        (E t).childVelocity.translation_contDiff n+
        classicalBlockSize basisVector q (E t).childAcceleration.toLp
        (E t).childAcceleration.translation_contDiff n ≤
          (k^(10*(q+2)))^(n+1)*(n.factorial : ℝ)^2) := by
  have hk1 : 1 ≤ k := by linarith
  let E := data G k m hgraph ell hell D V W K hK hD hV hW k (k^2) hk1 (one_le_pow₀ hk1)
    (fun t ↦ (hb t).1) (fun t ↦ (hb t).2.1) (fun t ↦ (hb t).2.2.1)
    (fun t ↦ (hb t).2.2.2.1) (fun t ↦ (hb t).2.2.2.2)
  refine ⟨E,?_,?_⟩
  · intro t
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,inner_eq_forward G k m hgraph ell hell t⟩
  · intro t n
    exact (E t).source_physical_label_bound q k hk hbig hcost hKk le_rfl le_rfl n

end Euler.PhysicalChildFields
