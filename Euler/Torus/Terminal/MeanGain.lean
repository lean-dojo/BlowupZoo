/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanGain.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.MeanHolderJetBridge
public import Euler.Torus.Terminal.MeanParentInverseCaps
public import Euler.Torus.Terminal.MeanTime
public import Euler.Torus.Terminal.MeanTimeBounds
public import Euler.Torus.Terminal.MeanTimeReadout

/-!
# The mean correction of a step gains one time derivative

Measured with `q` time derivatives, the mean of a step needs its source only up to the order
`q - 1`. `TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps`: if the
coefficients have half-Hölder caps up to the time order `q` and the source the cap `Csrc * Z` up to
`q - 1`, the time norm of order `q` of the mean is at most a constant times `Z`. The constant
contains `D ^ p`, the bound of the two inverses, to the power `q + 1` at most.
`Euler.Torus.Terminal.ScheduledMeanBounds` proves the caps for each step.

## Motivation

How many time derivatives of its source does the mean correction of a step need when it is
measured with `q` time derivatives? This module proves the answer of the auxiliary note on
terminal smoothness, equation (2.3) of its Section 2: the mean at the time order `q` uses its
source only through the time order `q - 1`. This gain of one time derivative is what closes the
induction on the time order in the proof of Lemmas 1.2 and 1.3 of the note, and these two lemmas
give the auxiliary theorem on terminal smoothness.

## The idea

The mean is `B = (DₐX) v`, where the label velocity `v` solves the endpoint problem of Section 4
of the paper over the parent. Integrated once in time the problem reads
`ℙ(K v) = c + ℙ ∫₀ᵗ Ω v + ℙ ∫₀ᵗ g`, with the coefficients `K = (DₐX)ᵀ DₐX` and
`Ω = (DₐX)ᵀ (Mᵀ - M) DₐX` of (4.1), `g = (DₐX)ᵀ f` and `f` the source. One derivative in time
removes the two integrals, and `i` further derivatives express `ℙ(K ∂ₜⁱ⁺¹v)` by `∂ₜʲv` and `∂ₜʲg`
with `j ≤ i` and by time derivatives of the coefficients. The operator `v ↦ ℙ(K v)` is inverted
at each fixed time on divergence-free fields, with a bound that is a power of the bound `D` of
the parent. An induction on the time order therefore bounds `∂ₜⁱv` for `i ≤ q` by the time
derivatives of `g` of order at most `q - 1`. The spatial derivatives are carried along as ordered
words with the weight `ℓ ^ length`, so the power of `D` does not grow with the spatial order. The
product rule in time and space then gives `B = (DₐX) v`. The mean that the hierarchy selects is
`B` or its odd part, whose norms are not larger.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps`:
  for every mean solution `r` of the hierarchy over coefficients `d` on `[0, T]`, `T ≤ 1`, with a
  phase-independent source, a recovery `rec` of its label velocity with the bound `D ≥ 1`, and
  inverses bounded by `D ^ p` (`TorusEuler.TerminalMeanParentInverseData`): if the weighted
  half-Hölder norms of the spatial derivative words of length at most `n` are at most `Ccoef` for
  the time derivatives up to order `q` of `K`, `Ω` and `DₐX` and up to order `q - 1` of `(DₐX)ᵀ`,
  at most `Csrc * Z` for the time derivatives up to order `q - 1` of the source, and if the words
  of positive length of `K` and `Ω` are below the threshold `Kcost`, then the norm
  `timeJetSeminorm hT q` of the mean, in the unweighted norm of order `n`, is at most an explicit
  constant times `Z`. The constant contains `D ^ p` to the power `q + 1` at most, for every `n`.

## Relations

The proof combines the other modules on the mean of this folder:
`TorusEuler.EndpointPhysicalMeanRecovery.exists_terminalTimeEquation` (the equation for
`∂ₜⁱ⁺¹v`), `TorusEuler.EndpointPhysicalMeanRecovery.terminalInitialWordBounds` (the time order
zero), `TorusEuler.terminalMeanWords_timeJet_bound` (the induction on the time order),
`TorusEuler.terminalMeanProductWords_timeJet_bound` (the product rule, used for `g` and for `B`),
`TorusEuler.EndpointSlabHalfHolderJets.slabTimeJet_labelNorm_le_of_wordCap` (from half-Hölder
words to the label norm) and
`TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_raw` (from the mean of the
endpoint problem to the mean that the hierarchy selects). The theorem is used once, in
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds`, which proves the caps for
the parent of each step of a scheduled construction and states (2.3) with a power of the parent
frequency.

## What stays open

All bounds on the coefficients, on the two inverses and on the source are hypotheses here.
`TorusEuler.exists_terminalMeanParentInverseCaps` supplies the inverses and the threshold, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledMeanTimeBounds` supplies the rest. The
source enters through half-Hölder norms of its words; the passage to the profile norm of order
`n + 1`, which costs the one label derivative of (2.3), is made in that later theorem. The
constant is explicit and not optimized, and nothing is proved here about the pressure of the mean.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

local notation "S" => endpointHalfHolderSolenoidal
local notation "Coeff" => Vec3 →L[ℝ] Vec3
local notation "Leray" => endpointStrongSpatialLeray

/-- The norm of the space of divergence-free half-Hölder fields on the torus, as a named local
instance. -/
local instance terminalMeanGainSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the space of divergence-free half-Hölder fields on the
torus, as a named local instance. -/
local instance terminalMeanGainSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

set_option maxHeartbeats 5000000 in
/-- The actual selected mean uses time derivatives of the forcing only up to
`q - 1`. All coefficient costs have fixed parent powers, independently of
the retained level or the spatial jet order. In detail, this is equation (2.3) of the auxiliary
note before the caps are evaluated on a schedule. Let `r` be the mean solution of the hierarchy
over the coefficients `d` on `[0, T]`, `T ≤ 1`, for a source `force` that does not depend on the
phase, let `rec` be the recovery of its label velocity `v` with the bound `D ≥ 1`, and let
`inverse` hold the inverse at a fixed time and the inverse on paths in time, with the caps
`D ^ p` of `TerminalMeanParentInverseData`. All caps below are for words `w` of spatial
directions of length at most `n`, in the half-Hölder norm with the weight `ℓ ^ w.length`, at
every time of `[0, T]`. Assume that the words of positive length of `K = (DₐX)ᵀ DₐX` and of `Ω`,
times `D ^ p` and the fixed factors of `hK0` and `hBaseK`, are at most `Kcost`; that the time
derivatives up to order `q` of the words of `K`, `Ω` and `DₐX` are at most `Ccoef`; and that the
time derivatives up to order `q - 1` of the words of `(DₐX)ᵀ` are at most `Ccoef` and of the
source at most `Csrc * Z`. Then `timeJetSeminorm hT q` of the selected mean `r.output.B`, in the
unweighted norm of order `n`, is at most `(q + 1)` times the number of words times `C`. The
constant `C` is linear in `Z` and contains `D ^ p` to the power `q + 1` at most, whatever `n`
is. For `q = 0` the source enters at the time order `0`.

The theorem is the input of `ScheduledEulerConstruction.exists_scheduledMeanTimeBounds`. The
proof bounds the words of `v` by induction on the time order, from the time derivatives of the
projected equation and the inverse of `v ↦ ℙ(K v)` at a fixed time, and then applies the product
rule to `B = (DₐX) v`. -/
theorem selectedMean_timeJetSeminorm_le_of_holderCaps {T D ℓ h Ccoef Csrc Kcost Z : ℝ}
    {k : Vec3} {G M : HierarchyTwistedProfile T k Coeff}
    {κ force : HierarchyTwistedProfile T k Vec3} {hT : 0 < T} {d : MeanCoefficients G M}
    (r : MeanResult hT G M κ force d) (hT₁ : T ≤ 1) (hD : 1 ≤ D) (hℓ : 0 < ℓ)
    (hForce : (twistedHierarchyOperators hT G M κ).average force = force)
    (n q p : ℕ)
    (rec : EndpointPhysicalMeanRecovery hT D d.strain_bound d.deformation d.strain
      (fun t x => force.val.val.val (t, x, 0)) r.rawVelocity)
    (inverse : TerminalMeanParentInverseData rec p)
    (hCoef : 0 ≤ Ccoef) (hSrc : 0 ≤ Csrc) (hKcost : 0 ≤ Kcost) (hZ : 0 ≤ Z)
    (hK0 : ∀ w, 1 ≤ w.length → w.length ≤ n → ∀ t ∈ Icc 0 T,
      D ^ p * (ℓ ^ w.length * (2 * ‖Leray‖ * ‖rec.jets.kinetic.curve w t‖)) ≤ Kcost)
    (hBaseK : ∀ w, 1 ≤ w.length → w.length ≤ n →
      D ^ p * (ℓ ^ w.length * endpointPhysicalCoefficientWordNorm T rec.jets.kinetic.curve
        rec.jets.vorticity.curve w) ≤ Kcost)
    (hTimeK : ∀ i ≤ q, ∀ w, w.length ≤ n → ∀ t ∈ Icc 0 T,
      ℓ ^ w.length * ‖terminalTimeJet T i (rec.jets.kinetic.curve w) t‖ ≤ Ccoef ∧
        ℓ ^ w.length * ‖terminalTimeJet T i (rec.jets.vorticity.curve w) t‖ ≤ Ccoef)
    (hTimeF : ∀ jet : EndpointSlabHalfHolderJets T coordinateDirection
        (fun z => d.deformation (z.1, toUnitTorus z.2)),
      ∀ i ≤ q, ∀ w, w.length ≤ n → ∀ t ∈ Icc 0 T,
        ℓ ^ w.length * ‖terminalTimeJet T i (jet.curve w) t‖ ≤ Ccoef)
    (hTimeAdj : ∀ jet : EndpointSlabHalfHolderJets T coordinateDirection
        (fun z => (d.deformation (z.1, toUnitTorus z.2)).adjoint),
      ∀ i ≤ q - 1, ∀ w, w.length ≤ n → ∀ t ∈ Icc 0 T,
        ℓ ^ w.length * ‖terminalTimeJet T i (jet.curve w) t‖ ≤ Ccoef)
    (hTimeForce : ∀ jet : EndpointSlabHalfHolderJets T coordinateDirection
        (fun z => force.val.val.val (z.1,z.2,0)),
      ∀ i ≤ q - 1, ∀ w, w.length ≤ n → ∀ t ∈ Icc 0 T,
        ℓ ^ w.length * ‖terminalTimeJet T i (jet.curve w) t‖ ≤ Csrc * Z) :
    let K0 := D ^ p * (1 + (2 : ℝ) ^ n * Kcost) ^ n
    let A := max K0 (K0 * ‖Leray‖)
    let B := (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ q) * Ccoef
    let G0 := (2 : ℝ) ^ (n + 1 + (q - 1)) * Ccoef * (Csrc * Z)
    let C := (2 : ℝ) ^ (n + 1 + q) * Ccoef * ((1 + A * (1 + B)) ^ (q + 1) * G0)
    timeJetSeminorm hT q (unweightedSeminorm False ℓ h n hT) r.output.B ≤
      (((q : ℝ) + 1) * ((hierarchyAdmissibleWords (Fin 3) n).card : ℝ)) * C := by
  intro K0 A B G0 C
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  -- the source `f` on labels, the deformation `F = DₐX` and its transpose `Fa`
  let f (t : ℝ) (x : Vec3) := force.val.val.val (t,x,0)
  let F (z : ℝ × Vec3) := d.deformation (z.1, toUnitTorus z.2)
  let Fa (z : ℝ × Vec3) := (F z).adjoint
  have hF := d.deformation_smooth
  have hFa : ContDiffOn ℝ ∞ Fa (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    (ContinuousLinearMap.adjoint : Coeff ≃ₗᵢ[ℝ] Coeff).contDiff.comp_contDiffOn hF
  obtain ⟨hf, hfPer, _⟩ := meanSource_properties hT G M κ force hForce
  have hFPer (t : ℝ) (_ : t ∈ Icc 0 T) : SpatiallyPeriodic (fun x => F (t, x)) := by
    intro v x
    dsimp only [F]
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨v, rfl⟩]
  have hFaPer (t : ℝ) (ht : t ∈ Icc 0 T) :
      SpatiallyPeriodic (fun x => Fa (t, x)) := by
    intro v x
    exact congrArg ContinuousLinearMap.adjoint (hFPer t ht v x)
  -- the spatial derivative words of `f`, `F` and `Fa` as curves of half-Hölder fields
  obtain ⟨Jf⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection
    (fun z => f z.1 z.2) hf hfPer
  obtain ⟨JF⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection F hF hFPer
  obtain ⟨JFa⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection Fa hFa hFaPer
  -- the pulled-back source `g = Fa f` and the equations for the time derivatives of `v`
  obtain ⟨Jg, hSourceEq, hTimeEq⟩ := rec.exists_terminalTimeEquation hF hf hfPer
  -- the words of the label velocity `v` up to length `n`
  obtain ⟨w⟩ := rec.words n
  have hG0 : 0 ≤ G0 := by dsimp only [G0]; positivity
  have hK0₀ : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hPull (t : ℝ) (ht : t ∈ Icc 0 T) :
      Jg.curve [] t = (JFa.curve [] t).coefficientMul (Jf.curve [] t) := by
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [HalfHolder.eval_coefficientMul, Jg.eval_lift [] t ht x, JFa.eval_lift [] t ht x,
      Jf.eval_lift [] t ht x]
    rfl
  -- product rule: the time derivatives of the words of `g` through the order `q - 1`
  have hGcap := terminalMeanProductWords_timeJet_bound hT coordinateDirection n (q - 1)
    JFa.curve Jf.curve Jg.curve (fun s _ => JFa.smooth s) (fun s _ => Jf.smooth s)
    (fun s _ => Jg.smooth s) (fun i s _ => JFa.spatialDerivative i s)
    (fun i s _ => Jf.spatialDerivative i s) (fun i s _ => Jg.spatialDerivative i s)
    (fun t ht => hPull t ht) hℓ.le hCoef (mul_nonneg hSrc hZ) (hTimeAdj JFa) (hTimeForce Jf)
  have hμ : 0 < (D ^ 2)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hD) _)
  -- the time order zero: the words of `v` are bounded by the integrated equation and `g`
  have hInitial := rec.terminalInitialWordBounds hT₁ n w Jg.curve
    (fun s => (Jg.smooth s).continuousOn) hSourceEq hμ inverse.hLK inverse.hLip rec.kinetic_coercive
    inverse.hSup inverse.eS inverse.heS inverse.hAs inverse.eM inverse.heM inverse.hAm inverse.hCap
    hℓ hKcost hG0 hBaseK (fun s hs t ht => by
      simpa only [terminalTimeJet, iteratedDerivWithin_zero] using hGcap 0 (Nat.zero_le _) s hs t ht)
  -- the projected equation for the time derivative of order `i + 1` of `v`, for `i < q`
  have hEq (i : ℕ) (_ : i < q) (t : ℝ) (ht : t ∈ Icc 0 T) :
      endpointStrongSpatialProjection
        ((rec.jets.kinetic.curve [] t).coefficientMul (terminalTimeJet T (i + 1) (w.curve []) t).val) =
      endpointStrongSpatialProjection
        ((∑ j ∈ Finset.range (i + 1), i.choose j • (terminalTimeJet T j (rec.jets.vorticity.curve []) t).coefficientMul
          (terminalTimeJet T (i - j) (w.curve []) t).val) + terminalTimeJet T i (Jg.curve []) t -
          ∑ j ∈ Finset.range (i + 1), (i + 1).choose (j + 1) •
            (terminalTimeJet T (j + 1) (rec.jets.kinetic.curve []) t).coefficientMul
              (terminalTimeJet T (i - j) (w.curve []) t).val) := by
    have hEqual (j : ℕ) : terminalTimeJet T j (w.curve []) t = terminalTimeJet T j rec.curve t :=
      iteratedDerivWithin_congr w.base_eq ht
    simpa only [hEqual, terminalTimeJet] using hTimeEq i t ht
  -- induction on the time order: the time derivatives up to order `q` of all words of `v`
  have hV := terminalMeanWords_timeJet_bound hT coordinateDirection n q rec.jets.kinetic.curve
    rec.jets.vorticity.curve Jg.curve w.curve (fun s _ => rec.jets.kinetic.smooth s)
    (fun s _ => rec.jets.vorticity.smooth s) (fun s _ => Jg.smooth s) w.smooth
    (fun i s _ => rec.jets.kinetic.spatialDerivative i s) (fun i s _ => rec.jets.vorticity.spatialDerivative i s)
    (fun i s _ => Jg.spatialDerivative i s) (fun i s hs t ht => w.spatial_derivative s hs i t ht)
    hEq inverse.eS inverse.heS hμ rec.kinetic_coercive hℓ.le inverse.hAsPower hKcost hCoef hG0 hK0₀
    hK0 hTimeK (fun i hi => hGcap i (by omega)) hInitial
  let BoundV := (1 + A * (1 + B)) ^ (q + 1) * G0
  have hA₀ : 0 ≤ A := hK0₀.trans (le_max_left _ _)
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hBaseV : 1 ≤ 1 + A * (1 + B) := le_add_of_nonneg_right (by positivity)
  have hBoundV : 0 ≤ BoundV := by dsimp only [BoundV]; positivity
  have hVcap (i : ℕ) (hi : i ≤ q) (s : List (Fin 3)) (hs : s.length ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ℓ ^ s.length * ‖terminalTimeJet T i (w.curve s) t‖ ≤ BoundV := by
    have h := hV i hi s hs t ht
    have hAM : max K0 (D ^ p * ‖Leray‖ * (1 + (2 : ℝ) ^ n * Kcost) ^ n) = A := by
      dsimp only [K0, A]
      congr 1
      ring
    rw [hAM] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hBaseV (Nat.succ_le_succ hi)) hG0)
  -- the mean of the endpoint problem is `B = F v`, also as curves of half-Hölder fields
  obtain ⟨Jb⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection
    (Function.uncurry r.rawMean) r.rawMean_smooth r.rawMean_periodic
  have hBpull (t : ℝ) (ht : t ∈ Icc 0 T) :
      Jb.curve [] t = (JF.curve [] t).coefficientMul (w.curve [] t).val := by
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [HalfHolder.eval_coefficientMul, Jb.eval_lift [] t ht x, JF.eval_lift [] t ht x]
    change r.rawMean t x = F (t,x) (HalfHolder.eval (toUnitTorus x) (w.curve [] t).val)
    rw [w.base_eq ht, r.rawMean_value t ht x]
    exact congrArg (F (t,x)) (congrArg (fun v : Velocity => v t x) rec.lift_eq)
  let Wv (s : List (Fin 3)) (t : ℝ) := (w.curve s t).val
  have hWV (s : List (Fin 3)) (hs : s.length ≤ n) : ContDiffOn ℝ ∞ (Wv s) (Icc 0 T) :=
    endpointHalfHolderSolenoidal.subtypeL.contDiff.comp_contDiffOn (w.smooth s hs)
  have hWVcap (i : ℕ) (hi : i ≤ q) (s : List (Fin 3)) (hs : s.length ≤ n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ℓ ^ s.length * ‖terminalTimeJet T i (Wv s) t‖ ≤ BoundV := by
    have hJ : terminalTimeJet T i (Wv s) t = (terminalTimeJet T i (w.curve s) t).val :=
      terminalIteratedDerivWithin_clm (uniqueDiffOn_Icc hT) endpointHalfHolderSolenoidal.subtypeL
        (w.smooth s hs) i ht
    rw [hJ]
    exact hVcap i hi s hs t ht
  -- product rule: the time derivatives up to order `q` of the words of `B`
  have hBcap := terminalMeanProductWords_timeJet_bound hT coordinateDirection n q JF.curve Wv Jb.curve
    (fun s _ => JF.smooth s) hWV (fun s _ => Jb.smooth s)
    (fun i s _ => JF.spatialDerivative i s)
    (fun i s hs t ht => w.spatial_derivative s hs i t ht)
    (fun i s _ => Jb.spatialDerivative i s) (fun t ht => hBpull t ht)
    hℓ.le hCoef hBoundV (hTimeF JF) hWVcap
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  -- from the words to the label norm of `B`, and from `B` to the mean that the hierarchy selects
  refine (selectedMean_timeJetSeminorm_le_of_raw r hT₁ hℓ.le
    (C := ((hierarchyAdmissibleWords (Fin 3) n).card : ℝ) * C)
    (mul_nonneg (Nat.cast_nonneg _) hC) n q (fun i hi => ?_)).trans_eq (by ring)
  exact Jb.slabTimeJet_labelNorm_le_of_wordCap hT r.rawMean_smooth hℓ.le n i hC
    (hBcap i hi)

end
end TorusEuler.HierarchyTwistedProfile
