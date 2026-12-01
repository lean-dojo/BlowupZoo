/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstancePairSharesPin

/-!
# With exact profiles the pair shares of the cells add up to the actuator and pin terms

Each cell has a pair share, an integral over the cell of gradient modes of the perturbation against
recorded profiles of the actuators and pins. The main result is
`Breakdown.CertCell.InstancePair.pairSharesFromExactProfiles`: under four propositions such as
`HalfPlanePairing`, with exact profiles the shares sum to at most `(∑ κ_i multiplierRight_i + 2 ∑
ζ_i pinValue_i)/(4π) + e ∑ κ_i²`. This is for a mode class, actuator and pin instances, `e ≥ 0` and
every perturbation. `NavierStokes.Unforced.CertCell.InstancePairSurrogate` uses it, together with
`Breakdown.CertCell.InstancePair.Internal.actuator_input`.

## Motivation

The cell calculus gives each cell a pair share: the integral over the cell of the modes of
the gradient of the perturbation against recorded profiles of the actuators and the pins,
with coefficients `κ` and `2ζ`. When the profiles are the exact modes of the gradients of
the actuators and of the pins, do the shares add up to the terms of the rest inequality,
`∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i`, divided by `4π`? The module proves this,
the proposition `PairSharesFromExactProfiles`. It serves the pair surrogate of the cell
layer (question `unforced`).

## The idea

The gradient of an actuator and a pin are both pair inputs: measurable, periodic, square
integrable, compatible with the reflection, with modes only on the pair labels, and
supported over the cells. For a pair input `B`, the pairing with the gradient `G` of a
perturbation is `4π` times the sum over the cells of the mode integrals. With exact profiles
the share of a cell is the combination of these mode integrals. Summing over the cells
gives the combination of the pairings divided by `4π`. The pairing with the gradient of an
actuator is `multiplierRight` by the integration by parts, and the pairing with a pin is
`pinValue` by definition. The statement allows an error `e ∑ κ_i²` with `e ≥ 0`, which is
not needed here.

## Main results

* **all** `Breakdown.CertCell.InstancePair.pairSharesFromExactProfiles`: the proposition
  `PairSharesFromExactProfiles` follows from `CellMatFieldRegular`, `ActuatorGradientModes`,
  `HalfPlanePairing` and `ActuatorPairingByParts`. The conclusion: for a mode class, an
  actuator instance, actuators of the prescribed shape with support over the cells, a pin
  instance, an exact pair entry `IsPairEntry D R S` and `e ≥ 0`, for every parameter `q`,
  every perturbation and all `κ`, `ζ`, the sum over the cells of `pairShare` is at most
  `(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) + e ∑ κ_i²`.
* **all** `Breakdown.CertCell.InstancePair.Internal.actuator_input`: under these hypotheses
  the gradient of each actuator is a `PairInput` for the pair labels and the rectangles of
  the mesh.

## Relations

The module uses `pairing_eq_sum` of `NavierStokes.Unforced.CertCell.InstancePairSharesCut`
and `pin_input` of `NavierStokes.Unforced.CertCell.InstancePairSharesPin`.
`Breakdown.CertCell.CellCalculus.pairShare` is defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`. Both theorems are used in
`NavierStokes.Unforced.CertCell.InstancePairSurrogate`.

## What stays open

The four propositions are hypotheses; the modules
`NavierStokes.Unforced.CertCell.InstanceRegular`,
`NavierStokes.Unforced.CertCell.InstancePairGradModes`,
`NavierStokes.Unforced.CertCell.InstancePairHalfPlane` and
`NavierStokes.Unforced.CertCell.InstancePairByParts` prove them. The statement is for exact
profiles; a cell system records surrogate profiles, treated in
`NavierStokes.Unforced.CertCell.InstancePairSurrogate`.
-/

@[expose] public section

open scoped ENNReal ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

namespace Internal

open Bridge.Internal.ModeFlip (ae_flip_gradient ae_joint_flip grad_of_columns)

/-- If `ActuatorGradientModes`, then the gradient of each actuator is a pair input for the pair
labels and the rectangles of the mesh. That is, `PairInput D.azimuthOrder R.pairLabels (fun K =>
(D.mesh.box K).rect) (gradField (D.cert.actuator i))` for every `i`: it is measurable, periodic,
square integrable over a period, compatible with `flipPoint`, with modes only on the pair labels and
support over the rectangles. The other hypotheses are
`Bridge.IsModeClass D.cert.symmetries D.azimuthOrder`, `ActuatorShapeFacts D.azimuthOrder (S i)
(D.cert.actuator i)` for every `i`, `ActuatorSupportInCells D` and `IsPairEntry D R S`. -/
theorem actuator_input (hgm : ActuatorGradientModes) {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (S : Fin k → Finset (ℤ × ℤ))
    (hclass : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder)
    (hfmt : ∀ i, ActuatorShapeFacts D.azimuthOrder (S i) (D.cert.actuator i))
    (hsupp : ActuatorSupportInCells D) (hrec : IsPairEntry D R S) (i : Fin k) :
    PairInput D.azimuthOrder R.pairLabels (fun K => (D.mesh.box K).rect) (gradField (D.cert.actuator i)) := by
  obtain ⟨γ, -, hγ1, -⟩ := hclass.flip
  refine ⟨(hfmt i).gradient_measurable, (hfmt i).gradient_periodic, (hfmt i).gradient_finite, ?_, ?_, ?_⟩
  · have hinv : ∀ᵐ z : ℝ × Space, D.cert.actuator i z.1 (flipPoint z.2) = flipPoint (D.cert.actuator i z.1 z.2) :=
      (hfmt i).invariant.mono fun z hz => hz.2
    have hvs : ∀ᵐ s, ∀ᵐ x, D.cert.actuator i s (flipPoint x) = flipPoint (D.cert.actuator i s x) :=
      Measure.ae_ae_of_ae_prod hinv
    have hGs : ∀ᵐ s, ∀ᵐ x, ∀ j, gradField (D.cert.actuator i) s (flipPoint x) (unitVector j)
        = frameSign j • flipPoint (gradField (D.cert.actuator i) s x (unitVector j)) := by
      filter_upwards [hvs] with s h1
      filter_upwards [ae_flip_gradient γ.1 hγ1 ((hfmt i).weak_gradient s) 1 (one_mul 1)
        (h1.mono fun x hx => by rw [hx, one_smul])] with x hx j
      rw [hx j, one_mul]
    have hGj : ∀ j, ∀ᵐ z : ℝ × Space, gradField (D.cert.actuator i) z.1 (flipPoint z.2) (unitVector j)
        = frameSign j • flipPoint (gradField (D.cert.actuator i) z.1 z.2 (unitVector j)) := fun j =>
      ae_joint_flip γ.1 hγ1 (fun s x => gradField (D.cert.actuator i) s x (unitVector j))
        ((continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable (hfmt i).gradient_measurable)
        (frameSign j) (hGs.mono fun s hs => hs.mono fun x hx => hx j)
    filter_upwards [ae_all_iff.2 hGj] with z hz u
    exact grad_of_columns γ.1 hγ1 hz u
  · intro ξ hξ
    refine hgm D.azimuthOrder (S i) (D.cert.actuator i) (lt_of_lt_of_le zero_lt_one hclass.order_pos) (hfmt i) ξ
      fun ι hι => ⟨hξ ι (hrec.actuator_labels i ι hι).1, fun h => hξ (-ι) (hrec.actuator_labels i ι hι).2 ?_⟩
    rw [labelHarmonic_neg, h, neg_neg]
  · intro σ y h
    by_contra hno
    push Not at hno
    apply h
    have hU : IsOpen (cylFold ⁻¹' (⋃ K, (D.mesh.box K).rect)ᶜ) :=
      (isOpen_compl_iff.2 (isClosed_iUnion_of_finite fun K => isClosed_Icc.prod isClosed_Icc)).preimage
        continuous_cylFold
    have hyU : y ∈ cylFold ⁻¹' (⋃ K, (D.mesh.box K).rect)ᶜ := by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact hno
    have hz : D.cert.actuator i σ =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hyU] with y' hy'
      by_contra hb
      obtain ⟨K, hK⟩ := hsupp i σ y' hb
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy'
      exact hy' K hK
    show fderiv ℝ (D.cert.actuator i σ) y = 0
    rw [hz.fderiv_eq]
    exact fderiv_const_apply 0

end Internal

open Internal in
/-- With exact profiles, the pair shares of the cells sum to at most the actuator and pin terms over
`4π`. If `CellMatFieldRegular`, `ActuatorGradientModes`, `HalfPlanePairing` and
`ActuatorPairingByParts` hold, then for a mode class, actuator and pin instances, an exact pair
entry `IsPairEntry D R S` and `e ≥ 0`, every perturbation and all `κ`, `ζ` satisfy `∑_K pairShare ≤
(∑ κ_i multiplierRight_i + 2 ∑ ζ_i pinValue_i)/(4π) + e ∑ κ_i²`. The proof shows that the gradients
of the actuators and the pins are pair inputs (`actuator_input`, `pin_input`), applies
`pairing_eq_sum` to each, and identifies the pairings with `multiplierRight` by
`ActuatorPairingByParts` and with `pinValue` by definition. -/
theorem pairSharesFromExactProfiles (hreg : CellMatFieldRegular) (hgm : ActuatorGradientModes)
    (hhalf : HalfPlanePairing) (hibp : ActuatorPairingByParts) : PairSharesFromExactProfiles := by
  intro k C nE nM D R S jmax e hclass hact hfmt hsupp hpin hrec he q hq v G H g hp κ ζ
  have hbox := hpin.mesh_valid.box_valid
  have hq0 : ∀ K, (D.mesh.box K).rect ⊆ Set.Ici 0 ×ˢ Set.Ici 0 := fun K p hp' =>
    ⟨le_trans (hbox K).r_order.1 hp'.1.1, le_trans (hbox K).z_order.1 hp'.2.1⟩
  have hcl : ∀ K, IsClosed (D.mesh.box K).rect := fun K => isClosed_Icc.prod isClosed_Icc
  let Bg : Fin k ⊕ Fin k → ℝ → Space → (Space →L[ℝ] Space) :=
    Sum.elim (fun i => gradField (D.cert.actuator i)) (fun i => D.cert.pin i)
  have hin : ∀ gg, PairInput D.azimuthOrder R.pairLabels (fun K => (D.mesh.box K).rect) (Bg gg) := by
    rintro (i | i)
    · exact actuator_input hgm D R S hclass hfmt hsupp hrec i
    · exact pin_input hreg D R S hpin hrec i
  have hpe : ∀ gg, pairing G (Bg gg)
      = 4 * Real.pi * ∑ K, rectPair D.azimuthOrder R.pairLabels G (Bg gg) (D.mesh.box K).rect := fun gg =>
    pairing_eq_sum hhalf hclass hp hq0 hcl hpin.mesh_valid.boxes_apart (hin gg)
  have hshare : ∀ K, CellCalculus.pairShare D K R.pairLabels (R.pairProfile K) κ ζ G
      = ∑ gg, CellCalculus.pairWeight κ ζ gg * rectPair D.azimuthOrder R.pairLabels G (Bg gg) (D.mesh.box K).rect := by
    intro K
    unfold CellCalculus.pairShare rectPair
    refine Finset.sum_congr rfl fun gg _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    have hI : (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt D.azimuthOrder ι G a b p * starRingEnd ℂ (R.pairProfile K gg ι p a b))
        = ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
          CellCalculus.gradAt D.azimuthOrder ι G a b p
            * starRingEnd ℂ (CellCalculus.gradAt D.azimuthOrder ι (Bg gg) a b p) := by
      refine setIntegral_congr_fun (hcl K).measurableSet fun p hp' => ?_
      rcases gg with i | i
      · simp only [hrec.actuator_profile K i ι p hp', Bg, Sum.elim_inl]
      · simp only [hrec.pin_profile K i ι p hp', Bg, Sum.elim_inr]
    rw [hI]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hsum : ∑ K, CellCalculus.pairShare D K R.pairLabels (R.pairProfile K) κ ζ G
      = ∑ gg, CellCalculus.pairWeight κ ζ gg * (pairing G (Bg gg) / (4 * Real.pi)) := by
    simp_rw [hshare]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gg _ => ?_
    rw [← Finset.mul_sum, hpe gg, mul_div_cancel_left₀ _ hpi]
  rw [hsum, Fintype.sum_sum_type]
  have hA : ∀ i, pairing G (Bg (Sum.inl i)) = multiplierRight (D.pieces q) v G H (D.cert.actuator i) := fun i =>
    (hibp D S jmax hact hfmt q hq v G H g hp i).symm
  have hP : ∀ i, pairing G (Bg (Sum.inr i)) = pinValue (D.cert.pin i) G := fun i => rfl
  simp only [CellCalculus.pairWeight, hA, hP]
  have hk : 0 ≤ e * ∑ i, κ i ^ 2 := mul_nonneg he (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hE : (∑ i, κ i * multiplierRight (D.pieces q) v G H (D.cert.actuator i)
        + 2 * ∑ i, ζ i * pinValue (D.cert.pin i) G) / (4 * Real.pi)
      = ∑ i, κ i * (multiplierRight (D.pieces q) v G H (D.cert.actuator i) / (4 * Real.pi))
        + ∑ i, 2 * ζ i * (pinValue (D.cert.pin i) G / (4 * Real.pi)) := by
    rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hE]
  linarith

end InstancePair

end CertCell

end Breakdown
