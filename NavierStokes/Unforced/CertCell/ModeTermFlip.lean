/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The mode term is the same at the flipped point for the flipped label

The mode term takes the same value at a point `y` with label `ξ` and at the flipped point with the
flipped label, when `y` is off the plane `z = 0`. `Breakdown.CertCell.Bridge.modeTermFlip` proves
this, `ModeTermFlipHolds`, for flip compatible weights, when the modes of `v`, `G`, `H` at the
flipped point and label are the modes at `y` times the frame signs. The signs change neither the
norms of the modes nor those of their curls, and the coefficients of the mode density are flip
invariant. `Breakdown.CertCell.modeDensityBridge_closed` uses the theorem.

## Motivation

The reduction from space to the part `z > 0` of the half plane pairs each point with its
image under the flip and each index `ξ = (ξ₁, ξ₂)` with `(ξ₁, -ξ₂)`. The mode term of the
density must take the same value on the two. This module proves it from the flip rule of
the modes and the flip compatibility of the weights. It serves the passage from space-time
integrals to forms on the half plane in the cell layer (question `unforced`).

## The idea

The mode term is the mode density at the norms of the three modes and of two curls. Under
the flip the modes are multiplied entry by entry by signs `±1`, which leaves the norms
unchanged; the curl of a matrix with such signs is the curl with signs, so the norms of the
curls are unchanged too. The mode density has four coefficient functions, built from the
piece weights, their gradients and second derivatives, and sums of amplitudes over the
harmonics of the profile. Flip compatibility says that the pieces are permuted by the flip,
with modes sent to their flipped labels and frames reversed, and that the amplitudes are
invariant. Each ingredient of the coefficients is then invariant, away from the plane
`z = 0`.

## Main results

* **all** `Breakdown.CertCell.Bridge.modeTermFlip`: the proposition `ModeTermFlipHolds`. For
  flip compatible weights (`IsFlipCompatible m h w`) and a point `y` with `y₃ ≠ 0`, if the
  modes of `v`, `G`, `H` for `flipLabel ξ` at the flipped point are the modes for `ξ` at `y`
  times the frame signs, then `m.modeTerm P h w v G H` takes the same value at
  `(flipLabel ξ, flipPoint y)` and at `(ξ, y)`.
* **all** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.shareHat_flip`,
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.coefA_flip`,
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.coefAA_flip` and
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.coefB_flip`: the four coefficient
  functions of the mode density are invariant under the flip of label and point, for
  `y₃ ≠ 0`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.backSum_flip`,
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.fwdSum_flip`,
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.inward_flip`,
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.outward_flip` and
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.harmonicSum_flip`: the sums of amplitudes
  over the harmonics are invariant when the set of harmonics is closed under the flip and
  the amplitudes are flip invariant.
* **construction** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.flipIsometryEquiv`: the
  flip as a linear isometry of space. The lemmas
  `Breakdown.CertCell.norm_flipPoint` and
  `Breakdown.CertCell.flipPoint_flipPoint` say that it preserves
  the norm and is an involution.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.curlOfGrad_sign` and
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.curlGradOfSecondDeriv_sign`: the curl of a
  matrix multiplied by the frame signs is the curl multiplied by the frame signs, and the
  same one order higher.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.cnormSq_sign_mul`: the sum of
  squares does not change when each entry is multiplied by a real number of modulus one.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.secondDerivNorm_flip` and
  `Breakdown.CertCell.Bridge.Internal.ModeTermFlip.wtGrad_flip`: if `f (flip y) = g y` for all
  `y`, the norm of the second derivative and the weight gradient of `f` at the flipped point
  are those of `g` at the point.

There are 14 further lemmas on `flipLabel` and on the frame signs.

## Relations

The statement and `Breakdown.CertCell.Bridge.IsFlipCompatible` are defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`, the only library import. The end theorem
is used in `NavierStokes.Unforced.CertCell.CellLayerJunctions`; the flip isometry is used in
`NavierStokes.Unforced.CertCell.AssemblyFlipAverage`,
`NavierStokes.Unforced.CertCell.AssemblyLinkInitial`,
`NavierStokes.Unforced.CertCell.AssemblyPressureFlip`,
`NavierStokes.Unforced.CertCell.InstancePairByPartsModes` and
`NavierStokes.Unforced.CertCell.RowSharesInstance`.

## What stays open

Flip compatibility of the weights is a hypothesis; the conditions of a cell system supply
it. The flip rule of the modes is a hypothesis here and is proved in
`NavierStokes.Unforced.CertCell.ModeFlip`.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.ModeTermFlip

open PieceWeights

def flipLinearMap : Space →ₗ[ℝ] Space where
  toFun := flipPoint
  map_add' x z := by
    ext i
    simp only [flip_coord, PiLp.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [flip_coord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The flip `flipPoint`, `y ↦ (y 0, -y 1, -y 2)`, as a linear isometry of `ℝ³`. The lemmas
`Breakdown.CertCell.norm_flipPoint` and `Breakdown.CertCell.flipPoint_flipPoint` say that it
preserves the norm and is an involution. -/
def flipIsometryEquiv : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv := LinearEquiv.ofInvolutive flipLinearMap flipPoint_flipPoint
  norm_map' := norm_flipPoint

theorem comp_flip_eq {f g : Space → ℝ} (hfg : ∀ y, f (flipPoint y) = g y) : g = f ∘ flipIsometryEquiv := by
  funext z
  exact (hfg z).symm

theorem secondDerivNorm_flip {f g : Space → ℝ} (hfg : ∀ y, f (flipPoint y) = g y) (y : Space) :
    ModeWeights.secondDerivNorm f (flipPoint y) = ModeWeights.secondDerivNorm g y := by
  rw [comp_flip_eq hfg]
  unfold ModeWeights.secondDerivNorm
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  rfl

theorem wtGrad_flip {f g : Space → ℝ} (hfg : ∀ y, f (flipPoint y) = g y) (y : Space) :
    wtGrad f (flipPoint y) = wtGrad g y := by
  rw [comp_flip_eq hfg]
  unfold wtGrad
  rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  rfl

theorem flipLabel_flipLabel (ι : ℤ × ℤ) : flipLabel (flipLabel ι) = ι := by
  simp [flipLabel]

theorem flipLabel_neg (ι : ℤ × ℤ) : flipLabel (-ι) = -flipLabel ι := by
  simp [flipLabel]

theorem flipLabel_add (ι β : ℤ × ℤ) : flipLabel (ι + β) = flipLabel ι + flipLabel β := by
  ext <;> simp [flipLabel]
  ring

theorem flipLabel_sub (ι β : ℤ × ℤ) : flipLabel (ι - β) = flipLabel ι - flipLabel β := by
  ext <;> simp [flipLabel]
  ring

theorem flipLabel_injective : Function.Injective flipLabel :=
  Function.LeftInverse.injective flipLabel_flipLabel

theorem mem_flip_image {T : Set (ℤ × ℤ)} {ι : ℤ × ℤ} : flipLabel ι ∈ flipLabel '' T ↔ ι ∈ T :=
  flipLabel_injective.mem_set_image

theorem inPiece_flip {T : Set (ℤ × ℤ)} {ι : ℤ × ℤ} :
    inPiece (flipLabel '' T) (flipLabel ι) ↔ inPiece T ι := by
  unfold inPiece
  rw [← flipLabel_neg, mem_flip_image, mem_flip_image]

theorem frameFreq_flip (P a : ℝ) (ι : ℤ × ℤ) : frameFreq P (-a) (flipLabel ι) = frameFreq P a ι := by
  simp only [frameFreq, flipLabel, Int.cast_neg]
  ring

theorem backSum_flip (h : HarmonicBounds) (hH : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics)
    {T : Set (ℤ × ℤ)} {amp : ℤ × ℤ → Space → ℝ} (hamp : ∀ β y, amp (flipLabel β) (flipPoint y) = amp β y)
    (ι : ℤ × ℤ) (y : Space) :
    backSum h (flipLabel '' T) amp (flipLabel ι) (flipPoint y) = backSum h T amp ι y := by
  unfold backSum
  refine (Finset.sum_nbij' flipLabel flipLabel hH hH (fun β _ => flipLabel_flipLabel β)
    (fun β _ => flipLabel_flipLabel β) fun β _ => ?_).symm
  rw [← flipLabel_sub, mem_flip_image, hamp]

theorem fwdSum_flip (h : HarmonicBounds) (hH : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics)
    {T : Set (ℤ × ℤ)} {amp : ℤ × ℤ → Space → ℝ} (hamp : ∀ β y, amp (flipLabel β) (flipPoint y) = amp β y)
    (ι : ℤ × ℤ) (y : Space) :
    fwdSum h (flipLabel '' T) amp (flipLabel ι) (flipPoint y) = fwdSum h T amp ι y := by
  unfold fwdSum
  refine (Finset.sum_nbij' flipLabel flipLabel hH hH (fun β _ => flipLabel_flipLabel β)
    (fun β _ => flipLabel_flipLabel β) fun β _ => ?_).symm
  rw [← flipLabel_add, mem_flip_image, hamp]

theorem inward_flip (h : HarmonicBounds) (hH : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics)
    {T : Set (ℤ × ℤ)} {amp : ℤ × ℤ → Space → ℝ} (hamp : ∀ β y, amp (flipLabel β) (flipPoint y) = amp β y)
    (ι : ℤ × ℤ) (y : Space) :
    inward h (flipLabel '' T) amp (flipLabel ι) (flipPoint y) = inward h T amp ι y := by
  unfold inward
  rw [← flipLabel_neg, mem_flip_image, mem_flip_image, backSum_flip h hH hamp,
    backSum_flip h hH hamp]

theorem outward_flip (h : HarmonicBounds) (hH : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics)
    {T : Set (ℤ × ℤ)} {amp : ℤ × ℤ → Space → ℝ} (hamp : ∀ β y, amp (flipLabel β) (flipPoint y) = amp β y)
    (ι : ℤ × ℤ) (y : Space) :
    outward h (flipLabel '' T) amp (flipLabel ι) (flipPoint y) = outward h T amp ι y := by
  unfold outward
  rw [← flipLabel_neg, mem_flip_image, mem_flip_image, fwdSum_flip h hH hamp,
    fwdSum_flip h hH hamp]

theorem harmonicSum_flip (h : HarmonicBounds) (hH : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics)
    (hamp : ∀ β y, h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y) (y : Space) :
    harmonicSum h (flipPoint y) = harmonicSum h y := by
  unfold harmonicSum
  refine (Finset.sum_nbij' flipLabel flipLabel hH hH (fun β _ => flipLabel_flipLabel β)
    (fun β _ => flipLabel_flipLabel β) fun β _ => ?_).symm
  rw [hamp]

/-- The sum of squares `cnormSq x` of a complex vector does not change when each entry is multiplied
by a real number of modulus one. -/
theorem cnormSq_sign_mul {β : Type*} [Fintype β] (s : β → ℝ) (hs : ∀ b, |s b| = 1) (x : β → ℂ) :
    cnormSq (fun b => ((s b : ℝ) : ℂ) * x b) = cnormSq x := by
  unfold cnormSq
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul]

theorem curlOfGrad_sign (g : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad (fun ab => ((frameSign ab.1 * frameSign ab.2 : ℝ) : ℂ) * g ab)
      = fun i => ((frameSign i : ℝ) : ℂ) * curlOfGrad g i := by
  funext i
  fin_cases i <;>
    simp [curlOfGrad, Fin.sum_univ_three, alternatingSymbol, frameSign] <;> ring

theorem curlGradOfSecondDeriv_sign (hs : Fin 3 × Fin 3 × Fin 3 → ℂ) :
    curlGradOfSecondDeriv (fun abc => ((frameSign abc.1 * frameSign abc.2.1 * frameSign abc.2.2 : ℝ) : ℂ) * hs abc)
      = fun jl => ((frameSign jl.1 * frameSign jl.2 : ℝ) : ℂ) * curlGradOfSecondDeriv hs jl := by
  funext jl
  obtain ⟨j, l⟩ := jl
  fin_cases j <;> fin_cases l <;>
    simp [curlGradOfSecondDeriv, Fin.sum_univ_three, alternatingSymbol, frameSign] <;> ring


variable {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {h : HarmonicBounds} {w : Space → ℝ}

theorem shareHat_flip (hc : IsFlipCompatible m h w) (ξ : ℤ × ℤ) (y : Space) (hy : y 2 ≠ 0) :
    m.shareHat h (flipLabel ξ) (flipPoint y) = m.shareHat h ξ y := by
  obtain ⟨π, hπ⟩ := hc.eps_mirror
  have hampW : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y := fun β y => (hc.amplitudes_flip β y).1
  unfold shareHat
  refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
  obtain ⟨hmo, -, hpt⟩ := hπ β
  obtain ⟨hwt, -, hrest⟩ := hpt y
  obtain ⟨hs1, hs2, -, -, -, -, -, hsc⟩ := hrest hy
  have hwf : ∀ z, (m.epsP (π β)).wt (flipPoint z) = (m.epsP β).wt z := fun z => (hpt z).1
  rw [wtGrad_flip hwf, hs1, hs2, hsc, hwt, hmo, outward_flip h hc.harmonics_flip hampW]
  simp only [inPiece_flip]

theorem coefA_flip (hc : IsFlipCompatible m h w) (P : ℝ) (ξ : ℤ × ℤ) (y : Space) (hy : y 2 ≠ 0) :
    m.coefA P h (flipLabel ξ) (flipPoint y) = m.coefA P h ξ y := by
  obtain ⟨π, hπ⟩ := hc.eps_mirror
  have hH := hc.harmonics_flip
  have hampW : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y := fun β y => (hc.amplitudes_flip β y).1
  have hampGW : ∀ β y, h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y :=
    fun β y => (hc.amplitudes_flip β y).2.1
  have hampV : ∀ β y, h.ampVort (flipLabel β) (flipPoint y) = h.ampVort β y :=
    fun β y => (hc.amplitudes_flip β y).2.2.1
  have hampGV : ∀ β y, h.ampGradVort (flipLabel β) (flipPoint y) = h.ampGradVort β y :=
    fun β y => (hc.amplitudes_flip β y).2.2.2
  obtain ⟨hsv, hsgv⟩ := hc.sups_flip y
  unfold coefA
  congr 1
  · congr 1
    refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    obtain ⟨hmo, hfr, hpt⟩ := hπ β
    obtain ⟨hwt, hsp, hrest⟩ := hpt y
    obtain ⟨hs1, hs2, hlen, ht0, ht1, ht2, ht3, hsc⟩ := hrest hy
    have hwf : ∀ z, (m.epsP (π β)).wt (flipPoint z) = (m.epsP β).wt z := fun z => (hpt z).1
    rw [wtGrad_flip hwf, hs1, hs2, hsc, hwt, hsp, hlen, ht0, ht1, ht2, ht3, hsv, hsgv, hmo, hfr,
      frameFreq_flip, abs_neg, inward_flip h hH hampW, inward_flip h hH hampGW, inward_flip h hH hampV,
      inward_flip h hH hampGV]
    simp only [inPiece_flip]
  · refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    obtain ⟨hmo, -, hpt⟩ := hπ β
    obtain ⟨hwt, -, hrest⟩ := hpt y
    obtain ⟨-, -, -, -, ht1, -, -, -⟩ := hrest hy
    rw [hwt, ht1, hmo, outward_flip h hH hampGW]

theorem coefAA_flip (hc : IsFlipCompatible m h w) (ξ : ℤ × ℤ) (y : Space) (hy : y 2 ≠ 0) :
    m.coefAA h w (flipLabel ξ) (flipPoint y) = m.coefAA h w ξ y := by
  obtain ⟨π, hπ⟩ := hc.eps_mirror
  obtain ⟨ρ, hρ⟩ := hc.mu_mirror
  have hH := hc.harmonics_flip
  have hampW : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y := fun β y => (hc.amplitudes_flip β y).1
  have hampV : ∀ β y, h.ampVort (flipLabel β) (flipPoint y) = h.ampVort β y :=
    fun β y => (hc.amplitudes_flip β y).2.2.1
  obtain ⟨hsv, -⟩ := hc.sups_flip y
  unfold coefAA
  rw [hc.vorticity_flip, secondDerivNorm_flip (hc.strain_flip ξ), hc.weight_flip]
  congr 1
  · congr 1
    refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    obtain ⟨hmo, -, hpt⟩ := hπ β
    obtain ⟨hwt, -, hrest⟩ := hpt y
    obtain ⟨-, -, -, ht0, -, -, ht3, -⟩ := hrest hy
    rw [hwt, ht0, ht3, hsv, hmo, outward_flip h hH hampV]
    simp only [inPiece_flip]
  · refine (Equiv.sum_comp ρ _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    obtain ⟨hmo, -, -, hpt⟩ := hρ β
    obtain ⟨hwt, -, hrest⟩ := hpt y
    obtain ⟨hsh, ht4⟩ := hrest hy
    have hwf : ∀ z, (m.muP (ρ β)).wt (flipPoint z) = (m.muP β).wt z := fun z => (hpt z).1
    rw [wtGrad_flip hwf, hwt, hsh, ht4, hmo, outward_flip h hH hampW]
    simp only [inPiece_flip]

theorem coefB_flip (hc : IsFlipCompatible m h w) (P : ℝ) (ξ : ℤ × ℤ) (y : Space) (hy : y 2 ≠ 0) :
    m.coefB P h (flipLabel ξ) (flipPoint y) = m.coefB P h ξ y := by
  obtain ⟨π, hπ⟩ := hc.eps_mirror
  obtain ⟨ρ, hρ⟩ := hc.mu_mirror
  have hH := hc.harmonics_flip
  have hampW : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y := fun β y => (hc.amplitudes_flip β y).1
  have hampGW : ∀ β y, h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y :=
    fun β y => (hc.amplitudes_flip β y).2.1
  have hampGV : ∀ β y, h.ampGradVort (flipLabel β) (flipPoint y) = h.ampGradVort β y :=
    fun β y => (hc.amplitudes_flip β y).2.2.2
  obtain ⟨-, hsgv⟩ := hc.sups_flip y
  have hhs := harmonicSum_flip h hH hampGW y
  unfold coefB
  rw [secondDerivNorm_flip (hc.vorticity_flip ξ)]
  congr 1
  · congr 1
    · congr 1
      refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
      obtain ⟨hmo, -, hpt⟩ := hπ β
      obtain ⟨hwt, -, hrest⟩ := hpt y
      obtain ⟨-, -, hlen, -, -, ht2, -, -⟩ := hrest hy
      rw [hwt, hlen, ht2, hsgv, hmo, outward_flip h hH hampGV]
      simp only [inPiece_flip]
    · refine (Equiv.sum_comp ρ _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
      obtain ⟨hmo, hfr, het, hpt⟩ := hρ β
      obtain ⟨hwt, hsp, hrest⟩ := hpt y
      obtain ⟨hsh, ht4⟩ := hrest hy
      have hwf : ∀ z, (m.muP (ρ β)).wt (flipPoint z) = (m.muP β).wt z := fun z => (hpt z).1
      rw [wtGrad_flip hwf, hwt, hsp, hsh, ht4, het, hhs, hmo, hfr, frameFreq_flip, abs_neg,
        inward_flip h hH hampW, inward_flip h hH hampGW]
      simp only [inPiece_flip]
  · refine (Equiv.sum_comp ρ _).symm.trans (Finset.sum_congr rfl fun β _ => ?_)
    obtain ⟨hmo, -, het, -⟩ := hρ β
    rw [het, hhs, hmo, outward_flip h hH hampGW]

end Internal.ModeTermFlip

open Internal.ModeTermFlip in
/-- The mode term is the same at `(flipLabel ξ, flipPoint y)` and at `(ξ, y)`: this is
`ModeTermFlipHolds`. The hypotheses are flip compatible weights (`IsFlipCompatible m h w`),
`y 2 ≠ 0`, and that the modes of `v`, `G`, `H` for `flipLabel ξ` at `flipPoint y` are the modes for
`ξ` at `y` times the frame signs. The proof unfolds the mode term, removes the signs from the norms
of the modes and of their curls with `cnormSq_sign_mul`, `curlOfGrad_sign` and
`curlGradOfSecondDeriv_sign`, and rewrites the four coefficients with `shareHat_flip`, `coefA_flip`,
`coefAA_flip` and `coefB_flip`. -/
theorem modeTermFlip : ModeTermFlipHolds := by
  intro C nE nM m P h w hc v G H ξ σ y hy hV hG hHs
  unfold PieceWeights.modeTerm PieceWeights.modeDensity
  rw [hV, hG, hHs, curlOfGrad_sign, curlGradOfSecondDeriv_sign,
    cnormSq_sign_mul (fun a => frameSign a) abs_frameSign,
    cnormSq_sign_mul (fun a => frameSign a) abs_frameSign,
    cnormSq_sign_mul (fun ab : Fin 3 × Fin 3 => frameSign ab.1 * frameSign ab.2)
      (fun ab => by rw [abs_mul, abs_frameSign, abs_frameSign, one_mul]),
    cnormSq_sign_mul (fun ab : Fin 3 × Fin 3 => frameSign ab.1 * frameSign ab.2)
      (fun ab => by rw [abs_mul, abs_frameSign, abs_frameSign, one_mul]),
    cnormSq_sign_mul (fun abc : Fin 3 × Fin 3 × Fin 3 => frameSign abc.1 * frameSign abc.2.1 * frameSign abc.2.2)
      (fun abc => by rw [abs_mul, abs_mul, abs_frameSign, abs_frameSign, abs_frameSign, one_mul, one_mul]),
    shareHat_flip hc ξ y hy, coefA_flip hc P ξ y hy, coefAA_flip hc ξ y hy, coefB_flip hc P ξ y hy,
    hc.strain_flip, hc.vorticity_flip]

end Bridge

end CertCell

end Breakdown
