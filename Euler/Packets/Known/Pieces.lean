/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Recursion.KnownForce
public import Euler.Packets.Cylinder.Jets.SpatialInvariance

/-!
# The three known pieces of a recursive velocity jet

In the expansion (3.34) the velocity coefficient of order `i` is `V_i = A_i + B_i + C_{i-1}`: the
oscillatory coefficient `A_i`, the mean coefficient `B_i` and the corrector left over from order
`i-1`. When the forcing (3.35) of order `p` is assembled, only the coefficients with `i < p` and
the corrector `C_{p-1}` enter the known part `f_p^known` of (3.36). `KnownPiece` names these
three pieces, `KnownPiece.Active` records the index range in which each one is already
constructed, and `knownJets_eq_pieces` splits the known velocity jets into the three masked
pieces. `KnownPiece.high_tangent` and `PrefixFields.meanPiece_angleIndependent` transfer
tangency of `A_i` and angle independence of `B_i` to the masked jets.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

/-- The three pieces of the velocity coefficient `V_i = A_i + B_i + C_{i-1}`
of (3.34): the oscillatory part, the mean part and the previous corrector.
The corrector carries velocity grade `i` and profile grade `i-1`. -/
inductive KnownPiece where
  /-- The oscillatory coefficient `A_i`. -/
  | high
  /-- The mean coefficient `B_i`. -/
  | mean
  /-- The corrector `C_{i-1}` of the previous order. -/
  | corrector
  deriving DecidableEq

/-- Decoding a constructor index recovers the original known packet piece. -/
add_decl_doc Euler.PacketCylinderField.KnownPiece.ofNat_ctorIdx

/-- The three known pieces form a finite type. -/
instance : Fintype KnownPiece where
  elems := {.high, .mean, .corrector}
  complete k := by cases k <;> simp

namespace KnownPiece

/-- The velocity grades `i` at which a piece is already known when the order
`p` forcing is built: `A_i` for `1 ≤ i < p`, `B_i` for `2 ≤ i < p` and
`C_{i-1}` for `2 ≤ i ≤ p`. -/
@[expose] def Active (k : KnownPiece) (p i : ℕ) : Prop :=
  match k with
  | .high => 1 ≤ i ∧ i < p
  | .mean => 2 ≤ i ∧ i < p
  | .corrector => 2 ≤ i ∧ i ≤ p

/-- Activity of a piece is decidable. -/
instance (k : KnownPiece) (p i : ℕ) : Decidable (k.Active p i) := by
  cases k <;> unfold Active <;> infer_instance

/-- The vector field of a piece at grade `i`, masked to zero outside its
active range. -/
@[expose] def raw (k : KnownPiece) (p : ℕ) (a : ℕ → Profile) (i : ℕ) : VectorField :=
  if k.Active p i then
    match k with
    | .high => (a i).high
    | .mean => (a i).mean
    | .corrector => (a (i-1)).corrector
  else 0

/-- The sliced jet of the masked piece at grade `i`. -/
@[expose] def jet (k : KnownPiece) (O : Operators) (p : ℕ) (a : ℕ → Profile)
    (z : Domain) (i : ℕ) : VectorJet :=
  slicedJet O.interval (k.raw p a i) z

/-- An inactive piece has zero jet. -/
theorem jet_zero_of_inactive (k : KnownPiece) (O : Operators) (p : ℕ)
    (a : ℕ → Profile) (z : Domain) (i : ℕ) (hi : ¬ k.Active p i) :
    k.jet O p a z i = 0 := by
  simp only [jet, raw, hi, ite_false, slicedJet_zero]

end KnownPiece

/-- The known velocity jets split into the three masked pieces, given `C_0 = 0` and
`B_1 = 0`. -/
theorem knownJets_eq_pieces (O : Operators) (p : ℕ) (hp : 2 ≤ p)
    (a : ℕ → Profile) (hc : (a 0).corrector = 0) (hb : (a 1).mean = 0)
    (z : Domain) (i : ℕ) :
    knownJets O p a z i = KnownPiece.high.jet O p a z i +
      KnownPiece.mean.jet O p a z i + KnownPiece.corrector.jet O p a z i := by
  by_cases hi0 : i = 0
  · subst i
    simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.Active, slicedJet_zero, show 0 < p by omega]
  by_cases hi1 : i = 1
  · subst i
    simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.Active, slicedJet_zero, show 1 < p by omega, hc, hb]
  have hi2 : 2 ≤ i := by omega
  by_cases hip : i < p
  · simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.Active, hi0, hip, hi2, show 1 ≤ i by omega, show i ≤ p by omega]
  by_cases hie : i = p
  · subst i
    simp [knownJets, history, KnownPiece.jet, KnownPiece.raw, KnownPiece.Active,
      slicedJet_zero, hp]
  · simp [knownJets, history, KnownPiece.jet, KnownPiece.raw, KnownPiece.Active,
      slicedJet_zero, hip, hie, show ¬ i ≤ p by omega]

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Each masked piece is a field built from the strict prefix of profiles. -/
def PrefixFields.piece (F : PrefixFields P T p a) (k : KnownPiece) (i : ℕ) :
    Field P T (k.raw p a i) := by
  by_cases hi : k.Active p i
  · cases k with
    | high =>
      exact (F.high i hi.2).congr (fun _ _ _ ↦ by simp only [KnownPiece.raw, hi, ite_true])
    | mean =>
      exact (F.mean i hi.2).congr (fun _ _ _ ↦ by simp only [KnownPiece.raw, hi, ite_true])
    | corrector =>
      have hp : i-1 < p := by simp only [KnownPiece.Active] at hi; omega
      exact (F.corrector (i-1) hp).congr (fun _ _ _ ↦ by simp only [KnownPiece.raw, hi, ite_true])
  · exact (Field.zero P T).congr (fun _ _ _ ↦ by simp only [KnownPiece.raw, hi, ite_false])

/-- The spatial jet field of a masked piece. -/
@[expose]
def PrefixFields.pieceJet (F : PrefixFields P T p a) (O : Operators) (k : KnownPiece) (i : ℕ) :
    SpatialJetField P T (fun z ↦ k.jet O p a z i) :=
  SpatialJetField.ofField O.interval (F.piece k i)

/-- The oscillatory piece stays orthogonal to the normal when every `A_i`
with `i < p` does. -/
theorem KnownPiece.high_tangent
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    inner ℝ (O.normal (t, (x, θ))) ((KnownPiece.high.jet O p a (t, (x, θ)) i).1) = 0 := by
  by_cases hi : KnownPiece.high.Active p i
  · simpa only [KnownPiece.jet, KnownPiece.raw, hi, ite_true, slicedJet] using h i hi.2 t x θ
  · simp only [KnownPiece.jet_zero_of_inactive _ _ _ _ _ _ hi, Prod.fst_zero, inner_zero_right]

/-- The mean piece is independent of the angle when every `B_i` with `i < p`
is. -/
theorem KnownPiece.mean_angle
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0)))
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    KnownPiece.mean.raw p a i (t, (x, θ)) = KnownPiece.mean.raw p a i (t, (x, 0)) := by
  by_cases hi : KnownPiece.mean.Active p i
  · simpa only [KnownPiece.raw, hi, ite_true] using h i hi.2 t x θ
  · simp only [KnownPiece.raw, hi, ite_false, Pi.zero_apply]

/-- The jet of the mean piece is independent of the angle. -/
theorem PrefixFields.meanPiece_angleIndependent (F : PrefixFields P T p a)
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0)))
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    AngleIndependentJet (fun θ ↦ KnownPiece.mean.jet O p a (t, (x, θ)) i) :=
  (F.piece .mean i).slicedJet_angleIndependent O.interval (KnownPiece.mean_angle h i) t x

end Euler.PacketCylinderField
