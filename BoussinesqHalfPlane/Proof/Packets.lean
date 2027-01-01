/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Localized

/-!
# Wave packets and their normalized residuals

Estimates for the wave emitted by a tone, first on the deck with one new angle and then on the deck
with two. `AngleActs` says that multiplication by an angular factor preserves the localized class
`Weighted`. If the two profiles of a wave have this property, `ToneWeights.emit` puts the
displacement, temperature, flux primitive and pressure primitive of the emitted signal in that
class, and `SignalWeights.defects` does the same for its normalized flux and momentum defects, where
derivatives are taken along the slow embedding.

The remaining lemmas lift two localized fields, one depending on each new angle and supported in
disjoint sets, to the deck that carries both angles. `SignalWeights.normalized` and
`SignalWeights.residuals` place the sums of the slow derivatives and of the normalized defects of
two signals in the class `paired` of that deck. `pairRep_force` splits a separated vector load into
a part in the old variables and two localized parts, one for each angle.
-/

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
   {φ : ℕ → Hom Plane ℝ} {n : ℕ → Plane} {x : D.F2} {J : D.J4} {F G : D.F4}
   {X : D.J2} {i : D.J1} {f : D.Fn} {u v : (D.push φ).Fn}

/-- `AngleActs S L φ u` says that multiplication by the angular factor `u`, a scalar family on the
deck with the additional angle of phase `φ`, preserves the localized class on that deck: if `g`
belongs to `Weighted (S.push φ) (keepActive L φ)`, then so does `u g`. Nothing is asserted about `u`
alone, which may be discontinuous away from the support of the localized fields. -/
def AngleActs (S : Cover D) (L : D.Erasure) (φ : ℕ → Hom Plane ℝ)
    (u : (D.push φ).Fn) :=
  ∀ ⦃g⦄, Weighted (S.push φ) (keepActive L φ) g →
    Weighted (S.push φ) (keepActive L φ) (u*g)

namespace AngleActs

/-- If multiplication by `u` preserves the localized class, then so does multiplication by `½
u²`. -/
lemma halfSq (h : AngleActs S L φ u) :
    AngleActs S L φ (fun k => Fiber.halfSq (u k)) := by
  intro z hz
  apply ((h (h hz)).scale (Growth.num _ _ (1/2))).congr
  filter_upwards with k
  simp only [Fiber.halfSq,Pi.mul_apply,smul_mul_assoc,mul_assoc]

/-- If multiplication by `u` preserves the localized class and `f` is a localized family on the old
deck, then the product of `u` with the lift of `f`, constant in the new angle, is localized on the
deck with the new angle. -/
lemma raise (h : AngleActs S L φ u) (a : Weighted S L f) :
    Weighted (S.push φ) (keepActive L φ) (u * raiseFn (D:=D) φ f) := h (a.up φ)

/-- If multiplication by `u` preserves the localized class and the three slots of the scalar triple
`i` are localized on the old deck, then the triple obtained by multiplying each slot of the lift of
`i` by `u` has localized slots on the deck with the new angle. -/
lemma mark (h : AngleActs S L φ u) (a : WJ S L i) :
    WJ (S.push φ) (keepActive L φ) (fun k => Fiber.mark (u k) (upJ (i k))) :=
  ⟨h.raise a.a,h.raise a.b,h.raise a.c⟩

/-- If multiplication by `u` preserves the localized class and all components of the vector triple
`X` (displacement, velocity, acceleration) are localized on the old deck, then multiplying each slot
of the lift of `X` by `u` gives a vector triple with localized components on the deck with the new
angle. -/
lemma veil (h : AngleActs S L φ u) (a : WB S L X) :
    WB (S.push φ) (keepActive L φ) (fun k => Fiber.veil (u k) (upB (X k))) :=
  ⟨⟨h.raise a.a.x,h.raise a.a.y⟩,⟨h.raise a.b.x,h.raise a.b.y⟩,⟨h.raise a.c.x,h.raise a.c.y⟩⟩

end AngleActs

/-- `ToneWeights S L t` says that all fields of the sequence of tones `t` belong to the localized
class `Weighted S L`: they are local for the cover `S`, and their change under the erasure `L` of
inactive angles is rapidly small with the same time weight. A tone is the slowly varying part of an
inserted wave, before multiplication by a profile in the new angle. -/
structure ToneWeights (S : Cover D) (L : D.Erasure)
    (t : ∀ k, Tone (D.P k) (D.T k)) : Prop where
  /-- The three slots of the amplitude triple `(c, c', c'')` are localized. -/
  c : WJ S L (fun k => (t k).c)
  /-- All components of the displacement triple `(Y₀, Y₀', Y₀'')` are localized. -/
  y : WB S L (fun k => (t k).y)
  /-- The temperature amplitude `h` is localized. -/
  heat : Weighted S L (fun k => (t k).heat)
  /-- The scalar `α`, which multiplies the primitive of the profile in the pressure of the emitted
  wave, is localized. -/
  force : Weighted S L (fun k => (t k).force)

/-- `SignalWeights S L φ σ` says that all fields of the sequence of signals `σ` belong to the
localized class on the deck with the additional angle of phase `φ`, that is to `Weighted (S.push φ)
(keepActive L φ)`. The erasure `keepActive L φ` applies `L` to the old label and leaves the new
angle unchanged. -/
structure SignalWeights (S : Cover D) (L : D.Erasure) (φ : ℕ → Hom Plane ℝ)
    (σ : ∀ k, Signal (D.P k) (D.T k)) : Prop where
  /-- All components of the wave displacement, its velocity and its acceleration are localized. -/
  y : WB (S.push φ) (keepActive L φ) (fun k => (σ k).y)
  /-- The temperature profile of the wave is localized. -/
  heat : Weighted (S.push φ) (keepActive L φ) (fun k => (σ k).heat)
  /-- The three slots of the scalar flux primitive `χ`, with its first two time derivatives, are
  localized. -/
  flow : WJ (S.push φ) (keepActive L φ) (fun k => (σ k).flow)
  /-- The scalar pressure primitive `π` is localized. -/
  press : Weighted (S.push φ) (keepActive L φ) (fun k => (σ k).press)

namespace ToneWeights

variable {t : ∀ k, Tone (D.P k) (D.T k)}

/-- If the tones are localized, then both components of their net acceleration `H₀ = Y₀'' - (0, h)`
are localized. -/
lemma net (h : ToneWeights S L t) :
    W2 S L (fun k => Fiber.net (t k).heat (t k).y) :=
  h.y.c.sub (y:=fun k => forcing (t k).heat) ⟨Weighted.zero S L,h.heat⟩

/-- If the tones are localized for `S` and `L`, and `S` is saturated under `L`, then the scalar
products `Y₀ · H₀` of the displacement and the net acceleration are localized. -/
lemma extra (h : ToneWeights S L t) (p : Saturated S L) :
    Weighted S L (fun k => (t k).extra) :=
  (h.y.a.x.mul p h.net.x).add (h.y.a.y.mul p h.net.y)

/-- If the tones are localized for `S` and `L`, and `S` is saturated under `L`, then the triple
formed by the product `(Y₀)₁ (Y₀)₂` of the two displacement components and its first two time
derivatives, computed by the Leibniz rule, has localized slots. -/
lemma crossing (h : ToneWeights S L t) (p : Saturated S L) :
    WJ S L (fun k => (t k).crossing) := by
  have q : WJ S L (fun k => parallel (t k).y) := ⟨h.y.a.x,h.y.b.x,h.y.c.x⟩
  have j : MJ S L (fun k => acrossRow (t k).y) := ⟨h.y.a.y.tmul,h.y.b.y.tmul,h.y.c.y.tmul⟩
  exact q.mul p j

/-- Let the tones `t` be localized for a cover `S` saturated under `L`, and let multiplication by
the profile `u` and by `v` preserve the localized class (`AngleActs`). Then the signals `(t k).emit
(u k) (v k)` have localized fields: displacement `u Y₀`, temperature `u h`, flux primitive `v c - ½
u² (Y₀)₁ (Y₀)₂` and pressure primitive `v α + ½ u² Y₀ · H₀`. No relation between `u` and `v` is
needed for this statement. -/
lemma emit (h : ToneWeights S L t) (p : Saturated S L) (a : AngleActs S L φ u)
    (b : AngleActs S L φ v) :
    SignalWeights S L φ (fun k => (t k).emit (u k) (v k)) :=
  ⟨a.veil h.y,a.raise h.heat,(b.mark h.c).sub (a.halfSq.mark (h.crossing p)),
    (b.raise h.force).add (a.halfSq.raise (h.extra p))⟩

/-- Criterion for the tones `chord J G n f i`, whose displacement is the scalar triple `i` times the
vector triple `branch J n = (F n^⊥, F' n^⊥, F'' n^⊥)`, with `n^⊥ = (-n₂, n₁)`, and whose temperature
amplitude is `f`. They are localized if `S` is saturated under `L`, the entries of the first matrix
of `J` and of `G` are multipliers of the class (`TMul`), `f`, `i` and the displacement are
localized, and the sequences `‖n k‖` and `1 / (n k · n k)` have rate at most zero. The last two
hypotheses are used to bound the normal coefficient `α`. -/
lemma of_chord (p : Saturated S L) (a : M4 S L (fun k => (J k).1)) (b : M4 S L G)
    (h : Weighted S L f) (c : WJ S L i)
    (y : WB S L (fun k => jetBy (i k) (branch (J k) (n k))))
    (d : Cost m 0 (fun k => ‖n k‖)) (e : Cost m 0 (fun k => (pair (n k) (n k))⁻¹)) :
    ToneWeights S L (fun k => chord (J k) (G k) (n k) (f k) (i k)) := by
  refine ⟨c,y,h,?_⟩
  have z := y.c.sub (y:=fun k => forcing (f k)) ⟨Weighted.zero S L,h⟩
  exact ((((z.times p a.turn).sub (y.a.times p b.turn)).pair p
    (M2.face S L d)).times' p (TMul.lit S L e))

end ToneWeights

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Scales

variable {m : Horizon ℕ} {D : Deck m} {d : ℕ → ℝ}

/-- The slow embeddings on the deck with one additional angle of phase `φ`: for each index `k` the
linear map `y ↦ (d k • ι k y, 0)` from the plane to `P k × ℝ`. Derivatives along it act in the old
variables at fixed new angle and are normalized by `d k`. -/
def activeSlow (D : Deck m) (φ : ℕ → Hom Plane ℝ) (d : ℕ → ℝ) :
    ∀ k, Hom Plane ((D.push φ).P k) :=
  fun k => Split.slow (D.ι k) (d k)

/-- If the operator norms of the slow embeddings `Split.slow (ι k) (d k)` have rate at most zero,
then so have the norms of `activeSlow D φ d`, computed in the normed spaces of the deck with the
additional angle. -/
lemma activeSlow_bound (φ : ℕ → Hom Plane ℝ)
    (r : Cost m 0 (fun k => ‖Split.slow (D.ι k) (d k)‖)) :
    Cost m 0 (fun k => ‖activeSlow D φ d k‖) := by
  apply r.via
  exact Filter.Eventually.of_forall fun k =>
    ⟨norm_nonneg _,ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p =>
       (Split.slow (D.ι k) (d k)).le_opNorm p⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
  {φ : ℕ → Hom Plane ℝ} {x : D.F2} {X Y : D.J2} {i j : D.J1}
  {F : D.F4} {J : D.J4} {I : ∀ k, Hom Plane (D.P k)}

/-- All four entries of the sequence of matrix fields `x` belong to the localized class `Weighted S
L`. -/
abbrev W4 (S : Cover D) (L : D.Erasure) (x : D.F4) := Two (W2 S L) x

/-- All twelve entries of the sequence of matrix triples `x` (a matrix field with the slots of its
first two time derivatives) belong to the localized class `Weighted S L`. -/
abbrev WT (S : Cover D) (L : D.Erasure) (x : D.J4) := Tri (W4 S L) x

/-- A sequence of matrix fields with localized entries has entries in the multiplier class `TMul S
L`, which asks for order zero and for a rapidly small change under `L` near `S`, without a time
weight. -/
lemma W4.tmul (a : W4 S L F) : M4 S L F :=
  ⟨⟨a.x.x.tmul,a.x.y.tmul⟩,⟨a.y.x.tmul,a.y.y.tmul⟩⟩

/-- Let the cover `S` be saturated under `L`, let the vector family `x` have localized components,
and let the linear maps `I k` from the plane to the label spaces have operator norms of rate at most
zero. Then the matrices of derivatives of `x k` along `I k` have localized entries. -/
lemma W2.diff (a : W2 S L x) (p : Saturated S L) (r : Cost m 0 (fun k => ‖I k‖)) :
    W4 S L (fun k => Fiber.D (I k) (x k)) := ⟨a.x.grad p r,a.y.grad p r⟩

/-- Let the cover `S` be saturated under `L`, let the vector triple `X` have localized components,
and let the maps `I k` have operator norms of rate at most zero. Then the triples of derivative
matrices of `X k` along `I k`, one matrix for each slot, have localized entries. -/
lemma WB.diff (a : WB S L X) (p : Saturated S L) (r : Cost m 0 (fun k => ‖I k‖)) :
    WT S L (fun k => jetD (I k) (X k)) :=
  ⟨a.a.diff p r,a.b.diff p r,a.c.diff p r⟩

/-- The difference of two sequences of vector triples with localized components has localized
components. -/
lemma WB.sub (a : WB S L X) (b : WB S L Y) : WB S L (X-Y) :=
  ⟨a.a.sub b.a,a.b.sub b.b,a.c.sub b.c⟩

/-- The negative of a sequence of scalar triples with localized slots has localized slots. -/
lemma WJ.neg (a : WJ S L i) : WJ S L (-i) := ⟨a.a.neg,a.b.neg,a.c.neg⟩

/-- If two sequences of scalar triples `i` and `j` have localized slots, then the vector triple with
first components `i` and second components `j` has localized components. -/
lemma WJ.rows (a : WJ S L i) (b : WJ S L j) :
    WB S L (fun k => Fiber.rows (i k) (j k)) :=
  ⟨⟨a.a,b.a⟩,⟨a.b,b.b⟩,⟨a.c,b.c⟩⟩

/-- If the vector triple `X` and the matrix triple `J` have localized entries and `S` is saturated
under `L`, then the triple of the quadratic flux `(X₁ J₂₂, -X₁ J₂₁)` and its first two time
derivatives, computed by the Leibniz rule, has localized components. -/
lemma WB.mixed (a : WB S L X) (p : Saturated S L) (b : WT S L J) :
    WB S L (fun k => Normalize.mixed (X k) (J k)) := by
  have t : WJ S L (fun k => parallel (X k)) := ⟨a.a.x,a.b.x,a.c.x⟩
  have g : MJ S L (fun k => on3 (fun M => M.2.2) (J k)) :=
    ⟨b.a.y.y.tmul,b.b.y.y.tmul,b.c.y.y.tmul⟩
  have h : MJ S L (fun k => on3 (fun M => M.2.1) (J k)) :=
    ⟨b.a.y.x.tmul,b.b.y.x.tmul,b.c.y.x.tmul⟩
  exact (t.mul p g).rows (t.mul p h).neg

/-- If the vector triple `X` has localized components, `S` is saturated under `L` and the maps `I k`
have operator norms of rate at most zero, then the quadratic flux `(X₁ ∂_y X₂, -X₁ ∂_x X₂)`, with
derivatives along `I k`, and its first two time derivatives have localized components. -/
lemma WB.flux (a : WB S L X) (p : Saturated S L) (r : Cost m 0 (fun k => ‖I k‖)) :
    WB S L (fun k => jetFlux (I k) (X k)) := a.mixed p (a.diff p r)

namespace SignalWeights

variable {σ : ∀ k, Signal (D.P k) (D.T k)} {δ d scale : ℕ → ℝ}

/-- If the signals `σ` have localized fields, then both components of their net acceleration, the
acceleration of the wave minus the buoyancy `(0, h₁)` of its temperature `h₁`, are localized. -/
lemma net (a : SignalWeights S L φ σ) :
    W2 (S.push φ) (keepActive L φ) (fun k => Fiber.net (σ k).heat (σ k).y) :=
  ⟨a.y.c.x.sub (Weighted.zero _ _),a.y.c.y.sub a.heat⟩

/-- Let the signals `σ` have localized fields, let `S` be saturated under `L`, let the slow
embeddings `Split.slow (ι k) (d k)` have norms of rate at most zero, and suppose that eventually
`scale k * δ k ^ 2 = d k`. Then the flux defects and the momentum defects of the trials with
wavelength parameter `δ k`, multiplied by `scale k`, have localized components. The proof writes the
normalized defects through derivatives along the slow embedding. -/
lemma defects (a : SignalWeights S L φ σ) (p : Saturated S L)
    (r : Cost m 0 (fun k => ‖Split.slow (D.ι k) (d k)‖))
    (e : ∀ᶠ k in m.along, scale k * δ k ^ 2 = d k) :
    WB (S.push φ) (keepActive L φ)
      (fun k => scale k • (σ k).defect (D.ι k) (δ k)) ∧
    W2 (S.push φ) (keepActive L φ)
      (fun k => scale k • (σ k).error (D.ι k) (δ k)) := by
  have q := p.active φ
  let H : ∀ k, Hom Plane ((D.push φ).P k) := fun k => Split.slow (D.ι k) (d k)
  refine ⟨((a.flow.coil q (I:=H) r).sub (a.y.flux q (I:=H) r)).congr ?_,
    ((a.net.times q (a.y.a.diff q (I:=H) r).tmul.turn).sub (a.press.grad q (I:=H) r)).congr ?_⟩
  · exact e.mono fun k h => (Normalize.start_defect (σ k) (D.ι k) h).symm
  exact e.mono fun k h => (Normalize.start_error (σ k) (D.ι k) h).symm

end SignalWeights

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} {C : Space D} {S R : Cover D}
    {L M : D.Erasure} {φ ψ : ℕ → Hom Plane ℝ}
    {x : (D.push φ).F2} {y : (D.push ψ).F2}
    {X : (D.push φ).J2} {Y : (D.push ψ).J2}

/-- Let `x` be a localized vector family on the deck with the angle `φ`, for the cover `S` and the
erasure `L`, and `y` one on the deck with the angle `ψ`, for `R` and `M`. Assume that `S` and `R`
are saturated and eventually disjoint. Then the sum of the lifts of `x` and `y` to the deck with
both angles belongs to the energy version of the class `paired`, built on any given old class
`C`. -/
lemma W2.pairLift (u : W2 (S.push φ) (keepActive L φ) x)
    (v : W2 (R.push ψ) (keepActive M ψ) y)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    Part (paired C a b φ ψ) true
      (fun i => liftV (T:=D.T i) firstDrop (x i) + liftV (T:=D.T i) secondDrop (y i)) :=
  ⟨(u.x.pairedLeft C a b s ψ).add (v.x.pairedRight C a b s φ),
   (u.y.pairedLeft C a b s ψ).add (v.y.pairedRight C a b s φ)⟩

/-- The vector triple on `(P × ℝ) × ℝ` whose value at `((p, r), t)` is `X (p, r) + Y (p, t)`, in
each of the three slots. Here `X` depends on the first new angle and `Y` on the second. -/
def joinBody {P : Type} {T : ℝ} (X Y : Body (P × ℝ) T) : Body ((P × ℝ) × ℝ) T :=
  on3 (liftV firstDrop) X + on3 (liftV secondDrop) Y

/-- Let the vector triple `X` be localized on the deck with the angle `φ`, for `S` and `L`, and `Y`
on the deck with the angle `ψ`, for `R` and `M`, where `S` and `R` are saturated and eventually
disjoint. Then the joint triples `joinBody (X i) (Y i)` belong to the energy version of the class
`paired` on the deck with both angles. -/
lemma WB.pairLift (u : WB (S.push φ) (keepActive L φ) X)
    (v : WB (R.push ψ) (keepActive M ψ) Y)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    Curve (paired C a b φ ψ) true (fun i => joinBody (X i) (Y i)) :=
  ⟨u.a.pairLift v.a C a b s,u.b.pairLift v.b C a b s,u.c.pairLift v.c C a b s⟩

/-- Let both components of the vector load `z` on the deck with two new angles have a separated
representation `PairRep` in the energy mode. Then there are vector families `f` on the old deck, in
the energy version of `C`, and `u`, `v` on the decks with the first and the second angle, localized
for `S`, `L` and for `R`, `M`, such that for every index `z = f + u + v`, each term being lifted to
the deck with both angles. -/
lemma pairRep_force {z : ((D.push φ).push ψ).F2}
    (r : Two (PairRep C S R L M φ ψ true) z) :
    ∃ f : D.F2, ∃ u : (D.push φ).F2, ∃ v : (D.push ψ).F2,
      Part C true f ∧ W2 (S.push φ) (keepActive L φ) u ∧ W2 (R.push ψ) (keepActive M ψ) v ∧
      ∀ k, z k = liftV oldDrop (f k) + liftV (T:=D.T k) firstDrop (u k) + liftV
        (T:=D.T k) secondDrop (v k) := by
  obtain ⟨g,u,v,a,b,c,e⟩ := r.x
  obtain ⟨h,w,t,d,l,j,q⟩ := r.y
  refine ⟨fun i => (g i,h i),fun i => (u i,w i),fun i => (v i,t i),⟨a,d⟩,
    ⟨b.weighted,l.weighted⟩,⟨c.weighted,j.weighted⟩,fun k => ?_⟩
  apply Prod.ext
  · exact congrFun e k
  exact congrFun q k

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales Endpoint CompactRepair.Paired CompactRepair.Paired.Balance

variable {m : Horizon ℕ} {D : Deck m} {C : Space D} {S R : Cover D} {L M : D.Erasure}
  {φ ψ : ℕ → Hom Plane ℝ} {f : (D.push φ).Fn} {g : (D.push ψ).Fn}
  {F : (D.push φ).F4} {G : (D.push ψ).F4}
  {J : (D.push φ).J4} {K : (D.push ψ).J4}

/-- The scalar field on `(P × ℝ) × ℝ` whose value at `((p, r), t)` is `f (p, r) + g (p, t)`. -/
def joinScalar {P : Type} {T : ℝ} (f g : Field (P × ℝ) T) :=
  f ∘ firstDrop + g ∘ secondDrop

/-- The matrix field on `(P × ℝ) × ℝ` whose value at `((p, r), t)` is `F (p, r) + G (p, t)`. -/
def joinMatrix {P : Type} {T : ℝ} (F G : Mat (P × ℝ) T) :=
  upM F + on4 (fun f => f ∘ secondDrop) G

/-- The matrix triple on `(P × ℝ) × ℝ` whose value at `((p, r), t)` is `J (p, r) + K (p, t)`, in
each of the three slots. -/
def joinTensor {P : Type} {T : ℝ} (J K : Tensor (P × ℝ) T) :=
  upT J + on3 (on4 (fun f => f ∘ secondDrop)) K

/-- Let `f` be localized on the deck with the angle `φ`, for `S` and `L`, and `g` on the deck with
the angle `ψ`, for `R` and `M`, where `S` and `R` are saturated and eventually disjoint. Then
`joinScalar (f i) (g i)` belongs to the energy version of the class `paired` on the deck with both
angles. -/
lemma Weighted.pairLift (u : Weighted (S.push φ) (keepActive L φ) f)
    (v : Weighted (R.push ψ) (keepActive M ψ) g)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    InSpace (paired C a b φ ψ) true
      (fun i => joinScalar (f i) (g i)) :=
  (u.pairedLeft C a b s ψ).add (v.pairedRight C a b s φ)

/-- Let the matrix families `F` and `G` be localized on the decks with the angle `φ` and with the
angle `ψ`, for saturated and eventually disjoint covers `S` and `R`. Then all entries of `joinMatrix
(F i) (G i)` belong to the multiplier version of the class `paired`. -/
lemma W4.pairLift (u : W4 (S.push φ) (keepActive L φ) F)
    (v : W4 (R.push ψ) (keepActive M ψ) G)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    Coef (paired C a b φ ψ)
      (fun i => joinMatrix (F i) (G i)) :=
  ⟨(u.x.pairLift v.x C a b s).forget,(u.y.pairLift v.y C a b s).forget⟩

/-- Let the matrix triples `J` and `K` be localized on the decks with the angle `φ` and with the
angle `ψ`, for saturated and eventually disjoint covers `S` and `R`. Then all entries of `joinTensor
(J i) (K i)` belong to the multiplier version of the class `paired`. -/
lemma WT.pairLift (u : WT (S.push φ) (keepActive L φ) J)
    (v : WT (R.push ψ) (keepActive M ψ) K)
    (C : Space D) (a : Saturated S L) (b : Saturated R M)
    (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) :
    Flow (paired C a b φ ψ)
      (fun i => joinTensor (J i) (K i)) :=
  ⟨u.a.pairLift v.a C a b s,u.b.pairLift v.b C a b s,u.c.pairLift v.c C a b s⟩

namespace SignalWeights

variable {σ τ : ∀ k, Signal (D.P k) (D.T k)} {δ d scale : ℕ → ℝ}
  (u : SignalWeights S L φ σ) (v : SignalWeights R M ψ τ)
  (C : Space D) (a : Saturated S L) (b : Saturated R M)
  (s : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i))
  (r : Cost m 0 (fun k => ‖Split.slow (D.ι k) (d k)‖))

include u v s r

/-- Let `σ` be localized signals on the angle `φ`, for `S` and `L`, and `τ` localized signals on the
angle `ψ`, for `R` and `M`, where `S` and `R` are saturated and eventually disjoint and the slow
embeddings have norms of rate at most zero. Then the sum of the lifted slow derivatives of the two
displacement triples, and the sum of the lifted slow derivatives of the two net accelerations,
belong to the multiplier version of the class `paired`. In the induction step
(`Start.RegularOld.near`) these are the normalized remainders of the deformation gradient and of the
stress of the trial. -/
lemma normalized :
    Flow (paired C a b φ ψ)
      (fun k => upT (jetD (Split.slow (D.ι k) (d k)) (σ k).y) +
        on3 (on4 (fun f => f ∘ secondDrop)) (jetD (Split.slow (D.ι k) (d k)) (τ k).y)) ∧
    Coef (paired C a b φ ψ)
      (fun k => upM (Fiber.D (Split.slow (D.ι k) (d k)) (Fiber.net (σ k).heat (σ k).y)) +
        on4 (fun f => f ∘ secondDrop)
          (Fiber.D (Split.slow (D.ι k) (d k)) (Fiber.net (τ k).heat (τ k).y))) := by
  have l := activeSlow_bound (D:=D) (d:=d) φ r
  have h := activeSlow_bound (D:=D) (d:=d) ψ r
  have x := u.y.diff (a.active φ) (I:=activeSlow D φ d) l
  have y := v.y.diff (b.active ψ) (I:=activeSlow D ψ d) h
  have z := u.net.diff (a.active φ) (I:=activeSlow D φ d) l
  have w := v.net.diff (b.active ψ) (I:=activeSlow D ψ d) h
  constructor
  · simpa only [Deck.push,activeSlow,joinTensor] using! x.pairLift y C a b s
  simpa only [Deck.push,activeSlow,joinMatrix] using! z.pairLift w C a b s

/-- Let `σ` and `τ` be localized signals on the angles `φ` and `ψ`, for saturated and eventually
disjoint covers `S` and `R`, let the slow embeddings have norms of rate at most zero, and suppose
that eventually `scale k * δ k ^ 2 = d k`. Then the sum of the two lifted flux defects and the sum
of the two lifted momentum defects, multiplied by `scale k`, belong to the energy version of the
class `paired`. This is used for the residuals of the trial in `Start.RegularOld.defects`. -/
lemma residuals (e : ∀ᶠ k in m.along, scale k * δ k ^ 2 = d k) :
    Curve (paired C a b φ ψ) true
      (fun k => scale k • joinBody ((σ k).defect (D.ι k) (δ k)) ((τ k).defect (D.ι k) (δ k))) ∧
    Part (paired C a b φ ψ) true
      (fun k => scale k • (liftV firstDrop ((σ k).error (D.ι k) (δ k)) +
        liftV secondDrop ((τ k).error (D.ι k) (δ k)))) := by
  obtain ⟨x,y⟩ := u.defects a r e
  obtain ⟨t,w⟩ := v.defects b r e
  refine ⟨(x.pairLift t C a b s).congr ?_,(y.pairLift w C a b s).congr ?_⟩
  · filter_upwards with k
    simp only [joinBody,smul_add]
    rfl
  filter_upwards with k
  rw [smul_add]
  rfl

end SignalWeights

end

end BoussinesqWholePlane.Fiber.Phase
