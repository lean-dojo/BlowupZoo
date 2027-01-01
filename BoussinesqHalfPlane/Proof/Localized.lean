/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Discrepancy

/-!
# Localized fields with a weighted erasure error

The class `Weighted S L f` of scalar families that are local for the cover `S` and whose change
under the erasure `L` of inactive angles is of every order in the same norm weighted by the time
envelope. The multiplier class `TMul` asks only for order zero and an unweighted trace bound on the
support. The module proves closure under sums, products, directional derivatives, angular means and
primitives, for scalars, vectors and triples of time derivatives.

`Modes.solveWeighted` solves the scalar two-endpoint equation in this class, and `Weighted.cut`
restricts the class to a shorter time interval. `PatchAngle.joinedFast` and `Weighted.joined` treat
an angular factor that is a translated periodic function on the side `x₁ > 0` of the vertical axis
and a reflected one, possibly with a sign, on the other side. The factor may jump at the axis,
because the support of the localized field avoids it.
-/

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S R : Cover D} {L M : D.Erasure}
  {f g : D.Fn} {φ ψ : ℕ → Hom Plane ℝ} {C : Space D} {η : Bool}
  {u : ℕ → ℝ} {y : (D.push φ).Fn} {i : D.J1} {n : ℕ → Plane}

/-- A localized scalar family with a weighted erasure error: `f` is local for the cover `S`, and its
change under the erasure `L` of inactive angles is of every order in the norm weighted by the time
envelope of `S`. -/
structure Weighted (S : Cover D) (L : D.Erasure) (f : D.Fn) : Prop where
  /-- The family is local for the cover `S`: eventually periodic and supported in `S`, with Gevrey
  bounds of rate at most zero after division by the time envelope. -/
  loc : Local S f
  /-- The difference between the family and its composition with the erasure `L` is of every order
  in the weighted norm of `S`. -/
  shift : ShiftSmall S L f

/-- The multipliers for the class `Weighted`: scalar families of order zero, without a support
condition, whose trace on `S` under the erasure `L` is rapidly small in the unweighted sup norm. -/
structure TMul (S : Cover D) (L : D.Erasure) (f : D.Fn) : Prop where
  /-- The family has order zero in the multiplier mode. -/
  order : Order D false 0 f
  /-- Near the support of `S` the difference between the family and its composition with `L` is of
  every order in the unweighted sup norm. -/
  trace : RapidTrace S L f

/-- Both components of a sequence of vector fields satisfy `Weighted S L`. -/
abbrev W2 (S : Cover D) (L : D.Erasure) (x : D.F2) := Two (Weighted S L) x

/-- All three slots of a sequence of scalar triples (a field and the slots of its first two time
derivatives) satisfy `Weighted S L`. -/
abbrev WJ (S : Cover D) (L : D.Erasure) (x : D.J1) := Tri (Weighted S L) x

/-- All six scalar components of a sequence of vector triples satisfy `Weighted S L`. -/
abbrev WB (S : Cover D) (L : D.Erasure) (x : D.J2) := Tri (W2 S L) x

/-- Both components of a sequence of vector fields are multipliers `TMul S L`. -/
abbrev M2 (S : Cover D) (L : D.Erasure) (x : D.F2) := Two (TMul S L) x

/-- All four entries of a sequence of matrix fields are multipliers `TMul S L`. -/
abbrev M4 (S : Cover D) (L : D.Erasure) (x : D.F4) := Two (M2 S L) x

/-- All three slots of a sequence of scalar triples are multipliers `TMul S L`. -/
abbrev MJ (S : Cover D) (L : D.Erasure) (x : D.J1) := Tri (TMul S L) x

/-- All six scalar components of a sequence of vector triples are multipliers `TMul S L`. -/
abbrev MB (S : Cover D) (L : D.Erasure) (x : D.J2) := Tri (M2 S L) x

/-- All twelve entries of a sequence of matrix triples are multipliers `TMul S L`. -/
abbrev MT (S : Cover D) (L : D.Erasure) (x : D.J4) := Tri (M4 S L) x

/-- If `f` satisfies `ShiftSmall` and the real numbers `u i` have rate at most zero, then the family
`u i • f i` satisfies `ShiftSmall`. -/
lemma ShiftSmall.scale (h : ShiftSmall S L f) (j : Cost m 0 u) :
    ShiftSmall S L (fun i => u i • f i) := by
  intro a
  obtain ⟨_,_,b,c,w⟩ := h a
  refine ⟨_,_,b,j.abs.mul_left c,?_⟩
  filter_upwards [w] with i k
  change Fast _ _ _ _ (u i • f i - u i • (f i ∘ L i))
  rw [← smul_sub]
  exact k.scale _

/-- If `f` satisfies `ShiftSmall`, then so does `-f`. -/
lemma ShiftSmall.neg (h : ShiftSmall S L f) : ShiftSmall S L (-f) := by
  simpa only [neg_smul,one_smul,← Pi.neg_def] using h.scale (Growth.num _ _ (-1))

/-- A local family that eventually does not change under the erasure `L` belongs to `Weighted S
L`. -/
lemma FrozenLocal.weighted (h : FrozenLocal S L f) : Weighted S L f :=
  ⟨h.1,h.shift⟩

namespace Weighted

/-- A family in `Weighted S L` has a rapidly small trace on `S` in the unweighted sup norm. -/
lemma trace (h : Weighted S L f) : RapidTrace S L f := h.shift.trace

/-- Every family in `Weighted S L` is a multiplier `TMul S L`. -/
lemma tmul (h : Weighted S L f) : TMul S L f := ⟨h.loc.order _,h.trace⟩

/-- The zero family belongs to `Weighted S L` for every cover and every erasure. -/
lemma zero (S : Cover D) (L : D.Erasure) : Weighted S L 0 :=
  FrozenLocal.weighted ⟨Local.zero _,Eventually.of_forall fun _ => rfl⟩

/-- If `f` belongs to `Weighted S L` and `g` is eventually equal to `f`, then `g` belongs to
`Weighted S L`. -/
lemma congr (h : Weighted S L f) (e : ∀ᶠ i in m.along, f i = g i) : Weighted S L g := by
  refine ⟨h.loc.congr e,?_⟩
  intro a
  apply Gauge.map (h.shift a)
  filter_upwards [e] with i b
  intro r x k
  rwa [← b]

/-- The class `Weighted S L` is closed under sums. -/
lemma add (h : Weighted S L f) (j : Weighted S L g) : Weighted S L (f+g) :=
  ⟨h.loc.add j.loc,h.shift.add j.shift⟩

/-- The class `Weighted S L` is closed under negation. -/
lemma neg (h : Weighted S L f) : Weighted S L (-f) := ⟨h.loc.neg,h.shift.neg⟩

/-- The class `Weighted S L` is closed under differences. -/
lemma sub (h : Weighted S L f) (j : Weighted S L g) : Weighted S L (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

/-- If `f` belongs to `Weighted S L` and the real numbers `u i` have rate at most zero, then the
family `u i • f i` belongs to `Weighted S L`. -/
lemma scale (h : Weighted S L f) (j : Cost m 0 u) :
    Weighted S L (fun i => u i • f i) := ⟨h.loc.scale j,h.shift.scale j⟩

/-- If `f` belongs to `Weighted S L`, the cover is saturated for `L`, and `g` has order zero (in
either mode) and a rapidly small trace on `S`, then `f g` belongs to `Weighted S L`. -/
lemma mulOrder (h : Weighted S L f) (p : Saturated S L) (k : Order D η 0 g)
    (z : RapidTrace S L g) : Weighted S L (f*g) :=
  ⟨h.loc.mul k,ShiftSmall.product h.loc h.shift p k z⟩

/-- The statement of `Weighted.mulOrder` for the product `g f`, with the multiplier on the left. -/
lemma mulOrder' (h : Weighted S L f) (p : Saturated S L) (k : Order D η 0 g)
    (z : RapidTrace S L g) : Weighted S L (g*f) := by
  rw [mul_comm]
  exact h.mulOrder p k z

/-- For a cover saturated for `L`, the product `f g` of a family `f` in `Weighted S L` and a
multiplier `g` in `TMul S L` belongs to `Weighted S L`. -/
lemma times (h : Weighted S L f) (p : Saturated S L) (k : TMul S L g) :
    Weighted S L (f*g) := h.mulOrder p k.order k.trace

/-- For a cover saturated for `L`, the product `g f` of a multiplier `g` in `TMul S L` and a family
`f` in `Weighted S L` belongs to `Weighted S L`. -/
lemma times' (h : Weighted S L f) (p : Saturated S L) (k : TMul S L g) :
    Weighted S L (g*f) := h.mulOrder' p k.order k.trace

/-- For a cover saturated for `L`, the class `Weighted S L` is closed under products. -/
lemma mul (h : Weighted S L f) (p : Saturated S L) (j : Weighted S L g) :
    Weighted S L (f*g) := h.times p j.tmul

/-- For a cover saturated for `L` and label directions `w n` with norms of rate at most zero, the
directional derivatives along `w` of a family in `Weighted S L` belong to `Weighted S L`. -/
lemma col (h : Weighted S L f) (p : Saturated S L)
    {w : D.Dir} (d : Cost m 0 (fun n => ‖w n‖)) :
    Weighted S L (fun n => column (w n) (f n)) :=
  ⟨h.loc.col d,h.shift.col p h.loc d⟩

/-- The lift of a family in `Weighted S L`, constant in one new angle, belongs to the class
`Weighted` for the lifted cover and the erasure that keeps the new angle. -/
lemma up (h : Weighted S L f) (φ : ℕ → Hom Plane ℝ) :
    Weighted (S.push φ) (keepActive L φ) (raiseFn (D:=D) φ f) :=
  ⟨h.loc.up φ,h.shift.up φ⟩

/-- If a family with one active angle belongs to `Weighted` for the lifted cover and the erasure
that keeps this angle, then its mean over one period of the angle belongs to `Weighted S L`. -/
lemma mean (h : Weighted (S.push φ) (keepActive L φ) y) :
    Weighted S L (fun i => Fiber.mean (y i)) :=
  ⟨h.loc.mean,(ShiftSmall.angular h.loc h.shift).1⟩

/-- If a family with one active angle belongs to `Weighted` for the lifted cover and the erasure
that keeps this angle, then so does its oscillatory part, the family minus its angular mean. -/
lemma osc (h : Weighted (S.push φ) (keepActive L φ) y) :
    Weighted (S.push φ) (keepActive L φ) (fun i => Fiber.osc (y i)) :=
  ⟨h.loc.osc,(ShiftSmall.angular h.loc h.shift).2.1⟩

/-- If a family with one active angle belongs to `Weighted` for the lifted cover and the erasure
that keeps this angle, then so does its mean-zero periodic primitive in the angle. -/
lemma prim (h : Weighted (S.push φ) (keepActive L φ) y) :
    Weighted (S.push φ) (keepActive L φ) (fun i => Fiber.prim (y i)) :=
  ⟨h.loc.prim,(ShiftSmall.angular h.loc h.shift).2.2⟩

/-- Let `S` and `R` be saturated for `L` and `M` and eventually disjoint. A family in the first new
angle that belongs to `Weighted` for the lifted cover `S` lifts, constant in the second new angle,
to the energy version of the paired class over any class `C`. -/
lemma pairedLeft (h : Weighted (S.push φ) (keepActive L φ) y)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (ψ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (raiseFn (D:=D.push φ) ψ y) :=
  h.loc.pairedLeft h.trace C p q z ψ

/-- Let `S` and `R` be saturated for `L` and `M` and eventually disjoint. A family in the second new
angle that belongs to `Weighted` for the lifted cover `R` extends, constant in the first new angle,
to a member of the energy version of the paired class over any class `C`. -/
lemma pairedRight {v : (D.push ψ).Fn} (h : Weighted (R.push ψ) (keepActive M ψ) v)
    (C : Space D) (p : Saturated S L) (q : Saturated R M)
    (z : ∀ᶠ i in m.along, Disjoint (S.set i) (R.set i)) (φ : ℕ → Hom Plane ℝ) :
    InSpace (paired C p q φ ψ) true (liftRight D φ ψ v) :=
  h.loc.pairedRight h.trace C p q z φ

end Weighted

namespace TMul

/-- The class of multipliers `TMul S L` is closed under negation. -/
lemma neg (h : TMul S L f) : TMul S L (-f) := ⟨h.order.neg,h.trace.neg⟩

/-- The lift of a multiplier in `TMul S L`, constant in one new angle, is a multiplier for the
lifted cover and the erasure that keeps the new angle. -/
lemma up (h : TMul S L f) (φ : ℕ → Hom Plane ℝ) :
    TMul (S.push φ) (keepActive L φ) (raiseFn (D:=D) φ f) :=
  ⟨h.order.up φ,h.trace.up φ⟩

end TMul

/-- If the covectors `n k` have norms of rate at most zero, then the constant vector fields with
values `n k` are multipliers `M2 S L`, for every cover and every erasure. -/
lemma M2.face (S : Cover D) (L : D.Erasure) (p : Cost m 0 (fun k => ‖n k‖)) :
    M2 S L (fun k => Fiber.face (n k)) :=
  ⟨⟨(Part.face (whole D) p).x.order,RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩,
   ⟨(Part.face (whole D) p).y.order,RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
  {φ : ℕ → Hom Plane ℝ} {y : (D.push φ).Fn} {i : D.J1}

/-- If a sequence of scalar triples satisfies `JetTrace` for `S` and `L`, then its lift, constant in
one new angle, satisfies `JetTrace` for the lifted cover and the erasure that keeps the new
angle. -/
lemma JetTrace.up (j : JetTrace S L i) (φ : ℕ → Hom Plane ℝ) :
    JetTrace (S.push φ) (keepActive L φ) (fun k => upJ (i k)) := by
  have a : RapidTrace S L (fun n => (i n).1) :=
    fun r => Gauge.map (j r) (Eventually.of_forall fun _ _ _ h => h.a)
  have b : RapidTrace S L (fun n => (i n).2.1) :=
    fun r => Gauge.map (j r) (Eventually.of_forall fun _ _ _ h => h.b)
  have c : RapidTrace S L (fun n => (i n).2.2) :=
    fun r => Gauge.map (j r) (Eventually.of_forall fun _ _ _ h => h.c)
  exact JetTrace.combine (a.up φ) (b.up φ) (c.up φ)

/-- Solution of the scalar two-endpoint equation in the class `Weighted`. Let the coefficient
triples `i` satisfy the solvability hypothesis `Modes S` and the trace condition `JetTrace S L`, let
`S` be saturated for `L`, and let the right side `y`, with one active angle, belong to `Weighted`
for the lifted cover and eventually be continuous with zero angular mean. Then there is a sequence
of triples `v` in `WJ` for the lifted cover such that eventually the three slots of `v` are
continuous with zero angular mean, `v` consists of a function vanishing at both ends of the time
interval with its first two time derivatives, and `v` solves the equation with the lifted
coefficients and right side `y`. -/
lemma Modes.solveWeighted (q : Modes S i) (p : Saturated S L) (j : JetTrace S L i)
    (l : Weighted (S.push φ) (keepActive L φ) y)
    (e : ∀ᶠ k in m.along, Split.Flat (y k)) :
    ∃ v : (D.push φ).J1, WJ (S.push φ) (keepActive L φ) v ∧ ∀ᶠ k in m.along,
      Three Split.Flat (v k) ∧ Ends (D.ht k) true (v k) ∧ ode (upJ (i k)) (v k) = y k := by
  obtain ⟨v,a,b⟩ := q.solve l.loc e
  obtain ⟨r,K,A,h,k,d⟩ := q
  have est := ShiftSmall.solve (v:=fun n => upJ (i n)) (y:=v) (bc:=true) (K:=K) (M:=A)
    (p.active φ) l.loc l.shift (j.up φ) h k (by
      filter_upwards [b,d] with n w o
      obtain ⟨_,B,U,g⟩ := o
      exact ⟨w.2.1,w.2.2,B,up U,g.up⟩)
  obtain ⟨x,y,z⟩ := ShiftSmall.parts (v:=v) est
  exact ⟨v,⟨⟨a.a,x⟩,⟨a.b,y⟩,⟨a.c,z⟩⟩,b⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Scales Endpoint CompactRepair CompactRepair.Paired ContinuousLinearMap

variable {m : Horizon ℕ} {D : Deck m} {C : Space D} {S R : Cover D}
    {L M : D.Erasure} {φ ψ : ℕ → Hom Plane ℝ}
    {x y : D.F2} {i j : D.J1} {X Y : D.J2} {f : D.Fn} {J : D.J4} {F : D.F4}
    {I : ∀ k, Hom Plane (D.P k)} {u : ℕ → ℝ}

/-- If both components of a sequence of vector fields are local for `S`, then eventually both vanish
outside `S.set k`. -/
lemma L2.inside (q : L2 S x) : ∀ᶠ k in m.along, Both (Inside (S.set k)) (x k) :=
  (q.x.support.and q.y.support).mono fun _ h => ⟨h.1,h.2⟩

/-- If the three slots of a sequence of scalar triples are local for `S`, then eventually all three
vanish outside `S.set k`. -/
lemma LJ.inside (q : LJ S i) : ∀ᶠ k in m.along, Three (Inside (S.set k)) (i k) :=
  (q.a.support.and (q.b.support.and q.c.support)).mono fun _ h => ⟨h.1,h.2.1,h.2.2⟩

/-- If the six scalar components of a sequence of vector triples are local for `S`, then eventually
all six vanish outside `S.set k`. -/
lemma LB.inside (q : LB S X) : ∀ᶠ k in m.along, Three (Both (Inside (S.set k))) (X k) :=
  (q.a.inside.and (q.b.inside.and q.c.inside)).mono fun _ h => ⟨h.1,h.2.1,h.2.2⟩

/-- If the real numbers `u k` have rate at most zero, then the constant fields with values `u k` are
multipliers `TMul S L`, for every cover and every erasure. -/
lemma TMul.lit (S : Cover D) (L : D.Erasure) (p : Cost m 0 u) :
    TMul S L (fun k => Fiber.lit (u k)) :=
  ⟨(InSpace.lit (whole D) p).order,RapidTrace.invariant (Eventually.of_forall fun _ => rfl)⟩

/-- If the vector fields `x k = (x₁, x₂)` are multipliers `M2 S L`, then so are their rotations
`(-x₂, x₁)`. -/
lemma M2.perp (q : M2 S L x) : M2 S L (fun k => Fiber.perp (x k)) := ⟨q.y.neg,q.x⟩

/-- The lift of vector multipliers `M2 S L`, constant in one new angle, consists of multipliers for
the lifted cover and the erasure that keeps the new angle. -/
lemma M2.up (q : M2 S L x) (φ : ℕ → Hom Plane ℝ) :
    M2 (S.push φ) (keepActive L φ) (fun k => upV (x k)) := ⟨q.x.up φ,q.y.up φ⟩

/-- The transposes of matrix multipliers `M4 S L` are matrix multipliers `M4 S L`. -/
lemma M4.turn (q : M4 S L F) : M4 S L (fun k => Fiber.turn (F k)) :=
  ⟨⟨q.x.x,q.y.x⟩,⟨q.x.y,q.y.y⟩⟩

/-- The lift of matrix multipliers `M4 S L`, constant in one new angle, consists of multipliers for
the lifted cover and the erasure that keeps the new angle. -/
lemma M4.up (q : M4 S L F) (φ : ℕ → Hom Plane ℝ) :
    M4 (S.push φ) (keepActive L φ) (fun k => upM (F k)) := ⟨q.x.up φ,q.y.up φ⟩

/-- The lift of matrix triples in `MT S L`, constant in one new angle, consists of multipliers for
the lifted cover and the erasure that keeps the new angle. -/
lemma MT.up (q : MT S L J) (φ : ℕ → Hom Plane ℝ) :
    MT (S.push φ) (keepActive L φ) (fun k => upT (J k)) :=
  ⟨q.a.up φ,q.b.up φ,q.c.up φ⟩

/-- The lift of scalar triples in `MJ S L`, constant in one new angle, consists of multipliers for
the lifted cover and the erasure that keeps the new angle. -/
lemma MJ.up (q : MJ S L i) (φ : ℕ → Hom Plane ℝ) :
    MJ (S.push φ) (keepActive L φ) (fun k => upJ (i k)) :=
  ⟨q.a.up φ,q.b.up φ,q.c.up φ⟩

/-- Vector fields in `W2 S L` have both components local for `S`. -/
lemma W2.loc (q : W2 S L x) : L2 S x := ⟨q.x.loc,q.y.loc⟩

/-- Scalar triples in `WJ S L` have all three slots local for `S`. -/
lemma WJ.loc (q : WJ S L i) : LJ S i := ⟨q.a.loc,q.b.loc,q.c.loc⟩

/-- If `x` belongs to `W2 S L` and `y` is eventually equal to `x`, then `y` belongs to `W2 S L`. -/
lemma W2.congr (q : W2 S L x) (e : ∀ᶠ k in m.along, x k = y k) : W2 S L y :=
  ⟨q.x.congr (e.mono fun _ h => congrArg Prod.fst h),
   q.y.congr (e.mono fun _ h => congrArg Prod.snd h)⟩

/-- If the scalar triples `i` belong to `WJ S L` and `j` is eventually equal to `i`, then `j`
belongs to `WJ S L`. -/
lemma WJ.congr (q : WJ S L i) (e : ∀ᶠ k in m.along, i k = j k) : WJ S L j :=
  ⟨q.a.congr (e.mono fun _ h => congrArg Prod.fst h),
   q.b.congr (e.mono fun _ h => congrArg (fun u => u.2.1) h),
   q.c.congr (e.mono fun _ h => congrArg (fun u => u.2.2) h)⟩

/-- If the vector triples `X` belong to `WB S L` and `Y` is eventually equal to `X`, then `Y`
belongs to `WB S L`. -/
lemma WB.congr (q : WB S L X) (e : ∀ᶠ k in m.along, X k = Y k) : WB S L Y :=
  ⟨q.a.congr (e.mono fun _ h => congrArg Prod.fst h),
   q.b.congr (e.mono fun _ h => congrArg (fun u => u.2.1) h),
   q.c.congr (e.mono fun _ h => congrArg (fun u => u.2.2) h)⟩

/-- The class `W2 S L` of localized vector fields is closed under sums. -/
lemma W2.add (q : W2 S L x) (h : W2 S L y) : W2 S L (x+y) :=
  ⟨q.x.add h.x,q.y.add h.y⟩

/-- The class `W2 S L` of localized vector fields is closed under differences. -/
lemma W2.sub (q : W2 S L x) (h : W2 S L y) : W2 S L (x-y) :=
  ⟨q.x.sub h.x,q.y.sub h.y⟩

/-- If the vector fields `x k = (x₁, x₂)` belong to `W2 S L`, then so do their rotations `(-x₂,
x₁)`. -/
lemma W2.perp (q : W2 S L x) : W2 S L (fun k => Fiber.perp (x k)) := ⟨q.y.neg,q.x⟩

/-- For a cover saturated for `L`, the scalar product `y · x` of vector multipliers `y` in `M2 S L`
with vector fields `x` in `W2 S L` belongs to `Weighted S L`. -/
lemma W2.pair (q : W2 S L x) (p : Saturated S L) (h : M2 S L y) :
    Weighted S L (fun k => Fiber.pair (y k) (x k)) :=
  (q.x.times' p h.x).add (q.y.times' p h.y)

/-- For a cover saturated for `L`, the scalar product `x · y` of vector fields `x` in `W2 S L` with
vector multipliers `y` in `M2 S L` belongs to `Weighted S L`; compared with `W2.pair` the factors
are in the other order. -/
lemma W2.dot (q : W2 S L x) (p : Saturated S L) (h : M2 S L y) :
    Weighted S L (fun k => Fiber.pair (x k) (y k)) :=
  (q.x.times p h.x).add (q.y.times p h.y)

/-- For a cover saturated for `L`, the product `F x` of matrix multipliers `F` in `M4 S L` with
vector fields `x` in `W2 S L` belongs to `W2 S L`. -/
lemma W2.times (q : W2 S L x) (p : Saturated S L) (h : M4 S L F) :
    W2 S L (fun k => Fiber.times (F k) (x k)) := ⟨q.pair p h.x,q.pair p h.y⟩

/-- For a cover saturated for `L`, the product `f x` of a scalar family `f` in `Weighted S L` with
vector multipliers `x` in `M2 S L` belongs to `W2 S L`. -/
lemma Weighted.by (q : Weighted S L f) (p : Saturated S L) (h : M2 S L x) :
    W2 S L (fun k => byScalar (f k) (x k)) := ⟨q.times p h.x,q.times p h.y⟩

/-- For a cover saturated for `L`, multiplying each slot of a scalar triple in `WJ S L` by the same
vector multiplier `x` in `M2 S L` gives a vector triple in `WB S L`. -/
lemma WJ.line (q : WJ S L i) (p : Saturated S L) (h : M2 S L x) :
    WB S L (fun k => Split.line (x k) (i k)) :=
  ⟨q.a.by p h,q.b.by p h,q.c.by p h⟩

/-- The class `WJ S L` of localized scalar triples is closed under differences. -/
lemma WJ.sub (q : WJ S L i) (h : WJ S L j) : WJ S L (i-j) :=
  ⟨q.a.sub h.a,q.b.sub h.b,q.c.sub h.c⟩

/-- For a cover saturated for `L`, the Leibniz product `(a b, a' b + a b', a'' b + 2 a' b' + a b'')`
of a triple in `WJ S L` with a triple of multipliers in `MJ S L` belongs to `WJ S L`. -/
lemma WJ.mul (q : WJ S L i) (p : Saturated S L) (h : MJ S L j) :
    WJ S L (fun k => jetMul (i k) (j k)) :=
  ⟨q.a.times p h.a,(q.b.times p h.a).add (q.a.times p h.b),
    ((q.c.times p h.a).add (q.b.times p h.b)).add ((q.b.times p h.b).add (q.a.times p h.c))⟩

/-- For a cover saturated for `L`, the Jacobi expression `linear J F X` of vector triples `X` in `WB
S L`, with coefficient tensors `J` in `MT S L` and matrices `F` in `M4 S L`, belongs to `W2 S L`. -/
lemma WB.linear (l : WB S L X) (p : Saturated S L) (q : MT S L J) (h : M4 S L F) :
    W2 S L (fun k => Fiber.linear (J k) (F k) (X k)) :=
  ((((l.a.times p q.c).add (l.b.times p q.b)).add
      ((l.b.times p q.b).add (l.c.times p q.a))).times p q.a.turn).sub
      ((l.a.times p q.a).times p h.turn)

/-- For a cover saturated for `L` and linear maps `I k` from the plane to the label spaces with
norms of rate at most zero, the gradients along `I k` of a family in `Weighted S L` belong to `W2 S
L`. -/
lemma Weighted.grad (l : Weighted S L f) (p : Saturated S L) (r : Cost m 0 (fun k => ‖I k‖)) :
    W2 S L (fun k => Fiber.grad (I k) (f k)) := by
  have e (v : Plane) : Cost m 0 (fun k => ‖I k v‖) :=
    (r.mul (Growth.num _ _ ‖v‖)).via (Eventually.of_forall fun _ =>
      ⟨norm_nonneg _,le_opNorm _ _⟩)
  exact ⟨l.col p (w:=fun k => I k ex) (e ex),l.col p (w:=fun k => I k ey) (e ey)⟩

/-- For a cover saturated for `L` and linear maps `I k` from the plane to the label spaces with
norms of rate at most zero, the rotated gradients `(-∂₂ f, ∂₁ f)` along `I k` of the three slots `f`
of a triple in `WJ S L` form a vector triple in `WB S L`. -/
lemma WJ.coil (q : WJ S L i) (p : Saturated S L) (r : Cost m 0 (fun k => ‖I k‖)) :
    WB S L (fun k => Fiber.coil (I k) (i k)) :=
  ⟨(q.a.grad p r).perp,(q.b.grad p r).perp,(q.c.grad p r).perp⟩

variable {ξ : (D.push φ).F2} {b : (D.push φ).J1}

/-- If vector fields with one active angle belong to `W2` for the lifted cover and the erasure that
keeps this angle, then their angular means belong to `W2 S L`. -/
lemma W2.mean (q : W2 (S.push φ) (keepActive L φ) ξ) :
    W2 S L (fun k => meanV (ξ k)) := ⟨q.x.mean,q.y.mean⟩

/-- If vector fields with one active angle belong to `W2` for the lifted cover and the erasure that
keeps this angle, then so do their oscillatory parts. -/
lemma W2.osc (q : W2 (S.push φ) (keepActive L φ) ξ) :
    W2 (S.push φ) (keepActive L φ) (fun k => oscV (ξ k)) := ⟨q.x.osc,q.y.osc⟩

/-- If scalar triples with one active angle belong to `WJ` for the lifted cover and the erasure that
keeps this angle, then so do the mean-zero periodic primitives of their three slots. -/
lemma WJ.prim (q : WJ (S.push φ) (keepActive L φ) b) :
    WJ (S.push φ) (keepActive L φ) (fun k => primJ (b k)) :=
  ⟨q.a.prim,q.b.prim,q.c.prim⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint

variable {m : Horizon ℕ} {D : Deck m} {S : Cover D} {L : D.Erasure}
  {f : D.Fn} {x : D.F2} {i : D.J1} {X : D.J2}

/-- Compatibility of a cover `S` on the deck `D` with a cover `Q` on the deck shortened to the time
intervals of `B`: at every index the support of `S` is contained in that of `Q`, and the envelope of
`Q` is the restriction of the envelope of `S`. -/
structure Trimmed (B : Prefix D) (S : Cover D) (Q : Cover B.deck) : Prop where
  /-- At every index the support of `S` is contained in the support of `Q`. -/
  inside : ∀ n, S.set n ⊆ Q.set n
  /-- At every index the time envelope of `S`, restricted to the shorter interval, equals the time
  envelope of `Q`. -/
  clock : ∀ n, trimClock (B.le n) (S.clock n) = Q.clock n

variable {B : Prefix D} {Q : Cover B.deck}

/-- If `Q` is compatible with `S` on the shortened deck, then the same holds for the two covers
lifted to one new angle. -/
lemma Trimmed.push (t : Trimmed B S Q) (φ : ℕ → Hom Plane ℝ) :
    Trimmed (B.push φ) (S.push φ) (Q.push φ) :=
  ⟨fun n _ h => ⟨t.inside n h.1,h.2⟩,t.clock⟩

/-- If `f` satisfies `ShiftSmall` for `S`, and the cover `Q` on the shortened deck is compatible
with `S`, then the restriction of `f` to the shorter intervals satisfies `ShiftSmall` for `Q`, with
the same erasure. The radii and constants are those of `f`. -/
lemma ShiftSmall.cut (h : ShiftSmall S L f) (t : Trimmed B S Q) :
    ShiftSmall Q L (B.trim f) := by
  intro a
  apply Gauge.map (h a)
  filter_upwards with n
  intro r u j
  rw [← t.clock n]
  exact (j.cut (B.le n)).subset (t.inside n)

/-- If `f` belongs to `Weighted S L`, and the cover `Q` on the shortened deck is compatible with
`S`, then the restriction of `f` to the shorter intervals belongs to `Weighted Q L`. -/
lemma Weighted.cut (h : Weighted S L f) (t : Trimmed B S Q) :
    Weighted Q L (B.trim f) :=
  ⟨h.loc.cut B.ht B.le t.inside t.clock,h.shift.cut t⟩

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.Phase.PatchAngle

noncomputable section

open Filter Set Topology Scales CompactRepair.Paired Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ S : Set P} {L : Hom P P}
  {r A B c T : ℝ} {ρ : Clock T}
  {u f : Field (P × ℝ) T}

/-- The angular function `(p, z) ↦ u (0, ±z + c)`: the field `u` is evaluated at the label `0`, with
the angle reversed if `b` is `true` and kept if `b` is `false`, and then translated by the phase
`c`. -/
def spin (b : Bool) (c : ℝ) (u : Field (P × ℝ) T) : Field (P × ℝ) T :=
  fun z => u (0,(if b then -z.2 else z.2)+c)

/-- The angular function on the reflected side: `(p, z) ↦ u (0, -z + c)`, multiplied by `-1` if
`flip` is `true`. This is not the matrix transpose `Fiber.turn`. -/
def turn (flip : Bool) (c : ℝ) (u : Field (P × ℝ) T) : Field (P × ℝ) T :=
  if flip then -(spin true c u) else spin true c u

/-- The angular factor on both sides of the vertical axis. At a label whose physical position under
`π` has first coordinate positive it is `u (0, z + c)`; at all other labels it is `u (0, -z + c)`,
with an additional minus sign if `flip` is `true`. It may be discontinuous where the first
coordinate vanishes. -/
def joined (π : Hom P Plane) (flip : Bool) (c : ℝ) (u : Field (P × ℝ) T) :
    Field (P × ℝ) T :=
  fun z => if 0 < (π z.1).1 then spin false c u z else turn flip c u z

/-- The field `u` on `P × ℝ` is invariant under translation by every label vector and by every
integer in the angle; it is therefore independent of the label and has period one in the angle. -/
abbrev RecursAll (u : Field (P × ℝ) T) := Repeats (nextPeriods (univ : Set P)) u

omit [NormedSpace ℝ P] in
/-- A field that satisfies `RecursAll` does not depend on the label: `u (p, t) = u (0, t)`. -/
lemma changeLabel (h : RecursAll u) (p : P) (t : ℝ) : u (p,t) = u (0,t) := by
  simpa only [Prod.mk_add_mk,zero_add,add_zero] using
    h (p,0) ⟨mem_univ _,0,Int.cast_zero⟩ (0,t)

/-- If `u` has the Gevrey bound `B` at radius `r`, then so has `spin b c u`, for either orientation
`b` and every phase `c`. -/
lemma spinBound (h : Bound r B u) (b : Bool) (c : ℝ) :
    Bound r B (spin b c u) := by
  let j := ContinuousLinearMap.snd ℝ P ℝ
  let l : Hom (P × ℝ) (P × ℝ) := (0 : Hom (P × ℝ) P).prod (if b then -j else j)
  have norm : ‖l‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    have z : 0 ≤ ‖p‖ := norm_nonneg _
    have y : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
    cases b
    · change max ‖(0:P)‖ ‖p.2‖ ≤ ‖p‖
      rw [norm_zero]
      exact max_le z y
    change max ‖(0:P)‖ ‖-p.2‖ ≤ ‖p‖
    rw [norm_zero,norm_neg]
    exact max_le z y
  have a := (h.offset (0,c)).restrict l h.rad
    ((mul_le_mul_of_nonneg_left norm h.rad.le).trans_eq (mul_one r))
  have q : spin b c u = fun z => offset (0,c) u (l z) := by
    funext z
    cases b
    · change u (0,z.2+c) = u (0+0,z.2+c)
      rw [zero_add]
    change u (0,-z.2+c) = u (0+0,-z.2+c)
    rw [zero_add]
  rw [q]
  exact a

/-- If `u` has the Gevrey bound `B` at radius `r`, then so has `turn flip c u`, for either sign and
every phase `c`. -/
lemma turnBound (h : Bound r B u) (flip : Bool) (c : ℝ) :
    Bound r B (turn flip c u) := by
  cases flip
  · exact spinBound h true c
  exact (spinBound h true c).neg

omit [NormedSpace ℝ P] in
/-- If `u` satisfies `RecursAll`, then `spin b c u` is invariant under the periods `Γ × ℤ`, for
every set `Γ` of label vectors. -/
lemma spinPeriods (h : RecursAll u) (Γ : Set P) (b : Bool) (c : ℝ) :
    Repeats (nextPeriods Γ) (spin b c u) := by
  rintro ⟨q,t⟩ ⟨_,⟨m,hm⟩⟩ ⟨p,s⟩
  change (m : ℝ) = t at hm
  subst t
  cases b
  · change u (0,s+(m:ℝ)+c) = u (0,s+c)
    rw [show s+(m:ℝ)+c = s+c+(m:ℝ) by ring]
    simpa only [Prod.mk_add_mk,zero_add] using
      h (0,(m:ℝ)) ⟨mem_univ _,m,rfl⟩ (0,s+c)
  change u (0,-(s+(m:ℝ))+c) = u (0,-s+c)
  rw [show -(s+(m:ℝ))+c = -s+c+(-m:ℤ) by push_cast;ring]
  simpa only [Prod.mk_add_mk,zero_add] using
    h (0,(-m:ℤ)) ⟨mem_univ _,-m,rfl⟩ (0,-s+c)

/-- If `u` satisfies `RecursAll` and `π` is an anchor for `Γ`, so that it vanishes on `Γ`, then
`joined π flip c u` is invariant under the periods `Γ × ℤ`. -/
lemma joinedPeriods (h : RecursAll u) (a : CompactRepair.Anchor ι Γ π) (flip : Bool) (c : ℝ) :
    Repeats (nextPeriods Γ) (joined π flip c u) := by
  have y : Repeats (nextPeriods Γ) (turn flip c u) := by
    cases flip
    · exact spinPeriods h Γ true c
    exact (spinPeriods h Γ true c).neg
  intro z hz p
  simp only [joined,Prod.fst_add,map_add,a.zero z.1 hz.1,add_zero]
  split
  · exact spinPeriods h Γ false c z hz p
  exact y z hz p

/-- If the linear map `L` satisfies `π (L p) = π p` for every label `p`, then `joined π flip c u`
does not change under composition with `(p, z) ↦ (L p, z)`. -/
lemma joinedFixed (phys : ∀ p, π (L p) = π p) (flip : Bool) (c : ℝ)
    (u : Field (P × ℝ) T) :
    joined π flip c u ∘ Freeze.withAngle L = joined π flip c u := by
  funext p
  change joined π flip c u (L p.1,p.2) = _
  cases flip <;> simp [joined,turn,spin,phys]

/-- Let `S` be a closed set of labels whose physical positions under `π` never have first coordinate
zero. If `f` has the weighted Gevrey bound `A` at radius `r` with support in `S × ℝ`, and `u` has
the Gevrey bound `B` at the same radius, then the product of `joined π flip c u` with `f` has the
weighted Gevrey bound `(B + B) A` at radius `r` with support in `S × ℝ`. -/
lemma joinedFast (cl : IsClosed S) (off : ∀ p ∈ S, (π p).1 ≠ 0)
    (a : Fast (tube S) ρ r A f) (h : Bound r B u) (flip : Bool) (c : ℝ) :
    Fast (tube S) ρ r ((B+B)*A) (joined π flip c u * f) := by
  have i := a.mul' (spinBound h false c)
  have j := a.mul' (turnBound h flip c)
  refine ⟨fun p v => by rw [Pi.mul_apply,a.support p v,mul_zero],?_⟩
  rw [add_mul]
  apply glueBound i.bound j.bound
  apply LocalChoice.post (v:=⇑ρ.input)
  intro p
  have w : Continuous (fun x : P × ℝ => (π x.1).1) :=
    (π.continuous.comp continuous_fst).fst
  rcases lt_trichotomy 0 (π p.1).1 with t|t|t
  · left
    filter_upwards [continuousAt_const.eventually_lt (w.continuousAt (x:=p)) t] with x g
    simp only [Pi.mul_apply,joined,ite_eq_left g]
  · left
    have v : p.1 ∈ Sᶜ := fun m => off p.1 m t.symm
    have m : ∀ᶠ x in 𝓝 p, x.1 ∈ Sᶜ :=
      (continuous_fst.tendsto p).eventually (cl.isOpen_compl.eventually_mem v)
    filter_upwards [m] with x g
    rw [Pi.mul_apply,Pi.mul_apply,a.support x (fun q => g q.1),mul_zero,mul_zero]
  right
  filter_upwards [(w.continuousAt (x:=p)).eventually_lt continuousAt_const t] with x g
  simp only [Pi.mul_apply,joined,ite_eq_right (not_lt.mpr (le_of_lt g))]

end

end BoussinesqWholePlane.Fiber.Phase.PatchAngle

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Filter Set Scales CompactRepair.Paired Endpoint PatchAngle

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {S : Cover D} {L : D.Erasure}
  {φ : ℕ → Hom Plane ℝ} {r B : ℕ → ℝ} {f u : (D.push φ).Fn}

/-- Multiplication by a joined angular factor preserves the class `Weighted`. On an anchored deck
let `f` belong to `Weighted` for the lifted cover `S` and the erasure that keeps the active angle.
Assume that no label of `S` has physical position on the vertical axis `x₁ = 0` and that `L` does
not change the physical position. Let the functions `u i` be periodic in the angle, independent of
the label, and have Gevrey bounds at admissible radii with constants of rate at most zero. Then for
either value of `flip` and arbitrary phases `c i`, the product of `joined (D.π i) flip (c i) (u i)`
with `f i` belongs to the same class. The angular factor itself may be discontinuous at `x₁ = 0`. -/
lemma Weighted.joined (a : Weighted (S.push φ) (keepActive L φ) f)
    (off : ∀ i p, p ∈ S.set i → (D.π i p).1 ≠ 0)
    (phys : ∀ i p, D.π i (L i p) = D.π i p)
    (g : Broad m r) (k : Cost m 0 B)
    (h : ∀ i, Bound (r i) (B i) (u i)) (p : ∀ i, RecursAll (u i))
    (flip : Bool) (c : ℕ → ℝ) :
    Weighted (S.push φ) (keepActive L φ)
      ((show (D.push φ).Fn from fun i => PatchAngle.joined (D.π i) flip (c i) (u i)) * f) := by
  constructor
  · obtain ⟨_,_,hr,hu,t⟩ := Gauge.fit a.loc g (WeightedBound.flex _ _)
    refine Local.mk hr ((k.plus k).mul hu) ?_
    filter_upwards [t,hr.pos] with i b z
    exact ⟨(joinedPeriods (p i) (D.anchor i) flip (c i)).mul b.1.per,
      joinedFast (S.closed i) (off i) b.1.fast ((h i).shrink z b.2) flip (c i)⟩
  intro e
  obtain ⟨_,_,hr,hu,t⟩ := Gauge.fit (a.shift e) g (ShiftSmall.flex _ _ _)
  refine ⟨_,_,hr,(k.plus k).mul_left hu,?_⟩
  filter_upwards [t,hr.pos] with i b z
  let J : Field ((D.push φ).P i) ((D.push φ).T i) := PatchAngle.joined (D.π i) flip (c i) (u i)
  have eq : (J * f i) ∘ keepActive L φ i = J * (f i ∘ keepActive L φ i) := by
    change (J ∘ keepActive L φ i) * (f i ∘ keepActive L φ i) = _
    rw [show J ∘ keepActive L φ i = J from joinedFixed (phys i) flip (c i) (u i)]
  change Fast _ _ _ _ (J * f i - (J * f i) ∘ keepActive L φ i)
  rw [eq,← mul_sub]
  exact joinedFast (S.closed i) (off i) b.1 ((h i).shrink z b.2) flip (c i)

end

end BoussinesqWholePlane.Fiber.Phase
