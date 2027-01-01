/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Envelopes
import BoussinesqHalfPlane.Proof.PhaseIteration

/-!
# From a principal balance to the exact inverse

This module reduces preservation of a class by the exact projected inverse to a leading balance. A
`Remedy` is an admissible path that equals a prescribed leading triple plus the relative size times
a remainder, together with a load that is a gradient up to the relative size times another
remainder. `jointRepair` converts a leading balance into an exact solution of the projected problem
whose force differs from the prescribed one by the relative size times an explicit vector.
`Coupling.Repairable` packages these data independently of the perturbed coefficients, and
`Repairable.preserves` deduces preservation of the class when the relative size has negative rate
and the repairable loads are dense. `Start.engine` is the family of Newton runs of the constructed
stages, `Start.separated_approx` approximates every load in the class by an old load plus two local
loads, and `Start.principal_windows` concludes from `PrincipalData` at every depth that the
normalized increments lie in the required classes.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Split

open scoped RealInnerProductSpace

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : Hom Plane P} {κ : Hom Plane Q} {π : Hom P Plane} {π' : Hom Q Plane}
    {Γ : Set P} {Λ : Set Q} {T μ d δ : ℝ} {ht : 0<T}
    {X Y V W B : Body P T} {x y z g u v : Vec P T}

/-- Pullback of admissible paths to a larger label space. Let `l` be a linear map from the labels
`Q` to the labels `P` of norm at most one that intertwines the embeddings of the plane and maps
periods to periods, and let the projections satisfy `π (l.f q) = π' q`. If `X` satisfies
`AnchoredPath` on `P`, then `l.body X`, its composition with `l`, satisfies `AnchoredPath` on
`Q`. -/
lemma Drop.freePath (l : Drop κ Λ ι Γ) (e : ∀ q, π (l.f q) = π' q)
    (a : AnchoredPath ι π ht X) : AnchoredPath κ π' ht (l.body X) := by
  refine ⟨l.motion a.motion,l.vanishes a.left,?_,l.located a.one,l.located a.two,l.located a.three⟩
  obtain ⟨U,V,W,i,j,k,t⟩ := a.right
  have h {z : Vec P T} {u : P → Path T Sol} (r : View ι z (unproject u)) :
      View κ (l.vec z) (unproject (u ∘ l.f)) := by
    intro p s
    have b := r (l.f p) s
    unfold Realizes at b ⊢
    apply b.trans
    filter_upwards with q
    simp only [spot,Drop.vec,Function.comp_apply,map_add,l.plane]
  refine ⟨U ∘ l.f,V ∘ l.f,W ∘ l.f,h i,h j,h k,fun p => ?_⟩
  have b := t (l.f p)
  rw [cutoff,e] at b
  exact b

/-- A correction for the leading Jacobi equation. The vector triple `X` satisfies all conditions of
the projected problem except the equation, it equals the leading triple `Y` plus `μ` times the
remainder `W`, and the load `x` is, up to the correction `μ g`, orthogonal to the divergence-free
fields on every physical plane. In the application `Y` is a transverse shift along the packet and
`x` a load along its covector (`Remedy.packet`). -/
structure Remedy (ι : Hom Plane P) (π : Hom P Plane) (ht : 0<T) (μ : ℝ)
    (X Y W : Body P T) (x g : Vec P T) : Prop where
  /-- `X` satisfies all conditions of the projected Jacobi problem with the mixed end condition
  except the equation. -/
  freePath : AnchoredPath ι π ht X
  /-- `X` is the leading triple `Y` plus `μ` times the remainder `W`. -/
  split : X = Y + μ • W
  /-- The load `x + μ g` restricts to an element of `freeᗮ`, the orthogonal complement of the
  divergence-free fields, on every plane `p + ι ℝ²`. -/
  axial : Located ι freeᗮ (x + μ • g)

namespace Remedy

/-- A remedy pulls back along a linear map `l` of label spaces that intertwines the embeddings of
the plane, provided the projections satisfy `π (l.f q) = π' q`: all triples and vector fields are
composed with `l`, and `μ` is unchanged. -/
lemma drop (a : Remedy ι π ht μ X Y W x g) (l : Drop κ Λ ι Γ)
    (e : ∀ q, π (l.f q) = π' q) :
    Remedy κ π' ht μ (l.body X) (l.body Y) (l.body W) (l.vec x) (l.vec g) :=
  ⟨l.freePath e a.freePath,congrArg l.body a.split,l.located a.axial⟩

/-- Two remedies on the same label space with the same `μ` add slot by slot. -/
lemma add {X' Y' W' : Body P T} (a : Remedy ι π ht μ X Y W x g)
    (b : Remedy ι π ht μ X' Y' W' y u) :
    Remedy ι π ht μ (X+X') (Y+Y') (W+W') (x+y) (g+u) := by
  refine ⟨a.freePath.add b.freePath,?_,?_⟩
  · rw [a.split,b.split,smul_add]
    abel
  rw [smul_add,add_add_add_comm]
  exact a.axial.add b.axial

variable {n : Plane} {i : Jet (P × ℝ) T} {f : Field (P × ℝ) T} {S : Set P}

/-- The remedy of a single packet in a new angle with covector `n` and wavelength `δ ≠ 0`, where `μ
d = δ`. Let the scalar triple `i` satisfy `Ends ht true i`, let its three slots and the scalar field
`f` satisfy `Split.Primitive` (period one and mean zero in the new angle, with an energy bound for
the mean-zero primitive), and let `π` be an anchor for `ι`. Let the velocity slot of the primitive
of `i` vanish outside `tube S`, where `S` is closed and `‖π p‖ < 2` on `S`. Then `δ` times the
rotated gradient of the primitive of `i` equals `i n^⊥` plus `μ` times the rotated gradient of the
same primitive along the slow embedding `y ↦ (d ι y, 0)`, and `f n` plus `μ` times the slow gradient
of the primitive of `f` is `δ` times a full gradient. These identities form a `Remedy` on the label
space with the new angle. -/
lemma packet (q : Ends ht true i) (k : δ ≠ 0) (h : μ*d = δ)
    (l : IntegrableJet ι (δ⁻¹ • carrier n) i) (w : Primitive ι (δ⁻¹ • carrier n) f)
    (anchor : Anchor ι Γ π) (closed : IsClosed S)
    (small : Inside (tube S) (primJ i).2.1) (mask : ∀ p ∈ S, ‖π p‖ < 2) :
    Remedy (tower ι n δ) (liftAnchor π) ht μ (δ • coil (tower ι n δ) (primJ i))
      (line (perp (face n)) i) (coil (slow ι d) (primJ i))
      (byScalar f (face n)) (grad (slow ι d) (prim f)) := by
  have r := primitive_ends q ⟨l.a.flat.cont,l.b.flat.cont,l.c.flat.cont⟩
  have j : AnchoredPath (tower ι n δ) (liftAnchor π) ht (coil (tower ι n δ) (primJ i)) :=
    AnchoredPath.coil r ⟨l.a.energy,l.b.energy,l.c.energy⟩
      (anchor.more n δ) (tube_closed closed) small (fun p hp => mask _ hp.1)
  exact ⟨j.scale _,Prod.ext (l.a.recover k h n) (Prod.ext (l.b.recover k h n)
    (l.c.recover k h n)),w.grad k h⟩

end Remedy

variable {J J₀ J₂ : Tensor P T} {C C₀ C₂ : Mat P T}

/-- An exact solution from a leading balance. Let `X = Y + μ W` be a remedy with load `x` and
remainder `g`, let `V` satisfy `AnchoredPath`, let `z` be orthogonal to the divergence-free fields
on every physical plane, and suppose that `linear J₀ C₀ (V + Y) - y = z + x`. For the perturbed
coefficients `J = J₀ + μ J₂` and `C = C₀ + μ C₂`, the triple `V + X` solves the projected Jacobi
problem with the mixed end condition for the force `y - μ (g - R)`, where `R = change J J₂ C₀ C₂ J₀
(V + X) + linear J₀ C₀ W`. No smallness of `μ` is used. Several corrections are first combined by
`Remedy.add`. -/
theorem jointRepair (a : Remedy ι π ht μ X Y W x g) (b : AnchoredPath ι π ht V)
    (q : Located ι freeᗮ z)
    (balance : linear J₀ C₀ (V+Y) - y = z + x)
    (j : J = J₀ + μ • J₂) (k : C = C₀ + μ • C₂) :
    Resolves ι (cutoff π) ht J C
      (y - μ • (g - (change J J₂ C₀ C₂ J₀ (V+X) + linear J₀ C₀ W))) (V+X) := by
  apply (b.add a.freePath).project
  have split : V+X = V+Y+μ • W := by rw [a.split,add_assoc]
  rw [difference j k split]
  let R := change J J₂ C₀ C₂ J₀ (V+X) + linear J₀ C₀ W
  have eq : linear J₀ C₀ (V+Y) + μ • R - (y - μ • (g - R)) =
      linear J₀ C₀ (V+Y) - y + μ • g := by rw [smul_sub]; abel
  rw [eq,balance,add_assoc]
  exact q.add a.axial

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.Phase.Coupling

noncomputable section

open Filter Scales CompactRepair CompactRepair.Paired Endpoint Split

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {p : Coupling D}
  {x : D.F2} {J : D.J4} {G : D.F4} {a : ℝ}

/-- The force `x` admits a principal balance for the coupling `p`. There are families `V`, `X`, `Y`,
`W` of vector triples and `f`, `g`, `z` of vector fields, with `V`, `X`, `W` and `g` in `p.next` in
the energy mode, such that eventually the following holds: `X = Y + μ W` is a `Remedy` with load `f`
and remainder `g`, `V` satisfies `AnchoredPath`, `z` is orthogonal to the divergence-free fields on
every physical plane, and `linear F₀ C₀ (V + Y) - x = z + f` for the leading coefficients `F₀ =
p.leading` and `C₀ = p.stress`. The perturbation of the leading coefficients does not enter. -/
def Repairable (p : Coupling D) (x : D.F2) : Prop :=
  ∃ (V X Y W : D.J2) (f g z : D.F2),
    Curve p.next true V ∧ Curve p.next true X ∧ Curve p.next true W ∧
    Part p.next true g ∧ ∀ᶠ i in m.along,
      Remedy (D.ι i) (D.π i) (D.ht i) (p.μ i) (X i) (Y i) (W i) (f i) (g i) ∧
      AnchoredPath (D.ι i) (D.π i) (D.ht i) (V i) ∧ Located (D.ι i) freeᗮ (z i) ∧
      linear (p.leading i) (p.stress i) (V i+Y i) - x i = z i + f i

/-- From a principal balance to the perturbed operator. Let `x` be repairable, let the leading
coefficients be multipliers in the class, let `p.μ` have rate at most zero and let `(J, G)` satisfy
`p.Near`. Then there are `t` and `Z` in `p.next` in the energy mode such that `Z` solves the
projected problem `MixedProjects` with coefficients `(J, G)` and force `x - μ t`. -/
lemma Repairable.near (h : p.Repairable x) (j : Flow p.next p.leading)
    (b : Coef p.next p.stress) (u : Cost m 0 p.μ) (n : p.Near J G) :
    ∃ t Z, Part p.next true t ∧ Curve p.next true Z ∧
      MixedProjects D J G (x-(fun i => p.μ i • t i)) Z := by
  obtain ⟨V,X,Y,W,f,g,z,v,w,r,q,h⟩ := h
  obtain ⟨L,F,l,k,e⟩ := n
  have o : Flow p.next J := (j.add (l.scale u)).congr
    (e.mono fun _ d => d.1.symm)
  have c := v.add w
  have d := (l.cross o k c).add (j.cross l b c)
  refine ⟨_,_,q.sub (d.add (j.linear b r)),c,?_⟩
  filter_upwards [h,e,c.order.finite] with i h' e' c'
  exact ⟨jointRepair h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 e'.1 e'.2,c'⟩

/-- Preservation of the class by the exact inverse. Assume that every force in `p.next` in the
energy mode is approximated to every order by repairable forces, that the leading coefficients are
multipliers in the class, that `p.μ` has rate at most `a < 0`, that `(J, G)` satisfies `p.Near`, and
that `MixedInvertible D J G` holds. Then the projected inverse with coefficients `(J, G)` preserves
`p.next`. The balance gives an approximate inverse with remainder `μ` times a member of the class,
which is iterated in `MixedImproves.regular`. -/
theorem Repairable.preserves
    (approx : ∀ ⦃x⦄, Part p.next true x → ∀ b, ∃ y, O2 D true b (x-y) ∧ p.Repairable y)
    (j : Flow p.next p.leading) (b : Coef p.next p.stress)
    (u : Cost m a p.μ) (l : a<0) (n : p.Near J G) (i : MixedInvertible D J G) :
    MixedPreserves p.next J G := by
  apply MixedImproves.regular _ i u l
  intro x h r
  obtain ⟨y,t,z⟩ := approx h r
  obtain ⟨v,Z,g,k,q⟩ := z.near j b (u.weaken l.le) n
  exact ⟨y,v,Z,t,g,k,q⟩

end

end BoussinesqWholePlane.Fiber.Phase.Coupling

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Phase Scales Filter

variable {s : Start}

/-- The embedding `a.extension` of the plane after adding the two new angles satisfies `‖μ •
a.extension‖ ≤ μ * H_19(a.i)^(101/100) + 2 ‖a.dir‖`, where `μ = a.wave` is the wavelength and
`a.dir` the covector of the new packet. -/
lemma State.normal_bound (a : State s) :
    ‖a.wave • a.extension‖ ≤ a.wave*Scales.allowance a.i + 2*‖a.dir‖ := by
  have u : 0 < a.wave := level_pos _ _ _
  have v : 0 < Scales.allowance a.i := level_pos _ _ _
  have r : ‖a.extension‖ ≤ max ‖a.ι‖ (a.wave⁻¹*(2*‖a.dir‖)) := by
    unfold State.extension Mirror.pairDeck
    apply (tower_bound u).trans
    apply max_le (tower_bound u)
    rw [Mirror.norm_map]
    exact le_max_right _ _
  rw [norm_smul,Real.norm_of_nonneg u.le]
  apply (mul_le_mul_of_nonneg_left r u.le).trans
  rw [mul_max_of_nonneg _ _ u.le,← mul_assoc,mul_inv_cancel₀ u.ne',one_mul]
  exact max_le ((mul_le_mul_of_nonneg_left a.embed u.le).trans
    (le_add_of_nonneg_right (by positivity)))
    (le_add_of_nonneg_left (mul_pos u v).le)

namespace Start

variable (s : Start) (k : ℕ)

/-- The relative size of the insertion at the stage `s.old k i`: the wavelength times the bound
`H_19(j)^(101/100)` for the norm of the old embedding, where `j` is the index of that stage. -/
def factor (i : ℕ) := (s.old k i).wave*Scales.allowance (s.old k i).i

/-- At every fixed depth `k` the relative sizes `s.factor k` have a strictly negative rate. -/
lemma ratioBound : ∃ a, a < 0 ∧ Cost s.horizon a (s.factor k) := by
  have e := pow_pos (zero_lt_one.trans (ratio_gt 19)) (k+1)
  exact ⟨_,by linarith only [e],(s.waveCost k).times (s.oldLevel k 19 (101/100))⟩

/-- The relative sizes `s.factor k i` are positive. -/
lemma factor_pos (i : ℕ) : 0 < s.factor k i := mul_pos (level_pos _ _ _) (level_pos _ _ _)

/-- At every fixed depth `k` the norms of the new embeddings multiplied by the wavelength have rate
at most zero. -/
lemma normal : Cost s.horizon 0 (fun i => ‖(s.old k i).wave • (s.old k i).extension‖) := by
  obtain ⟨_,e,t⟩ := s.ratioBound k
  have direction : Cost s.horizon 0 (fun i => ‖(s.old k i).dir‖) :=
    ((s.oldLevel k 13 1).up (by decide : 13<19)).via
      (Eventually.of_forall fun i => ⟨norm_nonneg _,(s.old k i).active.size⟩)
  exact ((t.weaken e.le).plus ((Growth.num _ _ 2).mul direction)).via
    (Eventually.of_forall fun i => ⟨norm_nonneg _,(s.old k i).normal_bound⟩)

/-- The Newton runs of the insertions at the stages `s.old k i`, as a `Process` for any coupling `p`
on the deck `s.stages k`. The initial trials are the old solutions with the four mirror packets
added. The parameters are half the insertion radius, the constant `4 H_17`, the bound `outgoing
(6/5)` for the new embedding, the size `fourCost` of the initial defects and the contraction rate
`tolerance`, all evaluated at the stage index. -/
def engine (p : Coupling (s.stages k)) : p.Process where
  θ i := (s.old k i).add.heat
  X i := (s.old k i).add.data.path
  U i := (s.old k i).add.data.flux
  E i := (s.old k i).add.data.err
  r i := (s.old k i).radius/2
  K i := 2*(2*Scales.scale 17 (s.old k i).i)
  M i := outgoing (6/5) (s.old k i).i
  e i := fourCost (Signal.load (s.old k i).radius (incoming (6/5) (s.old k i).i)
    (Scales.scale 15 (s.old k i).i) (s.old k i).wave)
  ε i := tolerance (s.old k i).i
  dense i := (s.old k i).add.result.arrival.choose_spec.correction.choose

/-- The corrections `Z` chosen in the insertions at the stages `s.old k i` are limits of the Newton
runs `s.engine k p`. -/
lemma produces (p : Coupling (s.stages k)) :
    (s.engine k p).Produces (fun i => (s.old k i).add.Z) :=
  fun i => (s.old k i).add.result.arrival.choose_spec.correction.choose_spec

/-- At every fixed depth `k` the terminal radii of the Newton runs `s.engine k p` are broad. They
are bounded below by the Gevrey radius `previous` of the next stage. -/
lemma broad (p : Coupling (s.stages k)) :
    Broad s.horizon (s.engine k p).finalRadius := by
  have g (i : ℕ) : previous ((s.old k i).i+1) ≤ (s.engine k p).finalRadius i := by
    let a := s.old k i
    have v := (a.add.result.arrival.choose).base.one
    exact a.reserves.repeatedTests.radius.trans ((half_le_self
      (exitRadius_pos (half_pos a.radius_pos) v).le).trans
        (exitRadius_lt (half_pos a.radius_pos) v).le)
  have u (i : ℕ) : 0 < (s.engine k p).finalRadius i := (previous_pos _).trans_le (g i)
  refine ⟨Eventually.of_forall u,_,(s.oldLevel k 18 (ratio 18)).via ?_⟩
  filter_upwards with i
  refine ⟨(inv_pos.mpr (u i)).le,?_⟩
  rw [← one_div]
  apply (one_div_le_one_div_of_le (previous_pos _) (g i)).trans_eq
  rw [one_div,previous,level_succ,neg_one_mul,level_neg,inv_inv]

/-- The normalized increments of the initial trials: for a scalar entry `h` (a component of
displacement, velocity or acceleration, or the temperature), the entry of the initial trial minus
the lift of the same entry of the old solution restricted to `[0, (s.old k i).endTime]`, divided by
the wavelength. -/
def trialDelta (h : Piece) : (s.stages k).Fn := fun i =>
  let a := s.old k i
  a.wave⁻¹ • (h.read a.add.heat a.add.data.path -
    up (up (Fiber.cut a.valid (a.component h))))

/-- The hypotheses on a coupling `p` at depth `k` under which all finite Newton iterates stay in its
class. The wavelength and relative size are those of the stages, the leading coefficients are
multipliers in the class, the projected inverse preserves the class for all coefficients of the form
`Near`, and the initial trials have coefficients of that form, normalized defects in the class and
normalized increments in the class. -/
structure Input (p : Coupling (s.stages k)) : Prop where
  /-- The wavelength `p.δ` of the coupling is the wavelength of the insertion at each stage `s.old k
  i`. -/
  ray : p.δ = fun i => (s.old k i).wave
  /-- The relative size `p.μ` of the coupling is `s.factor k`. -/
  gain : p.μ = s.factor k
  /-- All entries of the leading triple are in the class in the multiplier mode. -/
  leading : Flow p.next p.leading
  /-- All entries of the leading force matrix are in the class in the multiplier mode. -/
  stress : Coef p.next p.stress
  /-- For all coefficients of the form `Near` that satisfy `MixedInvertible`, the projected Jacobi
  inverse with the mixed end condition preserves the class. -/
  projection : ∀ {J G}, p.Near J G → MixedInvertible (s.stages k) J G → MixedPreserves p.next J G
  /-- The coefficients of the initial trials are the leading ones plus the relative size times
  multipliers in the class. -/
  init : p.Near (p.framesOf (s.engine k p).X) (p.netOf (s.engine k p).θ (s.engine k p).X)
  /-- The normalized area-defect fluxes of the initial trials are in the class in the energy
  mode. -/
  flux : Curve p.next true (p.big (s.engine k p).U)
  /-- The normalized momentum errors of the initial trials are in the class in the energy mode. -/
  error : Part p.next true (p.bigV (s.engine k p).E)
  /-- For each of the seven scalar entries, the normalized increments of the initial trials over the
  old solutions are in the class in the energy mode. -/
  signal : ∀ h, InSpace p.next true (s.trialDelta k h)

variable {s k} {p : Coupling (s.stages k)}

/-- Under `s.Input k p` the coupling `p` is valid. The rate conditions follow from `ratioBound` and
`normal`. -/
lemma Input.valid (h : s.Input k p) : p.Valid := by
  obtain ⟨_,e,t⟩ := s.ratioBound k
  refine ⟨h.leading,h.stress,by rw [h.gain]; exact t.weaken e.le,?_,?_,h.projection⟩
  · unfold Coupling.normal
    rw [h.ray]
    exact s.normal k
  rw [h.ray,h.gain]
  exact Eventually.of_forall fun i => ⟨(level_pos _ _ _).ne',(s.factor_pos k i).ne'⟩

/-- Under `s.Input k p` the normalization factors `(δ μ)⁻¹` of the coupling have some finite
rate. -/
lemma Input.amp (h : s.Input k p) : ∃ b, Cost s.horizon b p.amp := by
  let a (i : ℕ) := Scales.allowance (s.old k i).i
  have t : Cost s.horizon ((6/5)*(ratio 19)^(k+1)) (fun i => (s.old k i).wave⁻¹) :=
    (s.oldLevel k 19 (6/5)).transfer (Eventually.of_forall fun i => by
      exact (congrArg Inv.inv (level_neg 19 (6/5) (s.old k i).i)).trans (inv_inv _))
  have u : Cost s.horizon (-(101/100)*(ratio 19)^(k+1)) (fun i => (a i)⁻¹) :=
    (s.oldLevel k 19 (-(101/100))).transfer (Eventually.of_forall fun i => (level_neg ..).symm)
  refine ⟨_,(t.times (t.times u)).transfer ?_⟩
  filter_upwards with i
  rw [Coupling.amp,h.ray,h.gain,factor,mul_inv,mul_inv]

/-- Under `s.Input k p` the family of Newton runs `s.engine k p` is controlled in the sense of
`Process.Controlled`. -/
lemma Input.control (h : s.Input k p) : (s.engine k p).Controlled := by
  have j := pow_pos (zero_lt_one.trans (ratio_gt 19)) (k+1)
  refine ⟨h.valid,h.init,h.flux,h.error,s.broad k p,
    (Growth.num _ _ 2).mul ((Growth.num _ _ 2).mul
      ((s.oldLevel k 17 1).up (by decide : 17<19))),?_,
    ⟨_,mul_neg_of_neg_of_pos (by norm_num : (-1:ℝ)/10 < 0) j,s.oldLevel k 19 (-1/10)⟩⟩
  obtain ⟨b,w⟩ := h.amp
  refine ⟨b,w.abs.via ?_⟩
  filter_upwards with i
  have n := ((s.produces k p) i).energy.a.x.nn
  have g := (s.old k i).reserves.repeatedTests.energy
  unfold added4 at g
  have a := (zero_le_one.trans (scale_ge 15 (s.old k i).i))
  have u := (le_add_of_nonneg_left (by unfold fourCost; positivity)).trans g
  exact ⟨mul_nonneg (abs_nonneg _) n,mul_le_of_le_one_right (abs_nonneg _) u⟩

/-- The scalar entries are additive in the vector triple: for each entry `h`, reading `(θ, X)` plus
reading `(0, Z)` equals reading `(θ, X + Z)`. -/
lemma readAdd {P : Type} {T : ℝ} (h : Piece) (θ : Field P T) (X Z : Body P T) :
    h.read θ X + h.read 0 Z = h.read θ (X+Z) := by
  cases h <;> simp only [Piece.read,Prod.fst_add,Prod.snd_add,add_zero]

/-- Under `s.Input k p`, for every number of Newton steps `j` and every scalar entry `x`, the
normalized increments `s.finite k j x` of the partial solutions over the old ones are in `p.next` in
the energy mode. They are the increments of the initial trials plus the relative size times the
normalized corrections of `Controlled.round`. -/
theorem Input.partial (h : s.Input k p) (j : ℕ) (x : Piece) :
    InSpace p.next true (s.finite k j x) := by
  have t := (h.control.round j).1.scale h.valid.cost
  have y : Curve p.next true (fun i => (s.old k i).wave⁻¹ • (s.old k i).partialZ j) := by
    apply t.congr
    filter_upwards with i
    have v : p.μ i ≠ 0 := by rw [h.gain]; exact (s.factor_pos k i).ne'
    change p.μ i • (p.amp i • (s.old k i).partialZ j) = _
    rw [smul_smul,Coupling.amp,mul_inv,←mul_assoc,mul_right_comm,mul_inv_cancel₀ v,one_mul,h.ray]
  have r : InSpace p.next true (fun i =>
    (s.old k i).wave⁻¹ • x.read 0 ((s.old k i).partialZ j)) := by
    cases x
    · exact y.a.x
    · exact y.a.y
    · exact y.b.x
    · exact y.b.y
    · exact y.c.x
    · exact y.c.y
    apply (InSpace.zero p.next true).congr
    filter_upwards with i
    exact (smul_zero ((s.old k i).wave⁻¹)).symm
  apply ((h.signal x).add r).congr
  filter_upwards with i
  let a := s.old k i
  change a.wave⁻¹ • (x.read a.add.heat a.add.data.path -
    up (up (Fiber.cut a.valid (a.component x)))) + a.wave⁻¹ • x.read 0 (a.partialZ j)
      = a.wave⁻¹ • a.finiteDelta j x
  rw [←smul_add,sub_add_eq_add_sub,State.finiteDelta,readAdd]

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable (s : Start) (k : ℕ)

/-- A scalar family on the deck `s.stages k` that is an exact separated sum in the energy mode: the
lift of a member of the class at depth `k`, plus a local field in the first new angle on the first
branch, plus a local field in the second new angle on the second branch. Eventually in the index,
the first local field is invariant under `keepA k`, which sets the second angle of each of the `k`
earlier insertions to zero, and the second under `keepB k`, which sets the first angle of each to
zero. Each may depend on the other angle of these insertions. -/
def Separated : (s.stages k).Fn → Prop :=
  let ht : ∀ i, 0 < (s.old k i).endTime := fun i => (s.old k i).pos
  let e := s.weights k ht (fun _ => le_rfl)
  let b := e.branches ht k
  PairRep (e.coefficients ht k) b.left b.right (b.keepA k) (b.keepB k)
    (s.leftRay k) (s.rightRay k) true

/-- Every member of `s.regularSpace k` in the energy mode is approximated to every order by
separated families `s.Separated k`. -/
lemma separated_approx {y : (s.stages k).Fn} (h : InSpace (s.regularSpace k) true y) :
    Approx (s.stages k) true (s.Separated k) y := by
  let ht : ∀ i, 0 < (s.old k i).endTime := fun i => (s.old k i).pos
  let e := s.weights k ht (fun _ => le_rfl)
  exact (e.traced ht k).approx (φ:=s.leftRay k) (ψ:=s.rightRay k)
    (p:=(e.saturation ht k).1) (q:=(e.saturation ht k).2)
    (Eventually.of_forall (e.branches ht k).disjoint) h

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable {s : Start} {k : ℕ} {p : Coupling (s.stages k)}

/-- The data at depth `k` from which the preservation of the class and the bounds for all Newton
iterates are deduced. The class of the coupling `p` is `s.regularSpace k`, the wavelength and
relative size are those of the stages, the leading coefficients are multipliers in the class, the
initial trials satisfy the same conditions as in `Input`, and every separated force is repairable.
In contrast to `Input`, preservation by the exact projected inverse is not assumed. -/
structure PrincipalData (s : Start) (k : ℕ) (p : Coupling (s.stages k)) : Prop where
  /-- The class of the coupling is `s.regularSpace k`. -/
  space : p.next = s.regularSpace k
  /-- The wavelength `p.δ` of the coupling is the wavelength of the insertion at each stage `s.old k
  i`. -/
  ray : p.δ = fun i => (s.old k i).wave
  /-- The relative size `p.μ` of the coupling is `s.factor k`. -/
  gain : p.μ = s.factor k
  /-- All entries of the leading triple are in the class in the multiplier mode. -/
  leading : Flow p.next p.leading
  /-- All entries of the leading force matrix are in the class in the multiplier mode. -/
  stress : Coef p.next p.stress
  /-- The coefficients of the initial trials are the leading ones plus the relative size times
  multipliers in the class. -/
  init : p.Near (p.framesOf (s.engine k p).X) (p.netOf (s.engine k p).θ (s.engine k p).X)
  /-- The normalized area-defect fluxes of the initial trials are in the class in the energy
  mode. -/
  flux : Curve p.next true (p.big (s.engine k p).U)
  /-- The normalized momentum errors of the initial trials are in the class in the energy mode. -/
  error : Part p.next true (p.bigV (s.engine k p).E)
  /-- For each of the seven scalar entries, the normalized increments of the initial trials over the
  old solutions are in the class in the energy mode. -/
  signal : ∀ h, InSpace p.next true (s.trialDelta k h)
  /-- Every vector field on the deck whose two components are separated families is repairable for
  the coupling. -/
  repair : ∀ ⦃x⦄, Two (s.Separated k) x → p.Repairable x

/-- `PrincipalData` implies `Input`. The preservation of the class by the projected inverse is
deduced from `Coupling.Repairable.preserves`, the negative rate of the relative size and the density
of separated forces. -/
lemma PrincipalData.input (h : s.PrincipalData k p) : s.Input k p := by
  refine ⟨h.ray,h.gain,h.leading,h.stress,?_,h.init,h.flux,h.error,h.signal⟩
  intro J G n i
  obtain ⟨a,l,r⟩ := s.ratioBound k
  have c : Cost s.horizon a p.μ := h.gain.symm ▸ r
  apply Coupling.Repairable.preserves _ h.leading h.stress c l n i
  intro x v b
  rw [h.space] at v
  obtain ⟨y,u,t⟩ := s.separated_approx k v.x b
  obtain ⟨z,w,q⟩ := s.separated_approx k v.y b
  exact ⟨fun i => (y i,z i),⟨t,q⟩,h.repair ⟨u,w⟩⟩

/-- If at every depth `k` there is a coupling with `PrincipalData`, then `s.Windows` holds: at every
depth there is a class with an early window, with a rate independent of the depth, that contains all
seven normalized increments of the exact solutions in the energy mode. The hypothesis is verified in
later modules. -/
theorem principal_windows
    (a : ∀ k, ∃ p : Coupling (s.stages k), s.PrincipalData k p) : s.Windows := by
  apply s.close_rounds
  apply s.finite_windows
  intro k j x
  obtain ⟨p,h⟩ := a k
  rw [← h.space]
  exact h.input.partial j x

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
