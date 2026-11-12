---
number: 0
slug: the-story-without-equations
title: The story without equations
summary: What finite-time blowup means and where the two programs of this book sit among the forced and unforced Euler and Navier–Stokes problems. How buoyancy and a stirring force sharpen a stripe of temperature, stage after stage, in the Alpöge–Buckmaster theorems, how a collapsing vortex column and a sequence of wave packets break the OpenAI flows, what Lean and the Comparator check, and how the book is laid out, told in words and pictures.
phases: [story]
---

::: plain
This book explains two programs that make a fluid break. In each of them a flow starts out perfectly smooth and, at a finite time, some measure of its motion becomes infinite. Both programs are written out in Lean, a proof assistant that checks every logical step, and the book follows each proof from the idea down to the Lean declarations.
:::

The first program is due to Levent Alpöge and Tristan Buckmaster [@fluid_lean]. It proves blowup for the Boussinesq equations in the plane, where warm fluid is pushed up by {{c00.buoyancy}}, and for the Euler equations of an ideal fluid in three dimensions, in both cases with a smooth force stirring the fluid. The second is due to OpenAI [@openai_ns] [@openai_euler]. It proves blowup for the Navier–Stokes equations, where the fluid has {{c00.viscosity}}, with a smooth force, and for the Euler equations with no force at all. Both formalizations started elsewhere, the first in the fluid_lean repository [@fluid_lean] and the second in OpenAI's NavierStokesAndEuler [@openai_repo]. The mathematics is theirs. My part was the Lean side: I cleaned up and reorganized both formalizations and joined them in one repository, and this book is my account of the proofs after that work.

![A two by two table under the equation of incompressible flow with viscosity nu and force f. Rows: Euler with nu equal to 0, Navier–Stokes with nu greater than 0. Columns: smooth forcing, no forcing. Euler with smooth forcing: checked, Alpöge–Buckmaster, force smooth up to the blowup time. Euler with no forcing: checked, OpenAI, smooth compactly supported data. Navier–Stokes with smooth forcing: checked, OpenAI, Clay alternatives C and D. Navier–Stokes with no forcing: open.](assets/ch00-blowup-table.png "The four cases on ℝ³. A check mark means finite-time blowup from smooth data, proved in Lean in this repository. The Boussinesq theorems of Part I are planar and sit outside the table.")

## What it means for a flow to blow up

::: plain
A fluid is described by its velocity at every point and time. The equations say how each small parcel accelerates. Blowup means that the equations, started from smooth data, produce a velocity or a velocity gradient that becomes infinite at a finite moment.
:::

The Navier–Stokes equations are Newton's second law for a small parcel of fluid. The parcel accelerates because of three things: pressure pushes it from high to low, viscosity drags it toward the speed of its neighbours, and an external force, if there is one, pushes it directly. Viscosity acts fastest on the smallest features, which is why it smooths things out. The fluid is {{c00.incompressible}}, so a parcel can change shape but never volume. The Euler equations are the same law with the viscosity removed. The Boussinesq equations add a temperature that the flow carries along and that pushes warm fluid up.

For smooth starting data, the equations have a smooth solution for at least a short time. The question is whether that solution can stop existing. {{c00.blowup}} means that some measure of the velocity, such as its largest value or its largest spatial rate of change, becomes infinite as time approaches a finite moment, even though everything was smooth and finite before.

A flow that produces infinite speed from smooth data marks a place where the equations stop describing real water and air, because they then let motion concentrate at ever smaller scales without limit. For the Navier–Stokes and Euler equations in two dimensions smooth solutions never break. In three, the question goes back to Leray in 1934, and before these results only partial ones were known.

The difference between two and three dimensions has a physical reason. In three dimensions a spinning tube of fluid can be stretched along its axis, and stretching makes it thinner and spin faster. In two dimensions there is no direction to stretch into, so the spin of each parcel can never grow on its own. A temperature changes that. Buoyancy turns a sideways temperature slope into spin, and the Boussinesq theorems use exactly this, in the plane. The two Euler theorems and the Navier–Stokes theorem live in three dimensions, and each finds its own way to feed the spin.

### Forcing and the Millennium problem

::: plain
A force could seem to make blowup easy: design any flow and let the force be whatever the equations then demand. The catch is that such a force is usually as singular as the flow. Every forced result in this book needs a force that stays smooth right through the blowup time, so that the breakdown is made by the fluid itself.
:::

Pick any smooth velocity field you like, and define the force to be whatever is needed to make the equations hold. The equations then hold by definition. If the velocity blows up, the force computed from it blows up too, and that is not allowed. The whole difficulty of a forced construction is to choose a flow that blows up while the force computed from it stays smooth through the moment of blowup.

The Clay Mathematics Institute lists the Navier–Stokes question as one of its Millennium problems. Fefferman's official statement [@fefferman_clay] asks for a proof of any one of four alternatives. Two of them, (A) and (B), would assert that smooth solutions always exist when there is no external force, one on all of space and one on a periodic box. The other two, (C) and (D), would assert breakdown: that there are smooth data and a smooth force, decaying or periodic as the statement specifies, for which no smooth solution exists for all time. Alternative (C) is posed on all of space, where the solution must also keep its {{c00.energy}} bounded, and (D) on the periodic box.

Clay's breakdown alternatives allow forcing. The Navier–Stokes theorem of OpenAI proves (C) and (D), with a force that is smooth, confined to a bounded region of space and time, and zero near the start. That is the kind of stirring the Clay statement allows, not a loophole: it steers the flow into a shape that then breaks. The result says nothing about whether an unforced flow can blow up from smooth data, which is the question behind (A) and (B), and that case is still open.

Euler is outside the prize problem. The Alpöge–Buckmaster Euler theorem allows a smooth force, as the Clay alternatives do for Navier–Stokes. The OpenAI Euler theorem has no force at all. For Euler without a force, blowup from smooth, compactly supported data on all of space had not been proved before. Earlier constructions needed data that were only partly smooth, or a boundary wall. [What is proved](#/chapter/what-is-proved) states the five results exactly, as the papers do and as Lean does.

## The Alpöge–Buckmaster flows

::: plain
Three theorems belong to this program. In each of them a fluid starts out smooth, is pushed by a smooth force, and still develops an infinitely steep gradient at a finite time. The force stays gentle the whole way.
:::

Two of the theorems are about the Boussinesq equations in the plane. There the temperature stays bounded but becomes infinitely steep. The third is about the Euler equations in three dimensions, whose spin becomes unbounded. A force from outside is allowed, but it must stay smooth, with every derivative bounded, right up to the blowup time. So the singularity has to come from the way the fluid moves.

### Warm fluid rises

::: plain
Warm fluid rises and cold fluid sinks. If the fluid is warmer on one side of a point than on the other, one side is pushed up and the other down, and the fluid at the point starts to turn.
:::

Warmer fluid to the right of a point spins the fluid there counterclockwise. A temperature that changes only with height makes no turn at all. It pushes whole horizontal slabs, and the pressure takes up the push.

Every field in the construction is odd: its value at the mirror point through the origin is minus its value at the original point. An odd velocity must vanish at the origin, which is its own mirror point, so the origin is a {{c00.stagnation-point}} and the fluid there never moves. Its spin changes at a rate equal to the buoyancy constant times the sideways slope of the temperature, plus whatever spin the force supplies. I think of this torque law as the one fact the whole construction is built around.

### A stripe that feeds on the slope

::: plain
Lay thin upright stripes of temperature over fluid that is warm below and cold above. Their sideways slope turns the fluid, the turning carries warm fluid up and cold fluid down beside them, and that deepens the stripes, so they grow exponentially. A slow stirring motion steers them and decides when the growth stops.
:::

Near the origin, the temperature left by earlier work looks like a straight slope, warm below. On it the construction plants very fine, nearly upright stripes at a tiny amplitude. The steeper the slope underneath, the faster they grow: for upright stripes the growth rate is the square root of the buoyancy constant times the slope.

The {{c00.stirrer}} steers the growth. It is a swirling flow, driven by the force, that near the origin turns the fluid like a rigid disc. Turning the old stripes by a small angle tilts their slope, and the tilted slope makes a torque of its own. That torque spins up a gentle shear, which turns the new stripes toward level and packs them closer together. Level stripes make no torque, so the growth stops.

When the new stripes first lie level, their fluid is still spinning and would carry them on past level. So the stirrer holds them a hair past level, where the torque runs backwards, for just as long as the spin needs to run down to zero. Finding that length for every start the proof needs is where the numerical work lies. At the landing the stripes are level, steep, warm below and still. The whole round is one {{c00.stage}}.

![An animation of stripes in a disc turning until they are level, beside plots of their amplitude, which gains about 44 digits, and of their angle.](assets/ch00-tilting-stripe.gif "One stage of the four-number model the proof reduces a stage to, with the stirrer's angle at 0.005, against the slow clock of the manoeuvre. The over tilt is shaded, and the stripe spacing is drawn fixed.")

An angle of 0.005 radians is under a third of a degree. By the end of the ramp the stripes are almost level and their amplitude has gained about 44 digits. The coast and the over tilt bring the spin down to zero, and the stripes are parked at slow time 3.4, packed about 715 times closer than they started.

### The staircase

::: plain
A parked stripe becomes the ground for the next, much finer stripe, which grows faster because the slope under it is steeper. Each round takes far less time than the one before, so infinitely many rounds fit before a fixed moment. At that moment the temperature gradient is infinite.
:::

A {{c00.parked-layer}} is the starting slope of the next stage. The next stripes are planted far finer, on a far steeper slope, so they grow much faster, and when they are parked the slope has jumped by a factor of at least ten billion. The proof records these heights as a staircase. At every time some point has a temperature gradient at least half the height of the current step.

With the buoyancy constant at 10⁵ and a first height of 1, the next heights are at least about 10²³, 10¹²⁴ and 10⁸⁸². Counting stages from 0, as the rest of the book does, stage 1 lasts at most about four thousandths of a unit of time and stage 2 at most 10⁻¹⁴. The lengths add up to a finite total, so the stages pile up at a fixed moment, the blowup time, and the heights, and with them the temperature gradient, go to infinity.

![Left: eight steps climbing on log log axes. Right: bars for the digits of each height and the zeros in each stage length.](assets/ch00-staircase.png "The staircase at buoyancy constant 10⁵, with every step as low and every stage as long as the proof allows. Left: digits of the height against digits of one over the time left before T*. Right: digits of each height and zeros after the decimal point in each stage length. Stage 0, at height 1, is not drawn.")

### A force that stays smooth

::: plain
The flow is designed first, and the force is the leftover that makes the designed flow obey the equations. The work is to show that this leftover stays smooth up to the blowup time, although the flow does not.
:::

Here each layer of stripes follows the equations very nearly, and the finer the stripes, the tinier their leftover in every derivative. The stirrer's push is part of the force too, and the total stays smooth right up to the blowup time. The solution is also the only one of its kind: any other reasonably smooth solution with the same start and force agrees with it while both exist. So the breakdown does not come from picking a bad solution.

### Swirl in a ring

::: plain
The same trick works for the Euler equations in three dimensions. In a ring of fluid that swirls around an axis, fluid that swirls faster is flung outward, just as warm fluid is pushed up. So swirl can play the part of temperature.
:::

Take a flow that looks the same from every angle around a vertical axis and swirls around it, and cut it with a half-plane that has the axis as its edge. In the cut the swirl is carried along as temperature is, and the distance from the axis plays height. Near a ring far from the axis the equations in the cut are the planar ones with small corrections from the curvature, and the staircase runs around a point of the cut, the node.

![Left: a ring around a vertical axis, cut by a half-plane. Right: the cut, with stripes in a disc around a node.](assets/ch00-ring.png "A schematic of the ring and the half-plane that cuts it. In the cut the distance from the axis plays height, and the parked stripes are cylinders around the axis on which the swirl is constant.")

The largest {{c00.vorticity}} of the three-dimensional flow becomes unbounded, fast enough that its integral over time is infinite. That is what a classical theorem of Beale, Kato and Majda requires of any smooth Euler flow that breaks down [@beale1984].

### A sine wave at rest

::: plain
The first two theorems say that some smooth start blows up. The third names its start: fluid at rest, with a temperature that is a single sine wave in the height, cut off far away. A smooth force again drives it to an infinite gradient at a finite time.
:::

Near the origin the sine wave is a straight slope, warm below, of any size at least 1, so the start already looks like a parked stripe. The buoyancy constant is 1, and the velocity is always the one its spin determines through the classical Biot-Savart law. The proof keeps a small ball around the origin on which the slope stays exactly straight, so the motion there obeys a small system solved in closed form.

This theorem also gives the first one. Its solution, at the smallest allowed size of the slope, is a smooth start that blows up at buoyancy constant 1, and multiplying the temperature by a fixed number turns it into a solution for any other buoyancy constant. The Lean library now proves the first theorem this way. The proof by the tower of stripes described above is kept beside it as a separate library.

## The OpenAI flows

::: plain
Two theorems belong to this program. A Navier–Stokes flow, stirred by a gentle force, reaches infinite speed at a finite time. An Euler flow with no force at all, started from a smooth velocity confined to a ball, reaches an infinite velocity gradient.
:::

![Two schematic timelines. Left: the Navier–Stokes speed is zero up to time 3/8 and grows without bound as t approaches 1. Right: the Euler velocity gradient at the origin jumps up at stage times accumulating at the lifespan T*.](assets/ch00-timelines.png "The two OpenAI theorems in time, schematic. Left: the Navier–Stokes flow is at rest until the force switches on, and its largest speed grows without bound as time approaches one. Right: the Euler flow gains a new wave packet at each stage, the stages end at times that pile up at a finite lifespan, and the gradient at the centre grows without bound along them.")

The numbers in both panels are for illustration only. What the picture gets right is the shape: one smooth approach to a single blowup time for Navier–Stokes, and a staircase of stages for Euler.

### A collapsing vortex column

::: plain
At the centre of the Navier–Stokes flow a thin spinning column of fluid shrinks onto a point. Fluid moving inward spins faster, as a skater does when she pulls in her arms, and that speed becomes infinite while the energy of the column goes to zero.
:::

Acceleration, transport, pressure and viscosity each become infinite at the singular point, and every part of the construction below is there to make one more piece of their sum cancel, so that the force left over stays smooth.

At the centre sits a slender vortex column spinning about a vertical axis. As the singular time approaches, the column shrinks toward a single point. Its radius shrinks like the square root of the time left, which is the rate at which viscosity spreads things out, so spinning and diffusion stay in balance. Its height shrinks a little more slowly, so the column gets ever more slender. Fluid spirals inward near the middle plane and leaves upward and downward along the axis, which is what incompressibility demands of fluid arriving at the axis.

A parcel moving inward keeps its angular momentum, so its swirl speed rises. In this flow the swirl speed grows slightly faster than one over the square root of the time left, and that is the speed that becomes infinite. The kinetic energy of the core still goes to zero, because the core's volume shrinks faster than the square of the speed grows. With the kind of exponent the proof uses, each factor of ten less time left multiplies the swirl speed by about 3.2 and divides the energy of the core by about 3. That is how the speed can be unbounded while the total energy stays bounded.

![A collapsing vortex core in the r z plane, with swirl speed as colour, meridional streamlines, and the core boundary shrinking toward the origin, beside the three scale laws on log axes with a moving marker.](assets/ch19-collapsing-core.png "The collapsing core, drawn in a vertical half plane through the axis. Colour is the swirl speed and the curves are the paths of fluid in that plane: inflow near the middle plane, outflow along the axis. The outline of the core shrinks toward the origin, faster across than along the axis. The anisotropy is exaggerated here so that it is visible.")

### The seam and the waves that close it

::: plain
The spinning core has to be joined to a slower flow outside, and the seam between them does not balance. Rings of small ripples are added there. Each ripple averages to zero, but together they carry momentum outward, exactly enough to pay for the imbalance.
:::

The core solves its equations to leading order, and so does the outer flow, but the seam between them, a ring-shaped band around the core, does not balance. Left alone, the missing push in that band is a force that blows up, which is exactly what is not allowed. The missing push has the form of a flux of momentum across cylinders around the axis: some angular momentum and some vertical momentum should be flowing outward through the band, and nothing in the smooth core flow carries it.

The idea of the paper is to let the fluid supply this push itself. Ripples added to a flow carry momentum from place to place, even though the fluid in them mostly moves back and forth. The construction adds rings of small, rapidly oscillating ripples in the band. Each ripple pattern averages to zero, but the products of its components do not, and these products form a momentum flux that is chosen to cancel the imbalance of the seam.

The products survive because of a sign rule. A parcel moving outward while spinning a little faster than its surroundings carries extra angular momentum outward. A parcel moving inward while spinning a little slower carries a deficit inward, which is the same as carrying extra outward. Both halves of one oscillation push angular momentum the same way, so the effect adds up instead of averaging out.

Each ripple starts exponentially small, grows by drawing energy from the shear of the spinning core, and then dies out as the shear packs its crests closer together and viscosity damps them. Two families of such pulses are needed, because the imbalance has two components, and they are laid on finer and finer scales as the core shrinks.

![Top: five wave patterns of increasing tilt and amplitude rising then falling. Bottom left: growth and damping rates crossing at the midpoint. Bottom right: a bell shaped envelope with peak one.](assets/ch19-pulse-envelope.png "One pulse over its lifetime. Top: the wave crests turn as the shear tilts them, and the amplitude rises and then falls. Bottom left: the growth rate falls and the viscous damping rises, and they cross at the midpoint. Bottom right: the resulting bell-shaped envelope, largest at the midpoint and very small at both ends.")

In the proof the pulses live much longer than in this picture, so they start and end far smaller than drawn, and switching a pulse on or off costs almost nothing.

### Correcting forever, then cutting off

::: plain
The core and the ripples still leave small errors. The proof removes them in an endless sequence of corrections, each smaller than the last, then cuts the whole construction off smoothly in space and time. A uniqueness argument shows that no well-behaved solution can avoid the breakdown.
:::

The proof removes the errors in an endless sequence of corrections. Each round cancels the current error and creates a smaller one, and the rounds are added up with smooth switches that turn each correction on only very close to the singular point. What is left is an error that shrinks faster than any power of the distance to the singular point, which is what "smooth through the singular time" requires.

The gain per round is tiny, a factor of about 0.997 in the numbers of [The Navier–Stokes proof in one pass](#/chapter/the-navier-stokes-proof-in-one-pass), but the proof never needs a fixed number of rounds, only that the improvement never stops. At any point away from the singular point the switches leave only finitely many rounds active, so the infinite sum is an ordinary finite sum there.

Far from the axis, the flow is a pure swirl that obeys the heat equation, needs no force, and settles down smoothly as the singular time approaches. That lets the whole construction be cut off smoothly outside a bounded region and before a starting time, with the cutoff producing only a smooth force.

A comparison argument then turns "I built one bad solution" into "no good solution exists". Two smooth solutions with the same force and the same start, both with finite energy, cannot drift apart: the energy of their difference starts at zero, and an energy estimate for the difference keeps it at zero. So any competitor with bounded energy would have to be the constructed flow, which has no smooth continuation past time one. That is alternative (C). Squeezing the compact construction into one cell of a periodic box and repeating it gives (D).

### An Euler flow with no force

::: plain
Without a force there is nothing to absorb an error, so the Euler flow is built as an infinite sequence of exact solutions. Each adds a small burst of ripples, a wave packet, that a shear amplifies until it becomes the shear for the next, much finer packet.
:::

The Navier–Stokes construction is approximate at every step and relies on the force to pay for what is left. The Euler flow must satisfy the equations exactly at every stage, so the paper builds it as an infinite sequence of exact solutions, each obtained from the last by adding one more wave packet. The proof then has to control how far the true solution drifts from each stage.

A wave packet is a small, localized patch of rapid oscillation, a short burst of ripples. Put it into a flow that shears, where neighbouring layers of fluid slide past each other. The shear carries the crests along and turns them, and the velocity gradient inside the packet grows along the way. With the right geometry, and with help from the gradients left behind by earlier stages, the growth is exponential for a while.

As in the Alpöge–Buckmaster constructions, all the flows are odd, so the velocity vanishes at the centre and every stage can be tracked at that one fixed point. At stage one, a packet sits at the centre inside a parent flow whose shear amplifies it. When its gradient has grown to a prescribed size, the packet's own shear becomes the shear that amplifies the next packet, which is placed at a much higher frequency and a much smaller scale. The child flow becomes the parent of the next stage.

![Left: striped fringes of a wave packet in the p, q plane, sheared and tilting as time runs, inside an elliptic envelope. Right: curves of the lengths of m and v and of their product against time.](assets/ch28-packet-shear.png "A wave packet carried by a pure shear. Left: the crests tilt toward the shear direction while the envelope is dragged along. Right: the frequency grows, the velocity amplitude stays of order one, and their product, the gradient, grows. A pure shear gives only this slow growth. The exponential growth in the proof comes from the older gradients underneath.")

### Small at the start, large at the end

Amplification separates a packet's size at time zero from the size of the gradient it produces later, and this is the step I find most surprising. Each packet has a high frequency, and a high-frequency ripple has large derivatives unless its amplitude is tiny. Amplification is what makes the amplitude tiny: a packet that must reach a given size after being amplified by a huge factor starts out that huge factor smaller. The scales are chosen so that, for every fixed number of derivatives, these starting sizes still shrink fast enough from stage to stage to add up to something finite. So the sum of all the packets at time zero converges in every measure of smoothness, and its limit is a single smooth velocity field, confined to a ball, with no singularity in it.

The stage times increase to a finite limit. The gradient at the centre at the end of each stage becomes arbitrarily large. The solution that starts from the limiting data cannot survive past the limit time, because a stability argument would force it to stay close to each stage's flow and inherit its exploding gradient. So its lifespan is finite. At the end of that lifespan its velocity gradient is unbounded, and the time integral of its largest vorticity is infinite, as the criterion of Beale, Kato and Majda says it must be.

The pressure has to be kept in check along the way: choosing each new packet only works if the pressure never curves upward too strongly, and the packets are shaped so that their large pressure contributions have the harmless sign.

## What Lean checks

::: plain
Every step of both programs is checked by Lean, a program that accepts a proof only when each step follows from the rules of logic. The statements sit in short separate files, and a second program, the Comparator, confirms that the long proofs prove exactly those statements.
:::

Both programs are written out in Lean and checked by its {{c00.kernel}}, on top of the Mathlib library. The Alpöge–Buckmaster proofs fill 2,006 files, 126 of them numerical certificates, and the OpenAI proofs 673 files for Navier–Stokes and 1,604 for Euler, with a small shared core. The package also keeps the original, longer proofs of a few steps as separate libraries. The largest is the first proof of the planar Boussinesq theorem, 961 files, 663 of them certificates. A formal proof is only as good as its statement, though. A Lean file can display a theorem that reads correctly and prove something else, for example because a definition was quietly weakened. The Comparator [@comparator] closes this gap. Each result has a short challenge file that imports only Mathlib and defines the derivatives, the equations and the kinds of solution from scratch, in a form meant to match the problem statement. The Navier–Stokes challenge is adapted from the Formal Conjectures project [@formal_conjectures]. The proof lives in a separate solution file that never imports the challenge. That separation is what let me rename and move a great deal of the development: none of it can change what is proved, because the challenge is compared term by term with what the solution file proves.

"The Comparator passes" means four things. The theorem in the solution has the same statement as the theorem in the challenge, after both are fully expanded into Lean's core language, and every definition mentioned in the statement is the same in both. The proof uses only Lean's three standard {{c00.axioms}}, which every Mathlib theorem about real numbers already uses, and in particular no unproved step. The proof is replayed by Lean's own kernel. And the two files are built and exported in a sandbox that may read the whole file system but write only to `/dev` and the build directory. All five challenges passed when the Comparator was last run. Several of the proofs have been shortened since then, and the Comparator has not been run again.

Some of the work is numerical, and the two programs use numbers differently. Some of the Alpöge–Buckmaster proofs, the one for the ring and the tower proof for the plane, need to know where a system of four changing numbers lands for a whole box of starting values, the turn of the new stripes, the spin of the old ones and the sizes of the new stripes' temperature and spin. Nobody can solve that system in closed form, so interval arithmetic in exact fractions proves it, and Lean's kernel checks every interval. The OpenAI proofs need a handful of explicit constants, such as a lower bound for one integral, and certify them by the same kind of exact arithmetic.

Two things are outside what the Comparator can check. First, whether a challenge file says what a mathematician means by the theorem is for a human reader to judge, and the files are short enough to read in full. [What is proved](#/chapter/what-is-proved) goes through them clause by clause. Second, the certificates rely on the kernel's arithmetic on whole numbers, which is trusted like the rest of the kernel. [Reading the Lean proof](#/chapter/reading-the-lean-proof) explains both.

## How to read the rest of the book

The opening part has two more chapters. [What is proved](#/chapter/what-is-proved) states the five results as their challenge files do, and [The two programs compared](#/chapter/the-two-programs-compared) puts the two approaches side by side: forcing against no forcing, the mechanism, the role of certificates and computer algebra, and what each takes from LeanPDE.

Part I, chapters 3 to 18, is the Alpöge–Buckmaster proofs. [How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) explains the mechanism, [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) lays out the construction, chapters 5 to 13 carry out the Boussinesq proof, chapters 14 to 16 lift it to the Euler ring in three dimensions, and chapters 17 and 18 prove the theorem from the sine wave at rest.

Part II, chapters 19 to 32, is the OpenAI proofs. [The physics of the blowup](#/chapter/the-physics-of-the-blowup) redoes the core, the seam and the pulses with numbers, [The Navier–Stokes proof in one pass](#/chapter/the-navier-stokes-proof-in-one-pass) lays out the five steps of the proof, chapters 21 to 26 carry them out, and chapter 27 proves (C) and (D). Chapters 28 to 32 are the Euler construction, from the amplification mechanism to the limit of the starting data and the final breakdown.

The closing part, [Reading the Lean proof](#/chapter/reading-the-lean-proof), covers the repository, the numerical certificates, the build, and how to run the Comparator yourself.

I computed every number in the worked examples. Where a proof does not fix a constant, I say so and pick one only to make the orders of magnitude visible.
