---
number: 2
slug: the-two-programs-compared
title: The two programs compared
summary: The Alpöge–Buckmaster and OpenAI programs side by side. What the force does in each, the mechanism that makes the gradient grow, how much of each proof is a computation and how the computation is certified, and what each takes from LeanPDE.
phases: [compare]
---

::: plain
Both programs build a flow that breaks, and both are checked in Lean down to three standard axioms. They differ in what the force is for, in the mechanism that drives the growth, and in how much of the proof is a computation that the kernel has to carry out.
:::

The two programs were developed apart and share no Lean code, except what both take from Mathlib, LeanPDE and SymLean [@symlean]. Their libraries do not import each other, and the book treats them in separate parts. Read side by side, they make different bets at almost every step. [Figure 2.1](#/chapter/the-two-programs-compared/figure-ch02-two-programs) lays the three constructions next to each other, one column for the Alpöge–Buckmaster program and one for each of the two OpenAI theorems.

![Three columns of five boxes joined by downward arrows. Alpöge–Buckmaster: odd fields pin the origin, one stage steered by the stirrer with certified windows, a tower of layers and a staircase of heights, a smooth leftover force, readouts and uniqueness. OpenAI Navier–Stokes: a collapsing vortex column, corrections to every order, momentum-carrying pulses, correction cycles summed with cutoffs, cutoff and uniqueness giving (C) and (D). OpenAI Euler: a wave packet on an odd parent flow, an exact solution per stage, amplification by the parent shear, the choice of scales and the iteration, the limiting datum with a finite lifespan.](assets/ch02-two-programs.png "The three constructions as flows of five steps, each box with the chapters that prove it. The notes at the bottom say what the Alpöge–Buckmaster column adds for its second and third theorems and what the force does in each OpenAI column.")

## Forcing and no forcing

::: plain
In the Alpöge–Buckmaster flows the force steers each stage, so it is part of the mechanism. In the OpenAI Navier–Stokes flow the force only absorbs what an approximate construction leaves over. The OpenAI Euler flow has no force, and pays for that by being exact at every stage.
:::

All three Alpöge–Buckmaster theorems apply a force, and the force has two jobs. The stirrer, a swirling flow near the origin, is driven by it, and the stirrer is what turns the old stripes and so decides when each new stripe stops growing and where it parks. The rest of the force is the leftover of the designed fields, which follow the equations very nearly. [A force that stays smooth](#/chapter/a-force-that-stays-smooth) shows that the sum stays smooth up to the blowup time. Without a force the stages could not be steered at all, and a theorem without one would need a different idea.

The OpenAI Navier–Stokes theorem also has a force, and it is also the leftover $R(u,p)$ of a designed flow. Here it does no steering. The collapsing vortex column needs no help to concentrate, and the force is there only because every step of the construction is approximate. The work of Part II's chapters 21 to 26 is to make this leftover smooth through the singular time, by correcting the flow to every order. The force vanishes near the start and outside a bounded region of space and time, which is what the Clay alternatives (C) and (D) allow.

The OpenAI Euler theorem has no force, so nothing can absorb an error. Each stage is an exact Euler solution, built from the previous one by adding a wave packet and then removing the whole remaining error. The difficulty moves from making a leftover smooth to proving stability: the solution from the limiting datum must stay close to every stage's flow long enough to inherit its growing gradient.

The three end statements reflect this. The Alpöge–Buckmaster solutions are unique in a Lipschitz class with a pressure-free weak form. The Navier–Stokes solution is unique among smooth solutions with bounded energy, which is what turns one bad solution into the nonexistence that (C) asks for. The Euler solution has a maximal lifespan in a Sobolev class where local existence holds, and that lifespan is finite.

## The mechanism

::: plain
The Alpöge–Buckmaster flows and the OpenAI Euler flow both grow in stages around a fixed point, each stage handing a steeper background to the next. The OpenAI Navier–Stokes flow is one self-similar profile that shrinks onto a point.
:::

[The story without equations](#/chapter/the-story-without-equations) tells each construction on its own. Side by side, the Alpöge–Buckmaster flows and the OpenAI Euler flow share a frame. Their fields are odd, so the origin is a stagnation point where every stage can be tracked, each stage hands a steeper background to the next, and the stage times pile up at the blowup time. They differ in what grows and why. In the Alpöge–Buckmaster flows a stripe of temperature, or of swirl in the ring, grows because buoyancy, or the flinging outward that stands in for it in the ring, turns its slope into spin, and the stirrer decides when it stops. The heights of the stages grow faster than any exponential. In the OpenAI Euler flow a wave packet's velocity gradient grows because the parent's shear turns its crests, and there is no temperature to feed it.

The OpenAI Navier–Stokes flow does not climb a staircase of growth. One self-similar vortex column shrinks onto a point, and its stages are correction cycles, each removing part of the error the previous ones left. The oscillatory pulses inside them grow and decay, and what matters is the momentum they carry across the seam around the core.

## Certificates and computer algebra

::: plain
Part of the Alpöge–Buckmaster program is a large computation: certificate files that trap the solutions of a small system of equations in narrow tubes, each checked by Lean's kernel. The OpenAI proofs certify only a handful of numbers. Both lean on two tactics of SymLean that turn calculus and bounds into checked proofs.
:::

The forced Euler proof and the original planar proof of the Boussinesq theorem reduce each stage to an ordinary differential equation in four numbers and need to know where its solutions land, uniformly over a box of starting values and parameters. No closed form is known. The proof traps every solution in a tube of polynomial faces with integer coefficients over $2^{60}$, and the kernel checks that the field crosses each face inward. In the default libraries the certificates fill 126 of the 441 modules under `BoussinesqBlowup`, and they account for 196 of its 206 steps of `decide +kernel` in [Figure 2.2](#/chapter/the-two-programs-compared/figure-ch02-tools). They are the certificates of the dressed windows on the first cell of the box of starting values, which the forced Euler proof reads. The original planar proof, kept beside the default one as the library `BoussinesqBlowupOriginal`, has 664 certificate modules with 1,333 such steps ([Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel)). The third theorem needs no certificate, since on its exactly affine core every constant is a letter with a proved range, and neither does the default proof of the first theorem, which is derived from the third.

The OpenAI proofs need a few explicit constants, such as $e^{1/5}<1.22140275817$ and a lower bound $0.6257391613$ for one integral. Six certificates in `Core/Numerics/CertifiedBounds.lean` prove them by interval arithmetic checked in the kernel: two calls of FloatLib's `interval` tactic and four calls of `cega`.

Both programs prove much of their explicit calculus with the tactics of SymLean, the computer algebra system that LeanPDE builds on. `cas` proves an identity, a derivative or an integral and leaves a proof term Lean checks, and `cega` proves a bound over a box of variables. The Alpöge–Buckmaster libraries call `cega` about twelve times as often as the OpenAI libraries, 463 calls against 37, and `cas` about 1.7 times as often, 1,126 calls against 655.

![Four panels of horizontal bars, one row per library: the steps decide +kernel, the calls of cas and of cega, and the import lines naming a LeanPDE or SymLean module, each bar labelled with its count.](assets/ch02-tools.png "Certificates, computer algebra, LeanPDE and SymLean in each library, counted in its source with comments removed. Blue bars are the three Alpöge–Buckmaster libraries, vermilion bars the three OpenAI libraries.")

## What each takes from LeanPDE

::: plain
Both programs build on LeanPDE, a Lean library for partial differential equations, at the same revision and on the same Mathlib, so one build serves both. They take different things from it.
:::

Both use LeanPDE [@leanpde] at the one revision that the package pins, and Mathlib [@mathlib] at `v4.35.0`. FloatLib [@floatlib] comes in through SymLean, and the interval enclosures of SymLean for the exponential, the logarithm, the square root and the trigonometric and hyperbolic functions are FloatLib's. The only direct import of FloatLib in either program is its `interval` tactic, in the OpenAI library `Core`.

The Alpöge–Buckmaster libraries import SymLean most, for `cas` and `cega`, then LeanPDE's partial derivatives, normed analysis and calculus. The planar analysis library Cm24 and the standard analysis in `BoussinesqBlowup/Lit`, potential theory and the Bogovskii operator among it, are proved from Mathlib, LeanPDE and SymLean.

The OpenAI libraries take, besides the tactics, LeanPDE's evolution and integration lemmas. Its Gronwall inequalities close the uniqueness argument on the torus and several energy bounds, a lemma on the derivative of a determinant keeps the Euler particle map volume preserving, its Picard iteration solves the tangent equation of the Navier–Stokes construction, and its parametric integrals are differentiated under joint smoothness. Four of the six certificates use SymLean's rational intervals and two FloatLib's `interval` tactic. [Reading the Lean proof](#/chapter/reading-the-lean-proof) follows these uses into the proofs that call them.
