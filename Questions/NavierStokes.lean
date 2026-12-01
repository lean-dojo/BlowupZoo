/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Questions.Answers

/-!
# The questions about the forced Navier–Stokes blowup

## Motivation

The forced Navier–Stokes blowup of level 7 (`NavierStokesR3.breakdown`) raises questions of one
kind: what happens when one thing is changed. Six of them come from a discussion with
Thomas Y. Hou, and a seventh asks how far the theorem is from a blowup without a force. The
libraries under `NavierStokes/` answer parts of them. This module gives the questions the names
that the tags of those libraries use.

## The idea

Each question is declared once, with the sentence that the page "What changes the blowup" of the
site shows for it. A theorem that bears on a question carries the tag `@[answers q : scope]`
(`Questions.Answers`). The site builder checks that the names and the sentences here are those of
its own record, so the page and the Lean source cannot drift apart unnoticed.

## Main results

This module proves no theorem. It declares seven questions:

* `perturbation` (Hou's first question): a small change of the force or of the start.
* `force` (the second): where the blowup needs the force.
* `analytic` (the third): a real-analytic force.
* `truncation` (the fourth): the construction cut after finitely many steps.
* `zoom` (the fifth): what a symmetric simulation that zooms in has to resolve.
* `precision` (the sixth): the digits that a computation needs.
* `unforced`: how far the forced blowup is from a blowup without a force.

## Relations

Uses `Questions.Answers`. The tagged theorems are in `NavierStokes/Robustness/`,
`NavierStokes/Quantitative/`, `NavierStokes/Relax/`, `NavierStokes/LeiRen/`,
`NavierStokes/Regularity/`, `NavierStokes/ForceCurl/`, `NavierStokes/Hypo/`,
`NavierStokes/Experiments/`, `NavierStokes/AnalyticForce/`, `NavierStokes/Precision/` and
`NavierStokes/SelfSimilar/`.

## What stays open

The list is the list of the page. A question that the page does not ask has no name here.
-/

register_question perturbation
  "If the force or the starting velocity is changed a little, does the fluid still blow up?"

register_question force "Where does the blowup need the force, and can the force be removed?"

register_question analytic "Could this blowup be built with a real-analytic force?"

register_question truncation
  "If the construction is cut off after finitely many steps, what is left of the blowup and of \
  the force?"

register_question zoom
  "What would a simulation that keeps the symmetry and zooms into the blowup have to resolve?"

register_question precision
  "How many digits would a computation need to see the waves beside the vortex?"

register_question unforced
  "How far is this forced blowup from a blowup without a force, and what must be given up to get \
  one?"
