/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Questions.Answers

/-!
# The questions about the boundary blowup of Chen and Hou

## Motivation

The boundary blowup of level 6.5 (`Boussinesq.BoundaryBlowup.blowupFromBounds` in the half-plane,
`Euler.BoundaryBlowup.blowupFromBounds` in the cylinder) is proved from stated numerical bounds.
A reader asks four things about it: what Lean proves, what exactly is assumed, what the cylinder
adds, and how the proof goes. This module gives these questions the names that the tags of the
two libraries use.

## The idea

Each question is declared once, with the sentence that the page "What the boundary blowup
assumes" of the site shows for it. The outlines `BoussinesqBlowup.Boundary.Outline` and
`EulerBlowup.Boundary.Outline` tag the theorems that bear on each question with
`attribute [answers "bb-steps" : all] T` (`Questions.Answers`). The site builder checks that the
names and the sentences here are those of its own record, so the page and the Lean source cannot
drift apart unnoticed.

## Main results

This module proves no theorem. It declares four questions:

* `"bb-proved"`: what Lean proves about the boundary blowup.
* `"bb-assumed"`: what exactly is assumed.
* `"bb-euler"`: what the cylinder adds to the Boussinesq hypotheses.
* `"bb-steps"`: how the proof goes.

The names have a hyphen, so the commands and the tags write them as strings.

## Relations

Uses `Questions.Answers`. The tagged theorems are in `BoussinesqBlowup/Boundary/` and
`EulerBlowup/Boundary/`, and `scripts/BoundaryBlowupRelations.lean` writes the record of their
tags and of which tagged theorem uses which.

## What stays open

The list is the list of the page. A question that the page does not ask has no name here.
-/

register_question "bb-proved" "What does Lean prove about the boundary blowup?"

register_question "bb-assumed" "What exactly is assumed?"

register_question "bb-euler" "What does the cylinder add to the Boussinesq hypotheses?"

register_question "bb-steps" "How does the proof go?"
