/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes48
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 1920 to 1951 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `1920 ≤ a ≤ 1951`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `48` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds60`: the stored words of the 32 nodes.
* `periodNodeOk_node1920` to `periodNodeOk_node1951`: one node each.
* `periodNodeOk_block60`: the 32 nodes together.

## Relations

The test is `periodNodeOk` of `ExactCert/AuxSolve/PeriodCheck.lean`. The stored words come from
a computation in floating point that is not trusted: a word that is wrong fails the test.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-solve-period.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The stored words of the nodes `1920` to `1951`: four words of 64 bits a node, a node a line. -/
def periodBounds60 : List ℕ := [
  0x0000000000000000, 0x0000000000069c09, 0x00000000003f01b9, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a745, 0x00000000003effa1, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b8f0, 0x00000000003efd98, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ca56, 0x00000000003efb9b, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d3a3, 0x00000000003ef9ae, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d0ed, 0x00000000003ef7d7, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c4b9, 0x00000000003ef61d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b5eb, 0x00000000003ef485, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006aabc, 0x00000000003ef311, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a4b3, 0x00000000003ef1c2, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a0d8, 0x00000000003ef094, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069bc3, 0x00000000003eef83, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000695e9, 0x00000000003eee89, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069439, 0x00000000003eed9f, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069c1b, 0x00000000003eecbe, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ae07, 0x00000000003eebe4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c357, 0x00000000003eeb0d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d1bc, 0x00000000003eea3d, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d213, 0x00000000003ee975, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006c559, 0x00000000003ee8ba, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006b3d0, 0x00000000003ee810, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a6c4, 0x00000000003ee779, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a1d8, 0x00000000003ee6f4, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a146, 0x00000000003ee680, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000069e69, 0x00000000003ee61c, 0x00000000003ee1f4,
  0x0000000000000000, 0x00000000000696c2, 0x00000000003ee5c3, 0x00000000003ee1f4,
  0x0000000000000000, 0x0000000000068f54, 0x00000000003ee573, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006911a, 0x00000000003ee527, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006a116, 0x00000000003ee4dd, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006ba88, 0x00000000003ee494, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d095, 0x00000000003ee44c, 0x00000000003ee1f4,
  0x0000000000000000, 0x000000000006d6d2, 0x00000000003ee406, 0x00000000003ee1f4]

/-- The node `a = 1920` passes its test. -/
theorem periodNodeOk_node1920 : periodNodeOk periodBounds60 1920 = true := by
  cega

/-- The node `a = 1921` passes its test. -/
theorem periodNodeOk_node1921 : periodNodeOk periodBounds60 1921 = true := by
  cega

/-- The node `a = 1922` passes its test. -/
theorem periodNodeOk_node1922 : periodNodeOk periodBounds60 1922 = true := by
  cega

/-- The node `a = 1923` passes its test. -/
theorem periodNodeOk_node1923 : periodNodeOk periodBounds60 1923 = true := by
  cega

/-- The node `a = 1924` passes its test. -/
theorem periodNodeOk_node1924 : periodNodeOk periodBounds60 1924 = true := by
  cega

/-- The node `a = 1925` passes its test. -/
theorem periodNodeOk_node1925 : periodNodeOk periodBounds60 1925 = true := by
  cega

/-- The node `a = 1926` passes its test. -/
theorem periodNodeOk_node1926 : periodNodeOk periodBounds60 1926 = true := by
  cega

/-- The node `a = 1927` passes its test. -/
theorem periodNodeOk_node1927 : periodNodeOk periodBounds60 1927 = true := by
  cega

/-- The node `a = 1928` passes its test. -/
theorem periodNodeOk_node1928 : periodNodeOk periodBounds60 1928 = true := by
  cega

/-- The node `a = 1929` passes its test. -/
theorem periodNodeOk_node1929 : periodNodeOk periodBounds60 1929 = true := by
  cega

/-- The node `a = 1930` passes its test. -/
theorem periodNodeOk_node1930 : periodNodeOk periodBounds60 1930 = true := by
  cega

/-- The node `a = 1931` passes its test. -/
theorem periodNodeOk_node1931 : periodNodeOk periodBounds60 1931 = true := by
  cega

/-- The node `a = 1932` passes its test. -/
theorem periodNodeOk_node1932 : periodNodeOk periodBounds60 1932 = true := by
  cega

/-- The node `a = 1933` passes its test. -/
theorem periodNodeOk_node1933 : periodNodeOk periodBounds60 1933 = true := by
  cega

/-- The node `a = 1934` passes its test. -/
theorem periodNodeOk_node1934 : periodNodeOk periodBounds60 1934 = true := by
  cega

/-- The node `a = 1935` passes its test. -/
theorem periodNodeOk_node1935 : periodNodeOk periodBounds60 1935 = true := by
  cega

/-- The node `a = 1936` passes its test. -/
theorem periodNodeOk_node1936 : periodNodeOk periodBounds60 1936 = true := by
  cega

/-- The node `a = 1937` passes its test. -/
theorem periodNodeOk_node1937 : periodNodeOk periodBounds60 1937 = true := by
  cega

/-- The node `a = 1938` passes its test. -/
theorem periodNodeOk_node1938 : periodNodeOk periodBounds60 1938 = true := by
  cega

/-- The node `a = 1939` passes its test. -/
theorem periodNodeOk_node1939 : periodNodeOk periodBounds60 1939 = true := by
  cega

/-- The node `a = 1940` passes its test. -/
theorem periodNodeOk_node1940 : periodNodeOk periodBounds60 1940 = true := by
  cega

/-- The node `a = 1941` passes its test. -/
theorem periodNodeOk_node1941 : periodNodeOk periodBounds60 1941 = true := by
  cega

/-- The node `a = 1942` passes its test. -/
theorem periodNodeOk_node1942 : periodNodeOk periodBounds60 1942 = true := by
  cega

/-- The node `a = 1943` passes its test. -/
theorem periodNodeOk_node1943 : periodNodeOk periodBounds60 1943 = true := by
  cega

/-- The node `a = 1944` passes its test. -/
theorem periodNodeOk_node1944 : periodNodeOk periodBounds60 1944 = true := by
  cega

/-- The node `a = 1945` passes its test. -/
theorem periodNodeOk_node1945 : periodNodeOk periodBounds60 1945 = true := by
  cega

/-- The node `a = 1946` passes its test. -/
theorem periodNodeOk_node1946 : periodNodeOk periodBounds60 1946 = true := by
  cega

/-- The node `a = 1947` passes its test. -/
theorem periodNodeOk_node1947 : periodNodeOk periodBounds60 1947 = true := by
  cega

/-- The node `a = 1948` passes its test. -/
theorem periodNodeOk_node1948 : periodNodeOk periodBounds60 1948 = true := by
  cega

/-- The node `a = 1949` passes its test. -/
theorem periodNodeOk_node1949 : periodNodeOk periodBounds60 1949 = true := by
  cega

/-- The node `a = 1950` passes its test. -/
theorem periodNodeOk_node1950 : periodNodeOk periodBounds60 1950 = true := by
  cega

/-- The node `a = 1951` passes its test. -/
theorem periodNodeOk_node1951 : periodNodeOk periodBounds60 1951 = true := by
  cega

/-- The nodes `1920 ≤ a ≤ 1951` pass their tests. -/
theorem periodNodeOk_block60 (a : ℕ) (h₁ : 1920 ≤ a) (h₂ : a < 1952) :
    periodNodeOk periodBounds60 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node1920, periodNodeOk_node1921, periodNodeOk_node1922, periodNodeOk_node1923,
    periodNodeOk_node1924, periodNodeOk_node1925, periodNodeOk_node1926, periodNodeOk_node1927,
    periodNodeOk_node1928, periodNodeOk_node1929, periodNodeOk_node1930, periodNodeOk_node1931,
    periodNodeOk_node1932, periodNodeOk_node1933, periodNodeOk_node1934, periodNodeOk_node1935,
    periodNodeOk_node1936, periodNodeOk_node1937, periodNodeOk_node1938, periodNodeOk_node1939,
    periodNodeOk_node1940, periodNodeOk_node1941, periodNodeOk_node1942, periodNodeOk_node1943,
    periodNodeOk_node1944, periodNodeOk_node1945, periodNodeOk_node1946, periodNodeOk_node1947,
    periodNodeOk_node1948, periodNodeOk_node1949, periodNodeOk_node1950, periodNodeOk_node1951]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
