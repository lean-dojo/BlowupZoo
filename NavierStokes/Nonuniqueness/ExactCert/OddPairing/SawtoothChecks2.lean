/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow -- shake: keep

/-!
# The stored sawtooth word sums are checked, points 2008 to 3011

## Motivation

Are the stored numbers of the points 2008 to 3011 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range2008` (one example): the points `2008` to `2015`.
* `sawtoothRow_range2016` (one example): the points `2016` to `2023`.
* `sawtoothRow_range2024` (one example): the points `2024` to `2031`.
* `sawtoothRow_range2032` (one example): the points `2032` to `2039`.
* `sawtoothRow_range2040` (one example): the points `2040` to `2047`.
* `sawtoothRow_range2048` (one example): the points `2048` to `2055`.
* `sawtoothRow_range2056` (one example): the points `2056` to `2063`.
* `sawtoothRow_range2064` (one example): the points `2064` to `2071`.
* `sawtoothRow_range2072` (one example): the points `2072` to `2079`.
* `sawtoothRow_range2080` (one example): the points `2080` to `2087`.
* `sawtoothRow_range2088` (one example): the points `2088` to `2095`.
* `sawtoothRow_range2096` (one example): the points `2096` to `2103`.
* `sawtoothRow_range2104` (one example): the points `2104` to `2111`.
* `sawtoothRow_range2112` (one example): the points `2112` to `2119`.
* `sawtoothRow_range2120` (one example): the points `2120` to `2127`.
* `sawtoothRow_range2128` (one example): the points `2128` to `2135`.
* `sawtoothRow_range2136` (one example): the points `2136` to `2143`.
* `sawtoothRow_range2144` (one example): the points `2144` to `2151`.
* `sawtoothRow_range2152` (one example): the points `2152` to `2159`.
* `sawtoothRow_range2160` (one example): the points `2160` to `2167`.
* `sawtoothRow_range2168` (one example): the points `2168` to `2175`.
* `sawtoothRow_range2176` (one example): the points `2176` to `2183`.
* `sawtoothRow_range2184` (one example): the points `2184` to `2191`.
* `sawtoothRow_range2192` (one example): the points `2192` to `2199`.
* `sawtoothRow_range2200` (one example): the points `2200` to `2207`.
* `sawtoothRow_range2208` (one example): the points `2208` to `2215`.
* `sawtoothRow_range2216` (one example): the points `2216` to `2223`.
* `sawtoothRow_range2224` (one example): the points `2224` to `2231`.
* `sawtoothRow_range2232` (one example): the points `2232` to `2239`.
* `sawtoothRow_range2240` (one example): the points `2240` to `2247`.
* `sawtoothRow_range2248` (one example): the points `2248` to `2255`.
* `sawtoothRow_range2256` (one example): the points `2256` to `2263`.
* `sawtoothRow_range2264` (one example): the points `2264` to `2271`.
* `sawtoothRow_range2272` (one example): the points `2272` to `2279`.
* `sawtoothRow_range2280` (one example): the points `2280` to `2287`.
* `sawtoothRow_range2288` (one example): the points `2288` to `2295`.
* `sawtoothRow_range2296` (one example): the points `2296` to `2303`.
* `sawtoothRow_range2304` (one example): the points `2304` to `2311`.
* `sawtoothRow_range2312` (one example): the points `2312` to `2319`.
* `sawtoothRow_range2320` (one example): the points `2320` to `2327`.
* `sawtoothRow_range2328` (one example): the points `2328` to `2335`.
* `sawtoothRow_range2336` (one example): the points `2336` to `2343`.
* `sawtoothRow_range2344` (one example): the points `2344` to `2351`.
* `sawtoothRow_range2352` (one example): the points `2352` to `2359`.
* `sawtoothRow_range2360` (one example): the points `2360` to `2367`.
* `sawtoothRow_range2368` (one example): the points `2368` to `2375`.
* `sawtoothRow_range2376` (one example): the points `2376` to `2383`.
* `sawtoothRow_range2384` (one example): the points `2384` to `2391`.
* `sawtoothRow_range2392` (one example): the points `2392` to `2399`.
* `sawtoothRow_range2400` (one example): the points `2400` to `2407`.
* `sawtoothRow_range2408` (one example): the points `2408` to `2415`.
* `sawtoothRow_range2416` (one example): the points `2416` to `2423`.
* `sawtoothRow_range2424` (one example): the points `2424` to `2431`.
* `sawtoothRow_range2432` (one example): the points `2432` to `2439`.
* `sawtoothRow_range2440` (one example): the points `2440` to `2447`.
* `sawtoothRow_range2448` (one example): the points `2448` to `2455`.
* `sawtoothRow_range2456` (one example): the points `2456` to `2463`.
* `sawtoothRow_range2464` (one example): the points `2464` to `2471`.
* `sawtoothRow_range2472` (one example): the points `2472` to `2479`.
* `sawtoothRow_range2480` (one example): the points `2480` to `2487`.
* `sawtoothRow_range2488` (one example): the points `2488` to `2495`.
* `sawtoothRow_range2496` (one example): the points `2496` to `2503`.
* `sawtoothRow_range2504` (one example): the points `2504` to `2511`.
* `sawtoothRow_range2512` (one example): the points `2512` to `2519`.
* `sawtoothRow_range2520` (one example): the points `2520` to `2527`.
* `sawtoothRow_range2528` (one example): the points `2528` to `2535`.
* `sawtoothRow_range2536` (one example): the points `2536` to `2543`.
* `sawtoothRow_range2544` (one example): the points `2544` to `2551`.
* `sawtoothRow_range2552` (one example): the points `2552` to `2559`.
* `sawtoothRow_range2560` (one example): the points `2560` to `2567`.
* `sawtoothRow_range2568` (one example): the points `2568` to `2575`.
* `sawtoothRow_range2576` (one example): the points `2576` to `2583`.
* `sawtoothRow_range2584` (one example): the points `2584` to `2591`.
* `sawtoothRow_range2592` (one example): the points `2592` to `2599`.
* `sawtoothRow_range2600` (one example): the points `2600` to `2607`.
* `sawtoothRow_range2608` (one example): the points `2608` to `2615`.
* `sawtoothRow_range2616` (one example): the points `2616` to `2623`.
* `sawtoothRow_range2624` (one example): the points `2624` to `2631`.
* `sawtoothRow_range2632` (one example): the points `2632` to `2639`.
* `sawtoothRow_range2640` (one example): the points `2640` to `2647`.
* `sawtoothRow_range2648` (one example): the points `2648` to `2655`.
* `sawtoothRow_range2656` (one example): the points `2656` to `2663`.
* `sawtoothRow_range2664` (one example): the points `2664` to `2671`.
* `sawtoothRow_range2672` (one example): the points `2672` to `2679`.
* `sawtoothRow_range2680` (one example): the points `2680` to `2687`.
* `sawtoothRow_range2688` (one example): the points `2688` to `2695`.
* `sawtoothRow_range2696` (one example): the points `2696` to `2703`.
* `sawtoothRow_range2704` (one example): the points `2704` to `2711`.
* `sawtoothRow_range2712` (one example): the points `2712` to `2719`.
* `sawtoothRow_range2720` (one example): the points `2720` to `2727`.
* `sawtoothRow_range2728` (one example): the points `2728` to `2735`.
* `sawtoothRow_range2736` (one example): the points `2736` to `2743`.
* `sawtoothRow_range2744` (one example): the points `2744` to `2751`.
* `sawtoothRow_range2752` (one example): the points `2752` to `2759`.
* `sawtoothRow_range2760` (one example): the points `2760` to `2767`.
* `sawtoothRow_range2768` (one example): the points `2768` to `2775`.
* `sawtoothRow_range2776` (one example): the points `2776` to `2783`.
* `sawtoothRow_range2784` (one example): the points `2784` to `2791`.
* `sawtoothRow_range2792` (one example): the points `2792` to `2799`.
* `sawtoothRow_range2800` (one example): the points `2800` to `2807`.
* `sawtoothRow_range2808` (one example): the points `2808` to `2815`.
* `sawtoothRow_range2816` (one example): the points `2816` to `2823`.
* `sawtoothRow_range2824` (one example): the points `2824` to `2831`.
* `sawtoothRow_range2832` (one example): the points `2832` to `2839`.
* `sawtoothRow_range2840` (one example): the points `2840` to `2847`.
* `sawtoothRow_range2848` (one example): the points `2848` to `2855`.
* `sawtoothRow_range2856` (one example): the points `2856` to `2863`.
* `sawtoothRow_range2864` (one example): the points `2864` to `2871`.
* `sawtoothRow_range2872` (one example): the points `2872` to `2879`.
* `sawtoothRow_range2880` (one example): the points `2880` to `2887`.
* `sawtoothRow_range2888` (one example): the points `2888` to `2895`.
* `sawtoothRow_range2896` (one example): the points `2896` to `2903`.
* `sawtoothRow_range2904` (one example): the points `2904` to `2911`.
* `sawtoothRow_range2912` (one example): the points `2912` to `2919`.
* `sawtoothRow_range2920` (one example): the points `2920` to `2927`.
* `sawtoothRow_range2928` (one example): the points `2928` to `2935`.
* `sawtoothRow_range2936` (one example): the points `2936` to `2943`.
* `sawtoothRow_range2944` (one example): the points `2944` to `2951`.
* `sawtoothRow_range2952` (one example): the points `2952` to `2959`.
* `sawtoothRow_range2960` (one example): the points `2960` to `2967`.
* `sawtoothRow_range2968` (one example): the points `2968` to `2975`.
* `sawtoothRow_range2976` (one example): the points `2976` to `2983`.
* `sawtoothRow_range2984` (one example): the points `2984` to `2991`.
* `sawtoothRow_range2992` (one example): the points `2992` to `2999`.
* `sawtoothRow_range3000` (one example): the points `3000` to `3007`.
* `sawtoothRow_range3008` (one example): the points `3008` to `3011`.
* `sawtoothRow_block2` (one example): the points `2008` to `3011` together.

## Relations

`sawtoothRowTest` (`SawtoothRow.lean`), `sawtoothTest` (`SawtoothPrograms.lean`);
`SawtoothAll.lean` joins the blocks. The weights of the quarter period are tested the same way
(`ExactCert/EigenResidual/PeriodWeights0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored numbers of the points `2008 ≤ m < 2016` are their sawtooth word sums. -/
theorem sawtoothRow_range2008 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2008 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2016 ≤ m < 2024` are their sawtooth word sums. -/
theorem sawtoothRow_range2016 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2016 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2024 ≤ m < 2032` are their sawtooth word sums. -/
theorem sawtoothRow_range2024 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2024 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2032 ≤ m < 2040` are their sawtooth word sums. -/
theorem sawtoothRow_range2032 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2032 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2040 ≤ m < 2048` are their sawtooth word sums. -/
theorem sawtoothRow_range2040 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2040 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2048 ≤ m < 2056` are their sawtooth word sums. -/
theorem sawtoothRow_range2048 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2048 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2056 ≤ m < 2064` are their sawtooth word sums. -/
theorem sawtoothRow_range2056 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2056 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2064 ≤ m < 2072` are their sawtooth word sums. -/
theorem sawtoothRow_range2064 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2064 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2072 ≤ m < 2080` are their sawtooth word sums. -/
theorem sawtoothRow_range2072 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2072 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2080 ≤ m < 2088` are their sawtooth word sums. -/
theorem sawtoothRow_range2080 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2080 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2088 ≤ m < 2096` are their sawtooth word sums. -/
theorem sawtoothRow_range2088 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2088 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2096 ≤ m < 2104` are their sawtooth word sums. -/
theorem sawtoothRow_range2096 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2096 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2104 ≤ m < 2112` are their sawtooth word sums. -/
theorem sawtoothRow_range2104 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2104 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2112 ≤ m < 2120` are their sawtooth word sums. -/
theorem sawtoothRow_range2112 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2112 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2120 ≤ m < 2128` are their sawtooth word sums. -/
theorem sawtoothRow_range2120 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2120 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2128 ≤ m < 2136` are their sawtooth word sums. -/
theorem sawtoothRow_range2128 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2128 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2136 ≤ m < 2144` are their sawtooth word sums. -/
theorem sawtoothRow_range2136 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2136 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2144 ≤ m < 2152` are their sawtooth word sums. -/
theorem sawtoothRow_range2144 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2144 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2152 ≤ m < 2160` are their sawtooth word sums. -/
theorem sawtoothRow_range2152 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2152 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2160 ≤ m < 2168` are their sawtooth word sums. -/
theorem sawtoothRow_range2160 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2160 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2168 ≤ m < 2176` are their sawtooth word sums. -/
theorem sawtoothRow_range2168 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2168 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2176 ≤ m < 2184` are their sawtooth word sums. -/
theorem sawtoothRow_range2176 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2176 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2184 ≤ m < 2192` are their sawtooth word sums. -/
theorem sawtoothRow_range2184 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2184 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2192 ≤ m < 2200` are their sawtooth word sums. -/
theorem sawtoothRow_range2192 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2192 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2200 ≤ m < 2208` are their sawtooth word sums. -/
theorem sawtoothRow_range2200 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2200 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2208 ≤ m < 2216` are their sawtooth word sums. -/
theorem sawtoothRow_range2208 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2208 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2216 ≤ m < 2224` are their sawtooth word sums. -/
theorem sawtoothRow_range2216 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2216 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2224 ≤ m < 2232` are their sawtooth word sums. -/
theorem sawtoothRow_range2224 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2224 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2232 ≤ m < 2240` are their sawtooth word sums. -/
theorem sawtoothRow_range2232 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2232 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2240 ≤ m < 2248` are their sawtooth word sums. -/
theorem sawtoothRow_range2240 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2240 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2248 ≤ m < 2256` are their sawtooth word sums. -/
theorem sawtoothRow_range2248 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2248 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2256 ≤ m < 2264` are their sawtooth word sums. -/
theorem sawtoothRow_range2256 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2256 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2264 ≤ m < 2272` are their sawtooth word sums. -/
theorem sawtoothRow_range2264 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2264 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2272 ≤ m < 2280` are their sawtooth word sums. -/
theorem sawtoothRow_range2272 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2272 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2280 ≤ m < 2288` are their sawtooth word sums. -/
theorem sawtoothRow_range2280 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2280 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2288 ≤ m < 2296` are their sawtooth word sums. -/
theorem sawtoothRow_range2288 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2288 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2296 ≤ m < 2304` are their sawtooth word sums. -/
theorem sawtoothRow_range2296 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2296 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2304 ≤ m < 2312` are their sawtooth word sums. -/
theorem sawtoothRow_range2304 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2304 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2312 ≤ m < 2320` are their sawtooth word sums. -/
theorem sawtoothRow_range2312 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2312 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2320 ≤ m < 2328` are their sawtooth word sums. -/
theorem sawtoothRow_range2320 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2320 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2328 ≤ m < 2336` are their sawtooth word sums. -/
theorem sawtoothRow_range2328 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2328 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2336 ≤ m < 2344` are their sawtooth word sums. -/
theorem sawtoothRow_range2336 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2336 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2344 ≤ m < 2352` are their sawtooth word sums. -/
theorem sawtoothRow_range2344 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2344 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2352 ≤ m < 2360` are their sawtooth word sums. -/
theorem sawtoothRow_range2352 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2352 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2360 ≤ m < 2368` are their sawtooth word sums. -/
theorem sawtoothRow_range2360 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2360 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2368 ≤ m < 2376` are their sawtooth word sums. -/
theorem sawtoothRow_range2368 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2368 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2376 ≤ m < 2384` are their sawtooth word sums. -/
theorem sawtoothRow_range2376 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2376 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2384 ≤ m < 2392` are their sawtooth word sums. -/
theorem sawtoothRow_range2384 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2384 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2392 ≤ m < 2400` are their sawtooth word sums. -/
theorem sawtoothRow_range2392 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2392 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2400 ≤ m < 2408` are their sawtooth word sums. -/
theorem sawtoothRow_range2400 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2400 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2408 ≤ m < 2416` are their sawtooth word sums. -/
theorem sawtoothRow_range2408 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2408 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2416 ≤ m < 2424` are their sawtooth word sums. -/
theorem sawtoothRow_range2416 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2416 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2424 ≤ m < 2432` are their sawtooth word sums. -/
theorem sawtoothRow_range2424 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2424 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2432 ≤ m < 2440` are their sawtooth word sums. -/
theorem sawtoothRow_range2432 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2432 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2440 ≤ m < 2448` are their sawtooth word sums. -/
theorem sawtoothRow_range2440 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2440 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2448 ≤ m < 2456` are their sawtooth word sums. -/
theorem sawtoothRow_range2448 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2448 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2456 ≤ m < 2464` are their sawtooth word sums. -/
theorem sawtoothRow_range2456 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2456 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2464 ≤ m < 2472` are their sawtooth word sums. -/
theorem sawtoothRow_range2464 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2464 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2472 ≤ m < 2480` are their sawtooth word sums. -/
theorem sawtoothRow_range2472 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2472 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2480 ≤ m < 2488` are their sawtooth word sums. -/
theorem sawtoothRow_range2480 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2480 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2488 ≤ m < 2496` are their sawtooth word sums. -/
theorem sawtoothRow_range2488 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2488 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2496 ≤ m < 2504` are their sawtooth word sums. -/
theorem sawtoothRow_range2496 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2496 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2504 ≤ m < 2512` are their sawtooth word sums. -/
theorem sawtoothRow_range2504 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2504 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2512 ≤ m < 2520` are their sawtooth word sums. -/
theorem sawtoothRow_range2512 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2512 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2520 ≤ m < 2528` are their sawtooth word sums. -/
theorem sawtoothRow_range2520 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2520 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2528 ≤ m < 2536` are their sawtooth word sums. -/
theorem sawtoothRow_range2528 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2528 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2536 ≤ m < 2544` are their sawtooth word sums. -/
theorem sawtoothRow_range2536 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2536 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2544 ≤ m < 2552` are their sawtooth word sums. -/
theorem sawtoothRow_range2544 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2544 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2552 ≤ m < 2560` are their sawtooth word sums. -/
theorem sawtoothRow_range2552 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2552 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2560 ≤ m < 2568` are their sawtooth word sums. -/
theorem sawtoothRow_range2560 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2560 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2568 ≤ m < 2576` are their sawtooth word sums. -/
theorem sawtoothRow_range2568 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2568 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2576 ≤ m < 2584` are their sawtooth word sums. -/
theorem sawtoothRow_range2576 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2576 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2584 ≤ m < 2592` are their sawtooth word sums. -/
theorem sawtoothRow_range2584 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2584 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2592 ≤ m < 2600` are their sawtooth word sums. -/
theorem sawtoothRow_range2592 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2592 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2600 ≤ m < 2608` are their sawtooth word sums. -/
theorem sawtoothRow_range2600 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2600 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2608 ≤ m < 2616` are their sawtooth word sums. -/
theorem sawtoothRow_range2608 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2608 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2616 ≤ m < 2624` are their sawtooth word sums. -/
theorem sawtoothRow_range2616 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2616 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2624 ≤ m < 2632` are their sawtooth word sums. -/
theorem sawtoothRow_range2624 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2624 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2632 ≤ m < 2640` are their sawtooth word sums. -/
theorem sawtoothRow_range2632 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2632 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2640 ≤ m < 2648` are their sawtooth word sums. -/
theorem sawtoothRow_range2640 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2640 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2648 ≤ m < 2656` are their sawtooth word sums. -/
theorem sawtoothRow_range2648 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2648 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2656 ≤ m < 2664` are their sawtooth word sums. -/
theorem sawtoothRow_range2656 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2656 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2664 ≤ m < 2672` are their sawtooth word sums. -/
theorem sawtoothRow_range2664 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2664 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2672 ≤ m < 2680` are their sawtooth word sums. -/
theorem sawtoothRow_range2672 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2672 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2680 ≤ m < 2688` are their sawtooth word sums. -/
theorem sawtoothRow_range2680 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2680 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2688 ≤ m < 2696` are their sawtooth word sums. -/
theorem sawtoothRow_range2688 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2688 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2696 ≤ m < 2704` are their sawtooth word sums. -/
theorem sawtoothRow_range2696 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2696 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2704 ≤ m < 2712` are their sawtooth word sums. -/
theorem sawtoothRow_range2704 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2704 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2712 ≤ m < 2720` are their sawtooth word sums. -/
theorem sawtoothRow_range2712 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2712 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2720 ≤ m < 2728` are their sawtooth word sums. -/
theorem sawtoothRow_range2720 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2720 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2728 ≤ m < 2736` are their sawtooth word sums. -/
theorem sawtoothRow_range2728 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2728 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2736 ≤ m < 2744` are their sawtooth word sums. -/
theorem sawtoothRow_range2736 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2736 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2744 ≤ m < 2752` are their sawtooth word sums. -/
theorem sawtoothRow_range2744 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2744 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2752 ≤ m < 2760` are their sawtooth word sums. -/
theorem sawtoothRow_range2752 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2752 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2760 ≤ m < 2768` are their sawtooth word sums. -/
theorem sawtoothRow_range2760 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2760 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2768 ≤ m < 2776` are their sawtooth word sums. -/
theorem sawtoothRow_range2768 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2768 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2776 ≤ m < 2784` are their sawtooth word sums. -/
theorem sawtoothRow_range2776 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2776 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2784 ≤ m < 2792` are their sawtooth word sums. -/
theorem sawtoothRow_range2784 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2784 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2792 ≤ m < 2800` are their sawtooth word sums. -/
theorem sawtoothRow_range2792 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2792 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2800 ≤ m < 2808` are their sawtooth word sums. -/
theorem sawtoothRow_range2800 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2800 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2808 ≤ m < 2816` are their sawtooth word sums. -/
theorem sawtoothRow_range2808 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2808 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2816 ≤ m < 2824` are their sawtooth word sums. -/
theorem sawtoothRow_range2816 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2816 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2824 ≤ m < 2832` are their sawtooth word sums. -/
theorem sawtoothRow_range2824 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2824 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2832 ≤ m < 2840` are their sawtooth word sums. -/
theorem sawtoothRow_range2832 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2832 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2840 ≤ m < 2848` are their sawtooth word sums. -/
theorem sawtoothRow_range2840 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2840 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2848 ≤ m < 2856` are their sawtooth word sums. -/
theorem sawtoothRow_range2848 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2848 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2856 ≤ m < 2864` are their sawtooth word sums. -/
theorem sawtoothRow_range2856 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2856 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2864 ≤ m < 2872` are their sawtooth word sums. -/
theorem sawtoothRow_range2864 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2864 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2872 ≤ m < 2880` are their sawtooth word sums. -/
theorem sawtoothRow_range2872 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2872 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2880 ≤ m < 2888` are their sawtooth word sums. -/
theorem sawtoothRow_range2880 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2880 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2888 ≤ m < 2896` are their sawtooth word sums. -/
theorem sawtoothRow_range2888 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2888 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2896 ≤ m < 2904` are their sawtooth word sums. -/
theorem sawtoothRow_range2896 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2896 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2904 ≤ m < 2912` are their sawtooth word sums. -/
theorem sawtoothRow_range2904 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2904 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2912 ≤ m < 2920` are their sawtooth word sums. -/
theorem sawtoothRow_range2912 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2912 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2920 ≤ m < 2928` are their sawtooth word sums. -/
theorem sawtoothRow_range2920 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2920 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2928 ≤ m < 2936` are their sawtooth word sums. -/
theorem sawtoothRow_range2928 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2928 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2936 ≤ m < 2944` are their sawtooth word sums. -/
theorem sawtoothRow_range2936 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2936 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2944 ≤ m < 2952` are their sawtooth word sums. -/
theorem sawtoothRow_range2944 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2944 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2952 ≤ m < 2960` are their sawtooth word sums. -/
theorem sawtoothRow_range2952 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2952 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2960 ≤ m < 2968` are their sawtooth word sums. -/
theorem sawtoothRow_range2960 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2960 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2968 ≤ m < 2976` are their sawtooth word sums. -/
theorem sawtoothRow_range2968 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2968 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2976 ≤ m < 2984` are their sawtooth word sums. -/
theorem sawtoothRow_range2976 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2976 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2984 ≤ m < 2992` are their sawtooth word sums. -/
theorem sawtoothRow_range2984 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2984 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2992 ≤ m < 3000` are their sawtooth word sums. -/
theorem sawtoothRow_range2992 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2992 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3000 ≤ m < 3008` are their sawtooth word sums. -/
theorem sawtoothRow_range3000 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3000 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `3008 ≤ m < 3012` are their sawtooth word sums. -/
theorem sawtoothRow_range3008 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 3008 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2008 ≤ m < 3012` are their sawtooth word sums. -/
theorem sawtoothRow_block2 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2008 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 16 := rangeAll_append sawtoothRow_range2008 sawtoothRow_range2016
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2024 16 := rangeAll_append sawtoothRow_range2024 sawtoothRow_range2032
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2040 16 := rangeAll_append sawtoothRow_range2040 sawtoothRow_range2048
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2056 16 := rangeAll_append sawtoothRow_range2056 sawtoothRow_range2064
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2072 16 := rangeAll_append sawtoothRow_range2072 sawtoothRow_range2080
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2088 16 := rangeAll_append sawtoothRow_range2088 sawtoothRow_range2096
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2104 16 := rangeAll_append sawtoothRow_range2104 sawtoothRow_range2112
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2120 16 := rangeAll_append sawtoothRow_range2120 sawtoothRow_range2128
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2136 16 := rangeAll_append sawtoothRow_range2136 sawtoothRow_range2144
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2152 16 := rangeAll_append sawtoothRow_range2152 sawtoothRow_range2160
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2168 16 := rangeAll_append sawtoothRow_range2168 sawtoothRow_range2176
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2184 16 := rangeAll_append sawtoothRow_range2184 sawtoothRow_range2192
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2200 16 := rangeAll_append sawtoothRow_range2200 sawtoothRow_range2208
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2216 16 := rangeAll_append sawtoothRow_range2216 sawtoothRow_range2224
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2232 16 := rangeAll_append sawtoothRow_range2232 sawtoothRow_range2240
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2248 16 := rangeAll_append sawtoothRow_range2248 sawtoothRow_range2256
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2264 16 := rangeAll_append sawtoothRow_range2264 sawtoothRow_range2272
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2280 16 := rangeAll_append sawtoothRow_range2280 sawtoothRow_range2288
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2296 16 := rangeAll_append sawtoothRow_range2296 sawtoothRow_range2304
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2312 16 := rangeAll_append sawtoothRow_range2312 sawtoothRow_range2320
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2328 16 := rangeAll_append sawtoothRow_range2328 sawtoothRow_range2336
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2344 16 := rangeAll_append sawtoothRow_range2344 sawtoothRow_range2352
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2360 16 := rangeAll_append sawtoothRow_range2360 sawtoothRow_range2368
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2376 16 := rangeAll_append sawtoothRow_range2376 sawtoothRow_range2384
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2392 16 := rangeAll_append sawtoothRow_range2392 sawtoothRow_range2400
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2408 16 := rangeAll_append sawtoothRow_range2408 sawtoothRow_range2416
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2424 16 := rangeAll_append sawtoothRow_range2424 sawtoothRow_range2432
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2440 16 := rangeAll_append sawtoothRow_range2440 sawtoothRow_range2448
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2456 16 := rangeAll_append sawtoothRow_range2456 sawtoothRow_range2464
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2472 16 := rangeAll_append sawtoothRow_range2472 sawtoothRow_range2480
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2488 16 := rangeAll_append sawtoothRow_range2488 sawtoothRow_range2496
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2504 16 := rangeAll_append sawtoothRow_range2504 sawtoothRow_range2512
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 16 := rangeAll_append sawtoothRow_range2520 sawtoothRow_range2528
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2536 16 := rangeAll_append sawtoothRow_range2536 sawtoothRow_range2544
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2552 16 := rangeAll_append sawtoothRow_range2552 sawtoothRow_range2560
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2568 16 := rangeAll_append sawtoothRow_range2568 sawtoothRow_range2576
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2584 16 := rangeAll_append sawtoothRow_range2584 sawtoothRow_range2592
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2600 16 := rangeAll_append sawtoothRow_range2600 sawtoothRow_range2608
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2616 16 := rangeAll_append sawtoothRow_range2616 sawtoothRow_range2624
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2632 16 := rangeAll_append sawtoothRow_range2632 sawtoothRow_range2640
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2648 16 := rangeAll_append sawtoothRow_range2648 sawtoothRow_range2656
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2664 16 := rangeAll_append sawtoothRow_range2664 sawtoothRow_range2672
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2680 16 := rangeAll_append sawtoothRow_range2680 sawtoothRow_range2688
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2696 16 := rangeAll_append sawtoothRow_range2696 sawtoothRow_range2704
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2712 16 := rangeAll_append sawtoothRow_range2712 sawtoothRow_range2720
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2728 16 := rangeAll_append sawtoothRow_range2728 sawtoothRow_range2736
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2744 16 := rangeAll_append sawtoothRow_range2744 sawtoothRow_range2752
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2760 16 := rangeAll_append sawtoothRow_range2760 sawtoothRow_range2768
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2776 16 := rangeAll_append sawtoothRow_range2776 sawtoothRow_range2784
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2792 16 := rangeAll_append sawtoothRow_range2792 sawtoothRow_range2800
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2808 16 := rangeAll_append sawtoothRow_range2808 sawtoothRow_range2816
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2824 16 := rangeAll_append sawtoothRow_range2824 sawtoothRow_range2832
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2840 16 := rangeAll_append sawtoothRow_range2840 sawtoothRow_range2848
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2856 16 := rangeAll_append sawtoothRow_range2856 sawtoothRow_range2864
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2872 16 := rangeAll_append sawtoothRow_range2872 sawtoothRow_range2880
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2888 16 := rangeAll_append sawtoothRow_range2888 sawtoothRow_range2896
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2904 16 := rangeAll_append sawtoothRow_range2904 sawtoothRow_range2912
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2920 16 := rangeAll_append sawtoothRow_range2920 sawtoothRow_range2928
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2936 16 := rangeAll_append sawtoothRow_range2936 sawtoothRow_range2944
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2952 16 := rangeAll_append sawtoothRow_range2952 sawtoothRow_range2960
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2968 16 := rangeAll_append sawtoothRow_range2968 sawtoothRow_range2976
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2984 16 := rangeAll_append sawtoothRow_range2984 sawtoothRow_range2992
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      3000 12 := rangeAll_append sawtoothRow_range3000 sawtoothRow_range3008
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2040 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2072 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2104 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2136 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2168 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2200 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2232 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2264 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2296 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2328 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2360 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2392 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2424 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2456 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2488 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2552 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2584 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2616 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2648 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2680 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2712 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2744 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2776 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2808 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2840 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2872 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2904 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2936 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2968 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2072 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2136 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2200 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2264 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2328 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2392 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2456 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2584 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2648 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2712 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2776 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2840 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2904 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2968 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2136 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2264 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2392 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2648 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2776 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2904 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2264 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2776 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2520 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      2008 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
