/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0649
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5288` to `5295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5288` to `5295`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node5288` to `node5295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5288_first`, `_second` to `node5295_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `5288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5288 : ℕ :=
  consChunk 288 0x8000000000000009b439e5b0800000000000002a8d951cc37fffffffffffffaf2cdd541d <|
  consChunk 288 0x8000000000000006b61470a67ffffffffffffff5ed21636b7ffffffffffffff386a1b802 <|
  consChunk 288 0x7ffffffffffffffc2f7e32d8800000000000000486c32aea7ffffffffffffffa84eaa2c9 <|
  consChunk 288 0x8000000000000001fcd0e0f47ffffffffffffffe113301218000000000000004047c8dfe <|
  consChunk 288 0x7ffffffffffffffe76830d507ffffffffffffffe80d6b9548000000000000001f2e6e73e <|
  consChunk 288 0x7fffffffffffffff86f3a2068000000000000001cb4672188000000000000000012cf4fb <|
  consChunk 288 0x7fffffffffffffffbd8fac1380000000000000010ef069a97fffffffffffffff2024680b <|
  consChunk 288 0x7fffffffffffffff3cc11bde7fffffffffffffffc74508a37ffffffffffffffedd69ee06 <|
  consChunk 288 0x80000000000a494f37a65a7f800000000168650ba288a07e7ffffffffffffffff3c75104 <|
  consChunk 288 0x80000000000006727cadbb9c8000000000005df984d2f49980000000000038b5a8b513b2 <|
  consChunk 288 0x80000000000019a7b3e98e8180000000000003e3f7d2236480000000000015731b6f9c40 <|
  consChunk 288 0x80000000000002dac1b517e6800000000000008c9ad696148000000000000a3ec077fc87 <|
  consChunk 288 0x80000000000000421848b26f8000000000000035082957178000000000000011f5dd8e9f <|
  consChunk 288 0x8000000000000028b3a6d3a78000000000000002aac87bed80000000000000b9e369cbb8 <|
  consChunk 288 0x80000000000000248d82f060800000000000005c1efa80ed8000000000000006d59a2a86 <|
  consChunk 288 0x8000000000000008cb70a8338000000000000015bc6f0f35800000000000000f82bdf6d2 <|
  consChunk 288 0x80000000000000050a7df2ce8000000000000004432897e4800000000000002f61b438a0 <|
  0x800000000000bb75b8c4d5d18000000000004e85d9782ae680000000000000003c72e911

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5288` pass. -/
theorem node5288_first : firstCheck 5288 node5288 = true := by
  cega

/-- The fields `13` to `24` of the node `5288` pass. -/
theorem node5288_second : fieldsCheck 13 12 5288 node5288 = true := by
  cega

/-- The stored value of the node `5289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5289 : ℕ :=
  consChunk 288 0x80000000000000098eed91298000000000000029d2fb43bb7fffffffffffffb052fa3a61 <|
  consChunk 288 0x80000000000000069adb94947ffffffffffffff615a9ff207ffffffffffffff3bad10a77 <|
  consChunk 288 0x7ffffffffffffffc3e9bf4ec800000000000000474e4f7277ffffffffffffffa9ad5ebf0 <|
  consChunk 288 0x8000000000000001f4fab8287ffffffffffffffe188a762f8000000000000003f4baedfb <|
  consChunk 288 0x7ffffffffffffffe7c5c24967ffffffffffffffe873fac038000000000000001eb7ac241 <|
  consChunk 288 0x7fffffffffffffff886b55dd8000000000000001c40b6db7800000000000000000ddd2cf <|
  consChunk 288 0x7fffffffffffffffbee5d8b080000000000000010aedfcab7fffffffffffffff23ef000d <|
  consChunk 288 0x7fffffffffffffff3fe6a2c87fffffffffffffffc8867f6e7ffffffffffffffee1f72b6d <|
  consChunk 288 0x80000000000a321082321907800000000166080b0f078b257ffffffffffffffff3ba1c86 <|
  consChunk 288 0x80000000000006656b3213e48000000000005cba7975c6dc800000000000388e6401e08a <|
  consChunk 288 0x80000000000019888de2e9ec80000000000003cd722784f180000000000015186d0c442e <|
  consChunk 288 0x80000000000002cdf30a5c3d8000000000000089799a4ba48000000000000a1606dffae3 <|
  consChunk 288 0x8000000000000040c49c24f780000000000000334e5514da800000000000001163ab194d <|
  consChunk 288 0x80000000000000278cc562ce8000000000000002a9bd98a080000000000000b5cefdf478 <|
  consChunk 288 0x8000000000000023889237d9800000000000005ac34c35c4800000000000000693f4639a <|
  consChunk 288 0x8000000000000008c0f2d84880000000000000152173592f800000000000000f6f514356 <|
  consChunk 288 0x8000000000000004f4eafaff800000000000000441072600800000000000002e8bc46234 <|
  0x800000000000bb1d02811ab08000000000004e2e9938b11d80000000000000003c2d73a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5289` pass. -/
theorem node5289_first : firstCheck 5289 node5289 = true := by
  cega

/-- The fields `13` to `24` of the node `5289` pass. -/
theorem node5289_second : fieldsCheck 13 12 5289 node5289 = true := by
  cega

/-- The stored value of the node `5290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5290 : ℕ :=
  consChunk 288 0x800000000000000969aaff0b80000000000000291b49d0cf7fffffffffffffb1751e89d9 <|
  consChunk 288 0x80000000000000067fa76fab7ffffffffffffff63dfac7a37ffffffffffffff3ee940c23 <|
  consChunk 288 0x7ffffffffffffffc4dda5429800000000000000463301faf7ffffffffffffffab0c8017c <|
  consChunk 288 0x8000000000000001ed1a6a727ffffffffffffffe2009f6488000000000000003e4e84983 <|
  consChunk 288 0x7ffffffffffffffe825016e47ffffffffffffffe8d87e94a8000000000000001e3f3223f <|
  consChunk 288 0x7fffffffffffffff8a04af0e8000000000000001bcd49971800000000000000000a9649d <|
  consChunk 288 0x7fffffffffffffffc01fb51d800000000000000106d9a9857fffffffffffffff27a53522 <|
  consChunk 288 0x7fffffffffffffff430626a97fffffffffffffffc9abd5a47ffffffffffffffee6832f13 <|
  consChunk 288 0x80000000000a1b246e23e649800000000163af27b4ecfc017ffffffffffffffff3bf88f1 <|
  consChunk 288 0x80000000000006588a50b02c8000000000005b833953f21280000000000038660ed3b7cc <|
  consChunk 288 0x80000000000019693878394a80000000000003b7cc5e6e5b80000000000014c0859c0463 <|
  consChunk 288 0x80000000000002c1a3ef1ed98000000000000086769958a580000000000009eeaa673442 <|
  consChunk 288 0x800000000000003f7784ff3e8000000000000031aa5d5c898000000000000010d7f2df63 <|
  consChunk 288 0x80000000000000267183c7c88000000000000002a930219880000000000000b1e824042a <|
  consChunk 288 0x80000000000000229031e0ed80000000000000596d92bf8c8000000000000006570754c5 <|
  consChunk 288 0x8000000000000008b52d02a480000000000000148c7934a4800000000000000f5dbb01a9 <|
  consChunk 288 0x8000000000000004dfbcb61280000000000000043df9976b800000000000002dbbbfffe9 <|
  0x800000000000bac468aecfa58000000000004dd7c98db9cf80000000000000003be884fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5290` pass. -/
theorem node5290_first : firstCheck 5290 node5290 = true := by
  cega

/-- The fields `13` to `24` of the node `5290` pass. -/
theorem node5290_second : fieldsCheck 13 12 5290 node5290 = true := by
  cega

/-- The stored value of the node `5291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5291 : ℕ :=
  consChunk 288 0x80000000000000094423e23c8000000000000028661fce397fffffffffffffb293a62b7b <|
  consChunk 288 0x80000000000000066439e0627ffffffffffffff6665693867ffffffffffffff42234354a <|
  consChunk 288 0x7ffffffffffffffc5d6c1332800000000000000451902f157ffffffffffffffac6f80afe <|
  consChunk 288 0x8000000000000001e519a35b7ffffffffffffffe27d584588000000000000003d4d73aed <|
  consChunk 288 0x7ffffffffffffffe887932f37ffffffffffffffe93aedd6e8000000000000001dc30ebd0 <|
  consChunk 288 0x7fffffffffffffff8bd32de58000000000000001b59312d18000000000000000009b1c98 <|
  consChunk 288 0x7fffffffffffffffc1332cb6800000000000000102a15a647fffffffffffffff2b465c54 <|
  consChunk 288 0x7fffffffffffffff462479407fffffffffffffffcaaad9097ffffffffffffffeeb181888 <|
  consChunk 288 0x80000000000a049816efcace8000000001615a156e73e45a7ffffffffffffffff3e0276c <|
  consChunk 288 0x800000000000064c20108e608000000000005a5688dfc214800000000000383c87a4b5ba <|
  consChunk 288 0x8000000000001949795b5a3080000000000003a38a46bb59800000000000146ca9232498 <|
  consChunk 288 0x80000000000002b619be5f018000000000000083ad9dc49480000000000009c95c844e32 <|
  consChunk 288 0x800000000000003e2ff3281280000000000000302caae30680000000000000105853d69e <|
  consChunk 288 0x80000000000000256989f7568000000000000002a8296e5780000000000000ae49f6f4e3 <|
  consChunk 288 0x8000000000000021acf015ee80000000000000581ce21a16800000000000000621abf095 <|
  consChunk 288 0x8000000000000008a587516280000000000000140172d9a1800000000000000f4e706f90 <|
  consChunk 288 0x8000000000000004caf11c148000000000000004388c3d64800000000000002cf44fd9df <|
  0x800000000000ba6bfc5091398000000000004d8174deb1de80000000000000003ba412fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5291` pass. -/
theorem node5291_first : firstCheck 5291 node5291 = true := by
  cega

/-- The fields `13` to `24` of the node `5291` pass. -/
theorem node5291_second : fieldsCheck 13 12 5291 node5291 = true := by
  cega

/-- The stored value of the node `5292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5292 : ℕ :=
  consChunk 288 0x80000000000000091e3eaf498000000000000027b352079c7fffffffffffffb3aeba6138 <|
  consChunk 288 0x8000000000000006487e82c77ffffffffffffff68ed409fd7ffffffffffffff455cba4b1 <|
  consChunk 288 0x7ffffffffffffffc6d60fa1580000000000000043ffdb5e97ffffffffffffffadd7828fa <|
  consChunk 288 0x8000000000000001dcf1942e7ffffffffffffffe2ff810798000000000000003c478e4c3 <|
  consChunk 288 0x7ffffffffffffffe8edf8d7a7ffffffffffffffe99b4dc1b8000000000000001d42a1660 <|
  consChunk 288 0x7fffffffffffffff8ddcaf318000000000000001ae41ed2d800000000000000000b60957 <|
  consChunk 288 0x7fffffffffffffffc21d91f28000000000000000fe3f59ae7fffffffffffffff2ed299dc <|
  consChunk 288 0x7fffffffffffffff4943644d7fffffffffffffffcb80bd797ffffffffffffffeefb943ea <|
  consChunk 288 0x800000000009ee714b9081c980000000015f08a95bc031837ffffffffffffffff41e68e9 <|
  consChunk 288 0x800000000000064072c9e62b8000000000005935de6e77fe80000000000038120f2b3203 <|
  consChunk 288 0x800000000000192934e8f0268000000000000390fce7c3e7800000000000141d8daf6197 <|
  consChunk 288 0x80000000000002ab7bbbab10800000000000008135cdbec180000000000009a680ad73fa <|
  consChunk 288 0x800000000000003ced342d20800000000000002ee10ff2cf800000000000000fe98773c5 <|
  consChunk 288 0x800000000000002479f7c36f8000000000000002a62f0f8c80000000000000ab04adc706 <|
  consChunk 288 0x8000000000000020e460b0b78000000000000056d0892a068000000000000005f62d6edb <|
  consChunk 288 0x8000000000000008909cb48c800000000000001383069b20800000000000000f41aecd02 <|
  consChunk 288 0x8000000000000004b68630bf80000000000000043007ade5800000000000002c3710bdc4 <|
  0x800000000000ba13e8d38ce68000000000004d2bb9786f9680000000000000003b600440

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5292` pass. -/
theorem node5292_first : firstCheck 5292 node5292 = true := by
  cega

/-- The fields `13` to `24` of the node `5292` pass. -/
theorem node5292_second : fieldsCheck 13 12 5292 node5292 = true := by
  cega

/-- The stored value of the node `5293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5293 : ℕ :=
  consChunk 288 0x8000000000000008f81ab57a800000000000002702efb25d7fffffffffffffb4c64de359 <|
  consChunk 288 0x80000000000000062c8df6ff7ffffffffffffff6b75a24c17ffffffffffffff4894133e3 <|
  consChunk 288 0x7ffffffffffffffc7da3394380000000000000042e7f64b47ffffffffffffffaf4327dda <|
  consChunk 288 0x8000000000000001d4ac0db67ffffffffffffffe38619b108000000000000003b3df6d2d <|
  consChunk 288 0x7ffffffffffffffe9577a1547ffffffffffffffe9f9b2bab8000000000000001cbeb6779 <|
  consChunk 288 0x7fffffffffffffff90185f548000000000000001a6e6f9a6800000000000000000f44978 <|
  consChunk 288 0x7fffffffffffffffc2e41e768000000000000000f9bb4d687fffffffffffffff324ae9d4 <|
  consChunk 288 0x7fffffffffffffff4c61616d7fffffffffffffffcc32a42b7ffffffffffffffef462bf67 <|
  consChunk 288 0x800000000009d8ad373bed0880000000015cbae09d6fe5d07ffffffffffffffff4762ca0 <|
  consChunk 288 0x8000000000000635b65158e280000000000058210e1613d380000000000037e73021567c <|
  consChunk 288 0x800000000000190873bfb838800000000000038030bc88bd80000000000013d3339cda6b <|
  consChunk 288 0x80000000000002a1cb8a2380800000000000007f1d148f68800000000000098617e50fbb <|
  consChunk 288 0x800000000000003baef8663b800000000000002dccb47c53800000000000000f8e8f44ab <|
  consChunk 288 0x8000000000000023a41b13728000000000000002a38e723a80000000000000a81a8c226c <|
  consChunk 288 0x800000000000002038106de88000000000000055881190228000000000000005d628122c <|
  consChunk 288 0x800000000000000876aedc73800000000000001311c57640800000000000000f379a62e0 <|
  consChunk 288 0x8000000000000004a27a032a800000000000000424b39011800000000000002b840bb7df <|
  0x800000000000b9bc1a3993188000000000004cd68899ec9580000000000000003b1c620f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5293` pass. -/
theorem node5293_first : firstCheck 5293 node5293 = true := by
  cega

/-- The fields `13` to `24` of the node `5293` pass. -/
theorem node5293_second : fieldsCheck 13 12 5293 node5293 = true := by
  cega

/-- The stored value of the node `5294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5294 : ℕ :=
  consChunk 288 0x8000000000000008d207f2b98000000000000026553a8a3d7fffffffffffffb5da24afec <|
  consChunk 288 0x800000000000000610a770627ffffffffffffff6dfa6fb827ffffffffffffff4bc4f9b0e <|
  consChunk 288 0x7ffffffffffffffc8dfce9e080000000000000041d2819e27ffffffffffffffb0aeed9a9 <|
  consChunk 288 0x8000000000000001cc6103f37ffffffffffffffe40eb28c88000000000000003a33957af <|
  consChunk 288 0x7ffffffffffffffe9c252b057ffffffffffffffea563db5d8000000000000001c395404f <|
  consChunk 288 0x7fffffffffffffff9270da0080000000000000019f913dab800000000000000001486d42 <|
  consChunk 288 0x7fffffffffffffffc392be0a8000000000000000f52850017fffffffffffffff35b0f9e4 <|
  consChunk 288 0x7fffffffffffffff4f7a09027fffffffffffffffcccc6c6e7ffffffffffffffef90a5480 <|
  consChunk 288 0x800000000009c340e707223880000000015a70de64307e807ffffffffffffffff4ddb9be <|
  consChunk 288 0x800000000000062bf802856c80000000000057164b6ba1c480000000000037bc9346f121 <|
  consChunk 288 0x80000000000018e75fd16e048000000000000370e5befa93800000000000138cdf9a2794 <|
  consChunk 288 0x8000000000000298e2daa42a800000000000007d616423868000000000000967bc940097 <|
  consChunk 288 0x800000000000003a755049a1800000000000002ceb45d9e7800000000000000f471adb84 <|
  consChunk 288 0x8000000000000022e4b76cd98000000000000002a108154780000000000000a57e472a10 <|
  consChunk 288 0x800000000000001fa49eb7828000000000000054434675778000000000000005c17e6905 <|
  consChunk 288 0x80000000000000085960e6208000000000000012abcd826a800000000000000f3004da22 <|
  consChunk 288 0x80000000000000048ecaad77800000000000000417a17e4d800000000000002ad99da23a <|
  0x800000000000b9647a1171228000000000004c81d2b613fd80000000000000003ad9365a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5294` pass. -/
theorem node5294_first : firstCheck 5294 node5294 = true := by
  cega

/-- The fields `13` to `24` of the node `5294` pass. -/
theorem node5294_second : fieldsCheck 13 12 5294 node5294 = true := by
  cega

/-- The stored value of the node `5295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5295 : ℕ :=
  consChunk 288 0x8000000000000008ac748c4e8000000000000025aa943d2a7fffffffffffffb6e9e5b84b <|
  consChunk 288 0x8000000000000005f5220f917ffffffffffffff7075f412d7ffffffffffffff4ee95f766 <|
  consChunk 288 0x7ffffffffffffffc9e2461de80000000000000040c1258937ffffffffffffffb215fb412 <|
  consChunk 288 0x8000000000000001c43110257ffffffffffffffe495f9a8c800000000000000392c6d488 <|
  consChunk 288 0x7ffffffffffffffea2c1946f7ffffffffffffffeab116e1a8000000000000001bb543db1 <|
  consChunk 288 0x7fffffffffffffff94c8f76680000000000000019855743d800000000000000001a073c0 <|
  consChunk 288 0x7fffffffffffffffc4396c848000000000000000f0a098cd7fffffffffffffff3906dce4 <|
  consChunk 288 0x7fffffffffffffff52871e027fffffffffffffffcd5e14a37ffffffffffffffefda1e6bc <|
  consChunk 288 0x800000000009ae1b9610d4068000000001582ae1e702f80b7ffffffffffffffff547ea05 <|
  consChunk 288 0x8000000000000623163a36008000000000005612896f75a58000000000003792d627107f <|
  consChunk 288 0x80000000000018c63a4f138380000000000003629834c2d580000000000013493e3e4a08 <|
  consChunk 288 0x800000000000029078ee2565800000000000007becb64cd7800000000000094ab3e306a0 <|
  consChunk 288 0x800000000000003940a9bc84800000000000002c2d991567800000000000000f0e59a8fc <|
  consChunk 288 0x800000000000002234716e5480000000000000029f22935c80000000000000a3145ae92b <|
  consChunk 288 0x800000000000001f21bb6dc480000000000000530249e18e8000000000000005b53bc087 <|
  consChunk 288 0x80000000000000083af1ea3980000000000000124d264fd5800000000000000f2a101078 <|
  consChunk 288 0x80000000000000047b76548980000000000000040a28fd1f800000000000002a34e8e628 <|
  0x800000000000b90cfabd85d58000000000004c2d8db692e880000000000000003a9686dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5295` pass. -/
theorem node5295_first : firstCheck 5295 node5295 = true := by
  cega

/-- The fields `13` to `24` of the node `5295` pass. -/
theorem node5295_second : fieldsCheck 13 12 5295 node5295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
