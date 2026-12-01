/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0318
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2640` to `2647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2640` to `2647`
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

* `node2640` to `node2647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2640_first`, `_second` to `node2647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2640 : ℕ :=
  consChunk 288 0x7fffffffffffffd7cd75a5aa7fffffffffffffb53c906fd28000000000000018da49af32 <|
  consChunk 288 0x7fffffffffffffe9f65f8e1a8000000000000017195577bd80000000000000222005ec35 <|
  consChunk 288 0x800000000000000d30711e6c7ffffffffffffff85ef6fe5c800000000000000d595d184f <|
  consChunk 288 0x7ffffffffffffffc8a0a1dfd8000000000000007f7832a177ffffffffffffff7684d0152 <|
  consChunk 288 0x80000000000000057f4a189e8000000000000003c4dfcc997ffffffffffffffb6b3dc939 <|
  consChunk 288 0x80000000000000015b77cbb87ffffffffffffffc26e41b177fffffffffffffff6989f072 <|
  consChunk 288 0x8000000000000000d490a44f7ffffffffffffffcbc955f138000000000000002b75b0a90 <|
  consChunk 288 0x80000000000000025fcddcb5800000000000000063dea7888000000000000002af641926 <|
  consChunk 288 0x800000000083a58fe57e336f8000000000d02d77f61782ac7ffffffffffffffffa316464 <|
  consChunk 288 0x80000000000c9cba6e4810d78000000000197170d26bc7888000000000244a9778948953 <|
  consChunk 288 0x800000000001538be7784ebb800000000004491658e32e8a80000000000a5c815b5a0cde <|
  consChunk 288 0x80000000000155fa2b91932c800000000001c3cf850162b8800000000003baec5072313b <|
  consChunk 288 0x80000000000051d89fac723b80000000000089cdbc05658780000000000042ff95b8bc14 <|
  consChunk 288 0x80000000000059859b403d4e800000000000025fa121cce58000000000009dfc7bd556d6 <|
  consChunk 288 0x800000000000372db1f0057b8000000000002b29939860b08000000000000e0587630f02 <|
  consChunk 288 0x80000000000000f3a4be24528000000000002d0af92227c180000000000003801d153d6b <|
  consChunk 288 0x8000000000000000f841d340800000000000001f2996c6c48000000000001e1960f52789 <|
  0x800000000000ae24eeb46cb180000000000037b3f37b268380000000000000002433d0e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2640` pass. -/
theorem node2640_first : firstCheck 2640 node2640 = true := by
  cega

/-- The fields `13` to `24` of the node `2640` pass. -/
theorem node2640_second : fieldsCheck 13 12 2640 node2640 = true := by
  cega

/-- The stored value of the node `2641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2641 : ℕ :=
  consChunk 288 0x7fffffffffffffd7473630877fffffffffffffb43cd6826b80000000000000192fd60259 <|
  consChunk 288 0x7fffffffffffffe9aaf087608000000000000017666d6b1c8000000000000022948b9473 <|
  consChunk 288 0x800000000000000d5d6a76497ffffffffffffff843b06ad2800000000000000d8564b02a <|
  consChunk 288 0x7ffffffffffffffc7dbf267a800000000000000812bac1f87ffffffffffffff74ba2749a <|
  consChunk 288 0x8000000000000005927481618000000000000003d19f00f47ffffffffffffffb5c7a4837 <|
  consChunk 288 0x80000000000000015f953fb57ffffffffffffffc1a03528a7fffffffffffffff67c79b11 <|
  consChunk 288 0x8000000000000000d7852d527ffffffffffffffcb10dfe528000000000000002c0644aa6 <|
  consChunk 288 0x8000000000000002680b3fb58000000000000000652f54748000000000000002b83330d5 <|
  consChunk 288 0x8000000000855330ddd3f0298000000000d1a6eee8b808de7ffffffffffffffffa4aec8e <|
  consChunk 288 0x80000000000cc62f5c583fbb800000000019c55d32b73bc0800000000024c155b603d99d <|
  consChunk 288 0x80000000000157f9c81c1ed8800000000004572d5bb7c02780000000000a7ec3c84e4c00 <|
  consChunk 288 0x8000000000015a6667781e95800000000001c9a1a9da2d91800000000003c73ee53b6d66 <|
  consChunk 288 0x80000000000052e53a8da2548000000000008b95f864700180000000000043e422acaf92 <|
  consChunk 288 0x8000000000005aac9a827bf18000000000000267afd05438800000000000a00d3bdd3653 <|
  consChunk 288 0x80000000000037e85c23f8a68000000000002bb66f3ed2a38000000000000e35b343e44f <|
  consChunk 288 0x80000000000000f6b54f56fc8000000000002d9f43e24a40800000000000038bde882c95 <|
  consChunk 288 0x8000000000000000fc0ba624800000000000001fefc8ec9f8000000000001e7d789bea61 <|
  0x800000000000ae87360854a380000000000037f11856b65a800000000000000024538e58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2641` pass. -/
theorem node2641_first : firstCheck 2641 node2641 = true := by
  cega

/-- The fields `13` to `24` of the node `2641` pass. -/
theorem node2641_second : fieldsCheck 13 12 2641 node2641 = true := by
  cega

/-- The stored value of the node `2642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2642 : ℕ :=
  consChunk 288 0x7fffffffffffffd6bfd353987fffffffffffffb33a544bd9800000000000001985f677e2 <|
  consChunk 288 0x7fffffffffffffe95ef326d18000000000000017b40816b380000000000000230a185591 <|
  consChunk 288 0x800000000000000d8a9d94d27ffffffffffffff8282a75d3800000000000000db194c959 <|
  consChunk 288 0x7ffffffffffffffc7170e8e980000000000000082e0b7c367ffffffffffffff72eecd014 <|
  consChunk 288 0x8000000000000005a5b144458000000000000003de8a53e67ffffffffffffffb4dc272a0 <|
  consChunk 288 0x8000000000000001639958f47ffffffffffffffc0d131a827fffffffffffffff65eb38ea <|
  consChunk 288 0x8000000000000000da9763ef7ffffffffffffffca57e9bac8000000000000002c98c4013 <|
  consChunk 288 0x8000000000000002705c993f80000000000000006697de1e8000000000000002c10bf4e6 <|
  consChunk 288 0x800000000087044198e911f38000000000d32296b6aca0687ffffffffffffffffa55e69d <|
  consChunk 288 0x80000000000cefaa3ff7377580000000001a19953ec4a21c800000000025388a992cbe84 <|
  consChunk 288 0x8000000000015c6b2272e5e0800000000004653373b6ae2580000000000aa108879f97bd <|
  consChunk 288 0x8000000000015eca06ce0964800000000001cf65ccb69287800000000003d383557fc5c5 <|
  consChunk 288 0x80000000000053f579cc8fc68000000000008d57759c785080000000000044c593adfbe7 <|
  consChunk 288 0x8000000000005bd294d4fe0e80000000000002707967ea1f800000000000a21989f6fd9a <|
  consChunk 288 0x80000000000038a0f7c654c88000000000002c45371931bd8000000000000e63f8d4fb9a <|
  consChunk 288 0x80000000000000fa29a175c98000000000002e3325e3d27a8000000000000398682d04c7 <|
  consChunk 288 0x8000000000000000ffe4d04b8000000000000020c8863d3e8000000000001ee1f34d24e8 <|
  0x800000000000aee9d79d232a800000000000382e98bc506e8000000000000000247365a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2642` pass. -/
theorem node2642_first : firstCheck 2642 node2642 = true := by
  cega

/-- The fields `13` to `24` of the node `2642` pass. -/
theorem node2642_second : fieldsCheck 13 12 2642 node2642 = true := by
  cega

/-- The stored value of the node `2643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2643 : ℕ :=
  consChunk 288 0x7fffffffffffffd63734e3fb7fffffffffffffb234eb6fc68000000000000019dcc0be7f <|
  consChunk 288 0x7fffffffffffffe912552d77800000000000001802381d61800000000000002380c240a3 <|
  consChunk 288 0x800000000000000db818ccdd7ffffffffffffff80c5f1a57800000000000000dddfc0f54 <|
  consChunk 288 0x7ffffffffffffffc651936118000000000000008497f453e7ffffffffffffff712202c2c <|
  consChunk 288 0x8000000000000005b907b2bc8000000000000003eba2169e7ffffffffffffffb3f0e6805 <|
  consChunk 288 0x80000000000000016788efd77ffffffffffffffc000f71d47fffffffffffffff63f7aa26 <|
  consChunk 288 0x8000000000000000ddc4e9ac7ffffffffffffffc99e23aea8000000000000002d2d31d2a <|
  consChunk 288 0x800000000000000278c38a7480000000000000006815c10f8000000000000002c9f10ccd <|
  consChunk 288 0x800000000088b90d6a7fd53c8000000000d4a082ddfd54637ffffffffffffffffa54729e <|
  consChunk 288 0x80000000000d193b5821942880000000001a6e330a3fddf3800000000025b0582f906ac1 <|
  consChunk 288 0x80000000000160e179d9490b80000000000473306b8a250880000000000ac35dc03677bf <|
  consChunk 288 0x8000000000016327f07707c5800000000001d52000130782800000000003dfc08892e9b0 <|
  consChunk 288 0x80000000000055095c228b6b8000000000008f13bdcbd64d80000000000045a4b3b6d18d <|
  consChunk 288 0x8000000000005cf822990e608000000000000279ec3f3afa800000000000a422d5601c38 <|
  consChunk 288 0x8000000000003958187294e88000000000002cd5e94cda108000000000000e90a6e49db6 <|
  consChunk 288 0x80000000000000fdf715f7be8000000000002ec6e795f9b380000000000003a5a6f2d468 <|
  consChunk 288 0x800000000000000103cd94758000000000000021b2c66d588000000000001f46f046e102 <|
  0x800000000000af4cc3a442f8800000000000386c6893d240800000000000000024935f56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2643` pass. -/
theorem node2643_first : firstCheck 2643 node2643 = true := by
  cega

/-- The fields `13` to `24` of the node `2643` pass. -/
theorem node2643_second : fieldsCheck 13 12 2643 node2643 = true := by
  cega

/-- The stored value of the node `2644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2644 : ℕ :=
  consChunk 288 0x7fffffffffffffd5ad28b29f7fffffffffffffb12c62b1dc800000000000001a34632a3a <|
  consChunk 288 0x7fffffffffffffe8c4ef9b0480000000000000185125f3c98000000000000023f8b70a46 <|
  consChunk 288 0x800000000000000de5fbc1217ffffffffffffff7f041dcbe800000000000000e0abb8c79 <|
  consChunk 288 0x7ffffffffffffffc58aa37ca8000000000000008652c6c677ffffffffffffff6f5216c49 <|
  consChunk 288 0x8000000000000005cc8824728000000000000003f8e626e97ffffffffffffffb304bc0f2 <|
  consChunk 288 0x80000000000000016b6faa537ffffffffffffffbf2ef710c7fffffffffffffff61f3ec29 <|
  consChunk 288 0x8000000000000000e107ba557ffffffffffffffc8e2db5d88000000000000002dc38b2a9 <|
  consChunk 288 0x80000000000000028143411c800000000000000069a2cbc58000000000000002d2e870ae <|
  consChunk 288 0x80000000008a723b8f7f89718000000000d620f20df20cad7ffffffffffffffffa4bbb96 <|
  consChunk 288 0x80000000000d430ac84b053a80000000001ac374fbf38e1e8000000000262910f6400c86 <|
  consChunk 288 0x800000000001656076331b238000000000048137d4a1ffad80000000000ae5e5f3128e38 <|
  consChunk 288 0x8000000000016787643be8ec800000000001dada916db659800000000003ec07970bf246 <|
  consChunk 288 0x8000000000005620ce8a095d80000000000090cec1055f09800000000000468378b72e57 <|
  consChunk 288 0x8000000000005e1ec1317e0f8000000000000283d8686fa6800000000000a62caecb15e3 <|
  consChunk 288 0x8000000000003a0f2c52b0738000000000002d68798a834f8000000000000ebc8a92725b <|
  consChunk 288 0x8000000000000102020179248000000000002f5b3feed40e80000000000003b369031e76 <|
  consChunk 288 0x800000000000000107c6369a8000000000000022ab21211a8000000000001facb92144f0 <|
  0x800000000000afafe49075f680000000000038aa7acf270b800000000000000024b3847f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2644` pass. -/
theorem node2644_first : firstCheck 2644 node2644 = true := by
  cega

/-- The fields `13` to `24` of the node `2644` pass. -/
theorem node2644_second : fieldsCheck 13 12 2644 node2644 = true := by
  cega

/-- The stored value of the node `2645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2645 : ℕ :=
  consChunk 288 0x7fffffffffffffd5216c086d7fffffffffffffb0206fa499800000000000001a8d1ba41b <|
  consChunk 288 0x7fffffffffffffe8768e34268000000000000018a107f875800000000000002472337a94 <|
  consChunk 288 0x800000000000000e147120da7ffffffffffffff7d3c21fc5800000000000000e380007ca <|
  consChunk 288 0x7ffffffffffffffc4c113a0f800000000000000881312f317ffffffffffffff6d7cbbba2 <|
  consChunk 288 0x8000000000000005e048b63680000000000000040656135b7ffffffffffffffb216158a5 <|
  consChunk 288 0x80000000000000016f5d8a0d7ffffffffffffffbe5a710007fffffffffffffff5fe99ed4 <|
  consChunk 288 0x8000000000000000e45779177ffffffffffffffc8251f6ff8000000000000002e5bc8c78 <|
  consChunk 288 0x800000000000000289dfe0d080000000000000006b3670cc8000000000000002dbfa378e <|
  consChunk 288 0x80000000008c30af77a1976e8000000000d7a4427d24f72f7ffffffffffffffffa42e317 <|
  consChunk 288 0x80000000000d6d506fd34df980000000001b19b14d02e9f7800000000026a3275e7606fe <|
  consChunk 288 0x80000000000169ed281eb4698000000000048f64fde2b09f80000000000b08d0f4db4f84 <|
  consChunk 288 0x8000000000016bf2797b845e800000000001e0a3e4559bb4800000000003f8704391f3fe <|
  consChunk 288 0x800000000000573bb26a03c5800000000000928e0238598380000000000047649a745a99 <|
  consChunk 288 0x8000000000005f488495e498800000000000028df9694452800000000000a83c0a9fa678 <|
  consChunk 288 0x8000000000003ac82fb7061e8000000000002dfcd4cbe75c8000000000000ee8c372043c <|
  consChunk 288 0x80000000000001062327168b8000000000002ff12ef25d1d80000000000003c167ffd84c <|
  consChunk 288 0x80000000000000010bcefbea8000000000000023ac4d65638000000000002013b3268904 <|
  0x800000000000b013377c65bb80000000000038e8cd79a8f1800000000000000024d3d713

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2645` pass. -/
theorem node2645_first : firstCheck 2645 node2645 = true := by
  cega

/-- The fields `13` to `24` of the node `2645` pass. -/
theorem node2645_second : fieldsCheck 13 12 2645 node2645 = true := by
  cega

/-- The stored value of the node `2646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2646 : ℕ :=
  consChunk 288 0x7fffffffffffffd493b8dc627fffffffffffffaf10c432e1800000000000001ae72b1544 <|
  consChunk 288 0x7fffffffffffffe826fa046b8000000000000018f217687e8000000000000024ed777805 <|
  consChunk 288 0x800000000000000e43a5e61e7ffffffffffffff7b6ce675b800000000000000e65f8bc43 <|
  consChunk 288 0x7ffffffffffffffc3f3a8d3880000000000000089dad7a527ffffffffffffff6b9f83bd8 <|
  consChunk 288 0x8000000000000005f460bba1800000000000000413f151b67ffffffffffffffb12349c96 <|
  consChunk 288 0x800000000000000173637e3a7ffffffffffffffbd829a0157fffffffffffffff5de2f155 <|
  consChunk 288 0x8000000000000000e7ab45697ffffffffffffffc763f17b48000000000000002ef5e1e0f <|
  consChunk 288 0x8000000000000002929db4b080000000000000006cc7a1698000000000000002e52eeaf1 <|
  consChunk 288 0x80000000008df55b784e63f38000000000d92adf2674fee07ffffffffffffffffa417b61 <|
  consChunk 288 0x80000000000d9848312bb12b80000000001b7144232158a28000000000271f16150a0a48 <|
  consChunk 288 0x8000000000016e8cfbc7f56e8000000000049dd529fa560a80000000000b2c51e34d9ba0 <|
  consChunk 288 0x8000000000017073f9c412fd800000000001e68b61531d7d8000000000040513f218ecdd <|
  consChunk 288 0x8000000000005859e652a493800000000000945769594a27800000000000484afdbafb3b <|
  consChunk 288 0x8000000000006077a6b6c697800000000000029804bf0ca6800000000000aa563302756d <|
  consChunk 288 0x8000000000003b85409a30ec8000000000002e92e67ecad28000000000000f16854d9c8a <|
  consChunk 288 0x800000000000010a2ff22bbe8000000000003089c78a31ec80000000000003cf58067d0e <|
  consChunk 288 0x80000000000000010fe82ad58000000000000024b024abcb800000000000207c4a3e906b <|
  0x800000000000b076c6a3de848000000000003927664918c0800000000000000024f45402

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2646` pass. -/
theorem node2646_first : firstCheck 2646 node2646 = true := by
  cega

/-- The fields `13` to `24` of the node `2646` pass. -/
theorem node2646_second : fieldsCheck 13 12 2646 node2646 = true := by
  cega

/-- The stored value of the node `2647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2647 : ℕ :=
  consChunk 288 0x7fffffffffffffd403d3ec447fffffffffffffadfd1d1b55800000000000001b42c8023c <|
  consChunk 288 0x7fffffffffffffe7d604997c80000000000000194484907180000000000000256ab93f3a <|
  consChunk 288 0x800000000000000e73bff7d37ffffffffffffff79957d5ba800000000000000e94cd68aa <|
  consChunk 288 0x7ffffffffffffffc3215aba68000000000000008babc38357ffffffffffffff69b863eac <|
  consChunk 288 0x800000000000000608e3de16800000000000000421b77be57ffffffffffffffb02af3da0 <|
  consChunk 288 0x8000000000000001778fb5f87ffffffffffffffbca6c72e07fffffffffffffff5be868c4 <|
  consChunk 288 0x8000000000000000eafbb3037ffffffffffffffc69e7b5ea8000000000000002f91cf50c <|
  consChunk 288 0x80000000000000029b80561580000000000000006e4ecade8000000000000002ee8dbc08 <|
  consChunk 288 0x80000000008fc10fb6a60b308000000000dab52a069055b07ffffffffffffffffa4de3c7 <|
  consChunk 288 0x80000000000dc42538843b6580000000001bca7c2baff7b38000000000279d4637152b20 <|
  consChunk 288 0x800000000001734495159aba800000000004aca14acf9c8c80000000000b50944851fe4e <|
  consChunk 288 0x8000000000017515103fd9a0800000000001ec9e25e2125b8000000000041208387daef9 <|
  consChunk 288 0x800000000000597b4f746144800000000000962ffdb4c163800000000000493914fdfe9c <|
  consChunk 288 0x80000000000061ae0d756b4a80000000000002a1ba52317e800000000000ac7fa52eb0c1 <|
  consChunk 288 0x8000000000003c482a1b15df8000000000002f2a9e0dacf38000000000000f46d5b08062 <|
  consChunk 288 0x800000000000010e03dd2fdc8000000000003125f49f775180000000000003dcf86fe146 <|
  consChunk 288 0x800000000000000114120b128000000000000025b1144f3a80000000000020e6da16d4d2 <|
  0x800000000000b0da9d63703680000000000039664dca392080000000000000002514f66d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2647` pass. -/
theorem node2647_first : firstCheck 2647 node2647 = true := by
  cega

/-- The fields `13` to `24` of the node `2647` pass. -/
theorem node2647_second : fieldsCheck 13 12 2647 node2647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
