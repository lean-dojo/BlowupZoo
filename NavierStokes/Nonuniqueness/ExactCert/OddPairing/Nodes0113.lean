/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0101
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `904` to `911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `904` to `911`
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

* `node0904` to `node0911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0904_first`, `_second` to `node0911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0904 : ℕ :=
  consChunk 288 0x800000000000b01e7efc196180000000000269b80e1760517ffffffffffd3bd93785babb <|
  consChunk 288 0x8000000000007082931a7afa7fffffffffff6aea175cfbf97fffffffffff5be461e7ea13 <|
  consChunk 288 0x7fffffffffffa4f5e63ba77180000000000027c2761c46b97fffffffffffc16fca94765e <|
  consChunk 288 0x80000000000020a6944b84557fffffffffffc5caee8af72c80000000000017707777ccd4 <|
  consChunk 288 0x7fffffffffffe5dffefd81607fffffffffffe8b7e1dc6bf180000000000008adc005808e <|
  consChunk 288 0x7ffffffffffff9468e20852f800000000000225b20a05d9f7ffffffffffff6ea3e912f15 <|
  consChunk 288 0x80000000000004080b84ee678000000000000117760001dd7ffffffffffff15c35711895 <|
  consChunk 288 0x8000000000000091e75f2fc87fffffffffffff0f79fd29c27fffffffffffe1e96e64f027 <|
  consChunk 288 0x800000000196b56944f53cc580000000021d41bf14053040800000000000090e1af60e79 <|
  consChunk 288 0x8000000000087d9dc121450680000000003addd98278d68a8000000000a3ee0bfdfb85b6 <|
  consChunk 288 0x8000000000352d43581d2f30800000000017b1da1c86807480000000000a793f26ab5944 <|
  consChunk 288 0x80000000003a85692a7c308080000000004e2b28675d6786800000000047ec76a2773895 <|
  consChunk 288 0x800000000000d51dbcad044c80000000001ac771560a3027800000000006a2445c8d7df2 <|
  consChunk 288 0x800000000005cc672509b2a58000000000066b2fe8c4c5f9800000000003b4d7d597eb17 <|
  consChunk 288 0x80000000000f76ce0db8b157800000000003f5fcacf9de64800000000002329f9337f2b9 <|
  consChunk 288 0x800000000000fe9d1a36ab7380000000000f66aa8a40c716800000000004cd170bc5e3af <|
  consChunk 288 0x80000000000047ebe045dde4800000000007436808472563800000000010215c3d026bd3 <|
  0x800000000000b7cf59148f14800000000005025ed683b9b880000000000000081ce16e61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `904` pass. -/
theorem node0904_first : firstCheck 904 node0904 = true := by
  cega

/-- The fields `13` to `24` of the node `904` pass. -/
theorem node0904_second : fieldsCheck 13 12 904 node0904 = true := by
  cega

/-- The stored value of the node `905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0905 : ℕ :=
  consChunk 288 0x800000000000b340c37e5e368000000000027888bf98fb807ffffffffffd2dfb13f29d5f <|
  consChunk 288 0x800000000000723eefe3d2137fffffffffff6750d56bbf637fffffffffff581e393e8efd <|
  consChunk 288 0x7fffffffffffa3b37331749280000000000028789bfceb887fffffffffffbf2957c3d6aa <|
  consChunk 288 0x80000000000020c5aeaf4e547fffffffffffc46a6055f4e78000000000001870bdf4325c <|
  consChunk 288 0x7fffffffffffe4942f5daaed7fffffffffffe84fd3941afb80000000000008b6b8b5c2b3 <|
  consChunk 288 0x7ffffffffffff9c78034b08680000000000022b1495d9e417ffffffffffff6bf9d6800c3 <|
  consChunk 288 0x8000000000000450f36c282d80000000000001c771513f6b7ffffffffffff111d2d84113 <|
  consChunk 288 0x8000000000000091843dd46a7ffffffffffffe83e235681a7fffffffffffe186de36842f <|
  consChunk 288 0x80000000018f9e8480282520800000000212c200c526f26480000000000008f1b7e9008c <|
  consChunk 288 0x800000000008bedcf106058780000000003b2f42770466668000000000a2266007a4b1cd <|
  consChunk 288 0x800000000035853469db82c7800000000015ef6edd0514598000000000096b31427c22ae <|
  consChunk 288 0x80000000003c0352e3b0c4d580000000004d5d9608c5806e800000000045ef51f1fbca29 <|
  consChunk 288 0x800000000000d10f5c4fef2080000000001b997ba067979b8000000000066cbb28e3f1a1 <|
  consChunk 288 0x80000000000559ca7112372c80000000000680dbebbc9fbc8000000000041c7ef40fe583 <|
  consChunk 288 0x80000000000e817b1c28a985800000000003dc0d0a738ff58000000000023c3cbcafdde3 <|
  consChunk 288 0x800000000000e54120eefb9780000000000eef2b5d0643d280000000000524f94b18075b <|
  consChunk 288 0x800000000000497e0c6396ab8000000000070fdac06b4b7780000000000ffbafae5d3687 <|
  0x800000000000b6e8e7a70d318000000000050def1d3525808000000000000008339233ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `905` pass. -/
theorem node0905_first : firstCheck 905 node0905 = true := by
  cega

/-- The fields `13` to `24` of the node `905` pass. -/
theorem node0905_second : fieldsCheck 13 12 905 node0905 = true := by
  cega

/-- The stored value of the node `906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0906 : ℕ :=
  consChunk 288 0x800000000000b65acd74711e8000000000028742512581617ffffffffffd203c1d577a51 <|
  consChunk 288 0x80000000000073f48bcb8d1b7fffffffffff63bcb20fe0f87fffffffffff545ec45edbbe <|
  consChunk 288 0x7fffffffffffa2781d1f805e800000000000292bac86201b7fffffffffffbce21ca2a69a <|
  consChunk 288 0x80000000000020dd24189dbf7fffffffffffc30d238388568000000000001973a053ae17 <|
  consChunk 288 0x7fffffffffffe346c5bae4407fffffffffffe7ea4fe5021980000000000008c30cd50b4f <|
  consChunk 288 0x7ffffffffffffa4acd2ba2258000000000002301db3b74937ffffffffffff6999436ee60 <|
  consChunk 288 0x80000000000004961bff87b1800000000000027f82bcd7c07ffffffffffff0c9ab4dcf69 <|
  consChunk 288 0x800000000000008b5dc8387d7ffffffffffffdf5be7954a67fffffffffffe12c47aacd8e <|
  consChunk 288 0x800000000188d31bb6430004800000000208b3d82bda5ca180000000000008ceafc94a8d <|
  consChunk 288 0x8000000000090810255377d880000000003b8317654bc0618000000000a070b7824504a4 <|
  consChunk 288 0x800000000035e9148d3ba0068000000000144460d049710080000000000871176c6d9405 <|
  consChunk 288 0x80000000003d80fc2988144a80000000004c8b9bc8429171800000000043fb36a9b6c646 <|
  consChunk 288 0x800000000000cd745d52905280000000001c61efae37d87c80000000000645dcf36cf8fc <|
  consChunk 288 0x800000000004eae3f60ff29680000000000691a8dc6a6395800000000004978c863d7431 <|
  consChunk 288 0x80000000000d8efdc673f513800000000003c35e540dd6ee80000000000253e92650c143 <|
  consChunk 288 0x800000000000d578af2ebbe580000000000e7182115434bb8000000000057b011413c3a5 <|
  consChunk 288 0x8000000000004b0d4faaebb3800000000006d982bca0b9b180000000000fcf30ee0f1fb3 <|
  0x800000000000b610c73e83ff800000000005194a22575551800000000000000849ddabdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `906` pass. -/
theorem node0906_first : firstCheck 906 node0906 = true := by
  cega

/-- The fields `13` to `24` of the node `906` pass. -/
theorem node0906_second : fieldsCheck 13 12 906 node0906 = true := by
  cega

/-- The stored value of the node `907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0907 : ℕ :=
  consChunk 288 0x800000000000b96b313826db80000000000295db28144e907ffffffffffd12a3e9872e25 <|
  consChunk 288 0x80000000000075a226dcbca27fffffffffff602f8ab4fd767fffffffffff50a8b0a40993 <|
  consChunk 288 0x7fffffffffffa1449856bc7280000000000029db1da7115a7fffffffffffba9b5d43edc2 <|
  consChunk 288 0x80000000000020ecb085287f7fffffffffffc1b3c26767078000000000001a7858f310df <|
  consChunk 288 0x7fffffffffffe1f85e5aad9e7fffffffffffe787a0542fb180000000000008d2931fe8a0 <|
  consChunk 288 0x7ffffffffffffad033054941800000000000234c934a6b867ffffffffffff67847ea7b54 <|
  consChunk 288 0x80000000000004d73b4ec0f7800000000000033f50df2fa67ffffffffffff083f633b7dc <|
  consChunk 288 0x800000000000007f5d2cdb5b7ffffffffffffd6584bc32477fffffffffffe0d9f4c7af64 <|
  consChunk 288 0x80000000018254b70554f9248000000001ff189c21279a9580000000000008a527f6f314 <|
  consChunk 288 0x80000000000958fe906e2ae880000000003bda1dd516f79680000000009ece2cbabff1f2 <|
  consChunk 288 0x800000000036598187b190f1800000000012b0360e47c7218000000000078a35a6e4719c <|
  consChunk 288 0x80000000003efea5d1cd895b80000000004bb5e53ce1c3b98000000000421077e3eb07bd <|
  consChunk 288 0x800000000000ca5e50cb84bc80000000001d2060384e03e08000000000062ebf08c416c1 <|
  consChunk 288 0x80000000000480033fc5016d8000000000069d9ef700838480000000000525886f2d6e4d <|
  consChunk 288 0x80000000000ca0ab22fa906c800000000003abfbf31fea4e80000000000279235612012f <|
  consChunk 288 0x800000000000cf2a96e3f11680000000000dee31d5a072e5800000000005ce993f836ad8 <|
  consChunk 288 0x8000000000004c98b7bd186c800000000006a11e0a77b13180000000000f9bc07f707894 <|
  0x800000000000b54012450144800000000005246c6d2864e880000000000000085fd4b0f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `907` pass. -/
theorem node0907_first : firstCheck 907 node0907 = true := by
  cega

/-- The fields `13` to `24` of the node `907` pass. -/
theorem node0907_second : fieldsCheck 13 12 907 node0907 = true := by
  cega

/-- The stored value of the node `908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0908 : ℕ :=
  consChunk 288 0x800000000000bc7084925ff6800000000002a4495df507a37ffffffffffd053a390c26b6 <|
  consChunk 288 0x800000000000774679fca5247fffffffffff5cab417a7ecf7fffffffffff4cfebe866fe0 <|
  consChunk 288 0x7fffffffffffa0199b4521858000000000002a86659c87c37fffffffffffb8566142a162 <|
  consChunk 288 0x80000000000020f414f664d07fffffffffffc05ec83c94b68000000000001b7e201f469e <|
  consChunk 288 0x7fffffffffffe0a99677ad017fffffffffffe7280f26bd6580000000000008e51ecb7296 <|
  consChunk 288 0x7ffffffffffffb576e772a8480000000000023912facda0e7ffffffffffff65bd82f0f48 <|
  consChunk 288 0x80000000000005140bbab92e80000000000004067d2bac387ffffffffffff040ea97de91 <|
  consChunk 288 0x800000000000006d6ff8fd947ffffffffffffcd3af663db17fffffffffffe0902bf97673 <|
  consChunk 288 0x80000000017c249c172efefc8000000001f5f1ee9994125680000000000008754d88890f <|
  consChunk 288 0x800000000009b17f44db81d180000000003c3503e9b4035380000000009d400112da4d47 <|
  consChunk 288 0x800000000036d70c975a5b5f80000000001132665ee1ff5d800000000006b5db8689f57e <|
  consChunk 288 0x8000000000407c938c135b0280000000004adcf97354955e8000000000402f648767477a <|
  consChunk 288 0x800000000000c7df798b290080000000001dd463a6f41576800000000006287f9c01dd14 <|
  consChunk 288 0x8000000000041975516861d3800000000006a4d2d5c20e2f800000000005c5f7499f745a <|
  consChunk 288 0x80000000000bb7ce4496c12280000000000395f1770f356a800000000002ab5edfc8089e <|
  consChunk 288 0x800000000000d22b88ce12c580000000000d65c34c3199088000000000061f38b8f066b0 <|
  consChunk 288 0x8000000000004e1f4ad5746f800000000006676bd0dab44180000000000f614650268dac <|
  0x800000000000b473f498dbef8000000000052f64020295fc80000000000000087560c9fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `908` pass. -/
theorem node0908_first : firstCheck 908 node0908 = true := by
  cega

/-- The fields `13` to `24` of the node `908` pass. -/
theorem node0908_second : fieldsCheck 13 12 908 node0908 = true := by
  cega

/-- The stored value of the node `909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0909 : ℕ :=
  consChunk 288 0x800000000000bf695e2a33de800000000002b282c9b5adc47ffffffffffcf806f2873837 <|
  consChunk 288 0x80000000000078e0377bfd237fffffffffff5931bcc6fe277fffffffffff4963befc7770 <|
  consChunk 288 0x7fffffffffff9ef7df4473688000000000002b2cfb595a187fffffffffffb61472c44437 <|
  consChunk 288 0x80000000000020f3185c59d87fffffffffffbf0ec2d46dcd8000000000001c842da91d7d <|
  consChunk 288 0x7fffffffffffdf5b0caa9bc07fffffffffffe6cbe6d01f8d80000000000008fa8022cfa8 <|
  consChunk 288 0x7ffffffffffffbe03b19899f80000000000023cf6f6f79137ffffffffffff6445f4f4980 <|
  consChunk 288 0x800000000000054c4c38811f80000000000004d4a44f826c7ffffffffffff000be88c16e <|
  consChunk 288 0x8000000000000055875878717ffffffffffffc40bca083557fffffffffffe04f309e1a07 <|
  consChunk 288 0x80000000017643dddd5dedc48000000001ed41ba86c1c3b9800000000000083f5502b008 <|
  consChunk 288 0x80000000000a117868ba4a1c80000000003c9463bd3ac5da80000000009bc79844df505a <|
  consChunk 288 0x80000000003762355ac2bb7480000000000fca5f5b51a889800000000005f36172c882cc <|
  consChunk 288 0x800000000041fb057d1a00f680000000004a013f61e056df80000000003e58420fd0a305 <|
  consChunk 288 0x800000000000c60ab71e524280000000001e7d94320406c28000000000063445a318b1e8 <|
  consChunk 288 0x800000000003b7846cd203b7800000000006a7659478c115800000000006785a5956b099 <|
  consChunk 288 0x80000000000ad5a96da3a618800000000003814a141351b0800000000002ea049c00b6a3 <|
  consChunk 288 0x800000000000de3ea48d8fd380000000000cd8c3c531182f8000000000066c634813c99b <|
  consChunk 288 0x8000000000004fa008a351b98000000000062d2a9a2f7eee80000000000f1fb1bc560e97 <|
  0x800000000000b3aa1e3478be8000000000053a247e1efb7a80000000000000088a742723

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `909` pass. -/
theorem node0909_first : firstCheck 909 node0909 = true := by
  cega

/-- The fields `13` to `24` of the node `909` pass. -/
theorem node0909_second : fieldsCheck 13 12 909 node0909 = true := by
  cega

/-- The stored value of the node `910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0910 : ℕ :=
  consChunk 288 0x800000000000c25453cf47da800000000002c07d08174f277ffffffffffceb121e92c7d3 <|
  consChunk 288 0x8000000000007a6e0aae98767fffffffffff55c4e7cacfb17fffffffffff45da920973ea <|
  consChunk 288 0x7fffffffffff9de02208358e8000000000002bce5694b5597fffffffffffb3d6de819501 <|
  consChunk 288 0x80000000000020e9881288c57fffffffffffbdc44499ebcd8000000000001d89b9696def <|
  consChunk 288 0x7fffffffffffde0d61caaf907fffffffffffe673715cead1800000000000091284773da3 <|
  consChunk 288 0x7ffffffffffffc6a53e6400e8000000000002407124f008c7ffffffffffff631f24748ec <|
  consChunk 288 0x800000000000057fc062183280000000000005a95e0e9d307fffffffffffefc3a678134b <|
  consChunk 288 0x800000000000003797aa5dba7ffffffffffffbad2d76bc1f7fffffffffffe01743798939 <|
  consChunk 288 0x800000000170b374297ddc5e8000000001e50a238b4871e680000000000008037a32b4f5 <|
  consChunk 288 0x80000000000a78dd4a78d1fd80000000003cf8cb9055ad9680000000009a666c34ea53ac <|
  consChunk 288 0x800000000037fb64c9b927ff80000000000e7789955fbbd58000000000054225a4e76690 <|
  consChunk 288 0x8000000000437a30a73f6efb8000000000492304a3b8c5d280000000003c8b455f7ce268 <|
  consChunk 288 0x800000000000c4f36adedef580000000001f1b914be24b9480000000000653401639947a <|
  consChunk 288 0x8000000000035a77da0dc015800000000006a5849d584dbd8000000000073c2eda02b90d <|
  consChunk 288 0x800000000009fb7761e43da08000000000036e101fd15f8b8000000000033473160c81f5 <|
  consChunk 288 0x800000000000f3160b5393c380000000000c47c4b5c0fc38800000000006b5aa1a3097bb <|
  consChunk 288 0x8000000000005119eb3ac84b800000000005f316e451a57c80000000000ed6f9fd38ab96 <|
  0x800000000000b2e9b9d6f45c800000000005449de3b8d45880000000000000089f079fc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `910` pass. -/
theorem node0910_first : firstCheck 910 node0910 = true := by
  cega

/-- The fields `13` to `24` of the node `910` pass. -/
theorem node0910_second : fieldsCheck 13 12 910 node0910 = true := by
  cega

/-- The stored value of the node `911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0911 : ℕ :=
  consChunk 288 0x800000000000c52ff8013174800000000002ce2d83f6d6637ffffffffffcde63e3ec5427 <|
  consChunk 288 0x8000000000007bee96d4859e7fffffffffff5266b38d410e7fffffffffff4266261eef7a <|
  consChunk 288 0x7fffffffffff9cd32759c23b8000000000002c69ef8c35837fffffffffffb19ef484462d <|
  consChunk 288 0x80000000000020d737e64bab7fffffffffffbc7fe68aa75f8000000000001e8dfaddbf1b <|
  consChunk 288 0x7fffffffffffdcc13a0a7d097fffffffffffe61ef7e70cff800000000000092cf5820e25 <|
  consChunk 288 0x7ffffffffffffcf573f9c65c8000000000002437d881094d7ffffffffffff624a104e2f5 <|
  consChunk 288 0x80000000000005ae3064558980000000000006843cb5a1187fffffffffffef89d4bb81a1 <|
  consChunk 288 0x8000000000000013987c86e47ffffffffffffb1984d535557fffffffffffdfe8a2f59ef0 <|
  consChunk 288 0x80000000016b7456c5a13d208000000001dd4d6bbe29d2b080000000000007c200169459 <|
  consChunk 288 0x80000000000ae7aba346044780000000003d62c91021b09b8000000000991dfc03a44e34 <|
  consChunk 288 0x800000000038a2e8c4a8c8d280000000000d394dee7cec0e800000000004a189b804bce2 <|
  consChunk 288 0x800000000044fa3730173ace8000000000484284e97ef4d580000000003ac88b664e0f19 <|
  consChunk 288 0x800000000000c4ad5ba120e180000000001fae01d117794d80000000000686a4af2e8c84 <|
  consChunk 288 0x8000000000030293d23755c08000000000069f6935f0177880000000000810ecb5cb5b1a <|
  consChunk 288 0x8000000000092a6c744806ad8000000000035c4ca5fb443a80000000000389ff3d016ce9 <|
  consChunk 288 0x80000000000110537967c21880000000000bb35b84118aa8800000000006faac20ca4aff <|
  consChunk 288 0x800000000000528be81c2408800000000005b9e9dc4f6e0d80000000000e871efa6f7a4c <|
  0x800000000000b22dae32676a8000000000054ecc4086f2ca8000000000000008b313f77a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `911` pass. -/
theorem node0911_first : firstCheck 911 node0911 = true := by
  cega

/-- The fields `13` to `24` of the node `911` pass. -/
theorem node0911_second : fieldsCheck 13 12 911 node0911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
