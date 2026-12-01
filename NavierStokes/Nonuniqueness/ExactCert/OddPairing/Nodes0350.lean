/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0338
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2800` to `2807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2800` to `2807`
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

* `node2800` to `node2807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2800_first`, `_second` to `node2807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2800 : ℕ :=
  consChunk 288 0x7ffffffffffffedda686c7747ffffffffffffd9c3afa81a480000000000000b5b4edd705 <|
  consChunk 288 0x7fffffffffffff4ac46e198f80000000000000a556917fb3800000000000011686e38ffe <|
  consChunk 288 0x800000000000006a04c396a37fffffffffffffb459f6224580000000000000598abda167 <|
  consChunk 288 0x7fffffffffffffdd273634ce800000000000003fdab5c9a67fffffffffffffc2ba3bc2dc <|
  consChunk 288 0x80000000000000311432691e800000000000001dd08e16337fffffffffffffe6663410ed <|
  consChunk 288 0x8000000000000003c52035837fffffffffffffe3eafe7d657ffffffffffffffed976559d <|
  consChunk 288 0x8000000000000007bc2cca287fffffffffffffe0e642dc308000000000000013c3f72d3e <|
  consChunk 288 0x8000000000000015496b805b8000000000000004264e3986800000000000001123d3104b <|
  consChunk 288 0x8000000003d086cd7a0c33f78000000002cb06df412e58fa8000000000000002b33c0e01 <|
  consChunk 288 0x80000000005c8fca37efa07d8000000000bae1ef58afaa6d80000000010735f3555b4f57 <|
  consChunk 288 0x80000000000aa9f34482811380000000001f9e214b46b92e80000000004c1483400c3598 <|
  consChunk 288 0x800000000009c7143a96f0c880000000000cf16f2b0db49780000000001b3b83721bd09b <|
  consChunk 288 0x800000000002538dd3e1f6e88000000000044035f455adc480000000000232871b502ed1 <|
  consChunk 288 0x800000000002913fefe8a7b5800000000000232873d49fe1800000000004a51be15d9d1a <|
  consChunk 288 0x800000000001b0e809a208f280000000000136ea20eb3a558000000000009255e88c3df0 <|
  consChunk 288 0x8000000000000c2572ef7da1800000000001570f7efcef178000000000001e6a22e40cb2 <|
  consChunk 288 0x800000000000000d9c9a39aa800000000000116335d6c7d6800000000000e1f075cb0266 <|
  0x800000000001040674402f1d80000000000079b4dc92c3fb800000000000000041afc477

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2800` pass. -/
theorem node2800_first : firstCheck 2800 node2800 = true := by
  cega

/-- The fields `13` to `24` of the node `2800` pass. -/
theorem node2800_second : fieldsCheck 13 12 2800 node2800 = true := by
  cega

/-- The stored value of the node `2801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2801 : ℕ :=
  consChunk 288 0x7ffffffffffffeda538f43137ffffffffffffd9438f452cd80000000000000b7b0721e76 <|
  consChunk 288 0x7fffffffffffff485ed30c1f80000000000000a734f04f8a800000000000011a31211c37 <|
  consChunk 288 0x800000000000006b629efc2e7fffffffffffffb330f9468c800000000000005a79a49474 <|
  consChunk 288 0x7fffffffffffffdc960168608000000000000040a8b4b8417fffffffffffffc206753b8d <|
  consChunk 288 0x8000000000000031c3f2a8c1800000000000001e334a4df77fffffffffffffe63677079a <|
  consChunk 288 0x8000000000000003b992a9497fffffffffffffe3950bac8b7ffffffffffffffee5a9728b <|
  consChunk 288 0x8000000000000007d5225fe67fffffffffffffe0713b91238000000000000013fff12c7f <|
  consChunk 288 0x80000000000000159629e66080000000000000043a75b88380000000000000114f451348 <|
  consChunk 288 0x8000000003dd0fb53df67bf28000000002d137c2ae377d3e8000000000000002c7b2c068 <|
  consChunk 288 0x80000000005dc22ccaf548b48000000000bd3b20959ee68f80000000010a926784abb572 <|
  consChunk 288 0x80000000000ace89ae8ea58680000000002008cd053379e180000000004d089ce5d258d6 <|
  consChunk 288 0x800000000009e65d40fdf21080000000000d1c7dffde632280000000001b92d4bac3cec4 <|
  consChunk 288 0x8000000000025b0029b98d5e80000000000450219da11c278000000000023ab03786fb51 <|
  consChunk 288 0x80000000000299c9cfc6f7668000000000002404135bc5aa800000000004b3d96987b942 <|
  consChunk 288 0x800000000001b65e8e1e111c8000000000013ad00cccb39980000000000095184954de48 <|
  consChunk 288 0x8000000000000c744193a7198000000000015bd3a685cd0d8000000000001edb8c4cdc37 <|
  consChunk 288 0x800000000000000dde9a220580000000000011fb44dc9cf8800000000000e4b3de2779f6 <|
  0x8000000000010502494d2dc08000000000007aab022df98f800000000000000041d52914

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2801` pass. -/
theorem node2801_first : firstCheck 2801 node2801 = true := by
  cega

/-- The fields `13` to `24` of the node `2801` pass. -/
theorem node2801_second : fieldsCheck 13 12 2801 node2801 = true := by
  cega

/-- The stored value of the node `2802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2802 : ℕ :=
  consChunk 288 0x7ffffffffffffed6f9b2da897ffffffffffffd8c1ffef09980000000000000b9af658f81 <|
  consChunk 288 0x7fffffffffffff45f322bdd480000000000000a916bf7f29800000000000011de55a7ad5 <|
  consChunk 288 0x800000000000006cc34e1c297fffffffffffffb204699684800000000000005b69c7b0d8 <|
  consChunk 288 0x7fffffffffffffdc02904d3a800000000000004177990a7f7fffffffffffffc1514fd530 <|
  consChunk 288 0x800000000000003274b1646e800000000000001e9763583b7fffffffffffffe606e80c43 <|
  consChunk 288 0x8000000000000003ad6bc1887fffffffffffffe33dfe4fa87ffffffffffffffef2509887 <|
  consChunk 288 0x8000000000000007ee17b2737fffffffffffffdffba34a4380000000000000143cbeb6c2 <|
  consChunk 288 0x8000000000000015e3652ed380000000000000044f5d809380000000000000117b527f4e <|
  consChunk 288 0x8000000003e9be02d27c62998000000002d77759869caec38000000000000002dc32e30d <|
  consChunk 288 0x80000000005ef7abd46d2fde8000000000bf99dd8129ac1b80000000010df859d71ed86f <|
  consChunk 288 0x80000000000af3627460ba14800000000020746f591821c780000000004dfe958bedf8ff <|
  consChunk 288 0x80000000000a05c4cb28333580000000000d47d80c3e3d9080000000001beaa97ebe9db1 <|
  consChunk 288 0x800000000002628d19a71ce0800000000004602fa9aebea880000000000242ea8bf80636 <|
  consChunk 288 0x800000000002a26905fd4bb180000000000024e864129e87800000000004c293bddc6174 <|
  consChunk 288 0x800000000001bbcd3d30848a8000000000013ec4be03496080000000000097df92bfd7ff <|
  consChunk 288 0x8000000000000cc707099f5880000000000160a5b56c675b8000000000001f50721e0931 <|
  consChunk 288 0x800000000000000e2200a6e7800000000000129634c8358e800000000000e77812805117 <|
  0x80000000000105ffd4a053cd8000000000007ba40f2fa4af800000000000000041fa95dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2802` pass. -/
theorem node2802_first : firstCheck 2802 node2802 = true := by
  cega

/-- The fields `13` to `24` of the node `2802` pass. -/
theorem node2802_second : fieldsCheck 13 12 2802 node2802 = true := by
  cega

/-- The stored value of the node `2803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2803 : ℕ :=
  consChunk 288 0x7ffffffffffffed398ccb9347ffffffffffffd83effb7cf980000000000000bbb1fdf70d <|
  consChunk 288 0x7fffffffffffff4381543ea480000000000000aafc1a0acc8000000000000121a3a2e958 <|
  consChunk 288 0x800000000000006e26d247257fffffffffffffb0d44ac63a800000000000005c5b4245e8 <|
  consChunk 288 0x7fffffffffffffdb6cce1b26800000000000004247517d707fffffffffffffc09ab0b1f0 <|
  consChunk 288 0x8000000000000033265ba3fc800000000000001efce03bac7fffffffffffffe5d7724451 <|
  consChunk 288 0x8000000000000003a0b8364d7fffffffffffffe2e5c3b31a7ffffffffffffffeff75e495 <|
  consChunk 288 0x800000000000000806fd9f467fffffffffffffdf858acfdc80000000000000147a666177 <|
  consChunk 288 0x80000000000000163112c32e8000000000000004650a0e8d8000000000000011a80c95d0 <|
  consChunk 288 0x8000000003f6925edf2efff08000000002ddc5f48f1681358000000000000002f0b79758 <|
  consChunk 288 0x8000000000603069a219da5f8000000000c1fe49e9454fa7800000000111681dc1576a6a <|
  consChunk 288 0x80000000000b187c99b97d9f800000000020e117244d71ae80000000004ef67cb5f1e2fc <|
  consChunk 288 0x80000000000a254cb03cb48e80000000000d73843674305a80000000001c4308a53e2226 <|
  consChunk 288 0x8000000000026a35184f8e138000000000047062c99fa2138000000000024b377d41e055 <|
  consChunk 288 0x800000000002ab1ef911f21b80000000000025d59c16b64f800000000004d14a31f3a9aa <|
  consChunk 288 0x800000000001c13352cc8e4f80000000000142c87f0e7cae8000000000009aac1a5422d5 <|
  consChunk 288 0x8000000000000d1de11f2018800000000001658669fde2388000000000001fc8ce9879d8 <|
  consChunk 288 0x800000000000000e66d65a6c80000000000013340289273d800000000000ea3cba16d03c <|
  0x80000000000106ff0a26567c8000000000007c9fff8fe31280000000000000004220130b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2803` pass. -/
theorem node2803_first : firstCheck 2803 node2803 = true := by
  cega

/-- The fields `13` to `24` of the node `2803` pass. -/
theorem node2803_second : fieldsCheck 13 12 2803 node2803 = true := by
  cega

/-- The stored value of the node `2804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2804 : ℕ :=
  consChunk 288 0x7ffffffffffffed0306b69c47ffffffffffffd7ba876399880000000000000bdb8b872bd <|
  consChunk 288 0x7fffffffffffff41091d4dd280000000000000ace55b95b180000000000001256c57e459 <|
  consChunk 288 0x800000000000006f8d62ba9f7fffffffffffffafa0886b03800000000000005d4e64e1a2 <|
  consChunk 288 0x7fffffffffffffdad48d551a800000000000004317f460717fffffffffffffbfe2500d5d <|
  consChunk 288 0x8000000000000033d8fd7056800000000000001f63c66b807fffffffffffffe5a7e3f207 <|
  consChunk 288 0x80000000000000039396ec037fffffffffffffe28c3b95b87fffffffffffffff0d3071e8 <|
  consChunk 288 0x80000000000000081fbb5a6b7fffffffffffffdf0eeca8258000000000000014b8ecb198 <|
  consChunk 288 0x80000000000000167f2eb2b180000000000000047b74b1828000000000000011d58c879b <|
  consChunk 288 0x8000000004038e87fe6d638c8000000002e4245758f89cd9800000000000000305478242 <|
  consChunk 288 0x8000000000616cd04e658f5b8000000000c468f63acfe55f800000000114e2982960b1dd <|
  consChunk 288 0x80000000000b3dddec0c81968000000000214ef6e6b03a6280000000004ff09e8de53df9 <|
  consChunk 288 0x80000000000a4503ab1f27a480000000000d9f9c23f217c780000000001c9c175e8c3124 <|
  consChunk 288 0x80000000000271f866808d8480000000000480c52114a88e800000000002539bfa0399ad <|
  consChunk 288 0x800000000002b3efbf9ab46b80000000000026cb97d85770800000000004e0029d68af90 <|
  consChunk 288 0x800000000001c692c215023680000000000146db784448bb8000000000009d7fd726c94f <|
  consChunk 288 0x8000000000000d78b97309348000000000016a77dba0ba6f800000000000204441fb6a96 <|
  consChunk 288 0x800000000000000ead24095f80000000000013d4b788b080800000000000ed020ceb8c49 <|
  0x80000000000107ffd87433088000000000007d9ec9364e7c80000000000000004245abf0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2804` pass. -/
theorem node2804_first : firstCheck 2804 node2804 = true := by
  cega

/-- The fields `13` to `24` of the node `2804` pass. -/
theorem node2804_second : fieldsCheck 13 12 2804 node2804 = true := by
  cega

/-- The stored value of the node `2805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2805 : ℕ :=
  consChunk 288 0x7ffffffffffffeccbfe416937ffffffffffffd7348b94ff480000000000000bfc446854b <|
  consChunk 288 0x7fffffffffffff3e8a0126c380000000000000aed310878e800000000000012940105209 <|
  consChunk 288 0x8000000000000070f760652f7fffffffffffffae68faa33d800000000000005e43a80633 <|
  consChunk 288 0x7fffffffffffffda398d8a808000000000000043e9b718c17fffffffffffffbf27c44fca <|
  consChunk 288 0x80000000000000348cbb863d800000000000001fcc19f9087fffffffffffffe577f6051c <|
  consChunk 288 0x800000000000000386341b8d7fffffffffffffe2313bb4567fffffffffffffff1ba164f7 <|
  consChunk 288 0x80000000000000083830f63e7fffffffffffffde97b17e4c8000000000000014f8544313 <|
  consChunk 288 0x8000000000000016cdba75338000000000000004928e25cc800000000000001203f11bdb <|
  consChunk 288 0x800000000410b512f84dea368000000002ea939d36ee2776800000000000000319f2a1e7 <|
  consChunk 288 0x800000000062ad80a27fb66a8000000000c6dac5ee451959800000000118691ca5a1991d <|
  consChunk 288 0x80000000000b63918424d6f8800000000021be5c43f04f96800000000050ed7584ba3f2f <|
  consChunk 288 0x80000000000a65024e3fa69780000000000dcc47b80006be80000000001cf611ef3dcdd7 <|
  consChunk 288 0x80000000000279d71d5fcbda80000000000491668275c8c28000000000025c1fa1d38de7 <|
  consChunk 288 0x800000000002bce17b8ad0b780000000000027c9ef8bf7fc800000000004eec7dcbf56f9 <|
  consChunk 288 0x800000000001cbef99ae8f4c8000000000014afdb79735f6800000000000a05e014a065a <|
  consChunk 288 0x8000000000000dd751358d998000000000016f7d2a1df2ea80000000000020c22765f240 <|
  consChunk 288 0x800000000000000ef4f2bcfc800000000000147869476c58800000000000efc8b4ad66ef <|
  0x80000000000109022298fc0d8000000000007ea054a20f988000000000000000426b72c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2805` pass. -/
theorem node2805_first : firstCheck 2805 node2805 = true := by
  cega

/-- The fields `13` to `24` of the node `2805` pass. -/
theorem node2805_second : fieldsCheck 13 12 2805 node2805 = true := by
  cega

/-- The stored value of the node `2806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2806 : ℕ :=
  consChunk 288 0x7ffffffffffffec94672fa357ffffffffffffd6acfedfd0080000000000000c1d56ef2b9 <|
  consChunk 288 0x7fffffffffffff3c036a464580000000000000b0c5db021d800000000000012d1f7f2d1a <|
  consChunk 288 0x800000000000007265408a057fffffffffffffad2d6e85b3800000000000005f3b9597d8 <|
  consChunk 288 0x7fffffffffffffd99b85160b8000000000000044bcdeee667fffffffffffffbe6a94dafe <|
  consChunk 288 0x800000000000003541c7f79c800000000000002035de10577fffffffffffffe54758d7c8 <|
  consChunk 288 0x800000000000000378c12b8f7fffffffffffffe1d495bae37fffffffffffffff2aeed383 <|
  consChunk 288 0x8000000000000008503ba7177fffffffffffffde1fb813238000000000000015389e4329 <|
  consChunk 288 0x80000000000000171cbabbe28000000000000004aa43213e8000000000000012335acec7 <|
  consChunk 288 0x80000000041e08fc3ce86ff88000000002f1150aff9e68d280000000000000032ece587a <|
  consChunk 288 0x800000000063f334f1419da48000000000c954c3a413d20d80000000011bfd32767ec96c <|
  consChunk 288 0x80000000000b89a52cf531808000000000222fa18c06b226800000000051ed91bb1b7e2f <|
  consChunk 288 0x80000000000a8565ca6046ae80000000000df9b56d70387d80000000001d513f5f89e059 <|
  consChunk 288 0x80000000000281d143ca9d9d800000000004a259701175e380000000000264cb56846779 <|
  consChunk 288 0x800000000002c5fb4213ae0680000000000028d01c1e418c800000000004fda73d5d0223 <|
  consChunk 288 0x800000000001d14ef7688aea8000000000014f2f3e076151800000000000a34a6e7ecd3d <|
  consChunk 288 0x8000000000000e3956084d8d8000000000017499f431fe188000000000002141b93a2a18 <|
  consChunk 288 0x800000000000000f3e4bbcbc800000000000151f39306c3f800000000000f2919741210b <|
  0x8000000000010a05d80d45058000000000007fa4961ada7580000000000000004291734f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2806` pass. -/
theorem node2806_first : firstCheck 2806 node2806 = true := by
  cega

/-- The fields `13` to `24` of the node `2806` pass. -/
theorem node2806_second : fieldsCheck 13 12 2806 node2806 = true := by
  cega

/-- The stored value of the node `2807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2807 : ℕ :=
  consChunk 288 0x7ffffffffffffec5c36223147ffffffffffffd623d45191880000000000000c3ece8f9b7 <|
  consChunk 288 0x7fffffffffffff3974c9b10a80000000000000b2be52677680000000000001310b4fe890 <|
  consChunk 288 0x8000000000000073d772cb0d7fffffffffffffabedb08f2b800000000000006036adca69 <|
  consChunk 288 0x7fffffffffffffd8fa2cc91c800000000000004591ae5ade7fffffffffffffbdaa5094af <|
  consChunk 288 0x8000000000000035f85424218000000000000020a115a57f7fffffffffffffe515c36524 <|
  consChunk 288 0x80000000000000036b6af5f87fffffffffffffe1761e59187fffffffffffffff3b3d9db8 <|
  consChunk 288 0x800000000000000867badb767fffffffffffffdda6df08e8800000000000001579cb2444 <|
  consChunk 288 0x80000000000000176c34c6378000000000000004c281d99d800000000000001263e73a4a <|
  consChunk 288 0x80000000042b8d22277cdf998000000002f7a9d789018067800000000000000343f081e1 <|
  consChunk 288 0x8000000000653e9e282b0e1c8000000000cbd7ec4f8c627880000000011fa04dd9b8a167 <|
  consChunk 288 0x80000000000bb0263db9e199800000000022a31c6591df54800000000052f17b758aae8b <|
  consChunk 288 0x80000000000aa649a7b2f68780000000000e281130c2cdfc80000000001dade2b3365349 <|
  consChunk 288 0x80000000000289e6e85c7522800000000004b3af876196a38000000000026da786daf761 <|
  consChunk 288 0x800000000002cf43cc22d27580000000000029dda41f49be8000000000050cad6280d370 <|
  consChunk 288 0x800000000001d6b5c4fc0f6580000000000153700fd93add800000000000a648cfb6c21a <|
  consChunk 288 0x8000000000000e9e7bda259080000000000179d1b2ba407880000000000021c23d88cf81 <|
  consChunk 288 0x800000000000000f8938903c80000000000015c954c7aa9a800000000000f55d962dec4e <|
  0x8000000000010b0aeb8f632880000000000080ab85635d7a800000000000000042b7b757

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2807` pass. -/
theorem node2807_first : firstCheck 2807 node2807 = true := by
  cega

/-- The fields `13` to `24` of the node `2807` pass. -/
theorem node2807_second : fieldsCheck 13 12 2807 node2807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
