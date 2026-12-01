/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0180
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1536` to `1543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1536` to `1543`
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

* `node1536` to `node1543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1536_first`, `_second` to `node1543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1536 : ℕ :=
  consChunk 288 0x8000000000000000263e12198000000000000000d5936c2f7fffffffffffffff41cd69e2 <|
  consChunk 288 0x80000000000000001f2ce3007fffffffffffffffd542ca137fffffffffffffffc4e9a0f5 <|
  consChunk 288 0x7fffffffffffffffee242590800000000000000010f5d9897fffffffffffffffe7932548 <|
  consChunk 288 0x80000000000000000887e4ff7ffffffffffffffff704f24a800000000000000011212de0 <|
  consChunk 288 0x7ffffffffffffffff91c59087ffffffffffffffff93427bf8000000000000000085f2615 <|
  consChunk 288 0x7ffffffffffffffffe10933e800000000000000007dc7db5800000000000000000176f1f <|
  consChunk 288 0x7ffffffffffffffffee2cbbd800000000000000004a0dd3d7ffffffffffffffffbdaabc4 <|
  consChunk 288 0x7ffffffffffffffffc7d40337ffffffffffffffffed48b1d7ffffffffffffffffb0543f9 <|
  consChunk 288 0x800000000000000061547b228000000000000000564d1a497ffffffffffffffffff293a3 <|
  consChunk 288 0x80000000000000003d79011a80000000000000004899733c80000000000000005bbec809 <|
  consChunk 288 0x800000000000000005187fce80000000000000002a45f2c0800000000000000035ffa9b3 <|
  consChunk 288 0x800000000000000011e5533880000000000000001b6d91998000000000000000236eb0e2 <|
  consChunk 288 0x8000000000000000001954ec80000000000000000cfa96a6800000000000000006e195d0 <|
  consChunk 288 0x80000000000000000317a422800000000000000001ca33f98000000000000000097f6d55 <|
  consChunk 288 0x8000000000000000048ad9638000000000000000001fc9ee80000000000000000521d603 <|
  consChunk 288 0x80000000000000000173341d80000000000000000186a911800000000000000001602143 <|
  consChunk 288 0x8000000000000000162d6813800000000000000000f0c36b8000000000000000007f4fa4 <|
  0x8000000000000224edc6bfa1800000000000016a6a4c297e8000000000000001a708970c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1536` pass. -/
theorem node1536_first : firstCheck 1536 node1536 = true := by
  cega

/-- The fields `13` to `24` of the node `1536` pass. -/
theorem node1536_second : fieldsCheck 13 12 1536 node1536 = true := by
  cega

/-- The stored value of the node `1537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1537 : ℕ :=
  consChunk 288 0x800000000000000025d590eb8000000000000000d271d0d77fffffffffffffff4494b6d7 <|
  consChunk 288 0x80000000000000001ed6a97a7fffffffffffffffd5c4eba27fffffffffffffffc5a9f164 <|
  consChunk 288 0x7fffffffffffffffee4b9fdd800000000000000010be250d7fffffffffffffffe7d2bbae <|
  consChunk 288 0x80000000000000000874200b7ffffffffffffffff7121c66800000000000000010f8d1a7 <|
  consChunk 288 0x7ffffffffffffffff927506d7ffffffffffffffff9500160800000000000000008511044 <|
  consChunk 288 0x7ffffffffffffffffe0bd237800000000000000007c631948000000000000000000f6dfb <|
  consChunk 288 0x7ffffffffffffffffeedf97780000000000000000499ae2d7ffffffffffffffffbebdaeb <|
  consChunk 288 0x7ffffffffffffffffc8866ad7ffffffffffffffffedff6487ffffffffffffffffb1308fc <|
  consChunk 288 0x80000000000000002a07e7bf800000000000000024d375487fffffffffffffffffed43b8 <|
  consChunk 288 0x80000000000000001ce33034800000000000000020ebb8748000000000000000285ca544 <|
  consChunk 288 0x800000000000000002720a9780000000000000001536d08880000000000000001a035e6e <|
  consChunk 288 0x8000000000000000093d38b180000000000000000dc931ae80000000000000001150102f <|
  consChunk 288 0x80000000000000000002fdd7800000000000000006bee34e80000000000000000382a33a <|
  consChunk 288 0x80000000000000000170ae1d800000000000000000fdb4a1800000000000000004e5677f <|
  consChunk 288 0x800000000000000002603feb800000000000000000022f34800000000000000002bacadd <|
  consChunk 288 0x800000000000000000d44778800000000000000000a69652800000000000000000c486fa <|
  consChunk 288 0x800000000000000015d52b6b800000000000000000849440800000000000000000297ac5 <|
  0x8000000000000209c5ab1bd18000000000000167b0544df08000000000000001a6eaf34f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1537` pass. -/
theorem node1537_first : firstCheck 1537 node1537 = true := by
  cega

/-- The fields `13` to `24` of the node `1537` pass. -/
theorem node1537_second : fieldsCheck 13 12 1537 node1537 = true := by
  cega

/-- The stored value of the node `1538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1538 : ℕ :=
  consChunk 288 0x8000000000000000258d980d8000000000000000cf7bbac37fffffffffffffff47342261 <|
  consChunk 288 0x80000000000000001e9a453f7fffffffffffffffd62b31107fffffffffffffffc64b6ae0 <|
  consChunk 288 0x7fffffffffffffffee5e16d08000000000000000108efcbd7fffffffffffffffe7fb94e9 <|
  consChunk 288 0x80000000000000000869bb537ffffffffffffffff710830b800000000000000010e31edb <|
  consChunk 288 0x7ffffffffffffffff9277bc37ffffffffffffffff96bef148000000000000000084fabe3 <|
  consChunk 288 0x7ffffffffffffffffdff1a4d800000000000000007b60deb80000000000000000002b368 <|
  consChunk 288 0x7ffffffffffffffffefd44c280000000000000000499e4987ffffffffffffffffbfd3114 <|
  consChunk 288 0x7ffffffffffffffffc9181b97ffffffffffffffffeef887e7ffffffffffffffffb1ca7fb <|
  consChunk 288 0x80000000000000001ac476c5800000000000000018b952ce7fffffffffffffffffe47a97 <|
  consChunk 288 0x80000000000000000f9dea5880000000000000001296fa808000000000000000187aca69 <|
  consChunk 288 0x8000000000000000010cf74d80000000000000000a9e53a980000000000000000d369764 <|
  consChunk 288 0x800000000000000003e33873800000000000000005b87107800000000000000007426604 <|
  consChunk 288 0x8000000000000000000ff76e800000000000000002bc52af80000000000000000158cf52 <|
  consChunk 288 0x800000000000000000c462a380000000000000000041504a800000000000000002088f2a <|
  consChunk 288 0x8000000000000000010d92c480000000000000000015b63f800000000000000000e7ee71 <|
  consChunk 288 0x8000000000000000003fbca58000000000000000006e13ff8000000000000000002f17f3 <|
  consChunk 288 0x8000000000000000157e38978000000000000000001f3dbc8000000000000000003653a1 <|
  0x800000000000020cdbad89328000000000000164fbca4f3f8000000000000001a6cc525f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1538` pass. -/
theorem node1538_first : firstCheck 1538 node1538 = true := by
  cega

/-- The fields `13` to `24` of the node `1538` pass. -/
theorem node1538_second : fieldsCheck 13 12 1538 node1538 = true := by
  cega

/-- The stored value of the node `1539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1539 : ℕ :=
  consChunk 288 0x8000000000000000255426588000000000000000cc9eb3d57fffffffffffffff49bcf40a <|
  consChunk 288 0x80000000000000001e6971cf7fffffffffffffffd684adc77fffffffffffffffc6de482f <|
  consChunk 288 0x7fffffffffffffffee67703780000000000000001063e6907fffffffffffffffe81a59a3 <|
  consChunk 288 0x8000000000000000086366087ffffffffffffffff708a134800000000000000010d598c3 <|
  consChunk 288 0x7ffffffffffffffff9230a6c7ffffffffffffffff987a72080000000000000000853baa3 <|
  consChunk 288 0x7ffffffffffffffffdef18f1800000000000000007a8af067ffffffffffffffffff4182c <|
  consChunk 288 0x7fffffffffffffffff0e2a178000000000000000049d45f07ffffffffffffffffc0e6f9f <|
  consChunk 288 0x7ffffffffffffffffc99a5197fffffffffffffffff00bb4d7ffffffffffffffffb246a83 <|
  consChunk 288 0x8000000000000000407f987280000000000000003c52a63d7fffffffffffffffffda4a9e <|
  consChunk 288 0x800000000000000020e957de800000000000000029b76b318000000000000000398d88a6 <|
  consChunk 288 0x8000000000000000021118ff8000000000000000137b8d2d80000000000000001a6c6bf2 <|
  consChunk 288 0x8000000000000000065746fc800000000000000009fc540880000000000000000da68f60 <|
  consChunk 288 0x80000000000000000035a33a80000000000000000450cede80000000000000000232acc9 <|
  consChunk 288 0x800000000000000001a4458080000000000000000031454a800000000000000003508022 <|
  consChunk 288 0x800000000000000001b0cb388000000000000000004a72248000000000000000012e5f8c <|
  consChunk 288 0x8000000000000000003178db8000000000000000010d4f6a8000000000000000001b9210 <|
  consChunk 288 0x800000000000000015288ae0800000000000000000146ee28000000000000000009c3c5f <|
  0x800000000000020d696dd15e80000000000001623eebad538000000000000001a6bd0f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1539` pass. -/
theorem node1539_first : firstCheck 1539 node1539 = true := by
  cega

/-- The fields `13` to `24` of the node `1539` pass. -/
theorem node1539_second : fieldsCheck 13 12 1539 node1539 = true := by
  cega

/-- The stored value of the node `1540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1540 : ℕ :=
  consChunk 288 0x80000000000000002514d6dd8000000000000000c9c5c8de7fffffffffffffff4c42b726 <|
  consChunk 288 0x80000000000000001e3405a07fffffffffffffffd6e275c77fffffffffffffffc774f15a <|
  consChunk 288 0x7fffffffffffffffee7522bb80000000000000001037cea47fffffffffffffffe83d6118 <|
  consChunk 288 0x8000000000000000085b1eaa7ffffffffffffffff7040fa3800000000000000010c45de4 <|
  consChunk 288 0x7ffffffffffffffff920fcc77ffffffffffffffff9a2d7018000000000000000085507ae <|
  consChunk 288 0x7ffffffffffffffffde118e78000000000000000079a3e467fffffffffffffffffe6d1ff <|
  consChunk 288 0x7fffffffffffffffff1dd3b18000000000000000049f07af7ffffffffffffffffc1f50e8 <|
  consChunk 288 0x7ffffffffffffffffca20ac47fffffffffffffffff10b4777ffffffffffffffffb2ce84d <|
  consChunk 288 0x80000000000000007c92ab43800000000000000072b3fff77fffffffffffffffffd10b5f <|
  consChunk 288 0x800000000000000042d4ffb480000000000000005390e855800000000000000070bd994c <|
  consChunk 288 0x800000000000000004aa2e25800000000000000028beac108000000000000000370679dd <|
  consChunk 288 0x80000000000000000ea8677f8000000000000000172aca5680000000000000001f50fbdc <|
  consChunk 288 0x80000000000000000055333580000000000000000a3d3129800000000000000005626398 <|
  consChunk 288 0x8000000000000000035b7533800000000000000000db89a5800000000000000007b97a27 <|
  consChunk 288 0x800000000000000003c97b528000000000000000007549da80000000000000000357cf8b <|
  consChunk 288 0x800000000000000000b66df480000000000000000202ef0e8000000000000000009a7604 <|
  consChunk 288 0x800000000000000014d41da58000000000000000006d2290800000000000000001086172 <|
  0x800000000000020e3f6a31c8800000000000015f767e71818000000000000001a6c15bf3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1540` pass. -/
theorem node1540_first : firstCheck 1540 node1540 = true := by
  cega

/-- The fields `13` to `24` of the node `1540` pass. -/
theorem node1540_second : fieldsCheck 13 12 1540 node1540 = true := by
  cega

/-- The stored value of the node `1541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1541 : ℕ :=
  consChunk 288 0x800000000000000024bd52aa8000000000000000c6de12c27fffffffffffffff4ed6ff7c <|
  consChunk 288 0x80000000000000001deb77c87fffffffffffffffd753e55d7fffffffffffffffc81ff9d4 <|
  consChunk 288 0x7fffffffffffffffee9346848000000000000000100622397fffffffffffffffe87190ea <|
  consChunk 288 0x8000000000000000084b821b7ffffffffffffffff70b6d21800000000000000010a4bf0e <|
  consChunk 288 0x7ffffffffffffffff9279d577ffffffffffffffff9bd35b98000000000000000084c31ce <|
  consChunk 288 0x7ffffffffffffffffdd9dab18000000000000000078748367fffffffffffffffffddc047 <|
  consChunk 288 0x7fffffffffffffffff29b7f68000000000000000049adad07ffffffffffffffffc2f979c <|
  consChunk 288 0x7ffffffffffffffffcabce817fffffffffffffffff1ce5537ffffffffffffffffb38769d <|
  consChunk 288 0x80000000000000009dc80ab980000000000000008f55b9a77fffffffffffffffffcad6ca <|
  consChunk 288 0x8000000000000000599e12b280000000000000006ddbe776800000000000000090d692ad <|
  consChunk 288 0x800000000000000006b58e8d800000000000000039069dc180000000000000004b9c3b42 <|
  consChunk 288 0x80000000000000001607ed5e800000000000000022762bbe80000000000000002dc22d93 <|
  consChunk 288 0x80000000000000000054e28180000000000000000fa7ff528000000000000000084b12f0 <|
  consChunk 288 0x80000000000000000482486a800000000000000001b42ce080000000000000000ba73197 <|
  consChunk 288 0x800000000000000005a0d78c8000000000000000007340308000000000000000059e3e06 <|
  consChunk 288 0x80000000000000000161b82680000000000000000285ca9680000000000000000143658c <|
  consChunk 288 0x80000000000000001480ec5a800000000000000000e03d4c800000000000000001226db4 <|
  0x800000000000021b545b5135800000000000015ca3ee632a8000000000000001a6d7ebf8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1541` pass. -/
theorem node1541_first : firstCheck 1541 node1541 = true := by
  cega

/-- The fields `13` to `24` of the node `1541` pass. -/
theorem node1541_second : fieldsCheck 13 12 1541 node1541 = true := by
  cega

/-- The stored value of the node `1542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1542 : ℕ :=
  consChunk 288 0x800000000000000024413f918000000000000000c3dabcbe7fffffffffffffff5185ab31 <|
  consChunk 288 0x80000000000000001d85fdd57fffffffffffffffd7e356617fffffffffffffffc8ea9375 <|
  consChunk 288 0x7fffffffffffffffeec9fd0c80000000000000000fcbca6e7fffffffffffffffe8bf990d <|
  consChunk 288 0x80000000000000000830f36a7ffffffffffffffff72484fc8000000000000000106f8a1c <|
  consChunk 288 0x7ffffffffffffffff93b272d7ffffffffffffffff9d693bd8000000000000000083440da <|
  consChunk 288 0x7ffffffffffffffffddc8f678000000000000000076d79f77fffffffffffffffffdace37 <|
  consChunk 288 0x7fffffffffffffffff3024f18000000000000000048dd8897ffffffffffffffffc3f1c10 <|
  consChunk 288 0x7ffffffffffffffffcb7b10f7fffffffffffffffff23976b7ffffffffffffffffb48a82b <|
  consChunk 288 0x800000000000000088bb685180000000000000007a9bc6197fffffffffffffffffc915ad <|
  consChunk 288 0x80000000000000005277f3f2800000000000000062e7e75680000000000000007f5f125b <|
  consChunk 288 0x8000000000000000068385e3800000000000000036e48341800000000000000047320628 <|
  consChunk 288 0x80000000000000001660f3638000000000000000228d857080000000000000002d10bf0f <|
  consChunk 288 0x8000000000000000003508f680000000000000001019608680000000000000000886922d <|
  consChunk 288 0x8000000000000000042586a780000000000000000208980880000000000000000bdc1bd0 <|
  consChunk 288 0x800000000000000005b207dc80000000000000000046117a800000000000000006215d4b <|
  consChunk 288 0x800000000000000001a6377a80000000000000000229f1bf8000000000000000018b2144 <|
  consChunk 288 0x8000000000000000142ef2888000000000000000010ecfbc800000000000000000d4df2c <|
  0x8000000000000232930129d58000000000000159ce00bc8b8000000000000001a6f8e07a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1542` pass. -/
theorem node1542_first : firstCheck 1542 node1542 = true := by
  cega

/-- The fields `13` to `24` of the node `1542` pass. -/
theorem node1542_second : fieldsCheck 13 12 1542 node1542 = true := by
  cega

/-- The stored value of the node `1543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1543 : ℕ :=
  consChunk 288 0x8000000000000000239cd3e38000000000000000c0b7aab27fffffffffffffff54526f80 <|
  consChunk 288 0x80000000000000001d0096b07fffffffffffffffd893f7d27fffffffffffffffc9d8397a <|
  consChunk 288 0x7fffffffffffffffef1bbeae80000000000000000f87d1037fffffffffffffffe92a23b0 <|
  consChunk 288 0x8000000000000000080a5ccf7ffffffffffffffff7511940800000000000000010228a7c <|
  consChunk 288 0x7ffffffffffffffff95ce3be7ffffffffffffffff9eee5298000000000000000080baf66 <|
  consChunk 288 0x7ffffffffffffffffdea2df68000000000000000074c1d517fffffffffffffffffde8c2e <|
  consChunk 288 0x7fffffffffffffffff309b10800000000000000004771d707ffffffffffffffffc4dd4a7 <|
  consChunk 288 0x7ffffffffffffffffcc5efed7fffffffffffffffff2448317ffffffffffffffffb5df921 <|
  consChunk 288 0x80000000000000004e66ac9780000000000000004544b31d7fffffffffffffffffcc344b <|
  consChunk 288 0x80000000000000003307859e80000000000000003b77802a80000000000000004a64905f <|
  consChunk 288 0x8000000000000000043ae39d800000000000000023ec1b7b80000000000000002d35b990 <|
  consChunk 288 0x80000000000000000f5ac95b80000000000000001749151480000000000000001db9026a <|
  consChunk 288 0x8000000000000000000fc95f80000000000000000b2956e4800000000000000005df552d <|
  consChunk 288 0x8000000000000000028eb2f080000000000000000192ae7080000000000000000824bd69 <|
  consChunk 288 0x800000000000000003ea750a80000000000000000012bbc5800000000000000004723e66 <|
  consChunk 288 0x8000000000000000014ace8e8000000000000000013986d9800000000000000001363fe2 <|
  consChunk 288 0x800000000000000013de2bcc800000000000000000d24f228000000000000000005eb418 <|
  0x800000000000021228db2d1c80000000000001570d06ea678000000000000001a70673df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1543` pass. -/
theorem node1543_first : firstCheck 1543 node1543 = true := by
  cega

/-- The fields `13` to `24` of the node `1543` pass. -/
theorem node1543_second : fieldsCheck 13 12 1543 node1543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
