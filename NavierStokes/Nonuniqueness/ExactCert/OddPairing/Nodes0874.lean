/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0862
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6992` to `6999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6992` to `6999`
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

* `node6992` to `node6999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6992_first`, `_second` to `node6999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6992 : ℕ :=
  consChunk 288 0x8000000000001c62b01d6a8a8000000000002299201d003d7fffffffffffe4173783d8ff <|
  consChunk 288 0x8000000000000905e6b2e6817fffffffffffeef1509e31287ffffffffffff3fe0e64e4aa <|
  consChunk 288 0x7ffffffffffff8527407619480000000000000c1a8cf06737ffffffffffff6c139c1ef9a <|
  consChunk 288 0x7ffffffffffffd7e5755a7557ffffffffffff850879f97b0800000000000033468b118b5 <|
  consChunk 288 0x7ffffffffffffad00e848e307fffffffffffff1580e68468800000000000025d5d8d87f0 <|
  consChunk 288 0x7fffffffffffffe76936235680000000000000c494102581800000000000024ca10b34af <|
  consChunk 288 0x7ffffffffffffd31e0b81feb80000000000003f3f164489b7fffffffffffffd959a959c1 <|
  consChunk 288 0x7ffffffffffffda6435968bb800000000000010816b8e8987fffffffffffffe010746540 <|
  consChunk 288 0x800000005a02b7d93153455f800000001ef003c18793ccc8800000000000003ba1f04d78 <|
  consChunk 288 0x800000000d5a123780ed67d3800000000df10fb2376543e28000000023f5c2e266f9cc83 <|
  consChunk 288 0x80000000006e5307e5e1727a8000000004da79b4841a61818000000005bf23394816a5bf <|
  consChunk 288 0x80000000011a27307bbd16218000000001ae7922a4dc5a898000000002626b7f695b9ec4 <|
  consChunk 288 0x800000000030008cabe381b68000000000c3c04ad7d2125b80000000001cf90752122d17 <|
  consChunk 288 0x800000000046cea96c227f7b80000000001736d7eda7be678000000000690c1fdf9c4fb0 <|
  consChunk 288 0x80000000002f02e1a3eda4c8800000000015aef9c62739eb80000000001ca3996d815740 <|
  consChunk 288 0x80000000000a597b7f9b525080000000002772408f13945280000000001dc2d555c5b744 <|
  consChunk 288 0x800000000000048420cbfbe18000000000090cc8411b7630800000000015abf0aa1321d1 <|
  0x800000000004167a4c6552b380000000000440e7bf33fff5800000000000000181f0954c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6992` pass. -/
theorem node6992_first : firstCheck 6992 node6992 = true := by
  cega

/-- The fields `13` to `24` of the node `6992` pass. -/
theorem node6992_second : fieldsCheck 13 12 6992 node6992 = true := by
  cega

/-- The stored value of the node `6993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6993 : ℕ :=
  consChunk 288 0x8000000000001debe51d22ba800000000000250043f2ea747fffffffffffe2bb77176604 <|
  consChunk 288 0x80000000000009b1a8db0b6f7fffffffffffee0ac1ab33127ffffffffffff30d8103d266 <|
  consChunk 288 0x7ffffffffffff7d64643341f80000000000000f182374df87ffffffffffff649efb37a70 <|
  consChunk 288 0x7ffffffffffffd842643cbb17ffffffffffff7ec6f9b4a758000000000000369d4639aa8 <|
  consChunk 288 0x7ffffffffffffa86d9367d9f7ffffffffffffefd01befbbc8000000000000274e239d769 <|
  consChunk 288 0x7fffffffffffffed9ea14f3d80000000000000dc226c91d980000000000002599912a153 <|
  consChunk 288 0x7ffffffffffffd1a89900a7f800000000000042897affc337fffffffffffffcf3dcce263 <|
  consChunk 288 0x7ffffffffffffd882d27c7098000000000000106df4bfad37fffffffffffffd6287f3361 <|
  consChunk 288 0x800000005d3b37a3c12c66318000000020460a20219d0e2780000000000000356b95bb54 <|
  consChunk 288 0x800000000ddceb12e64762fd800000000e690df317eee848800000002552c83923583382 <|
  consChunk 288 0x800000000071c774cee7f08980000000050876aef082903c8000000005f29da0df2758a5 <|
  consChunk 288 0x800000000125d803b384fada8000000001bd843ba7d19ab1800000000279456a7c29c5cc <|
  consChunk 288 0x800000000031934fe8331fb78000000000ca5b43479248b580000000001d02490bb7a6e2 <|
  consChunk 288 0x800000000048ffb62899609f800000000017ea84df9443c480000000006df3abf4f21586 <|
  consChunk 288 0x800000000031702d94f61eb98000000000164bc162637b2c80000000001d7965ace5fa2f <|
  consChunk 288 0x80000000000a8f63bb2bf2e980000000002882c0fa30b89980000000001ee596fa1fd4a3 <|
  consChunk 288 0x80000000000004afadcb5c1c80000000000934571ef02519800000000016b4cc468e60c4 <|
  0x8000000000042c55736b99b28000000000045795d1a6a4e180000000000000018a67d8c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6993` pass. -/
theorem node6993_first : firstCheck 6993 node6993 = true := by
  cega

/-- The fields `13` to `24` of the node `6993` pass. -/
theorem node6993_second : fieldsCheck 13 12 6993 node6993 = true := by
  cega

/-- The stored value of the node `6994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6994 : ℕ :=
  consChunk 288 0x8000000000001f860361fc8d8000000000002784ffea83f77fffffffffffe1522494c3a3 <|
  consChunk 288 0x8000000000000a66317ffd767fffffffffffed1aa1d2d9447ffffffffffff210c12e1b57 <|
  consChunk 288 0x7ffffffffffff7540f5431e68000000000000124707b907e7ffffffffffff5ce11711783 <|
  consChunk 288 0x7ffffffffffffd8b8951fee37ffffffffffff7840ec8026d80000000000003a17e81a326 <|
  consChunk 288 0x7ffffffffffffa3a4f8678ca7ffffffffffffee31b647f85800000000000028ccd8d1ad2 <|
  consChunk 288 0x7ffffffffffffff48e07dc6480000000000000f517e478eb800000000000026661796ded <|
  consChunk 288 0x7ffffffffffffd02de667ab7800000000000045f796a38bc7fffffffffffffc477df7fd8 <|
  consChunk 288 0x7ffffffffffffd68f253879c8000000000000104da7803e07fffffffffffffcb90e92477 <|
  consChunk 288 0x80000000609cbbcd0e82baef8000000021ae750c85c0693f800000000000002e64a4e811 <|
  consChunk 288 0x800000000e662934152e9607800000000ee6db17a0c6219b8000000026c092cbdb87e78f <|
  consChunk 288 0x8000000000757002f7279882800000000538a498f82ccc6c800000000628a1f563f3538e <|
  consChunk 288 0x8000000001321a9d68403c868000000001cd441bf186ab3880000000029142b2399fbe2f <|
  consChunk 288 0x8000000000333a0aec4cd2aa8000000000d1405e806f1be980000000001d0786dbec69e6 <|
  consChunk 288 0x80000000004b4a3bde04da36800000000018a396ae59cdc98000000000731e7a57ae5255 <|
  consChunk 288 0x800000000033feca1f1f4089800000000016ef9b0f0f82b980000000001e57c4501f5d8b <|
  consChunk 288 0x80000000000ac53ad944995f8000000000299da89d600a2280000000002011c3ed78cecf <|
  consChunk 288 0x80000000000004dd29c682368000000000095bccb127498d800000000017cb6ce96811e1 <|
  0x80000000000442c5e5c324898000000000046ed63d7d61578000000000000001931e5471

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6994` pass. -/
theorem node6994_first : firstCheck 6994 node6994 = true := by
  cega

/-- The fields `13` to `24` of the node `6994` pass. -/
theorem node6994_second : fieldsCheck 13 12 6994 node6994 = true := by
  cega

/-- The stored value of the node `6995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6995 : ℕ :=
  consChunk 288 0x80000000000021317ff690f78000000000002a2849c09c817fffffffffffdfdb170a310e <|
  consChunk 288 0x8000000000000b23d862ca957fffffffffffec20bb0f023b7ffffffffffff1075bc6b495 <|
  consChunk 288 0x7ffffffffffff6cb95d8dcd5800000000000015a9b6dbcfb7ffffffffffff54d9094708f <|
  consChunk 288 0x7ffffffffffffd94a53628577ffffffffffff71744f4fd5380000000000003db6ecb46a9 <|
  consChunk 288 0x7ffffffffffff9ea549b6dc87ffffffffffffec7bd9469ee80000000000002a51088cf7e <|
  consChunk 288 0x7ffffffffffffffc48f25e2b800000000000010f84bfc76d8000000000000272e92a89bb <|
  consChunk 288 0x7ffffffffffffceaeba941f88000000000000498a5c6ec537fffffffffffffb8ff0b7803 <|
  consChunk 288 0x7ffffffffffffd488eb763818000000000000101f10fff477fffffffffffffc04046c458 <|
  consChunk 288 0x800000006429dd384f87782a80000000232a8b72fe52d4ed80000000000000267a7c161b <|
  consChunk 288 0x800000000ef636040893efcd800000000f6ad526dd2fa46e8000000028402c628c214316 <|
  consChunk 288 0x8000000000795089f39b9b6580000000056b289da8780a3180000000066158e6e8c4d374 <|
  consChunk 288 0x80000000013ef6c20d9087fc8000000001ddc5614d50d1ae8000000002aa751f3476b7b2 <|
  consChunk 288 0x800000000034f618747797548000000000d874c1c578417e80000000001d08efcdaa4cbc <|
  consChunk 288 0x80000000004db00c4bbafd11800000000019624aee96ccfc80000000007890364cb76ce5 <|
  consChunk 288 0x800000000036b0689cfb0f0a8000000000179b05f34048d280000000001f3f63dc2d1ff8 <|
  consChunk 288 0x80000000000afaf94b09e9b780000000002ac3b2ce82f89e80000000002147903b87772b <|
  consChunk 288 0x800000000000050cad9a798c800000000009832772a7adfd800000000018f08d83a3aec8 <|
  0x80000000000459cec7c66aef80000000000486ab9ca1609280000000000000019c164dcd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6995` pass. -/
theorem node6995_first : firstCheck 6995 node6995 = true := by
  cega

/-- The fields `13` to `24` of the node `6995` pass. -/
theorem node6995_second : fieldsCheck 13 12 6995 node6995 = true := by
  cega

/-- The stored value of the node `6996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6996 : ℕ :=
  consChunk 288 0x80000000000022eec6b880408000000000002ceb0ba577a17fffffffffffde56378f1661 <|
  consChunk 288 0x8000000000000beaf45d99c27fffffffffffeb1cded50e8d7fffffffffffeff0e0283099 <|
  consChunk 288 0x7ffffffffffff63ca17180f880000000000001942ba331987ffffffffffff4c8643325e8 <|
  consChunk 288 0x7ffffffffffffd9fa14e4bf57ffffffffffff6a5f3c8fe0b8000000000000417aa25e93f <|
  consChunk 288 0x7ffffffffffff996cc7391007ffffffffffffeaad7e3a4bf80000000000002bd990394eb <|
  consChunk 288 0x8000000000000004e2905999800000000000012b79425e7e800000000000027f1cff4420 <|
  consChunk 288 0x7ffffffffffffcd2bfe4cdaa80000000000004d42ad803d27fffffffffffffacca44ac84 <|
  consChunk 288 0x7ffffffffffffd26ff3eb71c80000000000000fe09c2aa5c7fffffffffffffb42d10c644 <|
  consChunk 288 0x8000000067e56b063018d1248000000024bbb385083cfee1800000000000001d99088b1b <|
  consChunk 288 0x800000000f8d84765cd74834800000000ff561aa05a4a3ce8000000029d2b5931e2669c1 <|
  consChunk 288 0x80000000007d6d2b7032a8d28000000005a02b832c68417780000000069cee34ff8bd533 <|
  consChunk 288 0x80000000014c74a9777c48a68000000001ef15f1d43450e78000000002c4efbf7633db2b <|
  consChunk 288 0x800000000036c8f2877bd9e38000000000dffe203f33199880000000001d06c637e93748 <|
  consChunk 288 0x8000000000503326a69b749b80000000001a26e87558f20780000000007e4cbca74bcdeb <|
  consChunk 288 0x80000000003986cfcf026ad88000000000184e8e774166e48000000000203106640c6d59 <|
  consChunk 288 0x80000000000b309ab606748080000000002bf5af3210d3e08000000000228732ae82624c <|
  consChunk 288 0x800000000000053e536d0550800000000009aa684f2bc44280000000001a24f59706d344 <|
  0x800000000004717340e355fa8000000000049f187f0248b58000000000000001a55220f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6996` pass. -/
theorem node6996_first : firstCheck 6996 node6996 = true := by
  cega

/-- The fields `13` to `24` of the node `6996` pass. -/
theorem node6996_second : fieldsCheck 13 12 6996 node6996 = true := by
  cega

/-- The stored value of the node `6997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6997 : ℕ :=
  consChunk 288 0x80000000000024be3830fc0a8000000000002fce205310d67fffffffffffdcc3849e0a4f <|
  consChunk 288 0x8000000000000cbbdae1cebf7fffffffffffea0ee77b722d7fffffffffffeecce1270d66 <|
  consChunk 288 0x7ffffffffffff5a6fb0f8e0b80000000000001d14a6152137ffffffffffff43e89a0b563 <|
  consChunk 288 0x7ffffffffffffdaca7eabd607ffffffffffff62fff12b07180000000000004563250cb58 <|
  consChunk 288 0x7ffffffffffff93f9c13c0e97ffffffffffffe8c59e334d980000000000002d6516c91c4 <|
  consChunk 288 0x800000000000000e6fba62c48000000000000149059d29d8800000000000028ae772d466 <|
  consChunk 288 0x7ffffffffffffcba6c17a0668000000000000512155e03297fffffffffffff9fd05aa45d <|
  consChunk 288 0x7ffffffffffffd044217893a80000000000000f90905bfef7fffffffffffffa74da50f59 <|
  consChunk 288 0x800000006bd26ec25f69b542800000002663767bd228eb768000000000000013aa9e36d8 <|
  consChunk 288 0x80000000102c91b4ceeed9ca800000001086edcff2d1ba1a800000002b796789bd7aff6c <|
  consChunk 288 0x800000000081ca5316cee3d08000000005d7d9d3799be9a88000000006db90a644ecfdc8 <|
  consChunk 288 0x80000000015a9cfc6be0d69580000000020144fb32b9a83c8000000002e0c6dd172ad9cc <|
  consChunk 288 0x800000000038b43687d175108000000000e7e2b9f324b2ac80000000001d015d1fda6b51 <|
  consChunk 288 0x800000000052d5b78e4039c880000000001af1c21984bea1800000000084581a079b562f <|
  consChunk 288 0x80000000003c83db74b3b5588000000000190ad04ea86aac8000000000212d7e612f92f6 <|
  consChunk 288 0x80000000000b661eb9d992e980000000002d34817a7645d1800000000023d0e68bb43c42 <|
  consChunk 288 0x800000000000057236b913b0800000000009d193c2316e7280000000001b697a3b712672 <|
  0x80000000000489b670288584800000000004b81f5f542c388000000000000001aed4416a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6997` pass. -/
theorem node6997_first : firstCheck 6997 node6997 = true := by
  cega

/-- The fields `13` to `24` of the node `6997` pass. -/
theorem node6997_second : fieldsCheck 13 12 6997 node6997 = true := by
  cega

/-- The stored value of the node `6998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6998 : ℕ :=
  consChunk 288 0x80000000000026a02711af6280000000000032d24e5bf3fc7fffffffffffdb2315ed42e0 <|
  consChunk 288 0x8000000000000d96df52219d7fffffffffffe8f6b9d9f0927fffffffffffed9af655135a <|
  consChunk 288 0x7ffffffffffff50a6d5998438000000000000212218676c67ffffffffffff3b0055433ab <|
  consChunk 288 0x7ffffffffffffdbbe69c0af37ffffffffffff5b54d2715bb8000000000000497058774d5 <|
  consChunk 288 0x7ffffffffffff8e4a9c204627ffffffffffffe6c334ce55980000000000002ef2083cb71 <|
  consChunk 288 0x800000000000001906f40320800000000000016839db55c78000000000000296304d9f7f <|
  consChunk 288 0x7ffffffffffffca2040e75598000000000000552708ded0f7fffffffffffff9208103b1d <|
  consChunk 288 0x7ffffffffffffce056ee5ca280000000000000f2d10284207fffffffffffff9998480c91 <|
  consChunk 288 0x800000006ff43181df4eac61800000002823853bf727f700800000000000000897ced596 <|
  consChunk 288 0x8000000010d3e608593b3efb80000000111feeb373b787b8800000002d359664d5ae9eae <|
  consChunk 288 0x8000000000866cb7646aa3ef800000000612641bdc91e02680000000071d720ff5ed3a41 <|
  consChunk 288 0x80000000016978d567b666ab80000000021462fa4f5d6c388000000002fe0ffcac8d2c98 <|
  consChunk 288 0x80000000003ab9a9cb684b338000000000f0295e641813bf80000000001cf916628a878d <|
  consChunk 288 0x8000000000559a1a30b6260880000000001bc339c615168180000000008ab68a04777710 <|
  consChunk 288 0x80000000003fa97c361bb8ce800000000019d078c3f4c2c780000000002235ac1bc07d81 <|
  consChunk 288 0x80000000000b9b89ce9b060380000000002e8121bff6336c80000000002524edb842854b <|
  consChunk 288 0x80000000000005a8745a88cb800000000009f8b31fd9f2f580000000001cbeff7690c0af <|
  0x800000000004a29b429e62bf800000000004d1c274c440898000000000000001b89f3a7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6998` pass. -/
theorem node6998_first : firstCheck 6998 node6998 = true := by
  cega

/-- The fields `13` to `24` of the node `6998` pass. -/
theorem node6998_second : fieldsCheck 13 12 6998 node6998 = true := by
  cega

/-- The stored value of the node `6999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6999 : ℕ :=
  consChunk 288 0x8000000000002894d52bd26180000000000035f8427987117fffffffffffd97520f1b085 <|
  consChunk 288 0x8000000000000e7c521bc4c37fffffffffffe7d4474568d57fffffffffffec5abda948de <|
  consChunk 288 0x7ffffffffffff466c53b48ab8000000000000256db6586c87ffffffffffff31ce40a7f6b <|
  consChunk 288 0x7ffffffffffffdcd8e7c5afb7ffffffffffff535c75f6a8880000000000004da1dff6531 <|
  consChunk 288 0x7ffffffffffff885dd57b1f37ffffffffffffe4a54387bae8000000000000307e8fb25d0 <|
  consChunk 288 0x8000000000000024c0749157800000000000018925c51e8e80000000000002a0dc4c1a79 <|
  consChunk 288 0x7ffffffffffffc899ec5fcbd800000000000059545c435b17fffffffffffff836838c2c3 <|
  consChunk 288 0x7ffffffffffffcbb3f35c4a780000000000000eb417f97827fffffffffffff8b032b0167 <|
  consChunk 288 0x80000000744e42830e15ba788000000029fdbe21f6fd98a17ffffffffffffffc4743b8af <|
  consChunk 288 0x8000000011841626dff731d58000000011c0e1e918545cc5800000002f08b473094edc5c <|
  consChunk 288 0x80000000008b595c70c226bc80000000064fff578bcba293800000000762c77f2bf285f5 <|
  consChunk 288 0x80000000017911c7767b2f5380000000022881d5297b0a1580000000031ce1ebe8950c6a <|
  consChunk 288 0x80000000003cdb3ebf0ea4b38000000000f8d97774593df180000000001cee6296bc05b0 <|
  consChunk 288 0x80000000005882dbc5a61b6c80000000001c9bc3bfe242c88000000000916c785e2ac11a <|
  consChunk 288 0x800000000042f9b86949ff1f80000000001aa04944e3b94f8000000000234a7cc5146d47 <|
  consChunk 288 0x80000000000bd0e640e3daa180000000002fdc9e0b4659518000000000268393420a82e9 <|
  consChunk 288 0x80000000000005e12a991cb580000000000a1fd5eaf4525480000000001e267a21786643 <|
  0x800000000004bc247b8adf00800000000004ec03bf075b958000000000000001c2b5afe4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6999` pass. -/
theorem node6999_first : firstCheck 6999 node6999 = true := by
  cega

/-- The fields `13` to `24` of the node `6999` pass. -/
theorem node6999_second : fieldsCheck 13 12 6999 node6999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
