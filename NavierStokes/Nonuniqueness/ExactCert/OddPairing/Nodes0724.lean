/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0712
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5792` to `5799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5792` to `5799`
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

* `node5792` to `node5799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5792_first`, `_second` to `node5799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5792 : ℕ :=
  consChunk 288 0x80000000000000000065de828000000000000000016670487ffffffffffffffffb1ad966 <|
  consChunk 288 0x800000000000000000367d587fffffffffffffffff9f363d7fffffffffffffffff959e15 <|
  consChunk 288 0x7fffffffffffffffffe5c9628000000000000000003297a77fffffffffffffffffd25368 <|
  consChunk 288 0x8000000000000000000fec297ffffffffffffffffff43863800000000000000000216855 <|
  consChunk 288 0x7ffffffffffffffffff5b1957ffffffffffffffffff02b028000000000000000000e2bbd <|
  consChunk 288 0x7fffffffffffffffffff4af98000000000000000000fad2680000000000000000003036b <|
  consChunk 288 0x7ffffffffffffffffffa76ef80000000000000000007672e7ffffffffffffffffff6fbd5 <|
  consChunk 288 0x7ffffffffffffffffff93dd47ffffffffffffffffffbb1f17ffffffffffffffffff63bb0 <|
  consChunk 288 0x8000000000003f1c246083cb80000000000bb79c0a1d0503800000000000000000015c2a <|
  consChunk 288 0x800000000000007c24c6a3d4800000000000012ad762622580000000000003ba8bb06a8e <|
  consChunk 288 0x800000000000010a4b93f2328000000000000000b950c955800000000000002556e10690 <|
  consChunk 288 0x8000000000000004e7360079800000000000000802f4126680000000000000186a818275 <|
  consChunk 288 0x800000000000000002d256e58000000000000000acba8eb680000000000000008f361144 <|
  consChunk 288 0x80000000000000002c579395800000000000000032bf3212800000000000000060a80e31 <|
  consChunk 288 0x800000000000000005b6c3ce8000000000000000a51721ed80000000000000000c41ff92 <|
  consChunk 288 0x80000000000000002ebfa86f8000000000000000151bca968000000000000000cdd9bec5 <|
  consChunk 288 0x80000000000000000033623980000000000000001f061b3a800000000000000036f61702 <|
  0x8000000000004789b89db5808000000000000a1d75d1ed25800000000000000005aa0892

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5792` pass. -/
theorem node5792_first : firstCheck 5792 node5792 = true := by
  cega

/-- The fields `13` to `24` of the node `5792` pass. -/
theorem node5792_second : fieldsCheck 13 12 5792 node5792 = true := by
  cega

/-- The stored value of the node `5793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5793 : ℕ :=
  consChunk 288 0x800000000000000000686f3b8000000000000000016237877ffffffffffffffffb36de8d <|
  consChunk 288 0x8000000000000000003936227fffffffffffffffff9d60717fffffffffffffffff93b77d <|
  consChunk 288 0x7fffffffffffffffffe303c0800000000000000000328da37fffffffffffffffffcfd5f1 <|
  consChunk 288 0x800000000000000000110e0d7ffffffffffffffffff20e9e80000000000000000023953d <|
  consChunk 288 0x7ffffffffffffffffff429397ffffffffffffffffff0aba58000000000000000000fe969 <|
  consChunk 288 0x7ffffffffffffffffffdf21b800000000000000000103ff1800000000000000000021a26 <|
  consChunk 288 0x7ffffffffffffffffffb581a8000000000000000000871aa7ffffffffffffffffff74a8b <|
  consChunk 288 0x7ffffffffffffffffff91a347ffffffffffffffffffc8c4a7ffffffffffffffffff5d375 <|
  consChunk 288 0x8000000000003e830136fe5c80000000000b9afeed2a0a9b80000000000000000000b8fe <|
  consChunk 288 0x800000000000007ab6a1ae358000000000000127f9a6d9fe80000000000003b0e585c4ad <|
  consChunk 288 0x8000000000000107b2344eac8000000000000000a1d027f48000000000000024ea343999 <|
  consChunk 288 0x8000000000000004d4fc52c48000000000000007dba249f1800000000000001824c633e1 <|
  consChunk 288 0x800000000000000002a7d3ef8000000000000000a37ef3628000000000000000898ee1ea <|
  consChunk 288 0x800000000000000029d15e29800000000000000031bc46b680000000000000005b6e2df8 <|
  consChunk 288 0x8000000000000000034a725b8000000000000000a3480aca8000000000000000098e28df <|
  consChunk 288 0x80000000000000002d81b2bc800000000000000013c646e68000000000000000cbb885ec <|
  consChunk 288 0x80000000000000000032049f80000000000000001e36d30a80000000000000003613056b <|
  0x800000000000475ba6128a5a8000000000000a1031ca3de78000000000000000059e05ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5793` pass. -/
theorem node5793_first : firstCheck 5793 node5793 = true := by
  cega

/-- The fields `13` to `24` of the node `5793` pass. -/
theorem node5793_second : fieldsCheck 13 12 5793 node5793 = true := by
  cega

/-- The stored value of the node `5794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5794 : ℕ :=
  consChunk 288 0x8000000000000000006d899380000000000000000160bf5d7ffffffffffffffffb4fc79b <|
  consChunk 288 0x8000000000000000003ded6f7fffffffffffffffff9969647fffffffffffffffff8f8405 <|
  consChunk 288 0x7fffffffffffffffffde986980000000000000000033294e7fffffffffffffffffcb93fb <|
  consChunk 288 0x80000000000000000012ec827fffffffffffffffffeeb996800000000000000000273885 <|
  consChunk 288 0x7ffffffffffffffffff1c6187ffffffffffffffffff1339c80000000000000000012a84a <|
  consChunk 288 0x7ffffffffffffffffffbf4ef800000000000000000114c4a80000000000000000000ce41 <|
  consChunk 288 0x7ffffffffffffffffffc8ff08000000000000000000a12267ffffffffffffffffff79fdd <|
  consChunk 288 0x7ffffffffffffffffff8cee87ffffffffffffffffffdbe347ffffffffffffffffff5192a <|
  consChunk 288 0x8000000000003deb44335d7f80000000000b7e9428a374d07fffffffffffffffffffcd98 <|
  consChunk 288 0x800000000000007957d1d90180000000000001253c54fc3380000000000003a760b1c4cd <|
  consChunk 288 0x80000000000001051c77bc2f8000000000000000940c233880000000000000248d6a7289 <|
  consChunk 288 0x8000000000000004c66bc6668000000000000007b92aa3938000000000000017e81cc345 <|
  consChunk 288 0x80000000000000000296b1f380000000000000009c64fede8000000000000000850834f2 <|
  consChunk 288 0x8000000000000000281ed461800000000000000030e6e6c1800000000000000058009ada <|
  consChunk 288 0x800000000000000001b090db8000000000000000a19eafe780000000000000000783ef6e <|
  consChunk 288 0x80000000000000002c571c5e800000000000000012f769a88000000000000000c9c308a8 <|
  consChunk 288 0x80000000000000000030aef680000000000000001d75746f8000000000000000358255af <|
  0x800000000000472e00058e4a8000000000000a03152cb15280000000000000000591fce9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5794` pass. -/
theorem node5794_first : firstCheck 5794 node5794 = true := by
  cega

/-- The fields `13` to `24` of the node `5794` pass. -/
theorem node5794_second : fieldsCheck 13 12 5794 node5794 = true := by
  cega

/-- The stored value of the node `5795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5795 : ℕ :=
  consChunk 288 0x8000000000000000007356b98000000000000000016027707ffffffffffffffffb675882 <|
  consChunk 288 0x800000000000000000432eb37fffffffffffffffff94daa37fffffffffffffffff8aabad <|
  consChunk 288 0x7fffffffffffffffffd9bd9c80000000000000000033f5c77fffffffffffffffffc6d7e6 <|
  consChunk 288 0x80000000000000000014fcdf7fffffffffffffffffeb16208000000000000000002b4071 <|
  consChunk 288 0x7fffffffffffffffffef295e7ffffffffffffffffff1bbb580000000000000000015ab5f <|
  consChunk 288 0x7ffffffffffffffffff9cd588000000000000000001279bc7fffffffffffffffffff69ae <|
  consChunk 288 0x7ffffffffffffffffffddd3b8000000000000000000bda477ffffffffffffffffff7f5d6 <|
  consChunk 288 0x7ffffffffffffffffff878837fffffffffffffffffff060d7ffffffffffffffffff44885 <|
  consChunk 288 0x8000000000003d54b16fed1280000000000b625f772e8f367ffffffffffffffffffecfb4 <|
  consChunk 288 0x80000000000000782139a0988000000000000122a8b40e52800000000000039e305551a5 <|
  consChunk 288 0x80000000000001028f93a94480000000000000009b91716a80000000000000244c49aee0 <|
  consChunk 288 0x8000000000000004bfe9d6ee8000000000000007a4df42f08000000000000017bc76f9d8 <|
  consChunk 288 0x800000000000000002a5adaa80000000000000009b6d37d4800000000000000083d5b8af <|
  consChunk 288 0x800000000000000028330ef9800000000000000030b8aa6b800000000000000058f6442e <|
  consChunk 288 0x8000000000000000023690948000000000000000a024f061800000000000000007aefb71 <|
  consChunk 288 0x80000000000000002bb8046a8000000000000000132559ac8000000000000000c848f298 <|
  consChunk 288 0x8000000000000000002f611780000000000000001d11566e8000000000000000355fb5cf <|
  0x80000000000047002679ba4880000000000009f5f3606afc800000000000000005860680

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5795` pass. -/
theorem node5795_first : firstCheck 5795 node5795 = true := by
  cega

/-- The fields `13` to `24` of the node `5795` pass. -/
theorem node5795_second : fieldsCheck 13 12 5795 node5795 = true := by
  cega

/-- The stored value of the node `5796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5796 : ℕ :=
  consChunk 288 0x80000000000000000077e9b58000000000000000015e78357ffffffffffffffffb7f6a64 <|
  consChunk 288 0x8000000000000000004773c07fffffffffffffffff91505b7fffffffffffffffff86eaba <|
  consChunk 288 0x7fffffffffffffffffd5b82480000000000000000034788e7fffffffffffffffffc2fbbb <|
  consChunk 288 0x80000000000000000016ae1c7fffffffffffffffffe80b798000000000000000002e8e43 <|
  consChunk 288 0x7fffffffffffffffffecfbd37ffffffffffffffffff23c67800000000000000000182ca5 <|
  consChunk 288 0x7ffffffffffffffffff7faf7800000000000000000136ba57ffffffffffffffffffe39bc <|
  consChunk 288 0x7ffffffffffffffffffefbc18000000000000000000d56747ffffffffffffffffff8463d <|
  consChunk 288 0x7ffffffffffffffffff834f6800000000000000000001f247ffffffffffffffffff3a012 <|
  consChunk 288 0x8000000000003cbedb9ee3c580000000000b4662483af8917ffffffffffffffffffdf79a <|
  consChunk 288 0x80000000000000770e71e5d68000000000000120262555cb8000000000000395560b41b5 <|
  consChunk 288 0x80000000000001000e0ad2048000000000000000b237ba7280000000000000241b140eaf <|
  consChunk 288 0x8000000000000004bf00c57080000000000000079cdf9ee880000000000000179b3c9162 <|
  consChunk 288 0x800000000000000002c112a080000000000000009f9c743c8000000000000000857aa943 <|
  consChunk 288 0x8000000000000000298f72b78000000000000000311ddf6880000000000000005d3a85e8 <|
  consChunk 288 0x800000000000000004695b4880000000000000009ec06ebd800000000000000009ca5c10 <|
  consChunk 288 0x80000000000000002bac8923800000000000000013f7c6538000000000000000c7315faf <|
  consChunk 288 0x8000000000000000002e1adc80000000000000001d0eb7e08000000000000000356c71a7 <|
  0x80000000000046d1ff05703580000000000009e8c53183448000000000000000057a265b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5796` pass. -/
theorem node5796_first : firstCheck 5796 node5796 = true := by
  cega

/-- The fields `13` to `24` of the node `5796` pass. -/
theorem node5796_second : fieldsCheck 13 12 5796 node5796 = true := by
  cega

/-- The stored value of the node `5797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5797 : ℕ :=
  consChunk 288 0x80000000000000000079aa908000000000000000015a103d7ffffffffffffffffb998575 <|
  consChunk 288 0x80000000000000000049799e7fffffffffffffffff901fc17fffffffffffffffff85b126 <|
  consChunk 288 0x7fffffffffffffffffd394b9800000000000000000344c227fffffffffffffffffc11df7 <|
  consChunk 288 0x8000000000000000001788517fffffffffffffffffe658f9800000000000000000303494 <|
  consChunk 288 0x7fffffffffffffffffebc9287ffffffffffffffffff2af7580000000000000000019882a <|
  consChunk 288 0x7ffffffffffffffffff6e76780000000000000000013d55c7ffffffffffffffffffd7e4a <|
  consChunk 288 0x7fffffffffffffffffffb3248000000000000000000e26f87ffffffffffffffffff88bed <|
  consChunk 288 0x7ffffffffffffffffff81d1480000000000000000000d0ad7ffffffffffffffffff35399 <|
  consChunk 288 0x8000000000003c2948c8095280000000000b2a9b74a72fc87ffffffffffffffffffd73dc <|
  consChunk 288 0x800000000000007605369a4e800000000000011d87f3a4fa800000000000038cad8d9f2c <|
  consChunk 288 0x80000000000000fd978d43658000000000000000c4ed4df68000000000000023de1e9193 <|
  consChunk 288 0x8000000000000004bbfa8233800000000000000796545bc38000000000000017735f04be <|
  consChunk 288 0x800000000000000002cb27738000000000000000a3ea823480000000000000008748e48c <|
  consChunk 288 0x80000000000000002ab2eaa18000000000000000317d6189800000000000000060d9a1da <|
  consChunk 288 0x8000000000000000067497e180000000000000009d4938e880000000000000000bfd75c2 <|
  consChunk 288 0x80000000000000002bcd1904800000000000000014939cf48000000000000000c600ce52 <|
  consChunk 288 0x8000000000000000002cdc1f80000000000000001d27370d8000000000000000353ed45f <|
  0x80000000000046a3862fbdf980000000000009db89d325528000000000000000056e5d18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5797` pass. -/
theorem node5797_first : firstCheck 5797 node5797 = true := by
  cega

/-- The fields `13` to `24` of the node `5797` pass. -/
theorem node5797_second : fieldsCheck 13 12 5797 node5797 = true := by
  cega

/-- The stored value of the node `5798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5798 : ℕ :=
  consChunk 288 0x80000000000000000077ac3080000000000000000151fbf17ffffffffffffffffbb68f18 <|
  consChunk 288 0x80000000000000000048848d7fffffffffffffffff920f447fffffffffffffffff87d52e <|
  consChunk 288 0x7fffffffffffffffffd3ef688000000000000000003335597fffffffffffffffffc1e536 <|
  consChunk 288 0x8000000000000000001745f97fffffffffffffffffe66dc98000000000000000002fa952 <|
  consChunk 288 0x7fffffffffffffffffebe2887ffffffffffffffffff31142800000000000000000195e93 <|
  consChunk 288 0x7ffffffffffffffffff6d001800000000000000000138a547ffffffffffffffffffd5c4e <|
  consChunk 288 0x7fffffffffffffffffffe2bc8000000000000000000e142b7ffffffffffffffffff8c3f2 <|
  consChunk 288 0x7ffffffffffffffffff83f5280000000000000000000f9b67ffffffffffffffffff3813b <|
  consChunk 288 0x8000000000003b93ad58c17c80000000000b0f0794ac4ac07ffffffffffffffffffd5f88 <|
  consChunk 288 0x8000000000000074ed819fd0800000000000011aadd25faa800000000000038412d4fb47 <|
  consChunk 288 0x80000000000000fb2a71b2938000000000000000c3426f8980000000000000237f4145c1 <|
  consChunk 288 0x8000000000000004aff78c29800000000000000786d46b5080000000000000173687ea43 <|
  consChunk 288 0x800000000000000002b4cece8000000000000000a37dfd47800000000000000086a73560 <|
  consChunk 288 0x80000000000000002a5bc99180000000000000003131529280000000000000006034186b <|
  consChunk 288 0x800000000000000006a55da080000000000000009bab39de80000000000000000c64ec8c <|
  consChunk 288 0x80000000000000002b9cebe8800000000000000014518a4e8000000000000000c434c8f8 <|
  consChunk 288 0x8000000000000000002ba4bd80000000000000001d06bcb880000000000000003495fa34 <|
  0x8000000000004674cb07d36180000000000009ce4595a21d80000000000000000562a802

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5798` pass. -/
theorem node5798_first : firstCheck 5798 node5798 = true := by
  cega

/-- The fields `13` to `24` of the node `5798` pass. -/
theorem node5798_second : fieldsCheck 13 12 5798 node5798 = true := by
  cega

/-- The stored value of the node `5799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5799 : ℕ :=
  consChunk 288 0x80000000000000000071daf28000000000000000014625517ffffffffffffffffbd69d6e <|
  consChunk 288 0x8000000000000000004484e57fffffffffffffffff972f907fffffffffffffffff8d6936 <|
  consChunk 288 0x7fffffffffffffffffd6d4eb800000000000000000312eff7fffffffffffffffffc55f71 <|
  consChunk 288 0x80000000000000000015e19b7fffffffffffffffffe853098000000000000000002ce0e3 <|
  consChunk 288 0x7fffffffffffffffffed4ea87ffffffffffffffffff3618a80000000000000000017a7dc <|
  consChunk 288 0x7ffffffffffffffffff7b9c78000000000000000001286de7ffffffffffffffffffdd697 <|
  consChunk 288 0x7fffffffffffffffffff88068000000000000000000d19627ffffffffffffffffff8ee18 <|
  consChunk 288 0x7ffffffffffffffffff89cf48000000000000000000097a47ffffffffffffffffff42b83 <|
  consChunk 288 0x8000000000003afe158f18de80000000000af3a1cb5d21bc7ffffffffffffffffffdbcd8 <|
  consChunk 288 0x8000000000000073c5efdd5680000000000001179d315e08800000000000037b8185e0fe <|
  consChunk 288 0x80000000000000f8c54e0b258000000000000000aced356c8000000000000022ffbf94c0 <|
  consChunk 288 0x80000000000000049a8ab4c280000000000000076d1b16918000000000000016e4b373c1 <|
  consChunk 288 0x8000000000000000028a13e080000000000000009db2b7a78000000000000000833b049d <|
  consChunk 288 0x8000000000000000289217b78000000000000000300e32a780000000000000005af845ab <|
  consChunk 288 0x800000000000000004d14bce800000000000000099f6d71a80000000000000000aa2a056 <|
  consChunk 288 0x80000000000000002af2d7a38000000000000000134884338000000000000000c1abc09e <|
  consChunk 288 0x8000000000000000002a749380000000000000001c91eda68000000000000000338dc968 <|
  0x800000000000464602c935f080000000000009c107029aca80000000000000000556ff3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5799` pass. -/
theorem node5799_first : firstCheck 5799 node5799 = true := by
  cega

/-- The fields `13` to `24` of the node `5799` pass. -/
theorem node5799_second : fieldsCheck 13 12 5799 node5799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
