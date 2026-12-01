/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0699
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5688` to `5695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5688` to `5695`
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

* `node5688` to `node5695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5688_first`, `_second` to `node5695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5688 : ℕ :=
  consChunk 288 0x800000000000000004eaa8f480000000000000000fb3ecbc7fffffffffffffffcc57892c <|
  consChunk 288 0x800000000000000002d2ecce7ffffffffffffffffb68cd137ffffffffffffffffaecac39 <|
  consChunk 288 0x7ffffffffffffffffe6c741680000000000000000243a9217ffffffffffffffffd9f4602 <|
  consChunk 288 0x800000000000000000def32a7fffffffffffffffff2e201c800000000000000001cc729e <|
  consChunk 288 0x7fffffffffffffffff54bbcd7fffffffffffffffff5ae797800000000000000000de7c92 <|
  consChunk 288 0x7fffffffffffffffffc8f07d800000000000000000c8cae280000000000000000002d615 <|
  consChunk 288 0x7fffffffffffffffffdf32e580000000000000000077fbf97fffffffffffffffffa298ef <|
  consChunk 288 0x7fffffffffffffffffad1fe67fffffffffffffffffeafaed7fffffffffffffffff809c4a <|
  consChunk 288 0x800000000000961caf8cd4a480000000001bacaeef35818a7ffffffffffffffffff8e4c7 <|
  consChunk 288 0x800000000000011cefc6513380000000000002d2e7d2abfb80000000000008a7e90ca5a3 <|
  consChunk 288 0x8000000000000271ae99f47b8000000000000001b844d6c0800000000000005be4c47d58 <|
  consChunk 288 0x800000000000000c011f3df18000000000000011eba406cb800000000000003b739d1693 <|
  consChunk 288 0x800000000000000009b0ce9080000000000000015d3211bb8000000000000001303d2183 <|
  consChunk 288 0x8000000000000000565589168000000000000000733f11b08000000000000000eb5eddac <|
  consChunk 288 0x800000000000000002b2b6c1800000000000000195ff925680000000000000000fd5267b <|
  consChunk 288 0x80000000000000006bb74cf0800000000000000028b0aa308000000000000001e0dcf746 <|
  consChunk 288 0x8000000000000000022016cb80000000000000004705307d800000000000000088f1faa3 <|
  0x8000000000005a288a30cea1800000000000104348a7087c80000000000000000b71cdac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5688` pass. -/
theorem node5688_first : firstCheck 5688 node5688 = true := by
  cega

/-- The fields `13` to `24` of the node `5688` pass. -/
theorem node5688_second : fieldsCheck 13 12 5688 node5688 = true := by
  cega

/-- The stored value of the node `5689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5689 : ℕ :=
  consChunk 288 0x800000000000000004eedfe880000000000000000f82e05a7fffffffffffffffcd39ebe5 <|
  consChunk 288 0x800000000000000002db7f3a7ffffffffffffffffb67abc47ffffffffffffffffaec2cc3 <|
  consChunk 288 0x7ffffffffffffffffe617f468000000000000000023f8f9d7ffffffffffffffffd970342 <|
  consChunk 288 0x800000000000000000e304f87fffffffffffffffff24cbb0800000000000000001d4229e <|
  consChunk 288 0x7fffffffffffffffff4e45fe7fffffffffffffffff5e8b90800000000000000000e5a674 <|
  consChunk 288 0x7fffffffffffffffffc29dbb800000000000000000ca439b7ffffffffffffffffffe4f1b <|
  consChunk 288 0x7fffffffffffffffffe3c7ff8000000000000000007c5c527fffffffffffffffffa4c6a9 <|
  consChunk 288 0x7fffffffffffffffffad010e7fffffffffffffffffef5ed47fffffffffffffffff7f758d <|
  consChunk 288 0x80000000000094ffeed32e7880000000001b78f29858d8167ffffffffffffffffff5c520 <|
  consChunk 288 0x800000000000011b178065ac80000000000002cd8087747680000000000008987df3654d <|
  consChunk 288 0x800000000000026d27af0f8f8000000000000001c684bd50800000000000005b42c64e6a <|
  consChunk 288 0x800000000000000bef370eb88000000000000011d7b01fa6800000000000003b0ba623a5 <|
  consChunk 288 0x800000000000000009b31c9480000000000000015fe87e5e800000000000000130c7c53d <|
  consChunk 288 0x8000000000000000577666a2800000000000000072f106a78000000000000000ecee5e0f <|
  consChunk 288 0x80000000000000000475a725800000000000000192f3e33980000000000000001165c7c5 <|
  consChunk 288 0x80000000000000006b34dacf8000000000000000296c850a8000000000000001ddd5e53a <|
  consChunk 288 0x800000000000000002158f63800000000000000046baa78e8000000000000000885343db <|
  0x80000000000059fa215eb3e08000000000001031fd2d3f1180000000000000000b61787a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5689` pass. -/
theorem node5689_first : firstCheck 5689 node5689 = true := by
  cega

/-- The fields `13` to `24` of the node `5689` pass. -/
theorem node5689_second : fieldsCheck 13 12 5689 node5689 = true := by
  cega

/-- The stored value of the node `5690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5690 : ℕ :=
  consChunk 288 0x800000000000000004ec4e7480000000000000000f4bdf697fffffffffffffffce1ee50d <|
  consChunk 288 0x800000000000000002de9cf57ffffffffffffffffb6c2ae77ffffffffffffffffaf1b5e0 <|
  consChunk 288 0x7ffffffffffffffffe5b28e780000000000000000239deee7ffffffffffffffffd939a0c <|
  consChunk 288 0x800000000000000000e508ae7fffffffffffffffff1ec7fe800000000000000001d7ca3b <|
  consChunk 288 0x7fffffffffffffffff4a39a57fffffffffffffffff620460800000000000000000e9ff40 <|
  consChunk 288 0x7fffffffffffffffffbe24b3800000000000000000ca72ec7ffffffffffffffffffaec5c <|
  consChunk 288 0x7fffffffffffffffffe758cd8000000000000000007f16d57fffffffffffffffffa6d3f1 <|
  consChunk 288 0x7fffffffffffffffffad49bb7ffffffffffffffffff2be797fffffffffffffffff7f2d78 <|
  consChunk 288 0x80000000000093e428a6ef0180000000001b458c3113fb0d7ffffffffffffffffff37842 <|
  consChunk 288 0x80000000000001195455eb3180000000000002c8095e6db380000000000008895e415681 <|
  consChunk 288 0x8000000000000268b05fd5b68000000000000001d6ea119c800000000000005a9c6ed542 <|
  consChunk 288 0x800000000000000bddb960268000000000000011c9d844c2800000000000003aa200b6fc <|
  consChunk 288 0x800000000000000009a8a97e800000000000000164cddccc8000000000000001329d65e8 <|
  consChunk 288 0x800000000000000058d78baa800000000000000072e3414e8000000000000000ef3da449 <|
  consChunk 288 0x800000000000000006bfc44b80000000000000018fe0aff6800000000000000013e07ada <|
  consChunk 288 0x80000000000000006b1f997c80000000000000002a2bb56c8000000000000001dae8cfc0 <|
  consChunk 288 0x8000000000000000020b35ec800000000000000046b55a818000000000000000878bf2f9 <|
  0x80000000000059cb87a939678000000000001020aa6361b280000000000000000b513b74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5690` pass. -/
theorem node5690_first : firstCheck 5690 node5690 = true := by
  cega

/-- The fields `13` to `24` of the node `5690` pass. -/
theorem node5690_second : fieldsCheck 13 12 5690 node5690 = true := by
  cega

/-- The stored value of the node `5691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5691 : ℕ :=
  consChunk 288 0x800000000000000004de7eb980000000000000000f0a55747fffffffffffffffcf0ac430 <|
  consChunk 288 0x800000000000000002d8bda07ffffffffffffffffb7a062c7ffffffffffffffffb014efc <|
  consChunk 288 0x7ffffffffffffffffe5c610f800000000000000002317a577ffffffffffffffffd982cce <|
  consChunk 288 0x800000000000000000e3af3a7fffffffffffffffff1e2cd7800000000000000001d4d086 <|
  consChunk 288 0x7fffffffffffffffff4a1df07fffffffffffffffff654082800000000000000000e9bbb5 <|
  consChunk 288 0x7fffffffffffffffffbcacf9800000000000000000c882327ffffffffffffffffff96039 <|
  consChunk 288 0x7fffffffffffffffffe947c38000000000000000007f1f667fffffffffffffffffa8b244 <|
  consChunk 288 0x7fffffffffffffffffae3f557ffffffffffffffffff47af97fffffffffffffffff805525 <|
  consChunk 288 0x80000000000092c953712ece80000000001b1276a6a38fef7ffffffffffffffffff280a9 <|
  consChunk 288 0x8000000000000117868df2a380000000000002c266c60649800000000000087a5189cafa <|
  consChunk 288 0x800000000000026444f617498000000000000001d78318858000000000000059dbb7ef53 <|
  consChunk 288 0x800000000000000bc5aba0df8000000000000011b5cc775f800000000000003a289b9b4d <|
  consChunk 288 0x8000000000000000097ea9da800000000000000166653650800000000000000132c89359 <|
  consChunk 288 0x80000000000000005906eba58000000000000000726b389f8000000000000000ee6d46c3 <|
  consChunk 288 0x800000000000000007b02afb80000000000000018cabc051800000000000000015311df1 <|
  consChunk 288 0x80000000000000006aea34b680000000000000002a2badfb8000000000000001d798722e <|
  consChunk 288 0x8000000000000000020109b980000000000000004695673f8000000000000000865321f0 <|
  0x800000000000599cc8b9a4d9800000000000100f54a17a6180000000000000000b411377

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5691` pass. -/
theorem node5691_first : firstCheck 5691 node5691 = true := by
  cega

/-- The fields `13` to `24` of the node `5691` pass. -/
theorem node5691_second : fieldsCheck 13 12 5691 node5691 = true := by
  cega

/-- The stored value of the node `5692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5692 : ℕ :=
  consChunk 288 0x800000000000000004c396a480000000000000000ebc55f87fffffffffffffffcfff5cc9 <|
  consChunk 288 0x800000000000000002c869ac7ffffffffffffffffb92cad67ffffffffffffffffb1ca638 <|
  consChunk 288 0x7ffffffffffffffffe665f1280000000000000000225eacc7ffffffffffffffffda608e6 <|
  consChunk 288 0x800000000000000000de6e827fffffffffffffffff23d815800000000000000001ca213e <|
  consChunk 288 0x7fffffffffffffffff4e94fe7fffffffffffffffff6838f2800000000000000000e41d0b <|
  consChunk 288 0x7fffffffffffffffffbeb0d8800000000000000000c4185d7ffffffffffffffffff9f3c5 <|
  consChunk 288 0x7fffffffffffffffffe954478000000000000000007c06ab7fffffffffffffffffaa5be5 <|
  consChunk 288 0x7fffffffffffffffffafff007ffffffffffffffffff452e67fffffffffffffffff8328ef <|
  consChunk 288 0x80000000000091afa73bce2f80000000001adfab5410507b7ffffffffffffffffff31443 <|
  consChunk 288 0x8000000000000115a07c273680000000000002bc9b7de7e1800000000000086b39ff48e5 <|
  consChunk 288 0x800000000000025fe1a1d3ec8000000000000001c2ac34398000000000000058fce19be5 <|
  consChunk 288 0x800000000000000ba4b6b3a1800000000000001195d4111080000000000000399c1b4d18 <|
  consChunk 288 0x8000000000000000093d7bbe80000000000000016225b4b680000000000000012fe61932 <|
  consChunk 288 0x80000000000000005798fa9b80000000000000007124a6328000000000000000e8fc2eb1 <|
  consChunk 288 0x8000000000000000068007b48000000000000001895f5c328000000000000000143ffb04 <|
  consChunk 288 0x80000000000000006a32ce7d8000000000000000294abe928000000000000001d39eba91 <|
  consChunk 288 0x800000000000000001f70a1c80000000000000004619365d800000000000000084b635b0 <|
  0x800000000000596e0891aad28000000000000ffe08c55b6680000000000000000b30f76d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5692` pass. -/
theorem node5692_first : firstCheck 5692 node5692 = true := by
  cega

/-- The fields `13` to `24` of the node `5692` pass. -/
theorem node5692_second : fieldsCheck 13 12 5692 node5692 = true := by
  cega

/-- The stored value of the node `5693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5693 : ℕ :=
  consChunk 288 0x8000000000000000049cb15480000000000000000e62f8c97fffffffffffffffd0fbb0bc <|
  consChunk 288 0x800000000000000002ae813b7ffffffffffffffffbb58cd97ffffffffffffffffb42bf4a <|
  consChunk 288 0x7ffffffffffffffffe7866b88000000000000000021775597ffffffffffffffffdbc67b1 <|
  consChunk 288 0x800000000000000000d59b6a7fffffffffffffffff2f43b9800000000000000001b860f9 <|
  consChunk 288 0x7fffffffffffffffff573d427fffffffffffffffff6af28c800000000000000000d99501 <|
  consChunk 288 0x7fffffffffffffffffc3e632800000000000000000bd6abe7ffffffffffffffffffc78fe <|
  consChunk 288 0x7fffffffffffffffffe7a6e0800000000000000000760f0f7fffffffffffffffffabd4f3 <|
  consChunk 288 0x7fffffffffffffffffb278117ffffffffffffffffff26e9f7fffffffffffffffff878510 <|
  consChunk 288 0x800000000000909796b7276e80000000001aad235e4c046f7ffffffffffffffffff51242 <|
  consChunk 288 0x8000000000000113adfe580580000000000002b6cce646e1800000000000085c1ff9b9f1 <|
  consChunk 288 0x800000000000025b83c162c28000000000000001a40a6d77800000000000005813bdd27d <|
  consChunk 288 0x800000000000000b7f92220d80000000000000116ee19a7e80000000000000390818ac86 <|
  consChunk 288 0x80000000000000000901987080000000000000015a7504e980000000000000012b35a205 <|
  consChunk 288 0x8000000000000000557afa2380000000000000006f4af5eb8000000000000000e12029db <|
  consChunk 288 0x80000000000000000426e0098000000000000001862047b7800000000000000011d531fd <|
  consChunk 288 0x8000000000000000690df1b38000000000000000282166a18000000000000001cf31c77b <|
  consChunk 288 0x800000000000000001ed366d8000000000000000454fd7f98000000000000000831020a6 <|
  0x800000000000593fadb9a1238000000000000feceac998dc80000000000000000b20ce36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5693` pass. -/
theorem node5693_first : firstCheck 5693 node5693 = true := by
  cega

/-- The fields `13` to `24` of the node `5693` pass. -/
theorem node5693_second : fieldsCheck 13 12 5693 node5693 = true := by
  cega

/-- The stored value of the node `5694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5694 : ℕ :=
  consChunk 288 0x8000000000000000046d92bb80000000000000000e020d4e7fffffffffffffffd1fc38c7 <|
  consChunk 288 0x8000000000000000028dffba7ffffffffffffffffbdf26987ffffffffffffffffb7037bb <|
  consChunk 288 0x7ffffffffffffffffe8ffada80000000000000000207085f7ffffffffffffffffdd8a415 <|
  consChunk 288 0x800000000000000000ca530d7fffffffffffffffff3ea9eb800000000000000001a1c0d0 <|
  consChunk 288 0x7fffffffffffffffff62cbb97fffffffffffffffff6d7cc7800000000000000000cba73a <|
  consChunk 288 0x7fffffffffffffffffcb5267800000000000000000b52ea6800000000000000000005710 <|
  consChunk 288 0x7fffffffffffffffffe4c6688000000000000000006e1ae87fffffffffffffffffad2a57 <|
  consChunk 288 0x7fffffffffffffffffb570987fffffffffffffffffef55877fffffffffffffffff8cef48 <|
  consChunk 288 0x8000000000008f819ffe02b380000000001a7ad9011436617ffffffffffffffffff80be3 <|
  consChunk 288 0x8000000000000111c632f32980000000000002b12c0994e9800000000000084d1b61fc8a <|
  consChunk 288 0x8000000000000257299c934880000000000000018f5d7eeb80000000000000573e07eca0 <|
  consChunk 288 0x800000000000000b5eb30bd780000000000000114bb4b87a80000000000000387f556f2e <|
  consChunk 288 0x800000000000000008e3e47f8000000000000001548ad85580000000000000012777ebb8 <|
  consChunk 288 0x80000000000000005428606b80000000000000006d9144928000000000000000db146937 <|
  consChunk 288 0x8000000000000000028f63b78000000000000001830d856580000000000000000fefa31c <|
  consChunk 288 0x800000000000000067edb090800000000000000027822e618000000000000001cae65365 <|
  consChunk 288 0x800000000000000001e38e04800000000000000044880533800000000000000081c24388 <|
  0x800000000000591199b243f68000000000000fdbf00534c780000000000000000b109f34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5694` pass. -/
theorem node5694_first : firstCheck 5694 node5694 = true := by
  cega

/-- The fields `13` to `24` of the node `5694` pass. -/
theorem node5694_second : fieldsCheck 13 12 5694 node5694 = true := by
  cega

/-- The stored value of the node `5695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5695 : ℕ :=
  consChunk 288 0x8000000000000000043bc93e80000000000000000d9f38997fffffffffffffffd2fbb818 <|
  consChunk 288 0x8000000000000000026b4bd37ffffffffffffffffc0af2cd7ffffffffffffffffba00eed <|
  consChunk 288 0x7ffffffffffffffffea97040800000000000000001f6047e7ffffffffffffffffdf6d6a7 <|
  consChunk 288 0x800000000000000000be39057fffffffffffffffff4f6d93800000000000000001897cf7 <|
  consChunk 288 0x7fffffffffffffffff6f58387fffffffffffffffff6fee3a800000000000000000bc8fe6 <|
  consChunk 288 0x7fffffffffffffffffd38412800000000000000000ac6f9480000000000000000004ad8a <|
  consChunk 288 0x7fffffffffffffffffe179028000000000000000006578467fffffffffffffffffae6ed5 <|
  consChunk 288 0x7fffffffffffffffffb892be7fffffffffffffffffebced87fffffffffffffffff92b30d <|
  consChunk 288 0x8000000000008e6e11ed873080000000001a48c896ea240a7ffffffffffffffffffb5df6 <|
  consChunk 288 0x800000000000010ff418f11b80000000000002abd4a300ce800000000000083e30d57b88 <|
  consChunk 288 0x8000000000000252d14d1db5800000000000000190a1371680000000000000568d7657b4 <|
  consChunk 288 0x800000000000000b47db96bc800000000000001133362ea280000000000000380df317c9 <|
  consChunk 288 0x800000000000000008e4e1ef80000000000000015401d8e88000000000000001268eb319 <|
  consChunk 288 0x8000000000000000546b82a680000000000000006c9815478000000000000000d9bc0e61 <|
  consChunk 288 0x80000000000000000303e4f980000000000000018024c62a8000000000000000101b8f5f <|
  consChunk 288 0x8000000000000000673b272d800000000000000027c9f0fe8000000000000001c744db7e <|
  consChunk 288 0x800000000000000001da103c8000000000000000440ac35f800000000000000080e898f4 <|
  0x80000000000058e37d1d22a58000000000000fcafcd9043780000000000000000b007dbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5695` pass. -/
theorem node5695_first : firstCheck 5695 node5695 = true := by
  cega

/-- The fields `13` to `24` of the node `5695` pass. -/
theorem node5695_second : fieldsCheck 13 12 5695 node5695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
