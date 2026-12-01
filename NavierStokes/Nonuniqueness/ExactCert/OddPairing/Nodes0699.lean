/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0687
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5592` to `5599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5592` to `5599`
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

* `node5592` to `node5599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5592_first`, `_second` to `node5599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5592 : ℕ :=
  consChunk 288 0x80000000000000001a141896800000000000000056c467047ffffffffffffffeec0f2178 <|
  consChunk 288 0x80000000000000000f089f757fffffffffffffffe76c75487fffffffffffffffe48bf449 <|
  consChunk 288 0x7ffffffffffffffff7b6abbd80000000000000000c2896ee7ffffffffffffffff3696b53 <|
  consChunk 288 0x800000000000000004978ee27ffffffffffffffffbcc5a9a8000000000000000097be9d3 <|
  consChunk 288 0x7ffffffffffffffffc8cf9557ffffffffffffffffc7223098000000000000000048005d1 <|
  consChunk 288 0x7ffffffffffffffffefd0ebf8000000000000000042f9efd800000000000000000284512 <|
  consChunk 288 0x7fffffffffffffffff36f80d80000000000000000269a8e67ffffffffffffffffdfb4c51 <|
  consChunk 288 0x7ffffffffffffffffe41dac47fffffffffffffffff72fbc77ffffffffffffffffd58db13 <|
  consChunk 288 0x800000000001266e399c400d8000000000355fdf664af54c7fffffffffffffffffebb4c5 <|
  consChunk 288 0x8000000000000204a7e39f6f80000000000005c4f57bde47800000000000100a8bc52288 <|
  consChunk 288 0x80000000000004a8f01538f480000000000000056f3416a180000000000000c4e5d3bdcd <|
  consChunk 288 0x8000000000000019c9a1335c800000000000001fa2535eba800000000000007c1f7dc192 <|
  consChunk 288 0x80000000000000002b635edc80000000000000023a67766980000000000000020b9f1fcf <|
  consChunk 288 0x80000000000000007f8e6a4a8000000000000000d5109a8680000000000000024f0dd2d2 <|
  consChunk 288 0x8000000000000000086a5b70800000000000000363fbba0c80000000000000001b8ea2e6 <|
  consChunk 288 0x8000000000000000d72e551380000000000000003b2485c2800000000000000389d36d91 <|
  consChunk 288 0x80000000000000000bb1d2b080000000000000008b1c8bfb800000000000000130f4ae35 <|
  0x8000000000006c4f28db416980000000000017d1f4d0768b8000000000000000124eb916

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5592` pass. -/
theorem node5592_first : firstCheck 5592 node5592 = true := by
  cega

/-- The fields `13` to `24` of the node `5592` pass. -/
theorem node5592_second : fieldsCheck 13 12 5592 node5592 = true := by
  cega

/-- The stored value of the node `5593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5593 : ℕ :=
  consChunk 288 0x800000000000000019cba0988000000000000000557aa74c7ffffffffffffffef04e0bcf <|
  consChunk 288 0x80000000000000000ee5925a7fffffffffffffffe7b521c37fffffffffffffffe4df5978 <|
  consChunk 288 0x7ffffffffffffffff7c2391780000000000000000bff22e27ffffffffffffffff385420e <|
  consChunk 288 0x8000000000000000048ecddb7ffffffffffffffffbcd6b3280000000000000000968d765 <|
  consChunk 288 0x7ffffffffffffffffc8f556d7ffffffffffffffffc817ca88000000000000000047b5bf1 <|
  consChunk 288 0x7ffffffffffffffffef82f0d80000000000000000424c82b800000000000000000221527 <|
  consChunk 288 0x7fffffffffffffffff3f1ae180000000000000000267d32d7ffffffffffffffffe043230 <|
  consChunk 288 0x7ffffffffffffffffe470b597fffffffffffffffff7a34b57ffffffffffffffffd5f76dc <|
  consChunk 288 0x8000000000012474d84a0eb8800000000035078a544787f77fffffffffffffffffe802c8 <|
  consChunk 288 0x800000000000020199817e4d80000000000005ba291d80df8000000000000ff207f4ff17 <|
  consChunk 288 0x80000000000004a15e2fc4a080000000000000054c4f4ed180000000000000c347746007 <|
  consChunk 288 0x80000000000000198fc04b11800000000000001f67eb2422800000000000007b265c8fe7 <|
  consChunk 288 0x80000000000000002a81f3db800000000000000231b20a7c80000000000000020566fea9 <|
  consChunk 288 0x80000000000000007d95a6628000000000000000d3513b868000000000000002459d897a <|
  consChunk 288 0x800000000000000006515c3980000000000000035cc671838000000000000000191d2a2c <|
  consChunk 288 0x8000000000000000d4dad35980000000000000003a25242280000000000000038422ef24 <|
  consChunk 288 0x80000000000000000b8121bf800000000000000089af6a9680000000000000012e14ef6a <|
  0x8000000000006c1c74e5400580000000000017baa74fcb5d8000000000000000123a4dd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5593` pass. -/
theorem node5593_first : firstCheck 5593 node5593 = true := by
  cega

/-- The fields `13` to `24` of the node `5593` pass. -/
theorem node5593_second : fieldsCheck 13 12 5593 node5593 = true := by
  cega

/-- The stored value of the node `5594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5594 : ℕ :=
  consChunk 288 0x8000000000000000199ac8be8000000000000000544d12437ffffffffffffffef467e51f <|
  consChunk 288 0x80000000000000000ed4efff7fffffffffffffffe7e9d5687fffffffffffffffe51d1605 <|
  consChunk 288 0x7ffffffffffffffff7beb7ec80000000000000000bdbea667ffffffffffffffff390cdc5 <|
  consChunk 288 0x8000000000000000048ccc9f7ffffffffffffffffbc3db64800000000000000009633531 <|
  consChunk 288 0x7ffffffffffffffffc89e9e17ffffffffffffffffc90f60d8000000000000000047fdad4 <|
  consChunk 288 0x7ffffffffffffffffeed88718000000000000000041e59948000000000000000001875d2 <|
  consChunk 288 0x7fffffffffffffffff4a3ccd8000000000000000026b532d7ffffffffffffffffe0d4100 <|
  consChunk 288 0x7ffffffffffffffffe4ac96d7fffffffffffffffff84771f7ffffffffffffffffd631a13 <|
  consChunk 288 0x800000000001227ca74f7714800000000034afc999e652077fffffffffffffffffe1c8f7 <|
  consChunk 288 0x80000000000001fec2c7a86280000000000005af408d9b9d8000000000000fda37e4a23f <|
  consChunk 288 0x8000000000000499e79d902d80000000000000052f1bf49c80000000000000c1a28985c3 <|
  consChunk 288 0x80000000000000195400c429800000000000001f3880932c800000000000007a26ca9e0b <|
  consChunk 288 0x800000000000000029ca3f7980000000000000022bedc9b6800000000000000200f91db9 <|
  consChunk 288 0x80000000000000007cb2546b8000000000000000d15fdb8780000000000000023c952a6e <|
  consChunk 288 0x800000000000000004eafa08800000000000000355dec03f800000000000000017476e80 <|
  consChunk 288 0x8000000000000000d2cdc8ed800000000000000039d565c780000000000000037e0802bf <|
  consChunk 288 0x80000000000000000b512b2e80000000000000008872577b80000000000000012b7b809a <|
  0x8000000000006be9dffdb3a480000000000017a371e10ca380000000000000001225eb74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5594` pass. -/
theorem node5594_first : firstCheck 5594 node5594 = true := by
  cega

/-- The fields `13` to `24` of the node `5594` pass. -/
theorem node5594_second : fieldsCheck 13 12 5594 node5594 = true := by
  cega

/-- The stored value of the node `5595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5595 : ℕ :=
  consChunk 288 0x8000000000000000197467d68000000000000000532e32bc7ffffffffffffffef869648d <|
  consChunk 288 0x80000000000000000ecc4ba77fffffffffffffffe815942b7fffffffffffffffe551056a <|
  consChunk 288 0x7ffffffffffffffff7b4d96080000000000000000bbba8307ffffffffffffffff3954e58 <|
  consChunk 288 0x8000000000000000048da9347ffffffffffffffffbb5dd1580000000000000000963598f <|
  consChunk 288 0x7ffffffffffffffffc813b6b7ffffffffffffffffca059ac800000000000000004883791 <|
  consChunk 288 0x7ffffffffffffffffee085a880000000000000000419d93b8000000000000000000d7b17 <|
  consChunk 288 0x7fffffffffffffffff5688138000000000000000027111f27ffffffffffffffffe164b74 <|
  consChunk 288 0x7ffffffffffffffffe4ddee57fffffffffffffffff8feb147ffffffffffffffffd657097 <|
  consChunk 288 0x800000000001208607ae0188800000000034589c7f2f8f197fffffffffffffffffda8a95 <|
  consChunk 288 0x80000000000001fc2ca981ff80000000000005a451c21e5a8000000000000fc31f63fbaa <|
  consChunk 288 0x80000000000004928d46d17f8000000000000005219de95e80000000000000c0051a0c9e <|
  consChunk 288 0x80000000000000191b9be7b1800000000000001f1ab417b780000000000000792b1aa20f <|
  consChunk 288 0x80000000000000002936365880000000000000022c8126f88000000000000002002ac6be <|
  consChunk 288 0x80000000000000007d8292708000000000000000cfd8a1858000000000000002368f36e5 <|
  consChunk 288 0x800000000000000005616d4480000000000000034f3d7b8280000000000000001794566e <|
  consChunk 288 0x8000000000000000d18065c480000000000000003a6fcff480000000000000037801dd9c <|
  consChunk 288 0x80000000000000000b21ec56800000000000000087b36eea8000000000000001292a445b <|
  0x8000000000006bb742351f20800000000000178c421d27a1800000000000000012119ff5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5595` pass. -/
theorem node5595_first : firstCheck 5595 node5595 = true := by
  cega

/-- The fields `13` to `24` of the node `5595` pass. -/
theorem node5595_second : fieldsCheck 13 12 5595 node5595 = true := by
  cega

/-- The stored value of the node `5596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5596 : ℕ :=
  consChunk 288 0x800000000000000019499e078000000000000000520ecc3d7ffffffffffffffefc60e51e <|
  consChunk 288 0x80000000000000000ebfdcd37fffffffffffffffe844d17c7fffffffffffffffe588923a <|
  consChunk 288 0x7ffffffffffffffff7ae6e4580000000000000000b9aa8b57ffffffffffffffff39d385a <|
  consChunk 288 0x8000000000000000048d02ad7ffffffffffffffffbaa6f48800000000000000009609aff <|
  consChunk 288 0x7ffffffffffffffffc7a64be7ffffffffffffffffcaf6b908000000000000000048e7675 <|
  consChunk 288 0x7ffffffffffffffffed50263800000000000000004147ac2800000000000000000037bdd <|
  consChunk 288 0x7fffffffffffffffff61ebc18000000000000000027591477ffffffffffffffffe1f1f18 <|
  consChunk 288 0x7ffffffffffffffffe5130ee7fffffffffffffffff9a7c617ffffffffffffffffd685e47 <|
  consChunk 288 0x8000000000011e918a2ca2b080000000003401fd97ee55437fffffffffffffffffd3fca4 <|
  consChunk 288 0x80000000000001f9bff999c9800000000000059960a52ec58000000000000fac825dacfa <|
  consChunk 288 0x800000000000048b4ac2230f80000000000000051e85da9080000000000000be6c1a82d1 <|
  consChunk 288 0x8000000000000018e662ea41800000000000001f09e646918000000000000078330d122e <|
  consChunk 288 0x800000000000000028a880aa800000000000000232126d1e80000000000000020237890e <|
  consChunk 288 0x80000000000000007f51366c8000000000000000cedb8676800000000000000232fd2585 <|
  consChunk 288 0x80000000000000000746cd0c800000000000000348b973b9800000000000000019d39fdb <|
  consChunk 288 0x8000000000000000d0f4c4d980000000000000003b75003c8000000000000003723ff2eb <|
  consChunk 288 0x80000000000000000af3629d8000000000000000877121c4800000000000000126db0bff <|
  0x8000000000006b8488f6e992800000000000177513805ef3800000000000000011fd6eb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5596` pass. -/
theorem node5596_first : firstCheck 5596 node5596 = true := by
  cega

/-- The fields `13` to `24` of the node `5596` pass. -/
theorem node5596_second : fieldsCheck 13 12 5596 node5596 = true := by
  cega

/-- The stored value of the node `5597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5597 : ℕ :=
  consChunk 288 0x8000000000000000190d136b800000000000000050e12abe7fffffffffffffff005b4e84 <|
  consChunk 288 0x80000000000000000ea511727fffffffffffffffe882b92f7fffffffffffffffe5cfc92b <|
  consChunk 288 0x7ffffffffffffffff7b442aa80000000000000000b75989e7ffffffffffffffff3b1ed09 <|
  consChunk 288 0x80000000000000000486edbc7ffffffffffffffffba7d721800000000000000009533421 <|
  consChunk 288 0x7ffffffffffffffffc79f94a7ffffffffffffffffcbdf69a8000000000000000048d395f <|
  consChunk 288 0x7ffffffffffffffffece739d8000000000000000040bbbac7ffffffffffffffffffc8f32 <|
  consChunk 288 0x7fffffffffffffffff6a8f3b80000000000000000275aeed7ffffffffffffffffe278f6a <|
  consChunk 288 0x7ffffffffffffffffe558e007fffffffffffffffffa24ed27ffffffffffffffffd6d956e <|
  consChunk 288 0x8000000000011c9fde6be742800000000033abe3de72b8317fffffffffffffffffcfa676 <|
  consChunk 288 0x80000000000001f75216a600800000000000058e684885088000000000000f9600dc930e <|
  consChunk 288 0x800000000000048417c1d07080000000000000051619868880000000000000bcc9c02986 <|
  consChunk 288 0x8000000000000018afc5654c800000000000001ef904e89b80000000000000773692781a <|
  consChunk 288 0x800000000000000028044dae80000000000000023775534880000000000000020445356d <|
  consChunk 288 0x8000000000000000809fa1bb8000000000000000cdfac13180000000000000022ecafdaf <|
  consChunk 288 0x800000000000000008eef97680000000000000034228d8fb80000000000000001c3fc19f <|
  consChunk 288 0x8000000000000000d0ac17c780000000000000003c0ed1bd80000000000000036c8c0727 <|
  consChunk 288 0x80000000000000000ac58b738000000000000000875435a98000000000000001243d3322 <|
  0x8000000000006b51b4419452800000000000175de6364d9d800000000000000011e95779

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5597` pass. -/
theorem node5597_first : firstCheck 5597 node5597 = true := by
  cega

/-- The fields `13` to `24` of the node `5597` pass. -/
theorem node5597_second : fieldsCheck 13 12 5597 node5597 = true := by
  cega

/-- The stored value of the node `5598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5598 : ℕ :=
  consChunk 288 0x800000000000000018b5d47d80000000000000004f9c0fe37fffffffffffffff04615adb <|
  consChunk 288 0x80000000000000000e74d2497fffffffffffffffe8d6ca737fffffffffffffffe62ec3df <|
  consChunk 288 0x7ffffffffffffffff7cc3aaf80000000000000000b4a3b1a7ffffffffffffffff3d9b735 <|
  consChunk 288 0x80000000000000000478cbe27ffffffffffffffffbb2477680000000000000000935ee74 <|
  consChunk 288 0x7ffffffffffffffffc8309d87ffffffffffffffffccbd80e80000000000000000480e6a7 <|
  consChunk 288 0x7ffffffffffffffffecf29a2800000000000000003fded267ffffffffffffffffffa1969 <|
  consChunk 288 0x7fffffffffffffffff6f37b48000000000000000026f50ca7ffffffffffffffffe2f7f7c <|
  consChunk 288 0x7ffffffffffffffffe5b818f7fffffffffffffffffa624727ffffffffffffffffd76399e <|
  consChunk 288 0x8000000000011ab1ca0428f780000000003356449a18a5347fffffffffffffffffce8da9 <|
  consChunk 288 0x80000000000001f4bf104a82800000000000058370e4791f8000000000000f7f478959fd <|
  consChunk 288 0x800000000000047ceb2849d98000000000000004fc1d1a2d80000000000000bb16b09658 <|
  consChunk 288 0x800000000000001873e29f8e800000000000001edbdd539680000000000000763047e35a <|
  consChunk 288 0x800000000000000027441fcf800000000000000237aff2b780000000000000020391f218 <|
  consChunk 288 0x80000000000000008053dde38000000000000000cca3ef2480000000000000022733b70b <|
  consChunk 288 0x800000000000000008d3325280000000000000033b80d82380000000000000001cecca3f <|
  consChunk 288 0x8000000000000000d001409680000000000000003bbabcdd800000000000000366925e7a <|
  consChunk 288 0x80000000000000000a986457800000000000000086ed37f38000000000000001213ea8b4 <|
  0x8000000000006b1ed82b5fdb8000000000001746c2df6231800000000000000011d5536f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5598` pass. -/
theorem node5598_first : firstCheck 5598 node5598 = true := by
  cega

/-- The fields `13` to `24` of the node `5598` pass. -/
theorem node5598_second : fieldsCheck 13 12 5598 node5598 = true := by
  cega

/-- The stored value of the node `5599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5599 : ℕ :=
  consChunk 288 0x800000000000000018412f3680000000000000004e3c9ceb7fffffffffffffff0875cf24 <|
  consChunk 288 0x80000000000000000e2cfd1b7fffffffffffffffe94348617fffffffffffffffe6a7f94e <|
  consChunk 288 0x7ffffffffffffffff7f8183b80000000000000000b17e0ed7ffffffffffffffff4167bae <|
  consChunk 288 0x80000000000000000461d7197ffffffffffffffffbcb00ba80000000000000000907386f <|
  consChunk 288 0x7ffffffffffffffffc9680f77ffffffffffffffffcd906f580000000000000000468693b <|
  consChunk 288 0x7ffffffffffffffffed7d485800000000000000003ea8dbc7ffffffffffffffffffc81d1 <|
  consChunk 288 0x7fffffffffffffffff6f89d880000000000000000261d5127ffffffffffffffffe36e80b <|
  consChunk 288 0x7ffffffffffffffffe6337027fffffffffffffffffa59fe47ffffffffffffffffd82a2f8 <|
  consChunk 288 0x80000000000118c810a544d5800000000033011591aaf4937fffffffffffffffffd0ff97 <|
  consChunk 288 0x80000000000001f1fdb0465080000000000005789c9e536a8000000000000f683351c111 <|
  consChunk 288 0x8000000000000475be093b788000000000000004d314538080000000000000b95ea32a7e <|
  consChunk 288 0x800000000000001834303dee800000000000001eaf9725ee8000000000000075263487ad <|
  consChunk 288 0x8000000000000000267d1034800000000000000231d5027c8000000000000001ff8a2b1c <|
  consChunk 288 0x80000000000000007e9535df8000000000000000caaa0fab80000000000000021c6156e0 <|
  consChunk 288 0x800000000000000006d9da18800000000000000334da1d0180000000000000001b5760cf <|
  consChunk 288 0x8000000000000000cea0282980000000000000003ab09ce0800000000000000360467ff9 <|
  consChunk 288 0x80000000000000000a6bead180000000000000008604f8d280000000000000011e22f5bf <|
  0x8000000000006aec2cfb1294800000000000172fc1457dac800000000000000011c1504b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5599` pass. -/
theorem node5599_first : firstCheck 5599 node5599 = true := by
  cega

/-- The fields `13` to `24` of the node `5599` pass. -/
theorem node5599_second : fieldsCheck 13 12 5599 node5599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
