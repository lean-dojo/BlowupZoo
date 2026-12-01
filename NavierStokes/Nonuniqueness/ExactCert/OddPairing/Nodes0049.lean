/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0037
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `392` to `399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `392` to `399`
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

* `node0392` to `node0399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0392_first`, `_second` to `node0399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0392 : ℕ :=
  consChunk 288 0x8000000000000008845dac167ffffffffffffff7cf29c05980000000000000157f6f8314 <|
  consChunk 288 0x7ffffffffffffffa69c676737ffffffffffffffc0699914d7ffffffffffffff434f76a1f <|
  consChunk 288 0x8000000000000001b05ae1937ffffffffffffffe2418dc8580000000000000078d421bc4 <|
  consChunk 288 0x800000000000000300ff08d77ffffffffffffffa411e3e1880000000000000053d871116 <|
  consChunk 288 0x8000000000000003d000056180000000000000039cb254de800000000000000113e63b9d <|
  consChunk 288 0x800000000000000559c0bbbe7ffffffffffffffeb38f5a8c80000000000000022d5a7fb3 <|
  consChunk 288 0x7fffffffffffffffa5eaf7607fffffffffffffff501a33e57ffffffffffffffcd24d160e <|
  consChunk 288 0x7ffffffffffffffec56375108000000000000003e90981767ffffffffffffffd9e51c2f8 <|
  consChunk 288 0x8000000001166ac089bad50f80000000047847ce302b49727ffffffffffffffbe00b3013 <|
  consChunk 288 0x80000000002ab646c9676a7c8000000000d65c34a2213dec80000000005819c1836de595 <|
  consChunk 288 0x8000000000072fc415c284338000000000581837917ab37e8000000000257c8e756733c6 <|
  consChunk 288 0x800000000028567c7fff77108000000000185ee5fb2bb80c80000000000ffcb821e33a3b <|
  consChunk 288 0x80000000000d8e58ffbd583280000000000723bfd603032f80000000000c02be8eca9d0a <|
  consChunk 288 0x800000000004da2bccefa44080000000000bc29b63f432a280000000000fc002af9f15f0 <|
  consChunk 288 0x80000000000555352a53685d80000000000d59742982b4e880000000002003ad73939bbb <|
  consChunk 288 0x8000000000112c1119bba152800000000007edacfcf7ed93800000000005a8a444c42bf9 <|
  consChunk 288 0x8000000000000000415db269800000000010babf44c4bfa8800000000006fefb5566a9d3 <|
  0x8000000000007ca95ca798f28000000000007bc8d8882b0a8000000000000000033a18b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `392` pass. -/
theorem node0392_first : firstCheck 392 node0392 = true := by
  cega

/-- The fields `13` to `24` of the node `392` pass. -/
theorem node0392_second : fieldsCheck 13 12 392 node0392 = true := by
  cega

/-- The stored value of the node `393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0393 : ℕ :=
  consChunk 288 0x8000000000000008e6dbc1a07ffffffffffffff748bcd0978000000000000016ba95dc40 <|
  consChunk 288 0x7ffffffffffffffa1e2f06207ffffffffffffffbed9615d77ffffffffffffff3b7ea3ae5 <|
  consChunk 288 0x8000000000000001a8132ac97ffffffffffffffe130a6dee8000000000000007d5065331 <|
  consChunk 288 0x80000000000000030f5fb28a7ffffffffffffffa17ee7dcc800000000000000580760685 <|
  consChunk 288 0x800000000000000401fc8b5f8000000000000003a4d35e6f8000000000000000f823275a <|
  consChunk 288 0x80000000000000057884ab207ffffffffffffffeb00b42ca80000000000000025dace1cd <|
  consChunk 288 0x7fffffffffffffffd29e8de07fffffffffffffff68f772857ffffffffffffffcc937d4ac <|
  consChunk 288 0x7ffffffffffffffec271844d80000000000000041dbebe0f7ffffffffffffffd878764d4 <|
  consChunk 288 0x8000000001135b13ca784d558000000004789bfd5aaa9a4e7ffffffffffffffbd43497b1 <|
  consChunk 288 0x800000000029051c151b26848000000000d63f29e320a95680000000005a667fe944823a <|
  consChunk 288 0x8000000000071136e8cf3160800000000057f05666fb9bf180000000002721f0fa47f1df <|
  consChunk 288 0x8000000000283063117766d6800000000019b7857a8a091880000000000edf49314ba585 <|
  consChunk 288 0x80000000000d6e6ec67058768000000000068543ac264c0a80000000000ba08793538ef9 <|
  consChunk 288 0x800000000004dc80d73ddc4980000000000c04d3b5fcb1618000000000109f04a9be058f <|
  consChunk 288 0x800000000004ef42f9d6d60980000000000d5091a1fe5aa080000000001f938abc71029e <|
  consChunk 288 0x800000000011bbcbd58062468000000000082207b210ab02800000000005a5ea3af93a4a <|
  consChunk 288 0x8000000000000000423538f98000000000103bde149cfc8c80000000000718cf5d11ecd9 <|
  0x8000000000007cde00725d2b8000000000007bf8b711cbce80000000000000000339ef8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `393` pass. -/
theorem node0393_first : firstCheck 393 node0393 = true := by
  cega

/-- The fields `13` to `24` of the node `393` pass. -/
theorem node0393_second : fieldsCheck 13 12 393 node0393 = true := by
  cega

/-- The stored value of the node `394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0394 : ℕ :=
  consChunk 288 0x80000000000000094c2debb47ffffffffffffff6c2ee2bf18000000000000017f831e8f8 <|
  consChunk 288 0x7ffffffffffffff9cfd4f0af7ffffffffffffffbd6e5eca07ffffffffffffff33a3d7204 <|
  consChunk 288 0x80000000000000019d0b9fde7ffffffffffffffe0264dd6080000000000000081ccd2a10 <|
  consChunk 288 0x80000000000000031c62e3237ffffffffffffff9ef8e35218000000000000005c571f832 <|
  consChunk 288 0x8000000000000004359ca05e8000000000000003ac72dae18000000000000000d97349df <|
  consChunk 288 0x8000000000000005959cf97d7ffffffffffffffeacf61d5380000000000000028ea8ec70 <|
  consChunk 288 0x8000000000000000013effb67fffffffffffffff84b135927ffffffffffffffcc0e1e1f8 <|
  consChunk 288 0x7ffffffffffffffec0a2859280000000000000045247146b7ffffffffffffffd6ffc2313 <|
  consChunk 288 0x80000000011051d671bae313800000000478f59ac58e035f7ffffffffffffffbcac676ae <|
  consChunk 288 0x80000000002759d87a502edf8000000000d61222904a277b80000000005cb66fbe459ad3 <|
  consChunk 288 0x800000000006f1ac05e6cec0800000000057bb809a1647a8800000000028cf60eb2dc22b <|
  consChunk 288 0x800000000027fb559ed7a90f80000000001b136c98faa36580000000000dce71c23754ef <|
  consChunk 288 0x80000000000d4f04a389388c800000000005f37cae3389d680000000000b3b6df4d6c86a <|
  consChunk 288 0x800000000004dd54be4fc78680000000000c46d9a67f913c80000000001181951eb6a126 <|
  consChunk 288 0x8000000000049402f2807bba80000000000d46d5824d33da80000000001f146b2b9da665 <|
  consChunk 288 0x8000000000124266b0962e7c8000000000085832dbd40220800000000005aca36008f204 <|
  consChunk 288 0x80000000000000004311bfb480000000000fb3e892e0d1c18000000000072f2a4600229c <|
  0x8000000000007d132f5a2fc78000000000007c29170370e880000000000000000339b83a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `394` pass. -/
theorem node0394_first : firstCheck 394 node0394 = true := by
  cega

/-- The fields `13` to `24` of the node `394` pass. -/
theorem node0394_second : fieldsCheck 13 12 394 node0394 = true := by
  cega

/-- The stored value of the node `395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0395 : ℕ :=
  consChunk 288 0x8000000000000009b4f506347ffffffffffffff63e69680d800000000000001937a6f830 <|
  consChunk 288 0x7ffffffffffffff97f2672107ffffffffffffffbc21f1bdb7ffffffffffffff2bb7449ba <|
  consChunk 288 0x80000000000000018ee432387ffffffffffffffdf2500044800000000000000864275a02 <|
  consChunk 288 0x80000000000000032818254a7ffffffffffffff9c7e429e780000000000000060cb1a801 <|
  consChunk 288 0x80000000000000046aa665fd8000000000000003b38ac2d78000000000000000b7f8ed6f <|
  consChunk 288 0x8000000000000005b0cedacd7ffffffffffffffeaa7f40dd8000000000000002c03282bb <|
  consChunk 288 0x800000000000000031c75be17fffffffffffffffa36da68a7ffffffffffffffcb945a2bc <|
  consChunk 288 0x7ffffffffffffffec004a3a68000000000000004868583b27ffffffffffffffd57b274de <|
  consChunk 288 0x80000000010d4fb6c0fd18ff800000000479564f16b601ee7ffffffffffffffbc3d79757 <|
  consChunk 288 0x800000000025b49c1f7f25fb8000000000d5d44653fdd06780000000005f0885b967f048 <|
  consChunk 288 0x800000000006d138ababb37e8000000000577a3933acaf2680000000002a84de5b48d8fa <|
  consChunk 288 0x800000000027b746a90be6ef80000000001c7184610cc76180000000000ccac28270d071 <|
  consChunk 288 0x80000000000d301ddd2cdca08000000000056eea7b03097580000000000ad3c447514371 <|
  consChunk 288 0x800000000004dcb1a9432cf380000000000c884b01a2123680000000001266fb782b0cc7 <|
  consChunk 288 0x8000000000044439b63c636f80000000000d3c410365bdff80000000001e86efec1f16fd <|
  consChunk 288 0x800000000012bf0a9d52d9c88000000000088fa11b1e4b9b800000000005bc89e1b1a01d <|
  consChunk 288 0x800000000000000043f35fdb80000000000f23b2452226a7800000000007422bc239cc86 <|
  0x8000000000007d48fed3265f8000000000007c5a0dc54a238000000000000000033972a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `395` pass. -/
theorem node0395_first : firstCheck 395 node0395 = true := by
  cega

/-- The fields `13` to `24` of the node `395` pass. -/
theorem node0395_second : fieldsCheck 13 12 395 node0395 = true := by
  cega

/-- The stored value of the node `396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0396 : ℕ :=
  consChunk 288 0x800000000000000a21ba2b797ffffffffffffff5bbc0dec8800000000000001a78708137 <|
  consChunk 288 0x7ffffffffffffff92c828bf87ffffffffffffffbaee928bd7ffffffffffffff23b264027 <|
  consChunk 288 0x80000000000000017d48cc7d7ffffffffffffffde2ef2b808000000000000008aab25aa9 <|
  consChunk 288 0x8000000000000003328ad91f7ffffffffffffff9a0decb4e800000000000000656615a86 <|
  consChunk 288 0x8000000000000004a0e408f68000000000000003ba16b3b5800000000000000093d15da0 <|
  consChunk 288 0x8000000000000005c9e2ea1b7ffffffffffffffea8d2522a8000000000000002f22e0905 <|
  consChunk 288 0x80000000000000006430a8c27fffffffffffffffc54d4ce67ffffffffffffffcb25ef6d0 <|
  consChunk 288 0x7ffffffffffffffec0a7fea38000000000000004ba5b5eb57ffffffffffffffd3eb1890c <|
  consChunk 288 0x80000000010a544b417d2672800000000479bd728dc034727ffffffffffffffbbf7e74df <|
  consChunk 288 0x80000000002415e302f707978000000000d585ce9196b8da8000000000615c8eecc99064 <|
  consChunk 288 0x800000000006afe5c8a863658000000000572c79214ce97880000000002c41fc05c2ef37 <|
  consChunk 288 0x80000000002764749c5dfe0f80000000001dd0ef600cd11180000000000bd49777dfdb56 <|
  consChunk 288 0x80000000000d11bde224313f800000000004f81436f79d8a80000000000a69f1b16e76e2 <|
  consChunk 288 0x800000000004da9d3a47c54880000000000cc8c4c52371258000000000134e5ee9dfdc85 <|
  consChunk 288 0x8000000000040092dd601e6c80000000000d30d56287dc1480000000001debac8acec7e8 <|
  consChunk 288 0x80000000001330f9b5c65c2a800000000008c7c7b4b77005800000000005d54af9bcf3b1 <|
  consChunk 288 0x800000000000000044da331880000000000e8c23dbc072f5800000000007520274682e1c <|
  0x8000000000007d7f5bc355288000000000007c8b88316eff800000000000000003391ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `396` pass. -/
theorem node0396_first : firstCheck 396 node0396 = true := by
  cega

/-- The fields `13` to `24` of the node `396` pass. -/
theorem node0396_second : fieldsCheck 13 12 396 node0396 = true := by
  cega

/-- The stored value of the node `397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0397 : ℕ :=
  consChunk 288 0x800000000000000a92d1bf317ffffffffffffff53b4f33a3800000000000001bba3f46bf <|
  consChunk 288 0x7ffffffffffffff8d82514fc7ffffffffffffffb9d1326477ffffffffffffff1b917fd43 <|
  consChunk 288 0x80000000000000016800741b7ffffffffffffffdd45b52098000000000000008f0294294 <|
  consChunk 288 0x80000000000000033bbc1acc7ffffffffffffff97a7e282f8000000000000006a2960636 <|
  consChunk 288 0x8000000000000004d82b09978000000000000003c0152f5080000000000000006d0c999c <|
  consChunk 288 0x8000000000000005e0a9db6c7ffffffffffffffea81242198000000000000003248267f1 <|
  consChunk 288 0x800000000000000098706ed57fffffffffffffffea65f35a7ffffffffffffffcac2cb8e0 <|
  consChunk 288 0x7ffffffffffffffec2a144a08000000000000004eda6b2967ffffffffffffffd2509158e <|
  consChunk 288 0x8000000001075e327122914880000000047a2834f288ef797ffffffffffffffbbdd28029 <|
  consChunk 288 0x8000000000227e755c8520f98000000000d527f9d3558f45800000000063b3377c360c53 <|
  consChunk 288 0x8000000000068db1b0a60e00800000000056d1b7546e8ab180000000002e05daae49a1e0 <|
  consChunk 288 0x8000000000270365d5f2cbb280000000001f310e57cdfaed80000000000aec24d30e9e17 <|
  consChunk 288 0x80000000000cf3e8378def9d8000000000048f81c57416a6800000000009fe6ddeff68e8 <|
  consChunk 288 0x800000000004d7187b89533380000000000d07e3dc10be3c80000000001436c44d0982fa <|
  consChunk 288 0x800000000003c9a3e1aead9480000000000d2493ce4bcc5380000000001d4329685725a0 <|
  consChunk 288 0x80000000001397903c4892258000000000090020c92c9f30800000000005f688e3152a58 <|
  consChunk 288 0x800000000000000045c6537e80000000000dee381b5877148000000000075eeb4b1a8df1 <|
  0x8000000000007db5fdd8d85f8000000000007cbd3de9e7a480000000000000000338bc1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `397` pass. -/
theorem node0397_first : firstCheck 397 node0397 = true := by
  cega

/-- The fields `13` to `24` of the node `397` pass. -/
theorem node0397_second : fieldsCheck 13 12 397 node0397 = true := by
  cega

/-- The stored value of the node `398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0398 : ℕ :=
  consChunk 288 0x800000000000000b0849c6ec7ffffffffffffff4bd24d1eb800000000000001cfd0b098e <|
  consChunk 288 0x7ffffffffffffff8821a67af7ffffffffffffffb8ca1445b7ffffffffffffff1354a8ffc <|
  consChunk 288 0x80000000000000014ef6bb137ffffffffffffffdc69f5ce88000000000000009346f4216 <|
  consChunk 288 0x8000000000000003439eeaaf7ffffffffffffff954da2e348000000000000006f1454b70 <|
  consChunk 288 0x80000000000000051060d15f8000000000000003c5884773800000000000000043a819fd <|
  consChunk 288 0x8000000000000005f4ff87257ffffffffffffffea85635f08000000000000003571a6ca9 <|
  consChunk 288 0x8000000000000000ce77b3cd800000000000000012bf6f307ffffffffffffffca6b18f8f <|
  consChunk 288 0x7ffffffffffffffec60b2e078000000000000005204137317ffffffffffffffd0ad3a018 <|
  consChunk 288 0x8000000001046b67da3e216e80000000047a923e7e11eca77ffffffffffffffbbeecf450 <|
  consChunk 288 0x800000000020ef4758c8a6368000000000d4bcc5ae9a6ab58000000000660ddee63ba5b5 <|
  consChunk 288 0x8000000000066a94383fe09a800000000056690ea09a5b5b80000000002fcf3ddefb7556 <|
  consChunk 288 0x80000000002694d6d15bf38a8000000000209175e8ba50f880000000000a118a40e0666e <|
  consChunk 288 0x80000000000cd6a04f54723480000000000435b271423d5680000000000991b9a87bb4f0 <|
  consChunk 288 0x800000000004d221f7078ee680000000000d4546839395a88000000000151f133a4ad1fc <|
  consChunk 288 0x8000000000039fefb50cf63b80000000000d177d675f9f6880000000001c8dec2bd2d1b9 <|
  consChunk 288 0x800000000013f2430d5a9f66800000000009382c109612228000000000061fdc9dbcdd7e <|
  consChunk 288 0x800000000000000046b7db8780000000000d4af738bc29a6800000000007692ff877b1bd <|
  0x8000000000007dec813c5fca8000000000007ceecb0b3af9800000000000000003384afc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `398` pass. -/
theorem node0398_first : firstCheck 398 node0398 = true := by
  cega

/-- The fields `13` to `24` of the node `398` pass. -/
theorem node0398_second : fieldsCheck 13 12 398 node0398 = true := by
  cega

/-- The stored value of the node `399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0399 : ℕ :=
  consChunk 288 0x800000000000000b81e76d8f7ffffffffffffff4410570c2800000000000001e4114ebdc <|
  consChunk 288 0x7ffffffffffffff82a3d648e7ffffffffffffffb7dcee6be7ffffffffffffff0affdac55 <|
  consChunk 288 0x8000000000000001323d71327ffffffffffffffdb9b78965800000000000000977916cc7 <|
  consChunk 288 0x80000000000000034a1770447ffffffffffffff93023d16b80000000000000074243f81a <|
  consChunk 288 0x8000000000000005497b953f8000000000000003ca758f8c8000000000000000178dd16a <|
  consChunk 288 0x800000000000000606cba8587ffffffffffffffea9a904f3800000000000000389e53a5f <|
  consChunk 288 0x800000000000000106329fe080000000000000003e52fb3c7ffffffffffffffca1f3e259 <|
  consChunk 288 0x7ffffffffffffffecb06842a8000000000000005520009e87ffffffffffffffcf036bd6b <|
  consChunk 288 0x80000000010179baa5edea4680000000047af6a58f09fb357ffffffffffffffbc2e9063d <|
  consChunk 288 0x80000000001f69501a3c7ecd8000000000d4467ec668ed768000000000686e429676f146 <|
  consChunk 288 0x8000000000064684352912b0800000000055f1787afe0e428000000000319cb5eab84b30 <|
  consChunk 288 0x800000000026199ea22f0336800000000021f1d7182f4ef380000000000944e761012c89 <|
  consChunk 288 0x80000000000cb9e94f736612800000000003eb138c20557880000000000924562e7b7b2d <|
  consChunk 288 0x800000000004cbb972fe9c1480000000000d808e2d64bdb28000000000160621b1fa74cd <|
  consChunk 288 0x80000000000383e9a4bad14080000000000d099353cd1ecc80000000001bcc83f44734a3 <|
  consChunk 288 0x800000000014409c16b99c5d8000000000096f6e1c69f2e980000000000650d71fcb69be <|
  consChunk 288 0x800000000000000047aee61980000000000ca3716e05a9c88000000000077124bd2d9239 <|
  0x8000000000007e2280b810e68000000000007d1fca53561080000000000000000337cb2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `399` pass. -/
theorem node0399_first : firstCheck 399 node0399 = true := by
  cega

/-- The fields `13` to `24` of the node `399` pass. -/
theorem node0399_second : fieldsCheck 13 12 399 node0399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
