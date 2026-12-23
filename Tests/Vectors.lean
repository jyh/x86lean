/-
# Tests.Vectors — the differential test vectors

Plan v1 §5, the P0 EXIT CRITERION: "one differential run of 20 scalar forms
against x86isa with ZERO unexplained disagreements, every disagreement filed
with its class."

THE TWENTY MNEMONICS are `mov add sub and or xor cmp test shl shr lea inc dec
neg not push pop jmp jcc call`.  They appear below in 38 FORMS, because a
mnemonic at one operand shape is not the same instruction as the same mnemonic
at another and the interesting bugs live in the differences — `movl` zero-extends
where `movw` does not, `shlb $1` takes the OF rule that `shlq $3` does not.

⭐ THE BYTES AND THE LENGTHS ARE NOT MINE.  Each `asm` string below was
assembled by clang (`-target x86_64-unknown-linux-gnu`) on this machine and the
`bytes`/`len` fields were read out of the disassembly.  `x86lean-diff
check-lengths` re-assembles them and FAILS if any `len` here disagrees with the
assembler, which is what closes the decode-trust gap for these vectors: an
`Instr.len` is a datum the model cannot check about itself (see `X86/Syntax.lean`),
and a wrong length is a wrong RIP on every single vector.

LANE. Personal lane, public sources only.  clang/LLVM is the assembler; nothing
from it is copied.
-/
import X86

namespace X86.Tests
open X86

/-- One differential vector: a form, its authoritative encoding, and the AST the
model is asked to execute. -/
structure Vec where
  id : String
  mnemonic : String
  /-- AT&T-syntax source, as handed to clang. -/
  asm : String
  /-- The assembled bytes, lowercase hex, from the disassembly. -/
  bytes : String
  instr : Instr
  deriving Repr, Inhabited

private def R (r : GPR) : Operand := .reg r
/-- The HIGH-8 view: AH/CH/DH/BH, bits 15:8 of the named register.  P0 never
used one, so P1 batch 1 is the first differential evidence that `high8` reads
and writes the right eight bits. -/
private def H (r : GPR) : Operand := .reg r true
private def M (b : GPR) : Operand := .mem { base := some b }

-- ⚠️ SUB-GROUP B1 (D268): THE TABLE HAD REACHED THE CODE GENERATOR'S RECURSION LIMIT.  With
-- `master`'s 1,058 entries plus ANY two new distinct ones, old constructors included, the
-- build fails at the `[` with "maximum recursion depth has been reached".  It is compilation,
-- not elaboration: the same file as a `noncomputable def` builds.  An exact duplicate of an
-- existing entry adds nothing (1,069 entries of which 11 are copies build at the default).
-- Measured for B1's eleven: 8,192 fails, 16,384 builds.  32,768 leaves B2 room.  It moves no
-- term and no emitted byte.
set_option maxRecDepth 32768 in
/-- THE VECTOR TABLE.  38 forms covering all twenty P0 mnemonics. -/
def vectors : List Vec :=
  [ { id := "mov_d",    mnemonic := "mov",  asm := "movl %ecx, %eax",  bytes := "89c8"
    , instr := ⟨.mov .d (R .rax) (R .rcx), 2⟩ }
  , { id := "mov_q",    mnemonic := "mov",  asm := "movq %rcx, %rax",  bytes := "4889c8"
    , instr := ⟨.mov .q (R .rax) (R .rcx), 3⟩ }
  , { id := "mov_b",    mnemonic := "mov",  asm := "movb %cl, %al",    bytes := "88c8"
    , instr := ⟨.mov .b (R .rax) (R .rcx), 2⟩ }
  , { id := "mov_w",    mnemonic := "mov",  asm := "movw %cx, %ax",    bytes := "6689c8"
    , instr := ⟨.mov .w (R .rax) (R .rcx), 3⟩ }
  , { id := "mov_ri",   mnemonic := "mov",  asm := "movq $0x12345678, %rax"
    , bytes := "48c7c078563412", instr := ⟨.mov .q (R .rax) (.imm 0x12345678), 7⟩ }
  , { id := "mov_rm",   mnemonic := "mov",  asm := "movq (%rbx), %rax", bytes := "488b03"
    , instr := ⟨.mov .q (R .rax) (M .rbx), 3⟩ }
  , { id := "mov_mr",   mnemonic := "mov",  asm := "movq %rax, (%rbx)", bytes := "488903"
    , instr := ⟨.mov .q (M .rbx) (R .rax), 3⟩ }
  , { id := "add_q",    mnemonic := "add",  asm := "addq %rcx, %rax",  bytes := "4801c8"
    , instr := ⟨.bin .add .q (R .rax) (R .rcx), 3⟩ }
  , { id := "add_b",    mnemonic := "add",  asm := "addb %cl, %al",    bytes := "00c8"
    , instr := ⟨.bin .add .b (R .rax) (R .rcx), 2⟩ }
  , { id := "add_ri",   mnemonic := "add",  asm := "addq $0x11, %rax", bytes := "4883c011"
    , instr := ⟨.bin .add .q (R .rax) (.imm 0x11), 4⟩ }
  , { id := "sub_q",    mnemonic := "sub",  asm := "subq %rcx, %rax",  bytes := "4829c8"
    , instr := ⟨.bin .sub .q (R .rax) (R .rcx), 3⟩ }
  , { id := "sub_b",    mnemonic := "sub",  asm := "subb %cl, %al",    bytes := "28c8"
    , instr := ⟨.bin .sub .b (R .rax) (R .rcx), 2⟩ }
  -- `and_q`, `or_q` and `xor_q` WERE here.  P1 batch 1 covers the same three
  -- forms systematically at all four widths, as `and_rr_q` and its siblings, so
  -- keeping the P0 rows would have run three of the 68-state sweeps twice and
  -- left the batch's own table with a hole where its widest form should be.
  -- `cmp_q` and `test_q` WERE here.  P1 batch 3 covers both mnemonics
  -- systematically at every width and operand shape (`cmp_rr_q`, `test_rr_q`
  -- and their siblings), so the P0 rows would have run a 74-state sweep twice
  -- and left the batch's own table with a hole at its widest register form —
  -- the same reason batch 1 retired `and_q`/`or_q`/`xor_q`.
  , { id := "shl_q3",   mnemonic := "shl",  asm := "shlq $3, %rax",    bytes := "48c1e003"
    , instr := ⟨.shift .shl .q (R .rax) (.imm8 3), 4⟩ }
  , { id := "shl_b1",   mnemonic := "shl",  asm := "shlb $1, %al",     bytes := "d0e0"
    , instr := ⟨.shift .shl .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "shl_cl",   mnemonic := "shl",  asm := "shlq %cl, %rax",   bytes := "48d3e0"
    , instr := ⟨.shift .shl .q (R .rax) .cl, 3⟩ }
  -- ⭐ THE MASKING BOUNDARY.  These four exist because the harness selftest
  -- FOUND THEIR ABSENCE: with only counts 1 and 3 in the table, a model that
  -- forgot to mask its shift count produced an identical result on every
  -- vector, and the planted bug went uncaught.  `shlq $64` masks to 0 (a
  -- no-op), `shlb $9` masks to 9 which is ≥ the 8-bit width (so CF is
  -- undefined), and `shrq $63` is the largest defined 64-bit count.
  , { id := "shl_q64",  mnemonic := "shl",  asm := "shlq $64, %rax",   bytes := "48c1e040"
    , instr := ⟨.shift .shl .q (R .rax) (.imm8 64), 4⟩ }
  , { id := "shl_b9",   mnemonic := "shl",  asm := "shlb $9, %al",     bytes := "c0e009"
    , instr := ⟨.shift .shl .b (R .rax) (.imm8 9), 3⟩ }
  , { id := "shr_q63",  mnemonic := "shr",  asm := "shrq $63, %rax",   bytes := "48c1e83f"
    , instr := ⟨.shift .shr .q (R .rax) (.imm8 63), 4⟩ }
  , { id := "shr_b9",   mnemonic := "shr",  asm := "shrb $9, %al",     bytes := "c0e809"
    , instr := ⟨.shift .shr .b (R .rax) (.imm8 9), 3⟩ }
  , { id := "shl_q1",   mnemonic := "shl",  asm := "shlq $1, %rax",    bytes := "48d1e0"
    , instr := ⟨.shift .shl .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "shr_q3",   mnemonic := "shr",  asm := "shrq $3, %rax",    bytes := "48c1e803"
    , instr := ⟨.shift .shr .q (R .rax) (.imm8 3), 4⟩ }
  , { id := "shr_b1",   mnemonic := "shr",  asm := "shrb $1, %al",     bytes := "d0e8"
    , instr := ⟨.shift .shr .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "lea",      mnemonic := "lea",  asm := "leaq 8(%rbx,%rcx,4), %rax"
    , bytes := "488d448b08"
    , instr := ⟨.lea .q .rax { base := some .rbx, index := some .rcx, scale := .s4, disp := 8 }, 5⟩ }
  , { id := "lea_d",    mnemonic := "lea",  asm := "leal 8(%rbx), %eax", bytes := "8d4308"
    , instr := ⟨.lea .d .rax { base := some .rbx, disp := 8 }, 3⟩ }
  -- `inc_q`, `inc_b` and `dec_q` WERE here.  P1 batch 4 covers roster families 5
  -- and 6 — `inc`/`dec` at a memory AND a register destination — at all four
  -- widths systematically, so these three would have run their sweeps twice.
  , { id := "neg_q",    mnemonic := "neg",  asm := "negq %rax",        bytes := "48f7d8"
    , instr := ⟨.un .neg .q (R .rax), 3⟩ }
  , { id := "neg_b",    mnemonic := "neg",  asm := "negb %al",         bytes := "f6d8"
    , instr := ⟨.un .neg .b (R .rax), 2⟩ }
  , { id := "not_q",    mnemonic := "not",  asm := "notq %rax",        bytes := "48f7d0"
    , instr := ⟨.un .not .q (R .rax), 3⟩ }
  , { id := "push_r",   mnemonic := "push", asm := "pushq %rax",       bytes := "50"
    , instr := ⟨.push .q (R .rax), 1⟩ }
  , { id := "pop_r",    mnemonic := "pop",  asm := "popq %rcx",        bytes := "59"
    , instr := ⟨.pop .q (R .rcx), 1⟩ }
  , { id := "jmp_ind",  mnemonic := "jmp",  asm := "jmp *%rax",        bytes := "ffe0"
    , instr := ⟨.jmp (.indirect (R .rax)), 2⟩ }
  -- `jmp_rel`, `je_rel` and `jne_rel` WERE here.  P1 batch 5 covers every
  -- condition at BOTH relative encodings, and `jmp` at both, so these three
  -- were two conditions of sixteen and one encoding of two.
  , { id := "call_ind", mnemonic := "call", asm := "call *%rax",       bytes := "ffd0"
    , instr := ⟨.call (.indirect (R .rax)), 2⟩ }
  , { id := "call_rel", mnemonic := "call", asm := "call .+5",         bytes := "e800000000"
    , instr := ⟨.call (.rel 0), 5⟩ }

  -- ══ P1 BATCH 1 ═════════════════════════════════════════════════════════
  -- The family `0xuxx0-|-|reg` of `p1/roster.tsv`: AND, OR and XOR writing a
  -- REGISTER, clearing CF and OF, computing SF/ZF/PF and leaving AF undefined.
  -- 21 forms in K's roster, 72 K variants; here at every width, because
  -- `andl` zero-extends into the upper 32 bits and `andw` does not, and a
  -- vector set that never crosses that boundary cannot test it.
  --
  -- FOUR THINGS THESE VECTORS REACH THAT P0'S NEVER DID:
  --  * the 32-bit forms, i.e. the zero-extension rule of SDM Vol. 1 §3.4.1.1
  --    on the ALU path rather than only on `mov`;
  --  * a MEMORY SOURCE with a register destination (`andq (%rbx), %rax`);
  --  * the HIGH-8 registers AH/CH, in both operand positions;
  --  * an immediate that the DECODER sign-extended — `$-1` as an imm8 and
  --    `$-2147483648` as an imm32 — which is the convention `Operand.imm`
  --    rests on (X86/Syntax.lean) and which nothing had yet exercised.
  --
  -- ⭐ AND THE ACCUMULATOR FORMS ARE HERE FOR A REASON THAT IS NOT SEMANTIC.
  -- `andb $0x5a, %al` (opcode 24 ib) and `andb $0x5a, %cl` (opcode 80 /4 ib)
  -- decode to the SAME AST: this model is post-decode, so it cannot tell them
  -- apart and should not try.  They are separate vectors because the bytes
  -- differ, and the bytes are the half of the pair under decode trust
  -- (TRUSTBASE.md).  A form whose only distinction is its encoding is exactly
  -- the form a decode bug hides in.
  , { id := "and_rr_b",     mnemonic := "and",   asm := "andb %cl, %al"
    , bytes := "20c8", instr := ⟨.bin .and .b (R .rax) (R .rcx), 2⟩ }
  , { id := "and_rm_b",     mnemonic := "and",   asm := "andb (%rbx), %al"
    , bytes := "2203", instr := ⟨.bin .and .b (R .rax) (M .rbx), 2⟩ }
  , { id := "and_rr_w",     mnemonic := "and",   asm := "andw %cx, %ax"
    , bytes := "6621c8", instr := ⟨.bin .and .w (R .rax) (R .rcx), 3⟩ }
  , { id := "and_rm_w",     mnemonic := "and",   asm := "andw (%rbx), %ax"
    , bytes := "662303", instr := ⟨.bin .and .w (R .rax) (M .rbx), 3⟩ }
  , { id := "and_rr_l",     mnemonic := "and",   asm := "andl %ecx, %eax"
    , bytes := "21c8", instr := ⟨.bin .and .d (R .rax) (R .rcx), 2⟩ }
  , { id := "and_rm_l",     mnemonic := "and",   asm := "andl (%rbx), %eax"
    , bytes := "2303", instr := ⟨.bin .and .d (R .rax) (M .rbx), 2⟩ }
  , { id := "and_rr_q",     mnemonic := "and",   asm := "andq %rcx, %rax"
    , bytes := "4821c8", instr := ⟨.bin .and .q (R .rax) (R .rcx), 3⟩ }
  , { id := "and_rm_q",     mnemonic := "and",   asm := "andq (%rbx), %rax"
    , bytes := "482303", instr := ⟨.bin .and .q (R .rax) (M .rbx), 3⟩ }
  , { id := "and_ri_b",     mnemonic := "and",   asm := "andb $0x5a, %cl"
    , bytes := "80e15a", instr := ⟨.bin .and .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "and_ri_w",     mnemonic := "and",   asm := "andw $0x1234, %cx"
    , bytes := "6681e13412", instr := ⟨.bin .and .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "and_ri_l",     mnemonic := "and",   asm := "andl $0x12345678, %ecx"
    , bytes := "81e178563412", instr := ⟨.bin .and .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "and_ri_q",     mnemonic := "and",   asm := "andq $0x12345678, %rcx"
    , bytes := "4881e178563412", instr := ⟨.bin .and .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "and_ri_q8n",   mnemonic := "and",   asm := "andq $-1, %rcx"
    , bytes := "4883e1ff", instr := ⟨.bin .and .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "and_ri_q32n",  mnemonic := "and",   asm := "andq $-2147483648, %rcx"
    , bytes := "4881e100000080", instr := ⟨.bin .and .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "and_acc_b",    mnemonic := "and",   asm := "andb $0x5a, %al"
    , bytes := "245a", instr := ⟨.bin .and .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "and_acc_w",    mnemonic := "and",   asm := "andw $0x1234, %ax"
    , bytes := "66253412", instr := ⟨.bin .and .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "and_acc_l",    mnemonic := "and",   asm := "andl $0x12345678, %eax"
    , bytes := "2578563412", instr := ⟨.bin .and .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "and_acc_q",    mnemonic := "and",   asm := "andq $0x12345678, %rax"
    , bytes := "482578563412", instr := ⟨.bin .and .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "and_h8s",      mnemonic := "and",   asm := "andb %ch, %al"
    , bytes := "20e8", instr := ⟨.bin .and .b (R .rax) (H .rcx), 2⟩ }
  , { id := "and_h8d",      mnemonic := "and",   asm := "andb %cl, %ah"
    , bytes := "20cc", instr := ⟨.bin .and .b (H .rax) (R .rcx), 2⟩ }
  , { id := "or_rr_b",      mnemonic := "or",    asm := "orb %cl, %al"
    , bytes := "08c8", instr := ⟨.bin .or .b (R .rax) (R .rcx), 2⟩ }
  , { id := "or_rm_b",      mnemonic := "or",    asm := "orb (%rbx), %al"
    , bytes := "0a03", instr := ⟨.bin .or .b (R .rax) (M .rbx), 2⟩ }
  , { id := "or_rr_w",      mnemonic := "or",    asm := "orw %cx, %ax"
    , bytes := "6609c8", instr := ⟨.bin .or .w (R .rax) (R .rcx), 3⟩ }
  , { id := "or_rm_w",      mnemonic := "or",    asm := "orw (%rbx), %ax"
    , bytes := "660b03", instr := ⟨.bin .or .w (R .rax) (M .rbx), 3⟩ }
  , { id := "or_rr_l",      mnemonic := "or",    asm := "orl %ecx, %eax"
    , bytes := "09c8", instr := ⟨.bin .or .d (R .rax) (R .rcx), 2⟩ }
  , { id := "or_rm_l",      mnemonic := "or",    asm := "orl (%rbx), %eax"
    , bytes := "0b03", instr := ⟨.bin .or .d (R .rax) (M .rbx), 2⟩ }
  , { id := "or_rr_q",      mnemonic := "or",    asm := "orq %rcx, %rax"
    , bytes := "4809c8", instr := ⟨.bin .or .q (R .rax) (R .rcx), 3⟩ }
  , { id := "or_rm_q",      mnemonic := "or",    asm := "orq (%rbx), %rax"
    , bytes := "480b03", instr := ⟨.bin .or .q (R .rax) (M .rbx), 3⟩ }
  , { id := "or_ri_b",      mnemonic := "or",    asm := "orb $0x5a, %cl"
    , bytes := "80c95a", instr := ⟨.bin .or .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "or_ri_w",      mnemonic := "or",    asm := "orw $0x1234, %cx"
    , bytes := "6681c93412", instr := ⟨.bin .or .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "or_ri_l",      mnemonic := "or",    asm := "orl $0x12345678, %ecx"
    , bytes := "81c978563412", instr := ⟨.bin .or .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "or_ri_q",      mnemonic := "or",    asm := "orq $0x12345678, %rcx"
    , bytes := "4881c978563412", instr := ⟨.bin .or .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "or_ri_q8n",    mnemonic := "or",    asm := "orq $-1, %rcx"
    , bytes := "4883c9ff", instr := ⟨.bin .or .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "or_ri_q32n",   mnemonic := "or",    asm := "orq $-2147483648, %rcx"
    , bytes := "4881c900000080", instr := ⟨.bin .or .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "or_acc_b",     mnemonic := "or",    asm := "orb $0x5a, %al"
    , bytes := "0c5a", instr := ⟨.bin .or .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "or_acc_w",     mnemonic := "or",    asm := "orw $0x1234, %ax"
    , bytes := "660d3412", instr := ⟨.bin .or .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "or_acc_l",     mnemonic := "or",    asm := "orl $0x12345678, %eax"
    , bytes := "0d78563412", instr := ⟨.bin .or .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "or_acc_q",     mnemonic := "or",    asm := "orq $0x12345678, %rax"
    , bytes := "480d78563412", instr := ⟨.bin .or .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "or_h8s",       mnemonic := "or",    asm := "orb %ch, %al"
    , bytes := "08e8", instr := ⟨.bin .or .b (R .rax) (H .rcx), 2⟩ }
  , { id := "or_h8d",       mnemonic := "or",    asm := "orb %cl, %ah"
    , bytes := "08cc", instr := ⟨.bin .or .b (H .rax) (R .rcx), 2⟩ }
  , { id := "xor_rr_b",     mnemonic := "xor",   asm := "xorb %cl, %al"
    , bytes := "30c8", instr := ⟨.bin .xor .b (R .rax) (R .rcx), 2⟩ }
  , { id := "xor_rm_b",     mnemonic := "xor",   asm := "xorb (%rbx), %al"
    , bytes := "3203", instr := ⟨.bin .xor .b (R .rax) (M .rbx), 2⟩ }
  , { id := "xor_rr_w",     mnemonic := "xor",   asm := "xorw %cx, %ax"
    , bytes := "6631c8", instr := ⟨.bin .xor .w (R .rax) (R .rcx), 3⟩ }
  , { id := "xor_rm_w",     mnemonic := "xor",   asm := "xorw (%rbx), %ax"
    , bytes := "663303", instr := ⟨.bin .xor .w (R .rax) (M .rbx), 3⟩ }
  , { id := "xor_rr_l",     mnemonic := "xor",   asm := "xorl %ecx, %eax"
    , bytes := "31c8", instr := ⟨.bin .xor .d (R .rax) (R .rcx), 2⟩ }
  , { id := "xor_rm_l",     mnemonic := "xor",   asm := "xorl (%rbx), %eax"
    , bytes := "3303", instr := ⟨.bin .xor .d (R .rax) (M .rbx), 2⟩ }
  , { id := "xor_rr_q",     mnemonic := "xor",   asm := "xorq %rcx, %rax"
    , bytes := "4831c8", instr := ⟨.bin .xor .q (R .rax) (R .rcx), 3⟩ }
  , { id := "xor_rm_q",     mnemonic := "xor",   asm := "xorq (%rbx), %rax"
    , bytes := "483303", instr := ⟨.bin .xor .q (R .rax) (M .rbx), 3⟩ }
  , { id := "xor_ri_b",     mnemonic := "xor",   asm := "xorb $0x5a, %cl"
    , bytes := "80f15a", instr := ⟨.bin .xor .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "xor_ri_w",     mnemonic := "xor",   asm := "xorw $0x1234, %cx"
    , bytes := "6681f13412", instr := ⟨.bin .xor .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "xor_ri_l",     mnemonic := "xor",   asm := "xorl $0x12345678, %ecx"
    , bytes := "81f178563412", instr := ⟨.bin .xor .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "xor_ri_q",     mnemonic := "xor",   asm := "xorq $0x12345678, %rcx"
    , bytes := "4881f178563412", instr := ⟨.bin .xor .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "xor_ri_q8n",   mnemonic := "xor",   asm := "xorq $-1, %rcx"
    , bytes := "4883f1ff", instr := ⟨.bin .xor .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "xor_ri_q32n",  mnemonic := "xor",   asm := "xorq $-2147483648, %rcx"
    , bytes := "4881f100000080", instr := ⟨.bin .xor .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "xor_acc_b",    mnemonic := "xor",   asm := "xorb $0x5a, %al"
    , bytes := "345a", instr := ⟨.bin .xor .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "xor_acc_w",    mnemonic := "xor",   asm := "xorw $0x1234, %ax"
    , bytes := "66353412", instr := ⟨.bin .xor .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "xor_acc_l",    mnemonic := "xor",   asm := "xorl $0x12345678, %eax"
    , bytes := "3578563412", instr := ⟨.bin .xor .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "xor_acc_q",    mnemonic := "xor",   asm := "xorq $0x12345678, %rax"
    , bytes := "483578563412", instr := ⟨.bin .xor .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "xor_h8s",      mnemonic := "xor",   asm := "xorb %ch, %al"
    , bytes := "30e8", instr := ⟨.bin .xor .b (R .rax) (H .rcx), 2⟩ }
  , { id := "xor_h8d",      mnemonic := "xor",   asm := "xorb %cl, %ah"
    , bytes := "30cc", instr := ⟨.bin .xor .b (H .rax) (R .rcx), 2⟩ }

  -- ══ P1 BATCH 2 ═════════════════════════════════════════════════════════
  -- The family `xxxxxx-|cf|reg` of `p1/roster.tsv`: ADC and SBB, the first
  -- forms whose RESULT reads a flag.  14 forms in K's roster, 48 K variants.
  -- Same shape sweep as batch 1, because the shapes are the same shapes — the
  -- new content is entirely in the carry, and the carry lives in the
  -- PRE-STATES rather than in the vectors.
  , { id := "adc_rr_b",     mnemonic := "adc",   asm := "adcb %cl, %al"
    , bytes := "10c8", instr := ⟨.bin .adc .b (R .rax) (R .rcx), 2⟩ }
  , { id := "adc_rm_b",     mnemonic := "adc",   asm := "adcb (%rbx), %al"
    , bytes := "1203", instr := ⟨.bin .adc .b (R .rax) (M .rbx), 2⟩ }
  , { id := "adc_rr_w",     mnemonic := "adc",   asm := "adcw %cx, %ax"
    , bytes := "6611c8", instr := ⟨.bin .adc .w (R .rax) (R .rcx), 3⟩ }
  , { id := "adc_rm_w",     mnemonic := "adc",   asm := "adcw (%rbx), %ax"
    , bytes := "661303", instr := ⟨.bin .adc .w (R .rax) (M .rbx), 3⟩ }
  , { id := "adc_rr_l",     mnemonic := "adc",   asm := "adcl %ecx, %eax"
    , bytes := "11c8", instr := ⟨.bin .adc .d (R .rax) (R .rcx), 2⟩ }
  , { id := "adc_rm_l",     mnemonic := "adc",   asm := "adcl (%rbx), %eax"
    , bytes := "1303", instr := ⟨.bin .adc .d (R .rax) (M .rbx), 2⟩ }
  , { id := "adc_rr_q",     mnemonic := "adc",   asm := "adcq %rcx, %rax"
    , bytes := "4811c8", instr := ⟨.bin .adc .q (R .rax) (R .rcx), 3⟩ }
  , { id := "adc_rm_q",     mnemonic := "adc",   asm := "adcq (%rbx), %rax"
    , bytes := "481303", instr := ⟨.bin .adc .q (R .rax) (M .rbx), 3⟩ }
  , { id := "adc_ri_b",     mnemonic := "adc",   asm := "adcb $0x5a, %cl"
    , bytes := "80d15a", instr := ⟨.bin .adc .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "adc_ri_w",     mnemonic := "adc",   asm := "adcw $0x1234, %cx"
    , bytes := "6681d13412", instr := ⟨.bin .adc .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "adc_ri_l",     mnemonic := "adc",   asm := "adcl $0x12345678, %ecx"
    , bytes := "81d178563412", instr := ⟨.bin .adc .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "adc_ri_q",     mnemonic := "adc",   asm := "adcq $0x12345678, %rcx"
    , bytes := "4881d178563412", instr := ⟨.bin .adc .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "adc_ri_q8n",   mnemonic := "adc",   asm := "adcq $-1, %rcx"
    , bytes := "4883d1ff", instr := ⟨.bin .adc .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "adc_ri_q32n",  mnemonic := "adc",   asm := "adcq $-2147483648, %rcx"
    , bytes := "4881d100000080", instr := ⟨.bin .adc .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "adc_acc_b",    mnemonic := "adc",   asm := "adcb $0x5a, %al"
    , bytes := "145a", instr := ⟨.bin .adc .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "adc_acc_w",    mnemonic := "adc",   asm := "adcw $0x1234, %ax"
    , bytes := "66153412", instr := ⟨.bin .adc .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "adc_acc_l",    mnemonic := "adc",   asm := "adcl $0x12345678, %eax"
    , bytes := "1578563412", instr := ⟨.bin .adc .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "adc_acc_q",    mnemonic := "adc",   asm := "adcq $0x12345678, %rax"
    , bytes := "481578563412", instr := ⟨.bin .adc .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "adc_h8s",      mnemonic := "adc",   asm := "adcb %ch, %al"
    , bytes := "10e8", instr := ⟨.bin .adc .b (R .rax) (H .rcx), 2⟩ }
  , { id := "adc_h8d",      mnemonic := "adc",   asm := "adcb %cl, %ah"
    , bytes := "10cc", instr := ⟨.bin .adc .b (H .rax) (R .rcx), 2⟩ }
  , { id := "sbb_rr_b",     mnemonic := "sbb",   asm := "sbbb %cl, %al"
    , bytes := "18c8", instr := ⟨.bin .sbb .b (R .rax) (R .rcx), 2⟩ }
  , { id := "sbb_rm_b",     mnemonic := "sbb",   asm := "sbbb (%rbx), %al"
    , bytes := "1a03", instr := ⟨.bin .sbb .b (R .rax) (M .rbx), 2⟩ }
  , { id := "sbb_rr_w",     mnemonic := "sbb",   asm := "sbbw %cx, %ax"
    , bytes := "6619c8", instr := ⟨.bin .sbb .w (R .rax) (R .rcx), 3⟩ }
  , { id := "sbb_rm_w",     mnemonic := "sbb",   asm := "sbbw (%rbx), %ax"
    , bytes := "661b03", instr := ⟨.bin .sbb .w (R .rax) (M .rbx), 3⟩ }
  , { id := "sbb_rr_l",     mnemonic := "sbb",   asm := "sbbl %ecx, %eax"
    , bytes := "19c8", instr := ⟨.bin .sbb .d (R .rax) (R .rcx), 2⟩ }
  , { id := "sbb_rm_l",     mnemonic := "sbb",   asm := "sbbl (%rbx), %eax"
    , bytes := "1b03", instr := ⟨.bin .sbb .d (R .rax) (M .rbx), 2⟩ }
  , { id := "sbb_rr_q",     mnemonic := "sbb",   asm := "sbbq %rcx, %rax"
    , bytes := "4819c8", instr := ⟨.bin .sbb .q (R .rax) (R .rcx), 3⟩ }
  , { id := "sbb_rm_q",     mnemonic := "sbb",   asm := "sbbq (%rbx), %rax"
    , bytes := "481b03", instr := ⟨.bin .sbb .q (R .rax) (M .rbx), 3⟩ }
  , { id := "sbb_ri_b",     mnemonic := "sbb",   asm := "sbbb $0x5a, %cl"
    , bytes := "80d95a", instr := ⟨.bin .sbb .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "sbb_ri_w",     mnemonic := "sbb",   asm := "sbbw $0x1234, %cx"
    , bytes := "6681d93412", instr := ⟨.bin .sbb .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "sbb_ri_l",     mnemonic := "sbb",   asm := "sbbl $0x12345678, %ecx"
    , bytes := "81d978563412", instr := ⟨.bin .sbb .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "sbb_ri_q",     mnemonic := "sbb",   asm := "sbbq $0x12345678, %rcx"
    , bytes := "4881d978563412", instr := ⟨.bin .sbb .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "sbb_ri_q8n",   mnemonic := "sbb",   asm := "sbbq $-1, %rcx"
    , bytes := "4883d9ff", instr := ⟨.bin .sbb .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "sbb_ri_q32n",  mnemonic := "sbb",   asm := "sbbq $-2147483648, %rcx"
    , bytes := "4881d900000080", instr := ⟨.bin .sbb .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "sbb_acc_b",    mnemonic := "sbb",   asm := "sbbb $0x5a, %al"
    , bytes := "1c5a", instr := ⟨.bin .sbb .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "sbb_acc_w",    mnemonic := "sbb",   asm := "sbbw $0x1234, %ax"
    , bytes := "661d3412", instr := ⟨.bin .sbb .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "sbb_acc_l",    mnemonic := "sbb",   asm := "sbbl $0x12345678, %eax"
    , bytes := "1d78563412", instr := ⟨.bin .sbb .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "sbb_acc_q",    mnemonic := "sbb",   asm := "sbbq $0x12345678, %rax"
    , bytes := "481d78563412", instr := ⟨.bin .sbb .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "sbb_h8s",      mnemonic := "sbb",   asm := "sbbb %ch, %al"
    , bytes := "18e8", instr := ⟨.bin .sbb .b (R .rax) (H .rcx), 2⟩ }
  , { id := "sbb_h8d",      mnemonic := "sbb",   asm := "sbbb %cl, %ah"
    , bytes := "18cc", instr := ⟨.bin .sbb .b (H .rax) (R .rcx), 2⟩ }
  -- ══ P1 BATCH 3 ═════════════════════════════════════════════════════════
  -- Families `xxxxxx-|-|flags/ctl` (CMP, 11 forms, 38 K variants) and
  -- `0xuxx0-|-|flags/ctl` (TEST, 8 forms, 25 K variants) of `p1/roster.tsv`:
  -- the two mnemonics whose DESTINATION IS THE FLAGS.  Nineteen forms, run
  -- together because they are one template question — does the destination get
  -- written? — asked of `sub` and of `and` respectively.
  --
  -- NO NEW TEMPLATE AND NO NEW MNEMONIC: `cmp` and `test` were both in P0's
  -- roster and `step` already discards their results.  This is what a
  -- zero-surcharge batch looks like — vectors, anchors and evidence, no
  -- semantics.
  --
  -- FOUR THINGS THESE VECTORS REACH THAT NOTHING BEFORE THEM DID:
  --  * ⭐ A MEMORY OPERAND IN THE DESTINATION POSITION THAT IS READ AND NEVER
  --    WRITTEN (`cmpq %rax, (%rbx)`, `testq $imm, (%rbx)`).  Every earlier
  --    memory destination in this repository — `mov`, `push`, `call` — was
  --    written.  A model that wrote `cmp`'s result back would be caught here
  --    and nowhere else, which is why that is this batch's planted bug.
  --  * `cmp` and `test` at widths b, w and l.  P0 shipped one vector each, both
  --    at q, so three quarters of their width behaviour was untested — and the
  --    32-bit form is where the zero-extension rule would show if these
  --    instructions wrote anything at all.
  --  * ⭐ RIP-RELATIVE ADDRESSING (`cmp_rip_q`), which `Ea.addr` has always
  --    implemented and which NO differential vector has ever executed — the
  --    only prior evidence was one `lea` anchor, i.e. this model checked
  --    against itself.  The roster is what surfaced it: K files `cmpq $L, %r64`
  --    as its own form, and asking what a `label` operand is post-decode leads
  --    straight to the addressing mode nothing had exercised.
  --  * The accumulator short forms at all four widths, for both mnemonics.
  --
  -- ⭐ AND WHAT `label` TURNS OUT TO BE, since two of CMP's eleven forms are
  -- `r,label` and `m,label`.  K's rule reads the operand from `<functargets>`
  -- as a `PointerVal`: it is an address the ASSEMBLER has not yet resolved.
  -- By the time a linker is done it is an ordinary sign-extended imm32, and
  -- `cmpq $L, %rax` and `cmpq $0x12345678, %rax` are THE SAME BYTES with a
  -- different number in them.  A post-decode model cannot distinguish them and
  -- should not try (X86/Syntax.lean).  So those two forms are covered by
  -- `cmp_ri_q`/`cmp_mi_q` BY IDENTITY, stated here rather than counted twice —
  -- and the addressing mode a label actually implies, RIP-relative, is covered
  -- by a vector of its own above.
  , { id := "cmp_rr_b", mnemonic := "cmp", asm := "cmpb %cl, %al"
    , bytes := "38c8", instr := ⟨.bin .cmp .b (R .rax) (R .rcx), 2⟩ }
  , { id := "cmp_rr_w", mnemonic := "cmp", asm := "cmpw %cx, %ax"
    , bytes := "6639c8", instr := ⟨.bin .cmp .w (R .rax) (R .rcx), 3⟩ }
  , { id := "cmp_rr_l", mnemonic := "cmp", asm := "cmpl %ecx, %eax"
    , bytes := "39c8", instr := ⟨.bin .cmp .d (R .rax) (R .rcx), 2⟩ }
  , { id := "cmp_rr_q", mnemonic := "cmp", asm := "cmpq %rcx, %rax"
    , bytes := "4839c8", instr := ⟨.bin .cmp .q (R .rax) (R .rcx), 3⟩ }
  , { id := "cmp_rm_b", mnemonic := "cmp", asm := "cmpb (%rbx), %al"
    , bytes := "3a03", instr := ⟨.bin .cmp .b (R .rax) (M .rbx), 2⟩ }
  , { id := "cmp_rm_w", mnemonic := "cmp", asm := "cmpw (%rbx), %ax"
    , bytes := "663b03", instr := ⟨.bin .cmp .w (R .rax) (M .rbx), 3⟩ }
  , { id := "cmp_rm_l", mnemonic := "cmp", asm := "cmpl (%rbx), %eax"
    , bytes := "3b03", instr := ⟨.bin .cmp .d (R .rax) (M .rbx), 2⟩ }
  , { id := "cmp_rm_q", mnemonic := "cmp", asm := "cmpq (%rbx), %rax"
    , bytes := "483b03", instr := ⟨.bin .cmp .q (R .rax) (M .rbx), 3⟩ }
  , { id := "cmp_mr_b", mnemonic := "cmp", asm := "cmpb %al, (%rbx)"
    , bytes := "3803", instr := ⟨.bin .cmp .b (M .rbx) (R .rax), 2⟩ }
  , { id := "cmp_mr_w", mnemonic := "cmp", asm := "cmpw %ax, (%rbx)"
    , bytes := "663903", instr := ⟨.bin .cmp .w (M .rbx) (R .rax), 3⟩ }
  , { id := "cmp_mr_l", mnemonic := "cmp", asm := "cmpl %eax, (%rbx)"
    , bytes := "3903", instr := ⟨.bin .cmp .d (M .rbx) (R .rax), 2⟩ }
  , { id := "cmp_mr_q", mnemonic := "cmp", asm := "cmpq %rax, (%rbx)"
    , bytes := "483903", instr := ⟨.bin .cmp .q (M .rbx) (R .rax), 3⟩ }
  , { id := "cmp_ri_b", mnemonic := "cmp", asm := "cmpb $0x5a, %cl"
    , bytes := "80f95a", instr := ⟨.bin .cmp .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "cmp_ri_w", mnemonic := "cmp", asm := "cmpw $0x1234, %cx"
    , bytes := "6681f93412", instr := ⟨.bin .cmp .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "cmp_ri_l", mnemonic := "cmp", asm := "cmpl $0x12345678, %ecx"
    , bytes := "81f978563412", instr := ⟨.bin .cmp .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "cmp_ri_q", mnemonic := "cmp", asm := "cmpq $0x12345678, %rcx"
    , bytes := "4881f978563412", instr := ⟨.bin .cmp .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "cmp_ri_q8n", mnemonic := "cmp", asm := "cmpq $-1, %rcx"
    , bytes := "4883f9ff", instr := ⟨.bin .cmp .q (R .rcx) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "cmp_ri_q32n", mnemonic := "cmp", asm := "cmpq $-2147483648, %rcx"
    , bytes := "4881f900000080", instr := ⟨.bin .cmp .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "cmp_acc_b", mnemonic := "cmp", asm := "cmpb $0x5a, %al"
    , bytes := "3c5a", instr := ⟨.bin .cmp .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "cmp_acc_w", mnemonic := "cmp", asm := "cmpw $0x1234, %ax"
    , bytes := "663d3412", instr := ⟨.bin .cmp .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "cmp_acc_l", mnemonic := "cmp", asm := "cmpl $0x12345678, %eax"
    , bytes := "3d78563412", instr := ⟨.bin .cmp .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "cmp_acc_q", mnemonic := "cmp", asm := "cmpq $0x12345678, %rax"
    , bytes := "483d78563412", instr := ⟨.bin .cmp .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "cmp_mi_b", mnemonic := "cmp", asm := "cmpb $0x5a, (%rbx)"
    , bytes := "803b5a", instr := ⟨.bin .cmp .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "cmp_mi_w", mnemonic := "cmp", asm := "cmpw $0x1234, (%rbx)"
    , bytes := "66813b3412", instr := ⟨.bin .cmp .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "cmp_mi_l", mnemonic := "cmp", asm := "cmpl $0x12345678, (%rbx)"
    , bytes := "813b78563412", instr := ⟨.bin .cmp .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "cmp_mi_q", mnemonic := "cmp", asm := "cmpq $0x12345678, (%rbx)"
    , bytes := "48813b78563412", instr := ⟨.bin .cmp .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "cmp_h8s", mnemonic := "cmp", asm := "cmpb %ch, %al"
    , bytes := "38e8", instr := ⟨.bin .cmp .b (R .rax) (H .rcx), 2⟩ }
  , { id := "cmp_h8d", mnemonic := "cmp", asm := "cmpb %cl, %ah"
    , bytes := "38cc", instr := ⟨.bin .cmp .b (H .rax) (R .rcx), 2⟩ }
  , { id := "cmp_rip_q", mnemonic := "cmp", asm := "cmpq $0x12345678, -0x3fe00b(%rip)"
    , bytes := "48813df51fc0ff78563412"
    , instr := ⟨.bin .cmp .q (.mem { ripRel := true, disp := 0xffffffffffc01ff5 })
                (.imm 0x12345678), 11⟩ }
  , { id := "test_rr_b", mnemonic := "test", asm := "testb %cl, %al"
    , bytes := "84c8", instr := ⟨.bin .test .b (R .rax) (R .rcx), 2⟩ }
  , { id := "test_rr_w", mnemonic := "test", asm := "testw %cx, %ax"
    , bytes := "6685c8", instr := ⟨.bin .test .w (R .rax) (R .rcx), 3⟩ }
  , { id := "test_rr_l", mnemonic := "test", asm := "testl %ecx, %eax"
    , bytes := "85c8", instr := ⟨.bin .test .d (R .rax) (R .rcx), 2⟩ }
  , { id := "test_rr_q", mnemonic := "test", asm := "testq %rcx, %rax"
    , bytes := "4885c8", instr := ⟨.bin .test .q (R .rax) (R .rcx), 3⟩ }
  , { id := "test_mr_b", mnemonic := "test", asm := "testb %al, (%rbx)"
    , bytes := "8403", instr := ⟨.bin .test .b (M .rbx) (R .rax), 2⟩ }
  , { id := "test_mr_w", mnemonic := "test", asm := "testw %ax, (%rbx)"
    , bytes := "668503", instr := ⟨.bin .test .w (M .rbx) (R .rax), 3⟩ }
  , { id := "test_mr_l", mnemonic := "test", asm := "testl %eax, (%rbx)"
    , bytes := "8503", instr := ⟨.bin .test .d (M .rbx) (R .rax), 2⟩ }
  , { id := "test_mr_q", mnemonic := "test", asm := "testq %rax, (%rbx)"
    , bytes := "488503", instr := ⟨.bin .test .q (M .rbx) (R .rax), 3⟩ }
  , { id := "test_ri_b", mnemonic := "test", asm := "testb $0x5a, %cl"
    , bytes := "f6c15a", instr := ⟨.bin .test .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "test_ri_w", mnemonic := "test", asm := "testw $0x1234, %cx"
    , bytes := "66f7c13412", instr := ⟨.bin .test .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "test_ri_l", mnemonic := "test", asm := "testl $0x12345678, %ecx"
    , bytes := "f7c178563412", instr := ⟨.bin .test .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "test_ri_q", mnemonic := "test", asm := "testq $0x12345678, %rcx"
    , bytes := "48f7c178563412", instr := ⟨.bin .test .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "test_ri_q32n", mnemonic := "test", asm := "testq $-2147483648, %rcx"
    , bytes := "48f7c100000080", instr := ⟨.bin .test .q (R .rcx) (.imm 0xffffffff80000000), 7⟩ }
  , { id := "test_acc_b", mnemonic := "test", asm := "testb $0x5a, %al"
    , bytes := "a85a", instr := ⟨.bin .test .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "test_acc_w", mnemonic := "test", asm := "testw $0x1234, %ax"
    , bytes := "66a93412", instr := ⟨.bin .test .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "test_acc_l", mnemonic := "test", asm := "testl $0x12345678, %eax"
    , bytes := "a978563412", instr := ⟨.bin .test .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "test_acc_q", mnemonic := "test", asm := "testq $0x12345678, %rax"
    , bytes := "48a978563412", instr := ⟨.bin .test .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "test_mi_b", mnemonic := "test", asm := "testb $0x5a, (%rbx)"
    , bytes := "f6035a", instr := ⟨.bin .test .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "test_mi_w", mnemonic := "test", asm := "testw $0x1234, (%rbx)"
    , bytes := "66f7033412", instr := ⟨.bin .test .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "test_mi_l", mnemonic := "test", asm := "testl $0x12345678, (%rbx)"
    , bytes := "f70378563412", instr := ⟨.bin .test .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "test_mi_q", mnemonic := "test", asm := "testq $0x12345678, (%rbx)"
    , bytes := "48f70378563412", instr := ⟨.bin .test .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "test_h8s", mnemonic := "test", asm := "testb %ch, %al"
    , bytes := "84e8", instr := ⟨.bin .test .b (R .rax) (H .rcx), 2⟩ }
  , { id := "test_h8d", mnemonic := "test", asm := "testb %cl, %ah"
    , bytes := "84cc", instr := ⟨.bin .test .b (H .rax) (R .rcx), 2⟩ }
  -- ══ P1 BATCH 4 ═════════════════════════════════════════════════════════
  -- Families `0xuxx0-|-|mem` (AND/OR/XOR to a MEMORY destination, 6 forms),
  -- `-xxxxx-|-|mem` (INC/DEC at a memory destination, 2 forms) and
  -- `-xxxxx-|-|reg` (INC/DEC at a register destination, 2 forms) of
  -- `p1/roster.tsv`.  Ten forms, and the LAST of the wave's zero-surcharge
  -- ones: every batch after this invents a template.
  --
  -- ⭐ THE NEW GROUND IS THE READ-MODIFY-WRITE TO MEMORY.  Batch 3 put a memory
  -- operand in a destination that is READ and never written.  These forms READ
  -- IT, COMPUTE, WRITE IT BACK AND SET FLAGS — and until now the only memory
  -- this repository ever WROTE was `mov`, `push` and `call`, none of which
  -- touch a flag and none of which read the location first.
  --
  -- ⛔ AND THESE ARE THE FORMS D15 REMOVED A FALSE CLAIM ABOUT.  The coverage
  -- table said `and`/`or`/`xor` covered the shape `m,r (q)` and no such vector
  -- existed; batch 3 deleted the claim and this batch is what earns it back.
  -- The row goes back with `m,r · m,imm` at ALL FOUR WIDTHS, which is more than
  -- the false claim ever asserted, and `mem_dest_claims_are_backed` is now what
  -- holds it rather than a comment.
  --
  -- THE WIDTH IS THE WHOLE RISK HERE.  A store that ignores its operand width
  -- is invisible at width q and invisible at every register destination — the
  -- register path truncates in `setReg` — and shows up only as clobbered
  -- NEIGHBOURS in the data window at b, w and l.  That is this batch's planted
  -- hard half, and it is why all four widths are here rather than q alone.
  , { id := "and_mr_b", mnemonic := "and", asm := "andb %al, (%rbx)"
    , bytes := "2003", instr := ⟨.bin .and .b (M .rbx) (R .rax), 2⟩ }
  , { id := "and_mr_w", mnemonic := "and", asm := "andw %ax, (%rbx)"
    , bytes := "662103", instr := ⟨.bin .and .w (M .rbx) (R .rax), 3⟩ }
  , { id := "and_mr_l", mnemonic := "and", asm := "andl %eax, (%rbx)"
    , bytes := "2103", instr := ⟨.bin .and .d (M .rbx) (R .rax), 2⟩ }
  , { id := "and_mr_q", mnemonic := "and", asm := "andq %rax, (%rbx)"
    , bytes := "482103", instr := ⟨.bin .and .q (M .rbx) (R .rax), 3⟩ }
  , { id := "and_mi_b", mnemonic := "and", asm := "andb $0x5a, (%rbx)"
    , bytes := "80235a", instr := ⟨.bin .and .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "and_mi_w", mnemonic := "and", asm := "andw $0x1234, (%rbx)"
    , bytes := "6681233412", instr := ⟨.bin .and .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "and_mi_l", mnemonic := "and", asm := "andl $0x12345678, (%rbx)"
    , bytes := "812378563412", instr := ⟨.bin .and .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "and_mi_q", mnemonic := "and", asm := "andq $0x12345678, (%rbx)"
    , bytes := "48812378563412", instr := ⟨.bin .and .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "or_mr_b", mnemonic := "or", asm := "orb %al, (%rbx)"
    , bytes := "0803", instr := ⟨.bin .or .b (M .rbx) (R .rax), 2⟩ }
  , { id := "or_mr_w", mnemonic := "or", asm := "orw %ax, (%rbx)"
    , bytes := "660903", instr := ⟨.bin .or .w (M .rbx) (R .rax), 3⟩ }
  , { id := "or_mr_l", mnemonic := "or", asm := "orl %eax, (%rbx)"
    , bytes := "0903", instr := ⟨.bin .or .d (M .rbx) (R .rax), 2⟩ }
  , { id := "or_mr_q", mnemonic := "or", asm := "orq %rax, (%rbx)"
    , bytes := "480903", instr := ⟨.bin .or .q (M .rbx) (R .rax), 3⟩ }
  , { id := "or_mi_b", mnemonic := "or", asm := "orb $0x5a, (%rbx)"
    , bytes := "800b5a", instr := ⟨.bin .or .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "or_mi_w", mnemonic := "or", asm := "orw $0x1234, (%rbx)"
    , bytes := "66810b3412", instr := ⟨.bin .or .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "or_mi_l", mnemonic := "or", asm := "orl $0x12345678, (%rbx)"
    , bytes := "810b78563412", instr := ⟨.bin .or .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "or_mi_q", mnemonic := "or", asm := "orq $0x12345678, (%rbx)"
    , bytes := "48810b78563412", instr := ⟨.bin .or .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "xor_mr_b", mnemonic := "xor", asm := "xorb %al, (%rbx)"
    , bytes := "3003", instr := ⟨.bin .xor .b (M .rbx) (R .rax), 2⟩ }
  , { id := "xor_mr_w", mnemonic := "xor", asm := "xorw %ax, (%rbx)"
    , bytes := "663103", instr := ⟨.bin .xor .w (M .rbx) (R .rax), 3⟩ }
  , { id := "xor_mr_l", mnemonic := "xor", asm := "xorl %eax, (%rbx)"
    , bytes := "3103", instr := ⟨.bin .xor .d (M .rbx) (R .rax), 2⟩ }
  , { id := "xor_mr_q", mnemonic := "xor", asm := "xorq %rax, (%rbx)"
    , bytes := "483103", instr := ⟨.bin .xor .q (M .rbx) (R .rax), 3⟩ }
  , { id := "xor_mi_b", mnemonic := "xor", asm := "xorb $0x5a, (%rbx)"
    , bytes := "80335a", instr := ⟨.bin .xor .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "xor_mi_w", mnemonic := "xor", asm := "xorw $0x1234, (%rbx)"
    , bytes := "6681333412", instr := ⟨.bin .xor .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "xor_mi_l", mnemonic := "xor", asm := "xorl $0x12345678, (%rbx)"
    , bytes := "813378563412", instr := ⟨.bin .xor .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "xor_mi_q", mnemonic := "xor", asm := "xorq $0x12345678, (%rbx)"
    , bytes := "48813378563412", instr := ⟨.bin .xor .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "inc_m_b", mnemonic := "inc", asm := "incb (%rbx)"
    , bytes := "fe03", instr := ⟨.un .inc .b (M .rbx), 2⟩ }
  , { id := "inc_m_w", mnemonic := "inc", asm := "incw (%rbx)"
    , bytes := "66ff03", instr := ⟨.un .inc .w (M .rbx), 3⟩ }
  , { id := "inc_m_l", mnemonic := "inc", asm := "incl (%rbx)"
    , bytes := "ff03", instr := ⟨.un .inc .d (M .rbx), 2⟩ }
  , { id := "inc_m_q", mnemonic := "inc", asm := "incq (%rbx)"
    , bytes := "48ff03", instr := ⟨.un .inc .q (M .rbx), 3⟩ }
  , { id := "inc_r_b", mnemonic := "inc", asm := "incb %al"
    , bytes := "fec0", instr := ⟨.un .inc .b (R .rax), 2⟩ }
  , { id := "inc_r_w", mnemonic := "inc", asm := "incw %ax"
    , bytes := "66ffc0", instr := ⟨.un .inc .w (R .rax), 3⟩ }
  , { id := "inc_r_l", mnemonic := "inc", asm := "incl %eax"
    , bytes := "ffc0", instr := ⟨.un .inc .d (R .rax), 2⟩ }
  , { id := "inc_r_q", mnemonic := "inc", asm := "incq %rax"
    , bytes := "48ffc0", instr := ⟨.un .inc .q (R .rax), 3⟩ }
  , { id := "dec_m_b", mnemonic := "dec", asm := "decb (%rbx)"
    , bytes := "fe0b", instr := ⟨.un .dec .b (M .rbx), 2⟩ }
  , { id := "dec_m_w", mnemonic := "dec", asm := "decw (%rbx)"
    , bytes := "66ff0b", instr := ⟨.un .dec .w (M .rbx), 3⟩ }
  , { id := "dec_m_l", mnemonic := "dec", asm := "decl (%rbx)"
    , bytes := "ff0b", instr := ⟨.un .dec .d (M .rbx), 2⟩ }
  , { id := "dec_m_q", mnemonic := "dec", asm := "decq (%rbx)"
    , bytes := "48ff0b", instr := ⟨.un .dec .q (M .rbx), 3⟩ }
  , { id := "dec_r_b", mnemonic := "dec", asm := "decb %al"
    , bytes := "fec8", instr := ⟨.un .dec .b (R .rax), 2⟩ }
  , { id := "dec_r_w", mnemonic := "dec", asm := "decw %ax"
    , bytes := "66ffc8", instr := ⟨.un .dec .w (R .rax), 3⟩ }
  , { id := "dec_r_l", mnemonic := "dec", asm := "decl %eax"
    , bytes := "ffc8", instr := ⟨.un .dec .d (R .rax), 2⟩ }
  , { id := "dec_r_q", mnemonic := "dec", asm := "decq %rax"
    , bytes := "48ffc8", instr := ⟨.un .dec .q (R .rax), 3⟩ }
  -- ══ P1 BATCH 5 ═════════════════════════════════════════════════════════
  -- The BRANCH subset of roster family `-------|-|flags/ctl`: 33 mnemonics at
  -- `rel8`, `rel32` and `label` — 99 of the family's 116 forms.
  --
  -- ⛔ AND THE FAMILY IS NOT THE BATCH, WHICH IS ITSELF THE FINDING.  Family 7
  -- keys on "writes no flag, destination is flags/ctl", and that description
  -- also fits `leaveq`, `lods`, `movs`, `nop`, `pdep`, `pext`, `retq`, `stos`
  -- and `ud2` — string operations, BMI2 bit-manipulation, and stack and misc
  -- forms, filed together with the branches because they agree about FLAGS.
  -- Those 17 forms are several different templates and are NOT in this batch.
  -- See docs/DECISIONS.md D17: the roster's family key is not a template key.
  --
  -- WHAT THE 33 MNEMONICS COME TO HERE: 30 of them are jcc SPELLINGS of the 16
  -- predicates in `Cc` (`jz` and `je` are one instruction; `Cc.synonyms` is the
  -- table and `thirty_branch_spellings` counts it), plus `jmp`, plus `jrcxz`
  -- and `jecxz` — the one branch whose condition is a REGISTER.
  --
  -- ⭐ AND THE ONE THING THE ROSTER GETS WRONG, found by trying to assemble it.
  -- K's tree carries `jecxz_rel32.k` and `jrcxz_rel32.k`, and **there is no
  -- rel32 encoding of either instruction**: `E3 cb` is rel8 only (SDM Vol. 2A,
  -- JCC).  clang refuses outright — "value of 297 is too large for field of 1
  -- byte".  Two of the roster's 525 forms cannot be assembled at all.
  --
  -- `label` is covered by identity with `rel8`/`rel32`, as in batch 3: the
  -- assembler picks the width and the linker fills the number in, and a
  -- post-decode model sees only the result.
  , { id := "jo_rel8", mnemonic := "jcc", asm := "jo .+18"
    , bytes := "7010", instr := ⟨.jcc .o 0x10, 2⟩ }
  , { id := "jno_rel8", mnemonic := "jcc", asm := "jno .+18"
    , bytes := "7110", instr := ⟨.jcc .no 0x10, 2⟩ }
  , { id := "jb_rel8", mnemonic := "jcc", asm := "jb .+18"
    , bytes := "7210", instr := ⟨.jcc .b 0x10, 2⟩ }
  , { id := "jae_rel8", mnemonic := "jcc", asm := "jae .+18"
    , bytes := "7310", instr := ⟨.jcc .ae 0x10, 2⟩ }
  , { id := "je_rel8", mnemonic := "jcc", asm := "je .+18"
    , bytes := "7410", instr := ⟨.jcc .e 0x10, 2⟩ }
  , { id := "jne_rel8", mnemonic := "jcc", asm := "jne .+18"
    , bytes := "7510", instr := ⟨.jcc .ne 0x10, 2⟩ }
  , { id := "jbe_rel8", mnemonic := "jcc", asm := "jbe .+18"
    , bytes := "7610", instr := ⟨.jcc .be 0x10, 2⟩ }
  , { id := "ja_rel8", mnemonic := "jcc", asm := "ja .+18"
    , bytes := "7710", instr := ⟨.jcc .a 0x10, 2⟩ }
  , { id := "js_rel8", mnemonic := "jcc", asm := "js .+18"
    , bytes := "7810", instr := ⟨.jcc .s 0x10, 2⟩ }
  , { id := "jns_rel8", mnemonic := "jcc", asm := "jns .+18"
    , bytes := "7910", instr := ⟨.jcc .ns 0x10, 2⟩ }
  , { id := "jp_rel8", mnemonic := "jcc", asm := "jp .+18"
    , bytes := "7a10", instr := ⟨.jcc .p 0x10, 2⟩ }
  , { id := "jnp_rel8", mnemonic := "jcc", asm := "jnp .+18"
    , bytes := "7b10", instr := ⟨.jcc .np 0x10, 2⟩ }
  , { id := "jl_rel8", mnemonic := "jcc", asm := "jl .+18"
    , bytes := "7c10", instr := ⟨.jcc .l 0x10, 2⟩ }
  , { id := "jge_rel8", mnemonic := "jcc", asm := "jge .+18"
    , bytes := "7d10", instr := ⟨.jcc .ge 0x10, 2⟩ }
  , { id := "jle_rel8", mnemonic := "jcc", asm := "jle .+18"
    , bytes := "7e10", instr := ⟨.jcc .le 0x10, 2⟩ }
  , { id := "jg_rel8", mnemonic := "jcc", asm := "jg .+18"
    , bytes := "7f10", instr := ⟨.jcc .g 0x10, 2⟩ }
  , { id := "jo_rel32", mnemonic := "jcc", asm := "jo .+200"
    , bytes := "0f80c2000000", instr := ⟨.jcc .o 0xc2, 6⟩ }
  , { id := "jno_rel32", mnemonic := "jcc", asm := "jno .+200"
    , bytes := "0f81c2000000", instr := ⟨.jcc .no 0xc2, 6⟩ }
  , { id := "jb_rel32", mnemonic := "jcc", asm := "jb .+200"
    , bytes := "0f82c2000000", instr := ⟨.jcc .b 0xc2, 6⟩ }
  , { id := "jae_rel32", mnemonic := "jcc", asm := "jae .+200"
    , bytes := "0f83c2000000", instr := ⟨.jcc .ae 0xc2, 6⟩ }
  , { id := "je_rel32", mnemonic := "jcc", asm := "je .+200"
    , bytes := "0f84c2000000", instr := ⟨.jcc .e 0xc2, 6⟩ }
  , { id := "jne_rel32", mnemonic := "jcc", asm := "jne .+200"
    , bytes := "0f85c2000000", instr := ⟨.jcc .ne 0xc2, 6⟩ }
  , { id := "jbe_rel32", mnemonic := "jcc", asm := "jbe .+200"
    , bytes := "0f86c2000000", instr := ⟨.jcc .be 0xc2, 6⟩ }
  , { id := "ja_rel32", mnemonic := "jcc", asm := "ja .+200"
    , bytes := "0f87c2000000", instr := ⟨.jcc .a 0xc2, 6⟩ }
  , { id := "js_rel32", mnemonic := "jcc", asm := "js .+200"
    , bytes := "0f88c2000000", instr := ⟨.jcc .s 0xc2, 6⟩ }
  , { id := "jns_rel32", mnemonic := "jcc", asm := "jns .+200"
    , bytes := "0f89c2000000", instr := ⟨.jcc .ns 0xc2, 6⟩ }
  , { id := "jp_rel32", mnemonic := "jcc", asm := "jp .+200"
    , bytes := "0f8ac2000000", instr := ⟨.jcc .p 0xc2, 6⟩ }
  , { id := "jnp_rel32", mnemonic := "jcc", asm := "jnp .+200"
    , bytes := "0f8bc2000000", instr := ⟨.jcc .np 0xc2, 6⟩ }
  , { id := "jl_rel32", mnemonic := "jcc", asm := "jl .+200"
    , bytes := "0f8cc2000000", instr := ⟨.jcc .l 0xc2, 6⟩ }
  , { id := "jge_rel32", mnemonic := "jcc", asm := "jge .+200"
    , bytes := "0f8dc2000000", instr := ⟨.jcc .ge 0xc2, 6⟩ }
  , { id := "jle_rel32", mnemonic := "jcc", asm := "jle .+200"
    , bytes := "0f8ec2000000", instr := ⟨.jcc .le 0xc2, 6⟩ }
  , { id := "jg_rel32", mnemonic := "jcc", asm := "jg .+200"
    , bytes := "0f8fc2000000", instr := ⟨.jcc .g 0xc2, 6⟩ }
  , { id := "jmp_rel8", mnemonic := "jmp", asm := "jmp .+18"
    , bytes := "eb10", instr := ⟨.jmp (.rel 0x10), 2⟩ }
  , { id := "jmp_rel32", mnemonic := "jmp", asm := "jmp .+200"
    , bytes := "e9c3000000", instr := ⟨.jmp (.rel 0xc3), 5⟩ }
  , { id := "jrcxz_rel8", mnemonic := "jrcxz", asm := "jrcxz .+18"
    , bytes := "e310", instr := ⟨.jcxz false 0x10, 2⟩ }
  , { id := "jecxz_rel8", mnemonic := "jecxz", asm := "jecxz .+18"
    , bytes := "67e30f", instr := ⟨.jcxz true 0x0f, 3⟩ }
  -- ══ P1 BATCH 6 ═════════════════════════════════════════════════════════
  -- The CONDITION-CODE families of `p1/roster.tsv` — 16, 18-22, 28-30, 34-38,
  -- 44 and 45 — **120 forms**: SETcc at a register and a memory destination
  -- (30 spellings × 2) and CMOVcc at `r,r` and `r,m` (30 × 2).
  --
  -- ⭐ 120 FORMS FOR TWO `step` CASES, AND THE REASON IS A P0 DESIGN CHOICE.
  -- `Cc` has one constructor per PREDICATE, not per mnemonic, so K's 30 `set`
  -- spellings and 30 `cmov` spellings are the SAME sixteen predicates the
  -- branches already use, read through a different opcode.  `Cc.suffixes` is
  -- that table and `Cc.setSpellings`/`Cc.cmovSpellings` derive the names; a
  -- model with one constructor per mnemonic would be writing 90 of them here.
  -- This is what "cheapest by BEHAVIOUR, not by form count" looks like when the
  -- earlier design was right.
  --
  -- ⚠️ AND THE ONE PLACE CMOVcc IS NOT WHAT IT LOOKS LIKE.  The destination is
  -- written WHETHER OR NOT the condition holds — only the VALUE is conditional.
  -- At widths w and q that is invisible.  At width `d` the write ZERO-EXTENDS
  -- (SDM Vol. 1 §3.4.1.1), so `cmovel %ecx, %eax` clears the upper half of RAX
  -- even when ZF is clear and nothing moves.  Every `cmov` vector here is at
  -- width `l` for exactly that reason, with `w` and `q` present for two
  -- conditions to give the contrast; and a model that skips the write on a
  -- false condition is this batch's planted hard half.
  , { id := "seto_r", mnemonic := "setcc", asm := "seto %al"
    , bytes := "0f90c0", instr := ⟨.setcc .o (R .rax), 3⟩ }
  , { id := "setno_r", mnemonic := "setcc", asm := "setno %al"
    , bytes := "0f91c0", instr := ⟨.setcc .no (R .rax), 3⟩ }
  , { id := "setb_r", mnemonic := "setcc", asm := "setb %al"
    , bytes := "0f92c0", instr := ⟨.setcc .b (R .rax), 3⟩ }
  , { id := "setae_r", mnemonic := "setcc", asm := "setae %al"
    , bytes := "0f93c0", instr := ⟨.setcc .ae (R .rax), 3⟩ }
  , { id := "sete_r", mnemonic := "setcc", asm := "sete %al"
    , bytes := "0f94c0", instr := ⟨.setcc .e (R .rax), 3⟩ }
  , { id := "setne_r", mnemonic := "setcc", asm := "setne %al"
    , bytes := "0f95c0", instr := ⟨.setcc .ne (R .rax), 3⟩ }
  , { id := "setbe_r", mnemonic := "setcc", asm := "setbe %al"
    , bytes := "0f96c0", instr := ⟨.setcc .be (R .rax), 3⟩ }
  , { id := "seta_r", mnemonic := "setcc", asm := "seta %al"
    , bytes := "0f97c0", instr := ⟨.setcc .a (R .rax), 3⟩ }
  , { id := "sets_r", mnemonic := "setcc", asm := "sets %al"
    , bytes := "0f98c0", instr := ⟨.setcc .s (R .rax), 3⟩ }
  , { id := "setns_r", mnemonic := "setcc", asm := "setns %al"
    , bytes := "0f99c0", instr := ⟨.setcc .ns (R .rax), 3⟩ }
  , { id := "setp_r", mnemonic := "setcc", asm := "setp %al"
    , bytes := "0f9ac0", instr := ⟨.setcc .p (R .rax), 3⟩ }
  , { id := "setnp_r", mnemonic := "setcc", asm := "setnp %al"
    , bytes := "0f9bc0", instr := ⟨.setcc .np (R .rax), 3⟩ }
  , { id := "setl_r", mnemonic := "setcc", asm := "setl %al"
    , bytes := "0f9cc0", instr := ⟨.setcc .l (R .rax), 3⟩ }
  , { id := "setge_r", mnemonic := "setcc", asm := "setge %al"
    , bytes := "0f9dc0", instr := ⟨.setcc .ge (R .rax), 3⟩ }
  , { id := "setle_r", mnemonic := "setcc", asm := "setle %al"
    , bytes := "0f9ec0", instr := ⟨.setcc .le (R .rax), 3⟩ }
  , { id := "setg_r", mnemonic := "setcc", asm := "setg %al"
    , bytes := "0f9fc0", instr := ⟨.setcc .g (R .rax), 3⟩ }
  , { id := "seto_m", mnemonic := "setcc", asm := "seto (%rbx)"
    , bytes := "0f9003", instr := ⟨.setcc .o (M .rbx), 3⟩ }
  , { id := "setno_m", mnemonic := "setcc", asm := "setno (%rbx)"
    , bytes := "0f9103", instr := ⟨.setcc .no (M .rbx), 3⟩ }
  , { id := "setb_m", mnemonic := "setcc", asm := "setb (%rbx)"
    , bytes := "0f9203", instr := ⟨.setcc .b (M .rbx), 3⟩ }
  , { id := "setae_m", mnemonic := "setcc", asm := "setae (%rbx)"
    , bytes := "0f9303", instr := ⟨.setcc .ae (M .rbx), 3⟩ }
  , { id := "sete_m", mnemonic := "setcc", asm := "sete (%rbx)"
    , bytes := "0f9403", instr := ⟨.setcc .e (M .rbx), 3⟩ }
  , { id := "setne_m", mnemonic := "setcc", asm := "setne (%rbx)"
    , bytes := "0f9503", instr := ⟨.setcc .ne (M .rbx), 3⟩ }
  , { id := "setbe_m", mnemonic := "setcc", asm := "setbe (%rbx)"
    , bytes := "0f9603", instr := ⟨.setcc .be (M .rbx), 3⟩ }
  , { id := "seta_m", mnemonic := "setcc", asm := "seta (%rbx)"
    , bytes := "0f9703", instr := ⟨.setcc .a (M .rbx), 3⟩ }
  , { id := "sets_m", mnemonic := "setcc", asm := "sets (%rbx)"
    , bytes := "0f9803", instr := ⟨.setcc .s (M .rbx), 3⟩ }
  , { id := "setns_m", mnemonic := "setcc", asm := "setns (%rbx)"
    , bytes := "0f9903", instr := ⟨.setcc .ns (M .rbx), 3⟩ }
  , { id := "setp_m", mnemonic := "setcc", asm := "setp (%rbx)"
    , bytes := "0f9a03", instr := ⟨.setcc .p (M .rbx), 3⟩ }
  , { id := "setnp_m", mnemonic := "setcc", asm := "setnp (%rbx)"
    , bytes := "0f9b03", instr := ⟨.setcc .np (M .rbx), 3⟩ }
  , { id := "setl_m", mnemonic := "setcc", asm := "setl (%rbx)"
    , bytes := "0f9c03", instr := ⟨.setcc .l (M .rbx), 3⟩ }
  , { id := "setge_m", mnemonic := "setcc", asm := "setge (%rbx)"
    , bytes := "0f9d03", instr := ⟨.setcc .ge (M .rbx), 3⟩ }
  , { id := "setle_m", mnemonic := "setcc", asm := "setle (%rbx)"
    , bytes := "0f9e03", instr := ⟨.setcc .le (M .rbx), 3⟩ }
  , { id := "setg_m", mnemonic := "setcc", asm := "setg (%rbx)"
    , bytes := "0f9f03", instr := ⟨.setcc .g (M .rbx), 3⟩ }
  , { id := "setne_h8", mnemonic := "setcc", asm := "setne %ah"
    , bytes := "0f95c4", instr := ⟨.setcc .ne (H .rax), 3⟩ }
  , { id := "cmovo_rr_l", mnemonic := "cmovcc", asm := "cmovo %ecx, %eax"
    , bytes := "0f40c1", instr := ⟨.cmov .o .d .rax (R .rcx), 3⟩ }
  , { id := "cmovno_rr_l", mnemonic := "cmovcc", asm := "cmovno %ecx, %eax"
    , bytes := "0f41c1", instr := ⟨.cmov .no .d .rax (R .rcx), 3⟩ }
  , { id := "cmovb_rr_l", mnemonic := "cmovcc", asm := "cmovb %ecx, %eax"
    , bytes := "0f42c1", instr := ⟨.cmov .b .d .rax (R .rcx), 3⟩ }
  , { id := "cmovae_rr_l", mnemonic := "cmovcc", asm := "cmovae %ecx, %eax"
    , bytes := "0f43c1", instr := ⟨.cmov .ae .d .rax (R .rcx), 3⟩ }
  , { id := "cmove_rr_l", mnemonic := "cmovcc", asm := "cmove %ecx, %eax"
    , bytes := "0f44c1", instr := ⟨.cmov .e .d .rax (R .rcx), 3⟩ }
  , { id := "cmovne_rr_l", mnemonic := "cmovcc", asm := "cmovne %ecx, %eax"
    , bytes := "0f45c1", instr := ⟨.cmov .ne .d .rax (R .rcx), 3⟩ }
  , { id := "cmovbe_rr_l", mnemonic := "cmovcc", asm := "cmovbe %ecx, %eax"
    , bytes := "0f46c1", instr := ⟨.cmov .be .d .rax (R .rcx), 3⟩ }
  , { id := "cmova_rr_l", mnemonic := "cmovcc", asm := "cmova %ecx, %eax"
    , bytes := "0f47c1", instr := ⟨.cmov .a .d .rax (R .rcx), 3⟩ }
  , { id := "cmovs_rr_l", mnemonic := "cmovcc", asm := "cmovs %ecx, %eax"
    , bytes := "0f48c1", instr := ⟨.cmov .s .d .rax (R .rcx), 3⟩ }
  , { id := "cmovns_rr_l", mnemonic := "cmovcc", asm := "cmovns %ecx, %eax"
    , bytes := "0f49c1", instr := ⟨.cmov .ns .d .rax (R .rcx), 3⟩ }
  , { id := "cmovp_rr_l", mnemonic := "cmovcc", asm := "cmovp %ecx, %eax"
    , bytes := "0f4ac1", instr := ⟨.cmov .p .d .rax (R .rcx), 3⟩ }
  , { id := "cmovnp_rr_l", mnemonic := "cmovcc", asm := "cmovnp %ecx, %eax"
    , bytes := "0f4bc1", instr := ⟨.cmov .np .d .rax (R .rcx), 3⟩ }
  , { id := "cmovl_rr_l", mnemonic := "cmovcc", asm := "cmovl %ecx, %eax"
    , bytes := "0f4cc1", instr := ⟨.cmov .l .d .rax (R .rcx), 3⟩ }
  , { id := "cmovge_rr_l", mnemonic := "cmovcc", asm := "cmovge %ecx, %eax"
    , bytes := "0f4dc1", instr := ⟨.cmov .ge .d .rax (R .rcx), 3⟩ }
  , { id := "cmovle_rr_l", mnemonic := "cmovcc", asm := "cmovle %ecx, %eax"
    , bytes := "0f4ec1", instr := ⟨.cmov .le .d .rax (R .rcx), 3⟩ }
  , { id := "cmovg_rr_l", mnemonic := "cmovcc", asm := "cmovg %ecx, %eax"
    , bytes := "0f4fc1", instr := ⟨.cmov .g .d .rax (R .rcx), 3⟩ }
  , { id := "cmovo_rm_l", mnemonic := "cmovcc", asm := "cmovo (%rbx), %eax"
    , bytes := "0f4003", instr := ⟨.cmov .o .d .rax (M .rbx), 3⟩ }
  , { id := "cmovno_rm_l", mnemonic := "cmovcc", asm := "cmovno (%rbx), %eax"
    , bytes := "0f4103", instr := ⟨.cmov .no .d .rax (M .rbx), 3⟩ }
  , { id := "cmovb_rm_l", mnemonic := "cmovcc", asm := "cmovb (%rbx), %eax"
    , bytes := "0f4203", instr := ⟨.cmov .b .d .rax (M .rbx), 3⟩ }
  , { id := "cmovae_rm_l", mnemonic := "cmovcc", asm := "cmovae (%rbx), %eax"
    , bytes := "0f4303", instr := ⟨.cmov .ae .d .rax (M .rbx), 3⟩ }
  , { id := "cmove_rm_l", mnemonic := "cmovcc", asm := "cmove (%rbx), %eax"
    , bytes := "0f4403", instr := ⟨.cmov .e .d .rax (M .rbx), 3⟩ }
  , { id := "cmovne_rm_l", mnemonic := "cmovcc", asm := "cmovne (%rbx), %eax"
    , bytes := "0f4503", instr := ⟨.cmov .ne .d .rax (M .rbx), 3⟩ }
  , { id := "cmovbe_rm_l", mnemonic := "cmovcc", asm := "cmovbe (%rbx), %eax"
    , bytes := "0f4603", instr := ⟨.cmov .be .d .rax (M .rbx), 3⟩ }
  , { id := "cmova_rm_l", mnemonic := "cmovcc", asm := "cmova (%rbx), %eax"
    , bytes := "0f4703", instr := ⟨.cmov .a .d .rax (M .rbx), 3⟩ }
  , { id := "cmovs_rm_l", mnemonic := "cmovcc", asm := "cmovs (%rbx), %eax"
    , bytes := "0f4803", instr := ⟨.cmov .s .d .rax (M .rbx), 3⟩ }
  , { id := "cmovns_rm_l", mnemonic := "cmovcc", asm := "cmovns (%rbx), %eax"
    , bytes := "0f4903", instr := ⟨.cmov .ns .d .rax (M .rbx), 3⟩ }
  , { id := "cmovp_rm_l", mnemonic := "cmovcc", asm := "cmovp (%rbx), %eax"
    , bytes := "0f4a03", instr := ⟨.cmov .p .d .rax (M .rbx), 3⟩ }
  , { id := "cmovnp_rm_l", mnemonic := "cmovcc", asm := "cmovnp (%rbx), %eax"
    , bytes := "0f4b03", instr := ⟨.cmov .np .d .rax (M .rbx), 3⟩ }
  , { id := "cmovl_rm_l", mnemonic := "cmovcc", asm := "cmovl (%rbx), %eax"
    , bytes := "0f4c03", instr := ⟨.cmov .l .d .rax (M .rbx), 3⟩ }
  , { id := "cmovge_rm_l", mnemonic := "cmovcc", asm := "cmovge (%rbx), %eax"
    , bytes := "0f4d03", instr := ⟨.cmov .ge .d .rax (M .rbx), 3⟩ }
  , { id := "cmovle_rm_l", mnemonic := "cmovcc", asm := "cmovle (%rbx), %eax"
    , bytes := "0f4e03", instr := ⟨.cmov .le .d .rax (M .rbx), 3⟩ }
  , { id := "cmovg_rm_l", mnemonic := "cmovcc", asm := "cmovg (%rbx), %eax"
    , bytes := "0f4f03", instr := ⟨.cmov .g .d .rax (M .rbx), 3⟩ }
  , { id := "cmove_rr_w", mnemonic := "cmovcc", asm := "cmove %cx, %ax"
    , bytes := "660f44c1", instr := ⟨.cmov .e .w .rax (R .rcx), 4⟩ }
  , { id := "cmove_rr_q", mnemonic := "cmovcc", asm := "cmove %rcx, %rax"
    , bytes := "480f44c1", instr := ⟨.cmov .e .q .rax (R .rcx), 4⟩ }
  , { id := "cmovne_rr_w", mnemonic := "cmovcc", asm := "cmovne %cx, %ax"
    , bytes := "660f45c1", instr := ⟨.cmov .ne .w .rax (R .rcx), 4⟩ }
  , { id := "cmovne_rr_q", mnemonic := "cmovcc", asm := "cmovne %rcx, %rax"
    , bytes := "480f45c1", instr := ⟨.cmov .ne .q .rax (R .rcx), 4⟩ }
  -- ══ P1 BATCH 7 ═════════════════════════════════════════════════════════
  -- The SHIFT group: roster families 8, 9, 12, 13, 60 and 61 — **24 forms**,
  -- `shl`/`sal`/`shr`/`sar` at a register AND a memory destination, in all
  -- three count encodings (`,one` = `D1 /r`, `,imm` = `C1 /r ib`, `,cl` =
  -- `D3 /r`).
  --
  -- TWO OF THE FOUR MNEMONICS COST NOTHING.  `sal` is an ALIAS of `shl` — the
  -- same opcode `/4` — so a post-decode model cannot distinguish them and must
  -- not try; it is covered by identity, like the `jcc` synonyms of batch 5.
  -- And `,one` is an ENCODING distinction: `D1` carries the count in the
  -- opcode, `C1 ib` in a byte, and both decode to `.imm8 1`.  Separate vectors
  -- because the BYTES differ and the bytes are the half under decode trust.
  --
  -- ⭐ SAR IS THE ONE REAL ADDITION, AND ITS CF IS DEFINED WHERE SHL's AND
  -- SHR's IS NOT.  The SDM's undefined clause names "SHL and SHR instructions
  -- where the count is greater than or equal to the size (in bits) of the destination
  -- operand" — SAR has NO such clause, because shifting right by more than the
  -- width still has an answer: every vacated bit, and the last one out, is the
  -- SIGN.  So `sar_b9` (count 9 at width 8) draws NO oracle bit for CF where
  -- `shr_b9` does, and that difference is a claim the differential arbitrates.
  , { id := "shl_r_one_b", mnemonic := "shl", asm := "shlb %al"
    , bytes := "d0e0", instr := ⟨.shift .shl .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "shl_r_one_q", mnemonic := "shl", asm := "shlq %rax"
    , bytes := "48d1e0", instr := ⟨.shift .shl .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "shl_ri5_b", mnemonic := "shl", asm := "shlb $5, %al"
    , bytes := "c0e005", instr := ⟨.shift .shl .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "shl_ri5_w", mnemonic := "shl", asm := "shlw $5, %ax"
    , bytes := "66c1e005", instr := ⟨.shift .shl .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "shl_ri5_l", mnemonic := "shl", asm := "shll $5, %eax"
    , bytes := "c1e005", instr := ⟨.shift .shl .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "shl_ri5_q", mnemonic := "shl", asm := "shlq $5, %rax"
    , bytes := "48c1e005", instr := ⟨.shift .shl .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "shl_r_cl_b", mnemonic := "shl", asm := "shlb %cl, %al"
    , bytes := "d2e0", instr := ⟨.shift .shl .b (R .rax) .cl, 2⟩ }
  , { id := "shl_r_cl_q", mnemonic := "shl", asm := "shlq %cl, %rax"
    , bytes := "48d3e0", instr := ⟨.shift .shl .q (R .rax) .cl, 3⟩ }
  , { id := "shl_m_one_b", mnemonic := "shl", asm := "shlb (%rbx)"
    , bytes := "d023", instr := ⟨.shift .shl .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "shl_m_one_q", mnemonic := "shl", asm := "shlq (%rbx)"
    , bytes := "48d123", instr := ⟨.shift .shl .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "shl_mi5_b", mnemonic := "shl", asm := "shlb $5, (%rbx)"
    , bytes := "c02305", instr := ⟨.shift .shl .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "shl_mi5_w", mnemonic := "shl", asm := "shlw $5, (%rbx)"
    , bytes := "66c12305", instr := ⟨.shift .shl .w (M .rbx) (.imm8 5), 4⟩ }
  , { id := "shl_mi5_l", mnemonic := "shl", asm := "shll $5, (%rbx)"
    , bytes := "c12305", instr := ⟨.shift .shl .d (M .rbx) (.imm8 5), 3⟩ }
  , { id := "shl_mi5_q", mnemonic := "shl", asm := "shlq $5, (%rbx)"
    , bytes := "48c12305", instr := ⟨.shift .shl .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "shl_m_cl_b", mnemonic := "shl", asm := "shlb %cl, (%rbx)"
    , bytes := "d223", instr := ⟨.shift .shl .b (M .rbx) .cl, 2⟩ }
  , { id := "shl_m_cl_q", mnemonic := "shl", asm := "shlq %cl, (%rbx)"
    , bytes := "48d323", instr := ⟨.shift .shl .q (M .rbx) .cl, 3⟩ }
  , { id := "shr_r_one_b", mnemonic := "shr", asm := "shrb %al"
    , bytes := "d0e8", instr := ⟨.shift .shr .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "shr_r_one_q", mnemonic := "shr", asm := "shrq %rax"
    , bytes := "48d1e8", instr := ⟨.shift .shr .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "shr_ri5_b", mnemonic := "shr", asm := "shrb $5, %al"
    , bytes := "c0e805", instr := ⟨.shift .shr .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "shr_ri5_w", mnemonic := "shr", asm := "shrw $5, %ax"
    , bytes := "66c1e805", instr := ⟨.shift .shr .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "shr_ri5_l", mnemonic := "shr", asm := "shrl $5, %eax"
    , bytes := "c1e805", instr := ⟨.shift .shr .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "shr_ri5_q", mnemonic := "shr", asm := "shrq $5, %rax"
    , bytes := "48c1e805", instr := ⟨.shift .shr .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "shr_r_cl_b", mnemonic := "shr", asm := "shrb %cl, %al"
    , bytes := "d2e8", instr := ⟨.shift .shr .b (R .rax) .cl, 2⟩ }
  , { id := "shr_r_cl_q", mnemonic := "shr", asm := "shrq %cl, %rax"
    , bytes := "48d3e8", instr := ⟨.shift .shr .q (R .rax) .cl, 3⟩ }
  , { id := "shr_m_one_b", mnemonic := "shr", asm := "shrb (%rbx)"
    , bytes := "d02b", instr := ⟨.shift .shr .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "shr_m_one_q", mnemonic := "shr", asm := "shrq (%rbx)"
    , bytes := "48d12b", instr := ⟨.shift .shr .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "shr_mi5_b", mnemonic := "shr", asm := "shrb $5, (%rbx)"
    , bytes := "c02b05", instr := ⟨.shift .shr .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "shr_mi5_w", mnemonic := "shr", asm := "shrw $5, (%rbx)"
    , bytes := "66c12b05", instr := ⟨.shift .shr .w (M .rbx) (.imm8 5), 4⟩ }
  , { id := "shr_mi5_l", mnemonic := "shr", asm := "shrl $5, (%rbx)"
    , bytes := "c12b05", instr := ⟨.shift .shr .d (M .rbx) (.imm8 5), 3⟩ }
  , { id := "shr_mi5_q", mnemonic := "shr", asm := "shrq $5, (%rbx)"
    , bytes := "48c12b05", instr := ⟨.shift .shr .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "shr_m_cl_b", mnemonic := "shr", asm := "shrb %cl, (%rbx)"
    , bytes := "d22b", instr := ⟨.shift .shr .b (M .rbx) .cl, 2⟩ }
  , { id := "shr_m_cl_q", mnemonic := "shr", asm := "shrq %cl, (%rbx)"
    , bytes := "48d32b", instr := ⟨.shift .shr .q (M .rbx) .cl, 3⟩ }
  , { id := "sar_r_one_b", mnemonic := "sar", asm := "sarb %al"
    , bytes := "d0f8", instr := ⟨.shift .sar .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "sar_r_one_q", mnemonic := "sar", asm := "sarq %rax"
    , bytes := "48d1f8", instr := ⟨.shift .sar .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "sar_ri5_b", mnemonic := "sar", asm := "sarb $5, %al"
    , bytes := "c0f805", instr := ⟨.shift .sar .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "sar_ri5_w", mnemonic := "sar", asm := "sarw $5, %ax"
    , bytes := "66c1f805", instr := ⟨.shift .sar .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "sar_ri5_l", mnemonic := "sar", asm := "sarl $5, %eax"
    , bytes := "c1f805", instr := ⟨.shift .sar .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "sar_ri5_q", mnemonic := "sar", asm := "sarq $5, %rax"
    , bytes := "48c1f805", instr := ⟨.shift .sar .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "sar_r_cl_b", mnemonic := "sar", asm := "sarb %cl, %al"
    , bytes := "d2f8", instr := ⟨.shift .sar .b (R .rax) .cl, 2⟩ }
  , { id := "sar_r_cl_q", mnemonic := "sar", asm := "sarq %cl, %rax"
    , bytes := "48d3f8", instr := ⟨.shift .sar .q (R .rax) .cl, 3⟩ }
  , { id := "sar_m_one_b", mnemonic := "sar", asm := "sarb (%rbx)"
    , bytes := "d03b", instr := ⟨.shift .sar .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "sar_m_one_q", mnemonic := "sar", asm := "sarq (%rbx)"
    , bytes := "48d13b", instr := ⟨.shift .sar .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "sar_mi5_b", mnemonic := "sar", asm := "sarb $5, (%rbx)"
    , bytes := "c03b05", instr := ⟨.shift .sar .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "sar_mi5_w", mnemonic := "sar", asm := "sarw $5, (%rbx)"
    , bytes := "66c13b05", instr := ⟨.shift .sar .w (M .rbx) (.imm8 5), 4⟩ }
  , { id := "sar_mi5_l", mnemonic := "sar", asm := "sarl $5, (%rbx)"
    , bytes := "c13b05", instr := ⟨.shift .sar .d (M .rbx) (.imm8 5), 3⟩ }
  , { id := "sar_mi5_q", mnemonic := "sar", asm := "sarq $5, (%rbx)"
    , bytes := "48c13b05", instr := ⟨.shift .sar .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "sar_m_cl_b", mnemonic := "sar", asm := "sarb %cl, (%rbx)"
    , bytes := "d23b", instr := ⟨.shift .sar .b (M .rbx) .cl, 2⟩ }
  , { id := "sar_m_cl_q", mnemonic := "sar", asm := "sarq %cl, (%rbx)"
    , bytes := "48d33b", instr := ⟨.shift .sar .q (M .rbx) .cl, 3⟩ }
  , { id := "sar_q63", mnemonic := "sar", asm := "sarq $63, %rax"
    , bytes := "48c1f83f", instr := ⟨.shift .sar .q (R .rax) (.imm8 63), 4⟩ }
  , { id := "sar_b9", mnemonic := "sar", asm := "sarb $9, %al"
    , bytes := "c0f809", instr := ⟨.shift .sar .b (R .rax) (.imm8 9), 3⟩ }
  -- ══ P1 BATCH 8 ═════════════════════════════════════════════════════════
  -- The ROTATE group: roster families 25, 26, 49, 50, 51 and 52 — **24 forms**,
  -- `rol`/`ror`/`rcl`/`rcr` at a register AND a memory destination, in all
  -- three count encodings.  Same opcode block as batch 7's shifts (`D0`-`D3`,
  -- `C0`/`C1`), a different `/r` field, and entirely different flag rules.
  --
  -- ⭐ THREE VECTORS AT THE END ARE THE WHOLE POINT.  The count is reduced
  -- TWICE and the two reductions differ: `rol`/`ror` reduce modulo the WIDTH,
  -- `rcl`/`rcr` modulo the width PLUS ONE (they rotate the operand and CF
  -- together, a `w+1`-bit ring).  And the FLAG rules key off the FIRST
  -- reduction, not the second:
  --   * `rol_b8` — masked 8, reduced 0.  The data does NOT move and CF is
  --     still written.  A model testing the reduced count for "did anything
  --     happen" leaves CF alone and is wrong here and nowhere else.
  --   * `rol_b9` — masked 9, reduced 1.  The data rotates by one and OF is
  --     UNDEFINED anyway, because the SDM's OF rule asks whether the count is
  --     1, and it is 9.
  --   * `rcl_b9` — masked 9, reduced 9 mod 9 = 0.  Nothing moves and CF is
  --     NOT written, because the SDM's loop simply does not execute — the
  --     opposite of `rol_b8`, at the same count, one opcode away.
  , { id := "rol_r_one_b", mnemonic := "rol", asm := "rolb %al"
    , bytes := "d0c0", instr := ⟨.rot .rol .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "rol_r_one_q", mnemonic := "rol", asm := "rolq %rax"
    , bytes := "48d1c0", instr := ⟨.rot .rol .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "rol_ri5_b", mnemonic := "rol", asm := "rolb $5, %al"
    , bytes := "c0c005", instr := ⟨.rot .rol .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "rol_ri5_w", mnemonic := "rol", asm := "rolw $5, %ax"
    , bytes := "66c1c005", instr := ⟨.rot .rol .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "rol_ri5_l", mnemonic := "rol", asm := "roll $5, %eax"
    , bytes := "c1c005", instr := ⟨.rot .rol .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "rol_ri5_q", mnemonic := "rol", asm := "rolq $5, %rax"
    , bytes := "48c1c005", instr := ⟨.rot .rol .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "rol_r_cl_b", mnemonic := "rol", asm := "rolb %cl, %al"
    , bytes := "d2c0", instr := ⟨.rot .rol .b (R .rax) .cl, 2⟩ }
  , { id := "rol_r_cl_q", mnemonic := "rol", asm := "rolq %cl, %rax"
    , bytes := "48d3c0", instr := ⟨.rot .rol .q (R .rax) .cl, 3⟩ }
  , { id := "rol_m_one_b", mnemonic := "rol", asm := "rolb (%rbx)"
    , bytes := "d003", instr := ⟨.rot .rol .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "rol_m_one_q", mnemonic := "rol", asm := "rolq (%rbx)"
    , bytes := "48d103", instr := ⟨.rot .rol .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "rol_mi5_b", mnemonic := "rol", asm := "rolb $5, (%rbx)"
    , bytes := "c00305", instr := ⟨.rot .rol .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "rol_mi5_q", mnemonic := "rol", asm := "rolq $5, (%rbx)"
    , bytes := "48c10305", instr := ⟨.rot .rol .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "rol_m_cl_b", mnemonic := "rol", asm := "rolb %cl, (%rbx)"
    , bytes := "d203", instr := ⟨.rot .rol .b (M .rbx) .cl, 2⟩ }
  , { id := "rol_m_cl_q", mnemonic := "rol", asm := "rolq %cl, (%rbx)"
    , bytes := "48d303", instr := ⟨.rot .rol .q (M .rbx) .cl, 3⟩ }
  , { id := "ror_r_one_b", mnemonic := "ror", asm := "rorb %al"
    , bytes := "d0c8", instr := ⟨.rot .ror .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "ror_r_one_q", mnemonic := "ror", asm := "rorq %rax"
    , bytes := "48d1c8", instr := ⟨.rot .ror .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "ror_ri5_b", mnemonic := "ror", asm := "rorb $5, %al"
    , bytes := "c0c805", instr := ⟨.rot .ror .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "ror_ri5_w", mnemonic := "ror", asm := "rorw $5, %ax"
    , bytes := "66c1c805", instr := ⟨.rot .ror .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "ror_ri5_l", mnemonic := "ror", asm := "rorl $5, %eax"
    , bytes := "c1c805", instr := ⟨.rot .ror .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "ror_ri5_q", mnemonic := "ror", asm := "rorq $5, %rax"
    , bytes := "48c1c805", instr := ⟨.rot .ror .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "ror_r_cl_b", mnemonic := "ror", asm := "rorb %cl, %al"
    , bytes := "d2c8", instr := ⟨.rot .ror .b (R .rax) .cl, 2⟩ }
  , { id := "ror_r_cl_q", mnemonic := "ror", asm := "rorq %cl, %rax"
    , bytes := "48d3c8", instr := ⟨.rot .ror .q (R .rax) .cl, 3⟩ }
  , { id := "ror_m_one_b", mnemonic := "ror", asm := "rorb (%rbx)"
    , bytes := "d00b", instr := ⟨.rot .ror .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "ror_m_one_q", mnemonic := "ror", asm := "rorq (%rbx)"
    , bytes := "48d10b", instr := ⟨.rot .ror .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "ror_mi5_b", mnemonic := "ror", asm := "rorb $5, (%rbx)"
    , bytes := "c00b05", instr := ⟨.rot .ror .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "ror_mi5_q", mnemonic := "ror", asm := "rorq $5, (%rbx)"
    , bytes := "48c10b05", instr := ⟨.rot .ror .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "ror_m_cl_b", mnemonic := "ror", asm := "rorb %cl, (%rbx)"
    , bytes := "d20b", instr := ⟨.rot .ror .b (M .rbx) .cl, 2⟩ }
  , { id := "ror_m_cl_q", mnemonic := "ror", asm := "rorq %cl, (%rbx)"
    , bytes := "48d30b", instr := ⟨.rot .ror .q (M .rbx) .cl, 3⟩ }
  , { id := "rcl_r_one_b", mnemonic := "rcl", asm := "rclb %al"
    , bytes := "d0d0", instr := ⟨.rot .rcl .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "rcl_r_one_q", mnemonic := "rcl", asm := "rclq %rax"
    , bytes := "48d1d0", instr := ⟨.rot .rcl .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "rcl_ri5_b", mnemonic := "rcl", asm := "rclb $5, %al"
    , bytes := "c0d005", instr := ⟨.rot .rcl .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "rcl_ri5_w", mnemonic := "rcl", asm := "rclw $5, %ax"
    , bytes := "66c1d005", instr := ⟨.rot .rcl .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "rcl_ri5_l", mnemonic := "rcl", asm := "rcll $5, %eax"
    , bytes := "c1d005", instr := ⟨.rot .rcl .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "rcl_ri5_q", mnemonic := "rcl", asm := "rclq $5, %rax"
    , bytes := "48c1d005", instr := ⟨.rot .rcl .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "rcl_r_cl_b", mnemonic := "rcl", asm := "rclb %cl, %al"
    , bytes := "d2d0", instr := ⟨.rot .rcl .b (R .rax) .cl, 2⟩ }
  , { id := "rcl_r_cl_q", mnemonic := "rcl", asm := "rclq %cl, %rax"
    , bytes := "48d3d0", instr := ⟨.rot .rcl .q (R .rax) .cl, 3⟩ }
  , { id := "rcl_m_one_b", mnemonic := "rcl", asm := "rclb (%rbx)"
    , bytes := "d013", instr := ⟨.rot .rcl .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "rcl_m_one_q", mnemonic := "rcl", asm := "rclq (%rbx)"
    , bytes := "48d113", instr := ⟨.rot .rcl .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "rcl_mi5_b", mnemonic := "rcl", asm := "rclb $5, (%rbx)"
    , bytes := "c01305", instr := ⟨.rot .rcl .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "rcl_mi5_q", mnemonic := "rcl", asm := "rclq $5, (%rbx)"
    , bytes := "48c11305", instr := ⟨.rot .rcl .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "rcl_m_cl_b", mnemonic := "rcl", asm := "rclb %cl, (%rbx)"
    , bytes := "d213", instr := ⟨.rot .rcl .b (M .rbx) .cl, 2⟩ }
  , { id := "rcl_m_cl_q", mnemonic := "rcl", asm := "rclq %cl, (%rbx)"
    , bytes := "48d313", instr := ⟨.rot .rcl .q (M .rbx) .cl, 3⟩ }
  , { id := "rcr_r_one_b", mnemonic := "rcr", asm := "rcrb %al"
    , bytes := "d0d8", instr := ⟨.rot .rcr .b (R .rax) (.imm8 1), 2⟩ }
  , { id := "rcr_r_one_q", mnemonic := "rcr", asm := "rcrq %rax"
    , bytes := "48d1d8", instr := ⟨.rot .rcr .q (R .rax) (.imm8 1), 3⟩ }
  , { id := "rcr_ri5_b", mnemonic := "rcr", asm := "rcrb $5, %al"
    , bytes := "c0d805", instr := ⟨.rot .rcr .b (R .rax) (.imm8 5), 3⟩ }
  , { id := "rcr_ri5_w", mnemonic := "rcr", asm := "rcrw $5, %ax"
    , bytes := "66c1d805", instr := ⟨.rot .rcr .w (R .rax) (.imm8 5), 4⟩ }
  , { id := "rcr_ri5_l", mnemonic := "rcr", asm := "rcrl $5, %eax"
    , bytes := "c1d805", instr := ⟨.rot .rcr .d (R .rax) (.imm8 5), 3⟩ }
  , { id := "rcr_ri5_q", mnemonic := "rcr", asm := "rcrq $5, %rax"
    , bytes := "48c1d805", instr := ⟨.rot .rcr .q (R .rax) (.imm8 5), 4⟩ }
  , { id := "rcr_r_cl_b", mnemonic := "rcr", asm := "rcrb %cl, %al"
    , bytes := "d2d8", instr := ⟨.rot .rcr .b (R .rax) .cl, 2⟩ }
  , { id := "rcr_r_cl_q", mnemonic := "rcr", asm := "rcrq %cl, %rax"
    , bytes := "48d3d8", instr := ⟨.rot .rcr .q (R .rax) .cl, 3⟩ }
  , { id := "rcr_m_one_b", mnemonic := "rcr", asm := "rcrb (%rbx)"
    , bytes := "d01b", instr := ⟨.rot .rcr .b (M .rbx) (.imm8 1), 2⟩ }
  , { id := "rcr_m_one_q", mnemonic := "rcr", asm := "rcrq (%rbx)"
    , bytes := "48d11b", instr := ⟨.rot .rcr .q (M .rbx) (.imm8 1), 3⟩ }
  , { id := "rcr_mi5_b", mnemonic := "rcr", asm := "rcrb $5, (%rbx)"
    , bytes := "c01b05", instr := ⟨.rot .rcr .b (M .rbx) (.imm8 5), 3⟩ }
  , { id := "rcr_mi5_q", mnemonic := "rcr", asm := "rcrq $5, (%rbx)"
    , bytes := "48c11b05", instr := ⟨.rot .rcr .q (M .rbx) (.imm8 5), 4⟩ }
  , { id := "rcr_m_cl_b", mnemonic := "rcr", asm := "rcrb %cl, (%rbx)"
    , bytes := "d21b", instr := ⟨.rot .rcr .b (M .rbx) .cl, 2⟩ }
  , { id := "rcr_m_cl_q", mnemonic := "rcr", asm := "rcrq %cl, (%rbx)"
    , bytes := "48d31b", instr := ⟨.rot .rcr .q (M .rbx) .cl, 3⟩ }
  , { id := "rol_b8", mnemonic := "rol", asm := "rolb $8, %al"
    , bytes := "c0c008", instr := ⟨.rot .rol .b (R .rax) (.imm8 8), 3⟩ }
  , { id := "rol_b9", mnemonic := "rol", asm := "rolb $9, %al"
    , bytes := "c0c009", instr := ⟨.rot .rol .b (R .rax) (.imm8 9), 3⟩ }
  , { id := "rcl_b9", mnemonic := "rcl", asm := "rclb $9, %al"
    , bytes := "c0d009", instr := ⟨.rot .rcl .b (R .rax) (.imm8 9), 3⟩ }
  -- ══ P1 BATCH 9 ═════════════════════════════════════════════════════════
  -- The BIT-TEST group: roster families 31, 32 and 41 — `bt`/`bts`/`btr`/`btc`
  -- at `r,imm`, `r,r` and `m,imm`, widths w/l/q (there is no 8-bit form).
  -- **12 of the group's 16 forms.**
  --
  -- ⛔ THE FOUR `m,r` FORMS WERE ORIGINALLY DECLINED HERE (docs/DECISIONS.md D23):
  -- with a MEMORY destination and a REGISTER offset the operand is the base of a
  -- BIT STRING whose SIGNED offset moves the effective address. They were later
  -- modelled and vectored separately in batch 40 (D331; see below).
  --
  -- ⭐ `bt` IS TO THIS GROUP WHAT `cmp` IS TO THE ALU: the test happens, CF
  -- takes the selected bit, and the destination is NOT written.  The other
  -- three do the identical test and then set, clear or complement.
  --
  -- ⚠️ AND ZF IS THE ONLY ARITHMETIC FLAG THAT SURVIVES.  The SDM: "the ZF flag
  -- is unaffected... the OF, SF, AF, and PF flags are undefined".  That is four
  -- oracle draws on an instruction that computes almost nothing — the widest
  -- undefined set in the model so far, and the reason these rows are T-frame.
  , { id := "bt_ri_w", mnemonic := "bt", asm := "bt $5, %ax"
    , bytes := "660fbae005", instr := ⟨.bit .bt .w (R .rax) (.imm 5), 5⟩ }
  , { id := "bt_ri_l", mnemonic := "bt", asm := "bt $5, %eax"
    , bytes := "0fbae005", instr := ⟨.bit .bt .d (R .rax) (.imm 5), 4⟩ }
  , { id := "bt_ri_q", mnemonic := "bt", asm := "bt $5, %rax"
    , bytes := "480fbae005", instr := ⟨.bit .bt .q (R .rax) (.imm 5), 5⟩ }
  , { id := "bt_rr_w", mnemonic := "bt", asm := "bt %cx, %ax"
    , bytes := "660fa3c8", instr := ⟨.bit .bt .w (R .rax) (R .rcx), 4⟩ }
  , { id := "bt_rr_l", mnemonic := "bt", asm := "bt %ecx, %eax"
    , bytes := "0fa3c8", instr := ⟨.bit .bt .d (R .rax) (R .rcx), 3⟩ }
  , { id := "bt_rr_q", mnemonic := "bt", asm := "bt %rcx, %rax"
    , bytes := "480fa3c8", instr := ⟨.bit .bt .q (R .rax) (R .rcx), 4⟩ }
  , { id := "bt_mi_w", mnemonic := "bt", asm := "btw $5, (%rbx)"
    , bytes := "660fba2305", instr := ⟨.bit .bt .w (M .rbx) (.imm 5), 5⟩ }
  , { id := "bt_mi_l", mnemonic := "bt", asm := "btl $5, (%rbx)"
    , bytes := "0fba2305", instr := ⟨.bit .bt .d (M .rbx) (.imm 5), 4⟩ }
  , { id := "bt_mi_q", mnemonic := "bt", asm := "btq $5, (%rbx)"
    , bytes := "480fba2305", instr := ⟨.bit .bt .q (M .rbx) (.imm 5), 5⟩ }
  , { id := "bts_ri_w", mnemonic := "bts", asm := "bts $5, %ax"
    , bytes := "660fbae805", instr := ⟨.bit .bts .w (R .rax) (.imm 5), 5⟩ }
  , { id := "bts_ri_l", mnemonic := "bts", asm := "bts $5, %eax"
    , bytes := "0fbae805", instr := ⟨.bit .bts .d (R .rax) (.imm 5), 4⟩ }
  , { id := "bts_ri_q", mnemonic := "bts", asm := "bts $5, %rax"
    , bytes := "480fbae805", instr := ⟨.bit .bts .q (R .rax) (.imm 5), 5⟩ }
  , { id := "bts_rr_w", mnemonic := "bts", asm := "bts %cx, %ax"
    , bytes := "660fabc8", instr := ⟨.bit .bts .w (R .rax) (R .rcx), 4⟩ }
  , { id := "bts_rr_l", mnemonic := "bts", asm := "bts %ecx, %eax"
    , bytes := "0fabc8", instr := ⟨.bit .bts .d (R .rax) (R .rcx), 3⟩ }
  , { id := "bts_rr_q", mnemonic := "bts", asm := "bts %rcx, %rax"
    , bytes := "480fabc8", instr := ⟨.bit .bts .q (R .rax) (R .rcx), 4⟩ }
  , { id := "bts_mi_w", mnemonic := "bts", asm := "btsw $5, (%rbx)"
    , bytes := "660fba2b05", instr := ⟨.bit .bts .w (M .rbx) (.imm 5), 5⟩ }
  , { id := "bts_mi_l", mnemonic := "bts", asm := "btsl $5, (%rbx)"
    , bytes := "0fba2b05", instr := ⟨.bit .bts .d (M .rbx) (.imm 5), 4⟩ }
  , { id := "bts_mi_q", mnemonic := "bts", asm := "btsq $5, (%rbx)"
    , bytes := "480fba2b05", instr := ⟨.bit .bts .q (M .rbx) (.imm 5), 5⟩ }
  , { id := "btr_ri_w", mnemonic := "btr", asm := "btr $5, %ax"
    , bytes := "660fbaf005", instr := ⟨.bit .btr .w (R .rax) (.imm 5), 5⟩ }
  , { id := "btr_ri_l", mnemonic := "btr", asm := "btr $5, %eax"
    , bytes := "0fbaf005", instr := ⟨.bit .btr .d (R .rax) (.imm 5), 4⟩ }
  , { id := "btr_ri_q", mnemonic := "btr", asm := "btr $5, %rax"
    , bytes := "480fbaf005", instr := ⟨.bit .btr .q (R .rax) (.imm 5), 5⟩ }
  , { id := "btr_rr_w", mnemonic := "btr", asm := "btr %cx, %ax"
    , bytes := "660fb3c8", instr := ⟨.bit .btr .w (R .rax) (R .rcx), 4⟩ }
  , { id := "btr_rr_l", mnemonic := "btr", asm := "btr %ecx, %eax"
    , bytes := "0fb3c8", instr := ⟨.bit .btr .d (R .rax) (R .rcx), 3⟩ }
  , { id := "btr_rr_q", mnemonic := "btr", asm := "btr %rcx, %rax"
    , bytes := "480fb3c8", instr := ⟨.bit .btr .q (R .rax) (R .rcx), 4⟩ }
  , { id := "btr_mi_w", mnemonic := "btr", asm := "btrw $5, (%rbx)"
    , bytes := "660fba3305", instr := ⟨.bit .btr .w (M .rbx) (.imm 5), 5⟩ }
  , { id := "btr_mi_l", mnemonic := "btr", asm := "btrl $5, (%rbx)"
    , bytes := "0fba3305", instr := ⟨.bit .btr .d (M .rbx) (.imm 5), 4⟩ }
  , { id := "btr_mi_q", mnemonic := "btr", asm := "btrq $5, (%rbx)"
    , bytes := "480fba3305", instr := ⟨.bit .btr .q (M .rbx) (.imm 5), 5⟩ }
  , { id := "btc_ri_w", mnemonic := "btc", asm := "btc $5, %ax"
    , bytes := "660fbaf805", instr := ⟨.bit .btc .w (R .rax) (.imm 5), 5⟩ }
  , { id := "btc_ri_l", mnemonic := "btc", asm := "btc $5, %eax"
    , bytes := "0fbaf805", instr := ⟨.bit .btc .d (R .rax) (.imm 5), 4⟩ }
  , { id := "btc_ri_q", mnemonic := "btc", asm := "btc $5, %rax"
    , bytes := "480fbaf805", instr := ⟨.bit .btc .q (R .rax) (.imm 5), 5⟩ }
  , { id := "btc_rr_w", mnemonic := "btc", asm := "btc %cx, %ax"
    , bytes := "660fbbc8", instr := ⟨.bit .btc .w (R .rax) (R .rcx), 4⟩ }
  , { id := "btc_rr_l", mnemonic := "btc", asm := "btc %ecx, %eax"
    , bytes := "0fbbc8", instr := ⟨.bit .btc .d (R .rax) (R .rcx), 3⟩ }
  , { id := "btc_rr_q", mnemonic := "btc", asm := "btc %rcx, %rax"
    , bytes := "480fbbc8", instr := ⟨.bit .btc .q (R .rax) (R .rcx), 4⟩ }
  , { id := "btc_mi_w", mnemonic := "btc", asm := "btcw $5, (%rbx)"
    , bytes := "660fba3b05", instr := ⟨.bit .btc .w (M .rbx) (.imm 5), 5⟩ }
  , { id := "btc_mi_l", mnemonic := "btc", asm := "btcl $5, (%rbx)"
    , bytes := "0fba3b05", instr := ⟨.bit .btc .d (M .rbx) (.imm 5), 4⟩ }
  , { id := "btc_mi_q", mnemonic := "btc", asm := "btcq $5, (%rbx)"
    , bytes := "480fba3b05", instr := ⟨.bit .btc .q (M .rbx) (.imm 5), 5⟩ }

  -- ══ P1 BATCH 10 ═══════════════════════════════════════════════════════════
  -- Roster family 15 (`-------|-|reg`), its NO-FLAG core: the width-changing
  -- and two-destination moves.  Not one of these instructions writes a flag,
  -- so the whole batch is a test of the DATA path.
  --
  -- ⭐ MOVZX / MOVSX: the first forms whose SOURCE WIDTH DIFFERS FROM THEIR
  -- DESTINATION WIDTH.  The three destination widths are all here on purpose:
  -- `.w` PRESERVES the bits above it, `.d` ZERO-EXTENDS over them and `.q`
  -- replaces the register (SDM Vol. 1 §3.4.1.1).  A model that extended to 64
  -- bits and wrote all of them would be right at `.d` and `.q` and wrong only
  -- at `.w` — which is the batch's second planted bug, and these two `bw` rows
  -- are the only vectors that can see it.
  , { id := "movzx_rr_bw", mnemonic := "movzx", asm := "movzbw %cl, %ax"
    , bytes := "660fb6c1", instr := ⟨.movx .zero .w .b .rax (R .rcx), 4⟩ }
  , { id := "movzx_rr_bl", mnemonic := "movzx", asm := "movzbl %cl, %eax"
    , bytes := "0fb6c1", instr := ⟨.movx .zero .d .b .rax (R .rcx), 3⟩ }
  , { id := "movzx_rr_bq", mnemonic := "movzx", asm := "movzbq %cl, %rax"
    , bytes := "480fb6c1", instr := ⟨.movx .zero .q .b .rax (R .rcx), 4⟩ }
  -- the HIGH-8 source: bits 15:8 of RCX, zero-extended into EAX.  The only
  -- vector in this batch whose source is not at the bottom of its register.
  , { id := "movzx_rr_h8", mnemonic := "movzx", asm := "movzbl %ch, %eax"
    , bytes := "0fb6c5", instr := ⟨.movx .zero .d .b .rax (H .rcx), 3⟩ }
  , { id := "movzx_rm_bl", mnemonic := "movzx", asm := "movzbl (%rbx), %eax"
    , bytes := "0fb603", instr := ⟨.movx .zero .d .b .rax (M .rbx), 3⟩ }
  , { id := "movzx_rm_bq", mnemonic := "movzx", asm := "movzbq (%rbx), %rax"
    , bytes := "480fb603", instr := ⟨.movx .zero .q .b .rax (M .rbx), 4⟩ }
  , { id := "movzx_rr_wl", mnemonic := "movzx", asm := "movzwl %cx, %eax"
    , bytes := "0fb7c1", instr := ⟨.movx .zero .d .w .rax (R .rcx), 3⟩ }
  , { id := "movzx_rr_wq", mnemonic := "movzx", asm := "movzwq %cx, %rax"
    , bytes := "480fb7c1", instr := ⟨.movx .zero .q .w .rax (R .rcx), 4⟩ }
  , { id := "movzx_rm_wl", mnemonic := "movzx", asm := "movzwl (%rbx), %eax"
    , bytes := "0fb703", instr := ⟨.movx .zero .d .w .rax (M .rbx), 3⟩ }
  , { id := "movsx_rr_bw", mnemonic := "movsx", asm := "movsbw %cl, %ax"
    , bytes := "660fbec1", instr := ⟨.movx .sign .w .b .rax (R .rcx), 4⟩ }
  , { id := "movsx_rr_bl", mnemonic := "movsx", asm := "movsbl %cl, %eax"
    , bytes := "0fbec1", instr := ⟨.movx .sign .d .b .rax (R .rcx), 3⟩ }
  , { id := "movsx_rr_bq", mnemonic := "movsx", asm := "movsbq %cl, %rax"
    , bytes := "480fbec1", instr := ⟨.movx .sign .q .b .rax (R .rcx), 4⟩ }
  , { id := "movsx_rm_bl", mnemonic := "movsx", asm := "movsbl (%rbx), %eax"
    , bytes := "0fbe03", instr := ⟨.movx .sign .d .b .rax (M .rbx), 3⟩ }
  , { id := "movsx_rr_wl", mnemonic := "movsx", asm := "movswl %cx, %eax"
    , bytes := "0fbfc1", instr := ⟨.movx .sign .d .w .rax (R .rcx), 3⟩ }
  , { id := "movsx_rr_wq", mnemonic := "movsx", asm := "movswq %cx, %rax"
    , bytes := "480fbfc1", instr := ⟨.movx .sign .q .w .rax (R .rcx), 4⟩ }
  , { id := "movsx_rm_wq", mnemonic := "movsx", asm := "movswq (%rbx), %rax"
    , bytes := "480fbf03", instr := ⟨.movx .sign .q .w .rax (M .rbx), 4⟩ }
  -- MOVSXD (`movslq`): a DIFFERENT OPCODE — `63 /r`, one byte, no `0f` escape —
  -- for the same rule.  It is the same constructor because the rule is what the
  -- model implements; the opcode difference lives in the bytes, which the
  -- encoding cross-check holds.
  , { id := "movsx_rr_lq", mnemonic := "movsx", asm := "movslq %ecx, %rax"
    , bytes := "4863c1", instr := ⟨.movx .sign .q .d .rax (R .rcx), 3⟩ }
  , { id := "movsx_rm_lq", mnemonic := "movsx", asm := "movslq (%rbx), %rax"
    , bytes := "486303", instr := ⟨.movx .sign .q .d .rax (M .rbx), 3⟩ }

  -- ⭐ THE IMPLICIT-ACCUMULATOR SIGN EXTENSIONS.  Six instructions, no operands,
  -- one bit apart in the opcode (`98` vs `99`) and writing DIFFERENT REGISTERS:
  -- the `98` trio widens RAX in place, the `99` trio fills RDX with RAX's sign
  -- and leaves RAX alone.  `cwtl` and `cltd` are the two whose write is 32 bits
  -- wide, so they CLEAR the upper half of the register they write — and for
  -- `cltd` that is only visible because `mkPre` now puts something in RDX.
  , { id := "cbtw", mnemonic := "cbtw", asm := "cbtw", bytes := "6698"
    , instr := ⟨.cext .cbw, 2⟩ }
  , { id := "cwtl", mnemonic := "cwtl", asm := "cwtl", bytes := "98"
    , instr := ⟨.cext .cwde, 1⟩ }
  , { id := "cltq", mnemonic := "cltq", asm := "cltq", bytes := "4898"
    , instr := ⟨.cext .cdqe, 2⟩ }
  , { id := "cwtd", mnemonic := "cwtd", asm := "cwtd", bytes := "6699"
    , instr := ⟨.cext .cwd, 2⟩ }
  , { id := "cltd", mnemonic := "cltd", asm := "cltd", bytes := "99"
    , instr := ⟨.cext .cdq, 1⟩ }
  , { id := "cqto", mnemonic := "cqto", asm := "cqto", bytes := "4899"
    , instr := ⟨.cext .cqo, 2⟩ }

  -- ⭐ XCHG, THE FIRST FORM THAT WRITES BOTH OF ITS OPERANDS.
  --
  -- ⚠️ `xchg_rr_w` AND `xchg_ar_w` ARE THE SAME BYTES, `6691`, and that is why
  -- both are here: the roster counts `ax,r` and `r,ax` as two forms, the
  -- assembler emits ONE encoding for both, and the encoding cross-check on the
  -- two rows is the evidence for saying so.  Without the second row the claim
  -- would be a sentence in a comment.
  , { id := "xchg_rr_b", mnemonic := "xchg", asm := "xchg %cl, %al"
    , bytes := "86c1", instr := ⟨.xchg .b (R .rax) (R .rcx), 2⟩ }
  , { id := "xchg_rr_w", mnemonic := "xchg", asm := "xchg %cx, %ax"
    , bytes := "6691", instr := ⟨.xchg .w (R .rax) (R .rcx), 2⟩ }
  , { id := "xchg_ar_w", mnemonic := "xchg", asm := "xchg %ax, %cx"
    , bytes := "6691", instr := ⟨.xchg .w (R .rcx) (R .rax), 2⟩ }
  , { id := "xchg_rr_l", mnemonic := "xchg", asm := "xchg %ecx, %eax"
    , bytes := "91", instr := ⟨.xchg .d (R .rax) (R .rcx), 1⟩ }
  , { id := "xchg_rr_q", mnemonic := "xchg", asm := "xchg %rcx, %rax"
    , bytes := "4891", instr := ⟨.xchg .q (R .rax) (R .rcx), 2⟩ }
  -- neither operand is the accumulator, so this one cannot take the `90+r`
  -- short encoding and goes through ModR/M
  , { id := "xchg_nn_q", mnemonic := "xchg", asm := "xchg %rbx, %rcx"
    , bytes := "4887cb", instr := ⟨.xchg .q (R .rcx) (R .rbx), 3⟩ }
  -- ⭐ AND THE ONE THAT SAYS WHY `xchg` IS NOT A SWAP OF VALUES BUT A PAIR OF
  -- WRITES.  `xchg %eax, %eax` moves no data and still CLEARS the upper half of
  -- RAX, because a 32-bit write zero-extends.  The assembler proves the point
  -- rather than the manual: it will NOT encode this as `90`, though `90` is
  -- "xchg eax, eax" in every opcode table — it emits `87 c0` — because `90` in
  -- 64-bit mode is NOP and NOP does not touch RAX.  `xchg %rax, %rax` DOES
  -- assemble to `90`, and is therefore not this instruction at all and is not
  -- in this table (docs/DECISIONS.md D24).
  , { id := "xchg_same_l", mnemonic := "xchg", asm := "xchg %eax, %eax"
    , bytes := "87c0", instr := ⟨.xchg .d (R .rax) (R .rax), 2⟩ }

  -- BSWAP at the two widths the SDM defines.  `bswapl` reverses four bytes and
  -- then zero-extends; `bswapq` reverses eight.
  , { id := "bswap_l", mnemonic := "bswap", asm := "bswap %eax", bytes := "0fc8"
    , instr := ⟨.bswap .d .rax, 2⟩ }
  , { id := "bswap_q", mnemonic := "bswap", asm := "bswap %rax", bytes := "480fc8"
    , instr := ⟨.bswap .q .rax, 3⟩ }

  -- ══ P1 BATCH 11 ═══════════════════════════════════════════════════════
  -- THE LOOP GROUP.  Each predicate at BOTH counter widths, because `addr32` is
  -- a width on the read, on the wrap AND on the write-back, and the three are
  -- separately wrong-able.
  --
  -- ⚠️ THE BYTES ARE THE AUTHORITY AND THE `.+18` IS NOT.  For the prefixed
  -- forms clang computes `.` from the address AFTER the `0x67` byte, so
  -- `addr32 loop .+18` encodes rel8 = 0x10 and actually targets `.+19`.  The
  -- model's `d` is the ENCODED rel8, which is what `scripts/check_encodings.py`
  -- compares against the disassembly — so this row is right and the comment is
  -- the only place the discrepancy in the source string is visible at all.
  , { id := "loop_rel8", mnemonic := "loop", asm := "loop .+18"
    , bytes := "e210", instr := ⟨.loop .loop false 0x10, 2⟩ }
  , { id := "loope_rel8", mnemonic := "loope", asm := "loope .+18"
    , bytes := "e110", instr := ⟨.loop .loope false 0x10, 2⟩ }
  , { id := "loopne_rel8", mnemonic := "loopne", asm := "loopne .+18"
    , bytes := "e010", instr := ⟨.loop .loopne false 0x10, 2⟩ }
  -- ⭐ THE BACKWARD BRANCH, which is the shape every real loop has.  `loop .-2`
  -- encodes rel8 = 0xFC = -4, so the target is two bytes BEFORE this
  -- instruction.  It is here because every other branch vector in this
  -- repository jumps forward, and a sign error in the displacement is invisible
  -- against a table of positive ones.
  , { id := "loop_back", mnemonic := "loop", asm := "loop .-2"
    , bytes := "e2fc", instr := ⟨.loop .loop false 0xFFFFFFFFFFFFFFFC, 2⟩ }
  -- The address-size-prefixed forms: the counter is ECX and the write-back
  -- zero-extends into RCX.
  , { id := "loop_a32", mnemonic := "loop", asm := "addr32 loop .+18"
    , bytes := "67e210", instr := ⟨.loop .loop true 0x10, 3⟩ }
  , { id := "loope_a32", mnemonic := "loope", asm := "addr32 loope .+18"
    , bytes := "67e110", instr := ⟨.loop .loope true 0x10, 3⟩ }
  , { id := "loopne_a32", mnemonic := "loopne", asm := "addr32 loopne .+18"
    , bytes := "67e010", instr := ⟨.loop .loopne true 0x10, 3⟩ }

  -- THE FLAG-CONTROL SINGLES.  One byte each, one flag each, and the whole
  -- group exists in this batch because `cld` and `std` are the model's only
  -- writers of DF.
  , { id := "clc", mnemonic := "clc", asm := "clc", bytes := "f8"
    , instr := ⟨.flagop .clc, 1⟩ }
  , { id := "stc", mnemonic := "stc", asm := "stc", bytes := "f9"
    , instr := ⟨.flagop .stc, 1⟩ }
  , { id := "cmc", mnemonic := "cmc", asm := "cmc", bytes := "f5"
    , instr := ⟨.flagop .cmc, 1⟩ }
  , { id := "cld", mnemonic := "cld", asm := "cld", bytes := "fc"
    , instr := ⟨.flagop .cld, 1⟩ }
  , { id := "std", mnemonic := "std", asm := "std", bytes := "fd"
    , instr := ⟨.flagop .std, 1⟩ }

  -- ══ P1 BATCH 12 ═══════════════════════════════════════════════════════
  -- The near-free four of roster family 7: `nop` at its three shapes, `ud2`,
  -- `retq` and `leaveq`.  Cheap in SEMANTICS — none of them touches a flag —
  -- and NOT cheap in STATE, which is the batch's finding: two of the four are
  -- unreachable against the existing pre-states.  See `frameStates` below.
  --
  -- ⛔ `lods` IS NOT HERE ALTHOUGH THE BANK LISTED IT AS A CHEAP CANDIDATE.
  -- ACL2 x86isa does not implement it: `machine/catalogue-data.lisp`, section
  -- "5.1.8 String Instructions", says in as many words "Unimplemented
  -- instructions: SCAS and LODS variations".  A form the oracle cannot execute
  -- cannot be differentially validated, so it is not a cheap form — it is a
  -- form that needs a different oracle.
  --
  -- ⛔⛔ AND THAT PARAGRAPH IS FALSE.  P1 BATCH 13 RAN THE OPCODES INSTEAD OF
  -- READING THE PROSE: `lodsb/w/l/q` and `scasb/w/l/q` all EXECUTE in ACL2
  -- x86isa — `lodsq` loads eight bytes and advances RSI by 8, `scasq` compares
  -- and advances RDI — while `blsr`, `blsmsk`, `bzhi`, `pdep`, `pext`, `andn`,
  -- `bextr`, `mulx` and `rorx` refuse in the same run, so the probe was
  -- calibrated in BOTH directions.  The same `:doc` is wrong the other way
  -- about `lzcnt` (listed unimplemented, executes) and silent about `blsi`
  -- (listed in neither its implemented nor its unimplemented set, executes).
  --
  -- ⇒ **A CATALOGUE'S PROSE IS A CLAIM ABOUT THE MODEL, NOT A MEASUREMENT OF
  -- IT** — and the previous batch's own bank had made "check the oracle's
  -- catalogue FIRST" the rule for pricing a form, which turned one file's stale
  -- doc-string into this project's roster policy.  `lods`/`scas` are back on
  -- the candidate list.  See docs/DECISIONS.md D36.
  --
  -- NOP's three shapes are ONE instruction and one constructor.  The bare `0x90`
  -- and the multi-byte `0F 1F /0` differ only in how many bytes they occupy;
  -- the operand of the long form exists to pad, and `step` never reads it.
  , { id := "nop", mnemonic := "nop", asm := "nop", bytes := "90"
    , instr := ⟨.nop none, 1⟩ }
  , { id := "nop_r_l", mnemonic := "nop", asm := "nopl %eax", bytes := "0f1fc0"
    , instr := ⟨.nop (some (R .rax)), 3⟩ }
  , { id := "nop_r_w", mnemonic := "nop", asm := "nopw %ax", bytes := "660f1fc0"
    , instr := ⟨.nop (some (R .rax)), 4⟩ }
  -- ⭐ THE MEMORY SHAPE IS THE ONE WITH A CLAIM IN IT.  `nopl (%rbx)` addresses
  -- the data window, and the assertion is that it does NOT read it: the post
  -- state must be RIP+3 and nothing else, with the window untouched.
  , { id := "nop_m_l", mnemonic := "nop", asm := "nopl (%rbx)", bytes := "0f1f03"
    , instr := ⟨.nop (some (M .rbx)), 3⟩ }
  , { id := "nop_m_w", mnemonic := "nop", asm := "nopw (%rbx)", bytes := "660f1f03"
    , instr := ⟨.nop (some (M .rbx)), 4⟩ }
  -- V8a (D347): ENDBR64, `F3 0F 1E FA`.  A NOP on every field the differential compares; the claim is
  -- that the post state is RIP+4 and nothing else, as x86isa's `x86-endbr32/endbr64` also models it.
  , { id := "endbr64", mnemonic := "endbr64", asm := "endbr64", bytes := "f30f1efa"
    , instr := ⟨.endbr64, 4⟩ }
  -- UD2: the first vector in the roster whose EXPECTED result is a refusal on
  -- both sides.  `bothRefused` is what makes the two models agree here.
  , { id := "ud2", mnemonic := "ud2", asm := "ud2", bytes := "0f0b"
    , instr := ⟨.ud2, 2⟩ }
  -- T0 of system mode (D635): INT3 and UD1. ⚠️ Both models refuse, and `bothRefused` compares nothing after a refusal,
  -- so these three say "it stops" and no more. INT3 is a TRAP (RIP past it) and UD1 a FAULT (RIP at it); that
  -- difference is refereed by silicon's saved RIP (`hwprobe/t0_probe.c`) and pinned by `step_int3`/`step_ud1`.
  -- The control that executes is `nop`, above, in the same run. UD1's memory operand is never read: the SIB form's
  -- address is whatever the state's registers make it.
  , { id := "int3", mnemonic := "int3", asm := "int3", bytes := "cc"
    , instr := ⟨.int3, 1⟩ }
  , { id := "ud1_r", mnemonic := "ud1", asm := "ud1l %eax, %ecx", bytes := "0fb9c8"
    , instr := ⟨.ud1 (R .rax), 3⟩ }
  , { id := "ud1_m", mnemonic := "ud1", asm := "ud1l 0x10(%rax,%rcx,4), %edx", bytes := "0fb9548810"
    , instr := ⟨.ud1 (.mem { base := some .rax, index := some .rcx, scale := .s4, disp := 0x10 }), 5⟩ }
  -- T1 of system mode (D636): the four run at CPL 0 on states of their own (`sysStates`), because x86isa answers them as
  -- ring 0 does and never reads the privilege level. Ring 3 is silicon's (`hwprobe/t1_probe.c`). HLT has no vector: at ring 0
  -- both models would stop, and `bothRefused` compares nothing after that.
  , { id := "pushfq", mnemonic := "pushfq", asm := "pushfq", bytes := "9c"
    , instr := ⟨.sysflag .pushfq, 1⟩ }
  , { id := "popfq", mnemonic := "popfq", asm := "popfq", bytes := "9d"
    , instr := ⟨.sysflag .popfq, 1⟩ }
  , { id := "cli", mnemonic := "cli", asm := "cli", bytes := "fa"
    , instr := ⟨.sysflag .cli, 1⟩ }
  , { id := "sti", mnemonic := "sti", asm := "sti", bytes := "fb"
    , instr := ⟨.sysflag .sti, 1⟩ }
  -- T2 of system mode (D637): the draws that x86isa runs too. ⛔ RDRAND names %rsi at every width: x86isa writes the register
  -- of ModR/M's `reg` field, which is the opcode's extension 6, so %rsi is the one operand whose frame it gets right.
  , { id := "rdtsc", mnemonic := "rdtsc", asm := "rdtsc", bytes := "0f31"
    , instr := ⟨.env .rdtsc, 2⟩ }
  , { id := "cpuid", mnemonic := "cpuid", asm := "cpuid", bytes := "0fa2"
    , instr := ⟨.env .cpuid, 2⟩ }
  , { id := "rdrand_w", mnemonic := "rdrand", asm := "rdrandw %si", bytes := "660fc7f6"
    , instr := ⟨.env (.rdrand .w .rsi), 4⟩ }
  , { id := "rdrand_d", mnemonic := "rdrand", asm := "rdrandl %esi", bytes := "0fc7f6"
    , instr := ⟨.env (.rdrand .d .rsi), 3⟩ }
  , { id := "rdrand_q", mnemonic := "rdrand", asm := "rdrandq %rsi", bytes := "480fc7f6"
    , instr := ⟨.env (.rdrand .q .rsi), 4⟩ }
  , { id := "retq", mnemonic := "retq", asm := "retq", bytes := "c3"
    , instr := ⟨.ret, 1⟩ }
  , { id := "leaveq", mnemonic := "leaveq", asm := "leaveq", bytes := "c9"
    , instr := ⟨.leave, 1⟩ }

  -- ══ P1 BATCH 13 ═══════════════════════════════════════════════════════
  -- The flagless shifts (roster family 15: `sarx`, `shlx`, `shrx` at `r,r,r`
  -- and `r,m,r`) and the byte-swapping move (`movbe` at `r,m` and `m,r`).
  --
  -- ⭐ THE COUNT REGISTER IS RDX, AND THAT IS WHY THIS BATCH NEEDS NO NEW
  -- PRE-STATE.  `mkPre` sets `rdx := ~~~a` — added in batch 10 so that `cltd`
  -- had a non-constant RDX to clobber — so the shift count sweeps over the
  -- complements of the whole adversarial list.  It reaches a masked count of
  -- ZERO (from `a = 0xFF`, whose complement's low byte is 0) and a masked count
  -- of 63/31 (from `a = 0`), which are the two ends of the mask.
  -- ⇒ The batch-12 rule — the cost of a form is a fact about the STATE it needs
  -- — cuts the other way here: these forms are cheap in state precisely because
  -- an EARLIER batch paid for the component they read.
  --
  -- ⚠️ AND THE MASK IS OBSERVABLE, which is what makes the sweep worth having:
  -- `a = 0` gives an unmasked count of 255, and a model that failed to mask
  -- would shift everything out and answer 0 where the machine answers
  -- `src >> 63`.
  , { id := "shlx_rrr_q", mnemonic := "shlx", asm := "shlxq %rdx, %rcx, %rax"
    , bytes := "c4e2e9f7c1", instr := ⟨.shiftx .shl .q .rax (R .rcx) .rdx, 5⟩ }
  , { id := "shlx_rrr_d", mnemonic := "shlx", asm := "shlxl %edx, %ecx, %eax"
    , bytes := "c4e269f7c1", instr := ⟨.shiftx .shl .d .rax (R .rcx) .rdx, 5⟩ }
  , { id := "shrx_rrr_q", mnemonic := "shrx", asm := "shrxq %rdx, %rcx, %rax"
    , bytes := "c4e2ebf7c1", instr := ⟨.shiftx .shr .q .rax (R .rcx) .rdx, 5⟩ }
  , { id := "shrx_rrr_d", mnemonic := "shrx", asm := "shrxl %edx, %ecx, %eax"
    , bytes := "c4e26bf7c1", instr := ⟨.shiftx .shr .d .rax (R .rcx) .rdx, 5⟩ }
  , { id := "sarx_rrr_q", mnemonic := "sarx", asm := "sarxq %rdx, %rcx, %rax"
    , bytes := "c4e2eaf7c1", instr := ⟨.shiftx .sar .q .rax (R .rcx) .rdx, 5⟩ }
  , { id := "sarx_rrr_d", mnemonic := "sarx", asm := "sarxl %edx, %ecx, %eax"
    , bytes := "c4e26af7c1", instr := ⟨.shiftx .sar .d .rax (R .rcx) .rdx, 5⟩ }
  -- The `r,m,r` shape: the SOURCE is memory and the destination is still a
  -- register.  `(%rbx)` is the data window, whose eight bytes carry `c` — the
  -- same value RCX carries — so these six sweep exactly as the six above do.
  , { id := "shlx_rmr_q", mnemonic := "shlx", asm := "shlxq %rdx, (%rbx), %rax"
    , bytes := "c4e2e9f703", instr := ⟨.shiftx .shl .q .rax (M .rbx) .rdx, 5⟩ }
  , { id := "shlx_rmr_d", mnemonic := "shlx", asm := "shlxl %edx, (%rbx), %eax"
    , bytes := "c4e269f703", instr := ⟨.shiftx .shl .d .rax (M .rbx) .rdx, 5⟩ }
  , { id := "shrx_rmr_q", mnemonic := "shrx", asm := "shrxq %rdx, (%rbx), %rax"
    , bytes := "c4e2ebf703", instr := ⟨.shiftx .shr .q .rax (M .rbx) .rdx, 5⟩ }
  , { id := "shrx_rmr_d", mnemonic := "shrx", asm := "shrxl %edx, (%rbx), %eax"
    , bytes := "c4e26bf703", instr := ⟨.shiftx .shr .d .rax (M .rbx) .rdx, 5⟩ }
  , { id := "sarx_rmr_q", mnemonic := "sarx", asm := "sarxq %rdx, (%rbx), %rax"
    , bytes := "c4e2eaf703", instr := ⟨.shiftx .sar .q .rax (M .rbx) .rdx, 5⟩ }
  , { id := "sarx_rmr_d", mnemonic := "sarx", asm := "sarxl %edx, (%rbx), %eax"
    , bytes := "c4e26af703", instr := ⟨.shiftx .sar .d .rax (M .rbx) .rdx, 5⟩ }
  -- MOVBE, both directions at all three widths.
  --
  -- ⚠️ THE THREE WIDTHS ARE THE INSTRUCTION.  A model that byte-reversed at 64
  -- bits and truncated afterwards agrees with this one at `.q` and disagrees at
  -- `.w` and `.d` in EVERY pre-state where the operand is not a palindrome —
  -- so the narrow widths are not width-padding, they are the only vectors that
  -- can tell the two apart.  `wrongMovbeFullWidth` is that model.
  , { id := "movbe_rm_q", mnemonic := "movbe", asm := "movbeq (%rbx), %rax"
    , bytes := "480f38f003", instr := ⟨.movbe .q (R .rax) (M .rbx), 5⟩ }
  , { id := "movbe_rm_d", mnemonic := "movbe", asm := "movbel (%rbx), %eax"
    , bytes := "0f38f003", instr := ⟨.movbe .d (R .rax) (M .rbx), 4⟩ }
  , { id := "movbe_rm_w", mnemonic := "movbe", asm := "movbew (%rbx), %ax"
    , bytes := "660f38f003", instr := ⟨.movbe .w (R .rax) (M .rbx), 5⟩ }
  -- The STORE direction — the batch's memory-DESTINATION claim, spelled `m(w)`
  -- in the coverage table.  At `.w` it writes TWO bytes into the middle of the
  -- eight-byte span the window carries, so a store of the wrong width shows as
  -- a difference in the bytes it should not have touched.
  , { id := "movbe_mr_q", mnemonic := "movbe", asm := "movbeq %rax, (%rbx)"
    , bytes := "480f38f103", instr := ⟨.movbe .q (M .rbx) (R .rax), 5⟩ }
  , { id := "movbe_mr_d", mnemonic := "movbe", asm := "movbel %eax, (%rbx)"
    , bytes := "0f38f103", instr := ⟨.movbe .d (M .rbx) (R .rax), 4⟩ }
  , { id := "movbe_mr_w", mnemonic := "movbe", asm := "movbew %ax, (%rbx)"
    , bytes := "660f38f103", instr := ⟨.movbe .w (M .rbx) (R .rax), 5⟩ }

  -- ══ P1 BATCH 14 ═══════════════════════════════════════════════════════
  -- The bit-counting group: POPCNT, LZCNT, TZCNT, BSF, BSR, BLSI at `r,r` and
  -- `r,m`, every width each of them has an encoding for.  Twelve roster rows,
  -- and NO NEW PRE-STATE — `preStates`' `diag` arm is `mkPre a a 0`, so RCX and
  -- the eight bytes at RBX both carry `a`, and `adversarial` contains 0.  The
  -- zero source is therefore reached by BOTH shapes rather than being a case
  -- this batch would have had to construct.  ⚠️ That is asserted rather than
  -- assumed: `bit_counting_reaches_a_zero_register_source` and
  -- `bit_counting_reaches_a_zero_memory_source` in `Tests/Coverage.lean`
  -- (cited here as one name until batch 16; the theorem was split in two and
  -- the citation was not).
  --
  -- ⭐⭐ LZCNT IS BSR PLUS AN F3 PREFIX, AND TZCNT IS BSF PLUS AN F3 PREFIX.
  -- Read the assembled bytes above: `bsrq %rcx, %rax` is `480fbdc1` and
  -- `lzcntq %rcx, %rax` is `f3480fbdc1` — the SAME OPCODE 0F BD, one byte
  -- apart.  That is not a coincidence of this table, it is the encoding: a CPU
  -- without the LZCNT feature executes `lzcnt` AS `bsr`, silently, because F3
  -- is a prefix it is entitled to ignore.
  --
  -- ⇒ THE TWO ANSWER DIFFERENT QUESTIONS ABOUT THE SAME BITS.  BSR reports the
  -- INDEX of the highest set bit; LZCNT counts the zeros ABOVE it.  They sum to
  -- the width minus one, so they agree at exactly one source per width and
  -- differ everywhere else.  Batch 13 measured this against the oracle and
  -- recorded the witness — `lzcntq 0x123456789ABCDEF0` = 3 where `bsr` = 60 —
  -- and `X86.Value.bitScanReverse`'s own comment names the confusion; the
  -- deliberately wrong model `wrongBsrIsLzcnt` is it, planted.
  --
  -- ⚠️ AND THE ZERO SOURCE SEPARATES THEM AGAIN, differently: `lzcnt` and
  -- `tzcnt` answer the WIDTH and set CF, while `bsf` and `bsr` leave the
  -- DESTINATION UNDEFINED and set ZF.  Four instructions on two opcodes, and
  -- every pair of them differs somewhere in this vector table.
  , { id := "popcnt_rr_w", mnemonic := "popcnt", asm := "popcntw %cx, %ax"
    , bytes := "66f30fb8c1", instr := ⟨.bitcnt .popcnt .w .rax (R .rcx), 5⟩ }
  , { id := "popcnt_rm_w", mnemonic := "popcnt", asm := "popcntw (%rbx), %ax"
    , bytes := "66f30fb803", instr := ⟨.bitcnt .popcnt .w .rax (M .rbx), 5⟩ }
  , { id := "popcnt_rr_d", mnemonic := "popcnt", asm := "popcntl %ecx, %eax"
    , bytes := "f30fb8c1", instr := ⟨.bitcnt .popcnt .d .rax (R .rcx), 4⟩ }
  , { id := "popcnt_rm_d", mnemonic := "popcnt", asm := "popcntl (%rbx), %eax"
    , bytes := "f30fb803", instr := ⟨.bitcnt .popcnt .d .rax (M .rbx), 4⟩ }
  , { id := "popcnt_rr_q", mnemonic := "popcnt", asm := "popcntq %rcx, %rax"
    , bytes := "f3480fb8c1", instr := ⟨.bitcnt .popcnt .q .rax (R .rcx), 5⟩ }
  , { id := "popcnt_rm_q", mnemonic := "popcnt", asm := "popcntq (%rbx), %rax"
    , bytes := "f3480fb803", instr := ⟨.bitcnt .popcnt .q .rax (M .rbx), 5⟩ }
  , { id := "lzcnt_rr_w", mnemonic := "lzcnt", asm := "lzcntw %cx, %ax"
    , bytes := "66f30fbdc1", instr := ⟨.bitcnt .lzcnt .w .rax (R .rcx), 5⟩ }
  , { id := "lzcnt_rm_w", mnemonic := "lzcnt", asm := "lzcntw (%rbx), %ax"
    , bytes := "66f30fbd03", instr := ⟨.bitcnt .lzcnt .w .rax (M .rbx), 5⟩ }
  , { id := "lzcnt_rr_d", mnemonic := "lzcnt", asm := "lzcntl %ecx, %eax"
    , bytes := "f30fbdc1", instr := ⟨.bitcnt .lzcnt .d .rax (R .rcx), 4⟩ }
  , { id := "lzcnt_rm_d", mnemonic := "lzcnt", asm := "lzcntl (%rbx), %eax"
    , bytes := "f30fbd03", instr := ⟨.bitcnt .lzcnt .d .rax (M .rbx), 4⟩ }
  , { id := "lzcnt_rr_q", mnemonic := "lzcnt", asm := "lzcntq %rcx, %rax"
    , bytes := "f3480fbdc1", instr := ⟨.bitcnt .lzcnt .q .rax (R .rcx), 5⟩ }
  , { id := "lzcnt_rm_q", mnemonic := "lzcnt", asm := "lzcntq (%rbx), %rax"
    , bytes := "f3480fbd03", instr := ⟨.bitcnt .lzcnt .q .rax (M .rbx), 5⟩ }
  , { id := "tzcnt_rr_w", mnemonic := "tzcnt", asm := "tzcntw %cx, %ax"
    , bytes := "66f30fbcc1", instr := ⟨.bitcnt .tzcnt .w .rax (R .rcx), 5⟩ }
  , { id := "tzcnt_rm_w", mnemonic := "tzcnt", asm := "tzcntw (%rbx), %ax"
    , bytes := "66f30fbc03", instr := ⟨.bitcnt .tzcnt .w .rax (M .rbx), 5⟩ }
  , { id := "tzcnt_rr_d", mnemonic := "tzcnt", asm := "tzcntl %ecx, %eax"
    , bytes := "f30fbcc1", instr := ⟨.bitcnt .tzcnt .d .rax (R .rcx), 4⟩ }
  , { id := "tzcnt_rm_d", mnemonic := "tzcnt", asm := "tzcntl (%rbx), %eax"
    , bytes := "f30fbc03", instr := ⟨.bitcnt .tzcnt .d .rax (M .rbx), 4⟩ }
  , { id := "tzcnt_rr_q", mnemonic := "tzcnt", asm := "tzcntq %rcx, %rax"
    , bytes := "f3480fbcc1", instr := ⟨.bitcnt .tzcnt .q .rax (R .rcx), 5⟩ }
  , { id := "tzcnt_rm_q", mnemonic := "tzcnt", asm := "tzcntq (%rbx), %rax"
    , bytes := "f3480fbc03", instr := ⟨.bitcnt .tzcnt .q .rax (M .rbx), 5⟩ }
  , { id := "bsf_rr_w", mnemonic := "bsf", asm := "bsfw %cx, %ax"
    , bytes := "660fbcc1", instr := ⟨.bitcnt .bsf .w .rax (R .rcx), 4⟩ }
  , { id := "bsf_rm_w", mnemonic := "bsf", asm := "bsfw (%rbx), %ax"
    , bytes := "660fbc03", instr := ⟨.bitcnt .bsf .w .rax (M .rbx), 4⟩ }
  , { id := "bsf_rr_d", mnemonic := "bsf", asm := "bsfl %ecx, %eax"
    , bytes := "0fbcc1", instr := ⟨.bitcnt .bsf .d .rax (R .rcx), 3⟩ }
  , { id := "bsf_rm_d", mnemonic := "bsf", asm := "bsfl (%rbx), %eax"
    , bytes := "0fbc03", instr := ⟨.bitcnt .bsf .d .rax (M .rbx), 3⟩ }
  , { id := "bsf_rr_q", mnemonic := "bsf", asm := "bsfq %rcx, %rax"
    , bytes := "480fbcc1", instr := ⟨.bitcnt .bsf .q .rax (R .rcx), 4⟩ }
  , { id := "bsf_rm_q", mnemonic := "bsf", asm := "bsfq (%rbx), %rax"
    , bytes := "480fbc03", instr := ⟨.bitcnt .bsf .q .rax (M .rbx), 4⟩ }
  , { id := "bsr_rr_w", mnemonic := "bsr", asm := "bsrw %cx, %ax"
    , bytes := "660fbdc1", instr := ⟨.bitcnt .bsr .w .rax (R .rcx), 4⟩ }
  , { id := "bsr_rm_w", mnemonic := "bsr", asm := "bsrw (%rbx), %ax"
    , bytes := "660fbd03", instr := ⟨.bitcnt .bsr .w .rax (M .rbx), 4⟩ }
  , { id := "bsr_rr_d", mnemonic := "bsr", asm := "bsrl %ecx, %eax"
    , bytes := "0fbdc1", instr := ⟨.bitcnt .bsr .d .rax (R .rcx), 3⟩ }
  , { id := "bsr_rm_d", mnemonic := "bsr", asm := "bsrl (%rbx), %eax"
    , bytes := "0fbd03", instr := ⟨.bitcnt .bsr .d .rax (M .rbx), 3⟩ }
  , { id := "bsr_rr_q", mnemonic := "bsr", asm := "bsrq %rcx, %rax"
    , bytes := "480fbdc1", instr := ⟨.bitcnt .bsr .q .rax (R .rcx), 4⟩ }
  , { id := "bsr_rm_q", mnemonic := "bsr", asm := "bsrq (%rbx), %rax"
    , bytes := "480fbd03", instr := ⟨.bitcnt .bsr .q .rax (M .rbx), 4⟩ }
  , { id := "blsi_rr_d", mnemonic := "blsi", asm := "blsil %ecx, %eax"
    , bytes := "c4e278f3d9", instr := ⟨.bitcnt .blsi .d .rax (R .rcx), 5⟩ }
  , { id := "blsi_rm_d", mnemonic := "blsi", asm := "blsil (%rbx), %eax"
    , bytes := "c4e278f31b", instr := ⟨.bitcnt .blsi .d .rax (M .rbx), 5⟩ }
  , { id := "blsi_rr_q", mnemonic := "blsi", asm := "blsiq %rcx, %rax"
    , bytes := "c4e2f8f3d9", instr := ⟨.bitcnt .blsi .q .rax (R .rcx), 5⟩ }
  , { id := "blsi_rm_q", mnemonic := "blsi", asm := "blsiq (%rbx), %rax"
    , bytes := "c4e2f8f31b", instr := ⟨.bitcnt .blsi .q .rax (M .rbx), 5⟩ }
  -- ⭐ P1 BATCH 15: the string group.  TWENTY VECTORS, FIVE MNEMONICS, FOUR
  -- WIDTHS, AND NOT ONE OPERAND BETWEEN THEM — the `asm` field is the bare
  -- mnemonic because that is the whole of the source form.
  --
  -- ⚠️ THE WIDTH IS CARRIED BY A PREFIX, NOT BY A ModR/M BYTE, and the four
  -- encodings of each form are the reason to spell all four out rather than
  -- trust a pattern: `l` is the BARE opcode, `w` is that opcode behind `66`,
  -- `q` is it behind `48`, and `b` is a DIFFERENT OPCODE (`a4` against `a5`).
  -- A table generated from "opcode plus width prefix" would have produced
  -- `66 a4` and `48 a4` for the byte forms, which no assembler emits.
  --
  -- ⛔ THESE ARE THE STRING MOVES, NOT THE SIGN-EXTENDING ONES.  `movsb` here
  -- assembles to `a4` and copies `[rsi]` to `[rdi]`; batch 10's `movsbl`
  -- assembles to `0f be` and sign-extends a byte into a register.  AT&T gives
  -- the two the same first six characters, and `scripts/check_encodings.py` is
  -- what makes the distinction a checked fact rather than a careful reading.
  , { id := "movs_b", mnemonic := "movs", asm := "movsb"
    , bytes := "a4", instr := ⟨.strop .movs .b, 1⟩ }
  , { id := "movs_w", mnemonic := "movs", asm := "movsw"
    , bytes := "66a5", instr := ⟨.strop .movs .w, 2⟩ }
  , { id := "movs_l", mnemonic := "movs", asm := "movsl"
    , bytes := "a5", instr := ⟨.strop .movs .d, 1⟩ }
  , { id := "movs_q", mnemonic := "movs", asm := "movsq"
    , bytes := "48a5", instr := ⟨.strop .movs .q, 2⟩ }
  , { id := "stos_b", mnemonic := "stos", asm := "stosb"
    , bytes := "aa", instr := ⟨.strop .stos .b, 1⟩ }
  , { id := "stos_w", mnemonic := "stos", asm := "stosw"
    , bytes := "66ab", instr := ⟨.strop .stos .w, 2⟩ }
  , { id := "stos_l", mnemonic := "stos", asm := "stosl"
    , bytes := "ab", instr := ⟨.strop .stos .d, 1⟩ }
  , { id := "stos_q", mnemonic := "stos", asm := "stosq"
    , bytes := "48ab", instr := ⟨.strop .stos .q, 2⟩ }
  , { id := "lods_b", mnemonic := "lods", asm := "lodsb"
    , bytes := "ac", instr := ⟨.strop .lods .b, 1⟩ }
  , { id := "lods_w", mnemonic := "lods", asm := "lodsw"
    , bytes := "66ad", instr := ⟨.strop .lods .w, 2⟩ }
  , { id := "lods_l", mnemonic := "lods", asm := "lodsl"
    , bytes := "ad", instr := ⟨.strop .lods .d, 1⟩ }
  , { id := "lods_q", mnemonic := "lods", asm := "lodsq"
    , bytes := "48ad", instr := ⟨.strop .lods .q, 2⟩ }
  , { id := "cmps_b", mnemonic := "cmps", asm := "cmpsb"
    , bytes := "a6", instr := ⟨.strop .cmps .b, 1⟩ }
  , { id := "cmps_w", mnemonic := "cmps", asm := "cmpsw"
    , bytes := "66a7", instr := ⟨.strop .cmps .w, 2⟩ }
  , { id := "cmps_l", mnemonic := "cmps", asm := "cmpsl"
    , bytes := "a7", instr := ⟨.strop .cmps .d, 1⟩ }
  , { id := "cmps_q", mnemonic := "cmps", asm := "cmpsq"
    , bytes := "48a7", instr := ⟨.strop .cmps .q, 2⟩ }
  , { id := "scas_b", mnemonic := "scas", asm := "scasb"
    , bytes := "ae", instr := ⟨.strop .scas .b, 1⟩ }
  , { id := "scas_w", mnemonic := "scas", asm := "scasw"
    , bytes := "66af", instr := ⟨.strop .scas .w, 2⟩ }
  , { id := "scas_l", mnemonic := "scas", asm := "scasl"
    , bytes := "af", instr := ⟨.strop .scas .d, 1⟩ }
  , { id := "scas_q", mnemonic := "scas", asm := "scasq"
    , bytes := "48af", instr := ⟨.strop .scas .q, 2⟩ }

  -- ⭐ P1 BATCH 16: THE ELEVEN `rep`-PREFIXED ROWS.  Twenty-eight vectors over
  -- three prefixes: `rep` on the three data movers, `repe` and `repne` on the
  -- two comparisons, each at all four widths.
  --
  -- ⚠️ THE PREFIX BYTE IS A PREFIX OF THE BYTES, and at width `w` it lands
  -- BEFORE the `66` operand-size prefix (`f3 66 a5`), not after it — the order
  -- clang emits and the only width where two prefixes meet.  Every one of these
  -- twenty-eight is checked against clang by `scripts/check_encodings.py`.
  --
  -- ⛔ `repz`/`repnz` HAVE NO VECTORS OF THEIR OWN AND MUST NOT: they assemble
  -- to bytes identical to `repe`/`repne` (`repSpellings`), so a vector apiece
  -- would be the same instruction differentially tested twice.
  --
  -- ⚠️ THE IDENTITY IS CHECKED AGAINST AN ASSEMBLER, NOT ASSERTED HERE — the
  -- `SYNONYMS` table of `scripts/check_encodings.py`.  A first draft of this
  -- comment cited a theorem "in Tests/Coverage.lean" that had not been written,
  -- which is verbatim the defect batch 11 left in `loopSpellings` and which
  -- `scripts/check_citations.py` caught in the same sweep.  The convention was
  -- copied together with its hole.  See docs/DECISIONS.md D48.
  , { id := "rep_movs_b", mnemonic := "rep", asm := "rep movsb"
    , bytes := "f3a4", instr := ⟨.repstrop .rep .movs .b, 2⟩ }
  , { id := "rep_movs_w", mnemonic := "rep", asm := "rep movsw"
    , bytes := "f366a5", instr := ⟨.repstrop .rep .movs .w, 3⟩ }
  , { id := "rep_movs_l", mnemonic := "rep", asm := "rep movsl"
    , bytes := "f3a5", instr := ⟨.repstrop .rep .movs .d, 2⟩ }
  , { id := "rep_movs_q", mnemonic := "rep", asm := "rep movsq"
    , bytes := "f348a5", instr := ⟨.repstrop .rep .movs .q, 3⟩ }
  , { id := "rep_stos_b", mnemonic := "rep", asm := "rep stosb"
    , bytes := "f3aa", instr := ⟨.repstrop .rep .stos .b, 2⟩ }
  , { id := "rep_stos_w", mnemonic := "rep", asm := "rep stosw"
    , bytes := "f366ab", instr := ⟨.repstrop .rep .stos .w, 3⟩ }
  , { id := "rep_stos_l", mnemonic := "rep", asm := "rep stosl"
    , bytes := "f3ab", instr := ⟨.repstrop .rep .stos .d, 2⟩ }
  , { id := "rep_stos_q", mnemonic := "rep", asm := "rep stosq"
    , bytes := "f348ab", instr := ⟨.repstrop .rep .stos .q, 3⟩ }
  , { id := "rep_lods_b", mnemonic := "rep", asm := "rep lodsb"
    , bytes := "f3ac", instr := ⟨.repstrop .rep .lods .b, 2⟩ }
  , { id := "rep_lods_w", mnemonic := "rep", asm := "rep lodsw"
    , bytes := "f366ad", instr := ⟨.repstrop .rep .lods .w, 3⟩ }
  , { id := "rep_lods_l", mnemonic := "rep", asm := "rep lodsl"
    , bytes := "f3ad", instr := ⟨.repstrop .rep .lods .d, 2⟩ }
  , { id := "rep_lods_q", mnemonic := "rep", asm := "rep lodsq"
    , bytes := "f348ad", instr := ⟨.repstrop .rep .lods .q, 3⟩ }
  , { id := "repe_cmps_b", mnemonic := "repe", asm := "repe cmpsb"
    , bytes := "f3a6", instr := ⟨.repstrop .repe .cmps .b, 2⟩ }
  , { id := "repe_cmps_w", mnemonic := "repe", asm := "repe cmpsw"
    , bytes := "f366a7", instr := ⟨.repstrop .repe .cmps .w, 3⟩ }
  , { id := "repe_cmps_l", mnemonic := "repe", asm := "repe cmpsl"
    , bytes := "f3a7", instr := ⟨.repstrop .repe .cmps .d, 2⟩ }
  , { id := "repe_cmps_q", mnemonic := "repe", asm := "repe cmpsq"
    , bytes := "f348a7", instr := ⟨.repstrop .repe .cmps .q, 3⟩ }
  , { id := "repe_scas_b", mnemonic := "repe", asm := "repe scasb"
    , bytes := "f3ae", instr := ⟨.repstrop .repe .scas .b, 2⟩ }
  , { id := "repe_scas_w", mnemonic := "repe", asm := "repe scasw"
    , bytes := "f366af", instr := ⟨.repstrop .repe .scas .w, 3⟩ }
  , { id := "repe_scas_l", mnemonic := "repe", asm := "repe scasl"
    , bytes := "f3af", instr := ⟨.repstrop .repe .scas .d, 2⟩ }
  , { id := "repe_scas_q", mnemonic := "repe", asm := "repe scasq"
    , bytes := "f348af", instr := ⟨.repstrop .repe .scas .q, 3⟩ }
  , { id := "repne_cmps_b", mnemonic := "repne", asm := "repne cmpsb"
    , bytes := "f2a6", instr := ⟨.repstrop .repn .cmps .b, 2⟩ }
  , { id := "repne_cmps_w", mnemonic := "repne", asm := "repne cmpsw"
    , bytes := "f266a7", instr := ⟨.repstrop .repn .cmps .w, 3⟩ }
  , { id := "repne_cmps_l", mnemonic := "repne", asm := "repne cmpsl"
    , bytes := "f2a7", instr := ⟨.repstrop .repn .cmps .d, 2⟩ }
  , { id := "repne_cmps_q", mnemonic := "repne", asm := "repne cmpsq"
    , bytes := "f248a7", instr := ⟨.repstrop .repn .cmps .q, 3⟩ }
  , { id := "repne_scas_b", mnemonic := "repne", asm := "repne scasb"
    , bytes := "f2ae", instr := ⟨.repstrop .repn .scas .b, 2⟩ }
  , { id := "repne_scas_w", mnemonic := "repne", asm := "repne scasw"
    , bytes := "f266af", instr := ⟨.repstrop .repn .scas .w, 3⟩ }
  , { id := "repne_scas_l", mnemonic := "repne", asm := "repne scasl"
    , bytes := "f2af", instr := ⟨.repstrop .repn .scas .d, 2⟩ }
  , { id := "repne_scas_q", mnemonic := "repne", asm := "repne scasq"
    , bytes := "f248af", instr := ⟨.repstrop .repn .scas .q, 3⟩ }
  -- ⭐⭐ P1 BATCH 17 — THE MULTIPLY-DIVIDE GROUP.  Thirty-two vectors over four
  -- mnemonics and two constructors, and the first vectors in this table for
  -- which a REFUSAL is the expected answer at most pre-states: measured on the
  -- oracle before any of them existed, `div` and `idiv` fault in 51%–84% of the
  -- eighty-two, depending on width and signedness.
  --
  -- ⚠️ THE MEMORY FORMS ARE AT `.b` AND `.q`, NOT ONE WIDTH, and the choice is
  -- structural rather than generous: `.b` is the width at which the destination
  -- pair is `AH:AL` — one register — and every other width puts the high half
  -- in RDX.  A memory-source vector at `.q` alone would leave the byte pair's
  -- write path tested only through register sources.  ⚠️ `imul`'s two- and
  -- three-operand forms have NO `.b` encoding at all, so their memory vector is
  -- `.q` and the shapes column says so.
  --
  -- ⭐ `imul3_q`'s IMMEDIATE IS NEGATIVE, alone in this table.  `69`/`6B` carry
  -- an imm32 that the decoder SIGN-EXTENDS to the operand width, so a positive
  -- immediate cannot tell a sign-extending decoder from a zero-extending one at
  -- `.q`.  `$-0x12345678` assembles to `88 a9 cb ed` and the AST carries
  -- `0xFFFFFFFFEDCBA988` — the extension already done, as this AST's `imm`
  -- always is.
  , { id := "mul_b", mnemonic := "mul", asm := "mulb %cl"
    , bytes := "f6e1", instr := ⟨.muldiv .mul .b (R .rcx), 2⟩ }
  , { id := "mul_w", mnemonic := "mul", asm := "mulw %cx"
    , bytes := "66f7e1", instr := ⟨.muldiv .mul .w (R .rcx), 3⟩ }
  , { id := "mul_l", mnemonic := "mul", asm := "mull %ecx"
    , bytes := "f7e1", instr := ⟨.muldiv .mul .d (R .rcx), 2⟩ }
  , { id := "mul_q", mnemonic := "mul", asm := "mulq %rcx"
    , bytes := "48f7e1", instr := ⟨.muldiv .mul .q (R .rcx), 3⟩ }
  , { id := "mul_mb", mnemonic := "mul", asm := "mulb (%rbx)"
    , bytes := "f623", instr := ⟨.muldiv .mul .b (M .rbx), 2⟩ }
  , { id := "mul_mq", mnemonic := "mul", asm := "mulq (%rbx)"
    , bytes := "48f723", instr := ⟨.muldiv .mul .q (M .rbx), 3⟩ }
  , { id := "imul1_b", mnemonic := "imul", asm := "imulb %cl"
    , bytes := "f6e9", instr := ⟨.muldiv .imul .b (R .rcx), 2⟩ }
  , { id := "imul1_w", mnemonic := "imul", asm := "imulw %cx"
    , bytes := "66f7e9", instr := ⟨.muldiv .imul .w (R .rcx), 3⟩ }
  , { id := "imul1_l", mnemonic := "imul", asm := "imull %ecx"
    , bytes := "f7e9", instr := ⟨.muldiv .imul .d (R .rcx), 2⟩ }
  , { id := "imul1_q", mnemonic := "imul", asm := "imulq %rcx"
    , bytes := "48f7e9", instr := ⟨.muldiv .imul .q (R .rcx), 3⟩ }
  , { id := "imul1_mb", mnemonic := "imul", asm := "imulb (%rbx)"
    , bytes := "f62b", instr := ⟨.muldiv .imul .b (M .rbx), 2⟩ }
  , { id := "imul1_mq", mnemonic := "imul", asm := "imulq (%rbx)"
    , bytes := "48f72b", instr := ⟨.muldiv .imul .q (M .rbx), 3⟩ }
  , { id := "imul2_w", mnemonic := "imul", asm := "imulw %cx, %ax"
    , bytes := "660fafc1", instr := ⟨.imulr .w .rax (R .rcx) none, 4⟩ }
  , { id := "imul2_l", mnemonic := "imul", asm := "imull %ecx, %eax"
    , bytes := "0fafc1", instr := ⟨.imulr .d .rax (R .rcx) none, 3⟩ }
  , { id := "imul2_q", mnemonic := "imul", asm := "imulq %rcx, %rax"
    , bytes := "480fafc1", instr := ⟨.imulr .q .rax (R .rcx) none, 4⟩ }
  , { id := "imul2_mq", mnemonic := "imul", asm := "imulq (%rbx), %rax"
    , bytes := "480faf03", instr := ⟨.imulr .q .rax (M .rbx) none, 4⟩ }
  , { id := "imul3_w", mnemonic := "imul", asm := "imulw $0x1234, %cx, %ax"
    , bytes := "6669c13412", instr := ⟨.imulr .w .rax (R .rcx) (some 0x1234), 5⟩ }
  , { id := "imul3_l", mnemonic := "imul", asm := "imull $0x12345678, %ecx, %eax"
    , bytes := "69c178563412", instr := ⟨.imulr .d .rax (R .rcx) (some 0x12345678), 6⟩ }
  , { id := "imul3_q", mnemonic := "imul", asm := "imulq $-0x12345678, %rcx, %rax"
    , bytes := "4869c188a9cbed", instr := ⟨.imulr .q .rax (R .rcx) (some 0xFFFFFFFFEDCBA988), 7⟩ }
  , { id := "imul3_mq", mnemonic := "imul", asm := "imulq $0x12345678, (%rbx), %rax"
    , bytes := "48690378563412", instr := ⟨.imulr .q .rax (M .rbx) (some 0x12345678), 7⟩ }
  , { id := "div_b", mnemonic := "div", asm := "divb %cl"
    , bytes := "f6f1", instr := ⟨.muldiv .div .b (R .rcx), 2⟩ }
  , { id := "div_w", mnemonic := "div", asm := "divw %cx"
    , bytes := "66f7f1", instr := ⟨.muldiv .div .w (R .rcx), 3⟩ }
  , { id := "div_l", mnemonic := "div", asm := "divl %ecx"
    , bytes := "f7f1", instr := ⟨.muldiv .div .d (R .rcx), 2⟩ }
  , { id := "div_q", mnemonic := "div", asm := "divq %rcx"
    , bytes := "48f7f1", instr := ⟨.muldiv .div .q (R .rcx), 3⟩ }
  , { id := "div_mb", mnemonic := "div", asm := "divb (%rbx)"
    , bytes := "f633", instr := ⟨.muldiv .div .b (M .rbx), 2⟩ }
  , { id := "div_mq", mnemonic := "div", asm := "divq (%rbx)"
    , bytes := "48f733", instr := ⟨.muldiv .div .q (M .rbx), 3⟩ }
  , { id := "idiv_b", mnemonic := "idiv", asm := "idivb %cl"
    , bytes := "f6f9", instr := ⟨.muldiv .idiv .b (R .rcx), 2⟩ }
  , { id := "idiv_w", mnemonic := "idiv", asm := "idivw %cx"
    , bytes := "66f7f9", instr := ⟨.muldiv .idiv .w (R .rcx), 3⟩ }
  , { id := "idiv_l", mnemonic := "idiv", asm := "idivl %ecx"
    , bytes := "f7f9", instr := ⟨.muldiv .idiv .d (R .rcx), 2⟩ }
  , { id := "idiv_q", mnemonic := "idiv", asm := "idivq %rcx"
    , bytes := "48f7f9", instr := ⟨.muldiv .idiv .q (R .rcx), 3⟩ }
  , { id := "idiv_mb", mnemonic := "idiv", asm := "idivb (%rbx)"
    , bytes := "f63b", instr := ⟨.muldiv .idiv .b (M .rbx), 2⟩ }
  , { id := "idiv_mq", mnemonic := "idiv", asm := "idivq (%rbx)"
    , bytes := "48f73b", instr := ⟨.muldiv .idiv .q (M .rbx), 3⟩ }
  -- ⭐⭐ P1 BATCH 18 — THE COMPARE-EXCHANGE PAIR AND THE DOUBLE SHIFTS.  Forty-one
  -- vectors over four mnemonics and three constructors.
  --
  -- ⛔ `cmpxchg`'s DESTINATION IS NEVER RAX, AND THAT IS THE WHOLE DESIGN OF
  -- THESE SEVEN.  The accumulator is not an operand: `cmpxchg` compares
  -- AL/AX/EAX/RAX with the destination, so `cmpxchg %rdx, %rax` compares RAX
  -- with itself, ZF is 1 in every pre-state, and the branch that writes the
  -- accumulator is UNREACHABLE.  With RCX and `(%rbx)` as destinations the split
  -- is real and was MEASURED on the oracle before a vector existed: 22 to 27 of
  -- the eighty-two take the equal branch, 55 to 60 the unequal, depending on
  -- width.  `mkPre`'s diagonal is where the two values meet.
  --
  -- ⚠️ THE DOUBLE SHIFTS TAKE THEIR SOURCE FROM RDX AND NOT FROM RCX, alone in
  -- this table among the register-destination forms.  The count is CL — the low
  -- byte of RCX — so a source in RCX would put the count INSIDE the source
  -- operand at `.w`, where CX and CL overlap, and a model that read the source
  -- at the wrong width would be shielded by the coincidence.  RDX carries
  -- `~~~a`, so the bits shifted in are the complement of the bits shifted out
  -- and any confusion between the two operands is loud.
  --
  -- ⭐ THE FIVE IMMEDIATES ARE FIVE DIFFERENT BRANCHES, not five samples of one.
  -- `$5` is the ordinary case; `$1` is the ONE count at which OF is defined
  -- rather than drawn from the oracle; `$0` is the branch that does nothing at
  -- all and touches no flag; `$16` at `.w` is the exact boundary, where the
  -- count equals the operand size and the answer is the SOURCE; and `$20` at
  -- `.w` is past it, where the SDM leaves the destination and all six flags
  -- undefined.
  --
  -- ⚠️ `shld_ri20_w` TESTS NO ARITHMETIC AND IS HERE ANYWAY.  Its destination is
  -- undefined in all eighty-two pre-states, so the comparator explains every
  -- disagreement in RAX and no wrong shift could ever be caught by it.  What it
  -- does test is the DECLARATION: `undefinedLeaked` demands that the registers
  -- the model declares undefined are exactly the registers that move between the
  -- two opposite oracle runs, in both directions, so this vector is the one that
  -- fails if the declaration is missing AND the one that fails if it is invented.
  -- The `_cl_w` vectors reach the same branch in 35 of 82 and the defined branch
  -- in 24, which is where the shift itself is observed.
  --
  -- ⛔ THERE IS NO `m,cl` VECTOR AT `.w`, AND THE MODEL REFUSES THAT COMBINATION
  -- RATHER THAN ANSWERING IT.  A 16-bit memory destination with a count above 16
  -- would put an oracle-drawn value into MEMORY, which `undefinedLeaked` has no
  -- declaration channel for and the comparator's `undefinableFields` is a closed
  -- list against.  Refusing is why this table has no vector there: the oracle
  -- COMPUTES that case, so a vector would be a refusal disagreement rather than
  -- a test.  See `dshiftMemUndefined` and docs/DECISIONS.md D52.
  , { id := "cmpxchg_r_b", mnemonic := "cmpxchg", asm := "cmpxchgb %dl, %cl"
    , bytes := "0fb0d1", instr := ⟨.cmpxchg .b (R .rcx) .rdx, 3⟩ }
  , { id := "cmpxchg_r_w", mnemonic := "cmpxchg", asm := "cmpxchgw %dx, %cx"
    , bytes := "660fb1d1", instr := ⟨.cmpxchg .w (R .rcx) .rdx, 4⟩ }
  , { id := "cmpxchg_r_l", mnemonic := "cmpxchg", asm := "cmpxchgl %edx, %ecx"
    , bytes := "0fb1d1", instr := ⟨.cmpxchg .d (R .rcx) .rdx, 3⟩ }
  , { id := "cmpxchg_r_q", mnemonic := "cmpxchg", asm := "cmpxchgq %rdx, %rcx"
    , bytes := "480fb1d1", instr := ⟨.cmpxchg .q (R .rcx) .rdx, 4⟩ }
  , { id := "cmpxchg_m_b", mnemonic := "cmpxchg", asm := "cmpxchgb %dl, (%rbx)"
    , bytes := "0fb013", instr := ⟨.cmpxchg .b (M .rbx) .rdx, 3⟩ }
  , { id := "cmpxchg_m_l", mnemonic := "cmpxchg", asm := "cmpxchgl %edx, (%rbx)"
    , bytes := "0fb113", instr := ⟨.cmpxchg .d (M .rbx) .rdx, 3⟩ }
  , { id := "cmpxchg_m_q", mnemonic := "cmpxchg", asm := "cmpxchgq %rdx, (%rbx)"
    , bytes := "480fb113", instr := ⟨.cmpxchg .q (M .rbx) .rdx, 4⟩ }
  , { id := "xadd_r_b", mnemonic := "xadd", asm := "xaddb %cl, %al"
    , bytes := "0fc0c8", instr := ⟨.xadd .b (R .rax) .rcx, 3⟩ }
  , { id := "xadd_r_w", mnemonic := "xadd", asm := "xaddw %cx, %ax"
    , bytes := "660fc1c8", instr := ⟨.xadd .w (R .rax) .rcx, 4⟩ }
  , { id := "xadd_r_l", mnemonic := "xadd", asm := "xaddl %ecx, %eax"
    , bytes := "0fc1c8", instr := ⟨.xadd .d (R .rax) .rcx, 3⟩ }
  , { id := "xadd_r_q", mnemonic := "xadd", asm := "xaddq %rcx, %rax"
    , bytes := "480fc1c8", instr := ⟨.xadd .q (R .rax) .rcx, 4⟩ }
  , { id := "xadd_m_b", mnemonic := "xadd", asm := "xaddb %al, (%rbx)"
    , bytes := "0fc003", instr := ⟨.xadd .b (M .rbx) .rax, 3⟩ }
  , { id := "xadd_m_l", mnemonic := "xadd", asm := "xaddl %eax, (%rbx)"
    , bytes := "0fc103", instr := ⟨.xadd .d (M .rbx) .rax, 3⟩ }
  , { id := "xadd_m_q", mnemonic := "xadd", asm := "xaddq %rax, (%rbx)"
    , bytes := "480fc103", instr := ⟨.xadd .q (M .rbx) .rax, 4⟩ }
  , { id := "shld_r_cl_w", mnemonic := "shld", asm := "shldw %cl, %dx, %ax"
    , bytes := "660fa5d0", instr := ⟨.dshift .shld .w (R .rax) .rdx .cl, 4⟩ }
  , { id := "shld_r_cl_l", mnemonic := "shld", asm := "shldl %cl, %edx, %eax"
    , bytes := "0fa5d0", instr := ⟨.dshift .shld .d (R .rax) .rdx .cl, 3⟩ }
  , { id := "shld_r_cl_q", mnemonic := "shld", asm := "shldq %cl, %rdx, %rax"
    , bytes := "480fa5d0", instr := ⟨.dshift .shld .q (R .rax) .rdx .cl, 4⟩ }
  , { id := "shrd_r_cl_w", mnemonic := "shrd", asm := "shrdw %cl, %dx, %ax"
    , bytes := "660fadd0", instr := ⟨.dshift .shrd .w (R .rax) .rdx .cl, 4⟩ }
  , { id := "shrd_r_cl_l", mnemonic := "shrd", asm := "shrdl %cl, %edx, %eax"
    , bytes := "0fadd0", instr := ⟨.dshift .shrd .d (R .rax) .rdx .cl, 3⟩ }
  , { id := "shrd_r_cl_q", mnemonic := "shrd", asm := "shrdq %cl, %rdx, %rax"
    , bytes := "480fadd0", instr := ⟨.dshift .shrd .q (R .rax) .rdx .cl, 4⟩ }
  , { id := "shld_ri5_w", mnemonic := "shld", asm := "shldw $5, %dx, %ax"
    , bytes := "660fa4d005", instr := ⟨.dshift .shld .w (R .rax) .rdx (.imm8 5), 5⟩ }
  , { id := "shld_ri5_l", mnemonic := "shld", asm := "shldl $5, %edx, %eax"
    , bytes := "0fa4d005", instr := ⟨.dshift .shld .d (R .rax) .rdx (.imm8 5), 4⟩ }
  , { id := "shld_ri5_q", mnemonic := "shld", asm := "shldq $5, %rdx, %rax"
    , bytes := "480fa4d005", instr := ⟨.dshift .shld .q (R .rax) .rdx (.imm8 5), 5⟩ }
  , { id := "shrd_ri5_w", mnemonic := "shrd", asm := "shrdw $5, %dx, %ax"
    , bytes := "660facd005", instr := ⟨.dshift .shrd .w (R .rax) .rdx (.imm8 5), 5⟩ }
  , { id := "shrd_ri5_l", mnemonic := "shrd", asm := "shrdl $5, %edx, %eax"
    , bytes := "0facd005", instr := ⟨.dshift .shrd .d (R .rax) .rdx (.imm8 5), 4⟩ }
  , { id := "shrd_ri5_q", mnemonic := "shrd", asm := "shrdq $5, %rdx, %rax"
    , bytes := "480facd005", instr := ⟨.dshift .shrd .q (R .rax) .rdx (.imm8 5), 5⟩ }
  , { id := "shld_ri1_l", mnemonic := "shld", asm := "shldl $1, %edx, %eax"
    , bytes := "0fa4d001", instr := ⟨.dshift .shld .d (R .rax) .rdx (.imm8 1), 4⟩ }
  , { id := "shrd_ri1_l", mnemonic := "shrd", asm := "shrdl $1, %edx, %eax"
    , bytes := "0facd001", instr := ⟨.dshift .shrd .d (R .rax) .rdx (.imm8 1), 4⟩ }
  , { id := "shld_ri0_l", mnemonic := "shld", asm := "shldl $0, %edx, %eax"
    , bytes := "0fa4d000", instr := ⟨.dshift .shld .d (R .rax) .rdx (.imm8 0), 4⟩ }
  , { id := "shld_ri16_w", mnemonic := "shld", asm := "shldw $16, %dx, %ax"
    , bytes := "660fa4d010", instr := ⟨.dshift .shld .w (R .rax) .rdx (.imm8 16), 5⟩ }
  , { id := "shld_ri20_w", mnemonic := "shld", asm := "shldw $20, %dx, %ax"
    , bytes := "660fa4d014", instr := ⟨.dshift .shld .w (R .rax) .rdx (.imm8 20), 5⟩ }
  , { id := "shld_mi5_w", mnemonic := "shld", asm := "shldw $5, %ax, (%rbx)"
    , bytes := "660fa40305", instr := ⟨.dshift .shld .w (M .rbx) .rax (.imm8 5), 5⟩ }
  , { id := "shld_mi5_l", mnemonic := "shld", asm := "shldl $5, %eax, (%rbx)"
    , bytes := "0fa40305", instr := ⟨.dshift .shld .d (M .rbx) .rax (.imm8 5), 4⟩ }
  , { id := "shld_mi5_q", mnemonic := "shld", asm := "shldq $5, %rax, (%rbx)"
    , bytes := "480fa40305", instr := ⟨.dshift .shld .q (M .rbx) .rax (.imm8 5), 5⟩ }
  , { id := "shrd_mi5_w", mnemonic := "shrd", asm := "shrdw $5, %ax, (%rbx)"
    , bytes := "660fac0305", instr := ⟨.dshift .shrd .w (M .rbx) .rax (.imm8 5), 5⟩ }
  , { id := "shrd_mi5_l", mnemonic := "shrd", asm := "shrdl $5, %eax, (%rbx)"
    , bytes := "0fac0305", instr := ⟨.dshift .shrd .d (M .rbx) .rax (.imm8 5), 4⟩ }
  , { id := "shrd_mi5_q", mnemonic := "shrd", asm := "shrdq $5, %rax, (%rbx)"
    , bytes := "480fac0305", instr := ⟨.dshift .shrd .q (M .rbx) .rax (.imm8 5), 5⟩ }
  , { id := "shld_m_cl_l", mnemonic := "shld", asm := "shldl %cl, %eax, (%rbx)"
    , bytes := "0fa503", instr := ⟨.dshift .shld .d (M .rbx) .rax .cl, 3⟩ }
  , { id := "shld_m_cl_q", mnemonic := "shld", asm := "shldq %cl, %rax, (%rbx)"
    , bytes := "480fa503", instr := ⟨.dshift .shld .q (M .rbx) .rax .cl, 4⟩ }
  , { id := "shrd_m_cl_l", mnemonic := "shrd", asm := "shrdl %cl, %eax, (%rbx)"
    , bytes := "0fad03", instr := ⟨.dshift .shrd .d (M .rbx) .rax .cl, 3⟩ }
  , { id := "shrd_m_cl_q", mnemonic := "shrd", asm := "shrdq %cl, %rax, (%rbx)"
    , bytes := "480fad03", instr := ⟨.dshift .shrd .q (M .rbx) .rax .cl, 4⟩ }
  -- ══ P1 BATCH 20 ═══════════════════════════════════════════════════════
  -- THE SHAPES THIS MODEL COULD ALWAYS EXPRESS AND HAD NEVER BEEN ASKED.
  --
  -- ⭐ NOT ONE LINE OF `X86/Semantics.lean` CHANGES FOR THE SEVENTY-ONE
  -- VECTORS BELOW.  `Op` is keyed by mnemonic with a SHARED operand pair
  -- (X86/Syntax.lean's header: "20 mnemonics x 4 shapes would be 80
  -- constructors"), so `add` at a memory destination, `sub` against an
  -- immediate and `push` of a memory operand were all expressible from P0
  -- onward.  What was missing was the EVIDENCE, and a shape that is
  -- expressible and untested is a claim nobody made and nobody checked.
  --
  -- ⚠️ THAT IS PRECISELY WHY THE BATCH IS WORTH RUNNING RATHER THAN
  -- ASSUMING.  A generic constructor makes a whole family compile; it does
  -- not make the family right.  Batch 4's memory-DESTINATION work was
  -- exactly this discovery for `and`/`or`/`xor`, and it found real defects
  -- in code that already type-checked.
  --
  -- WHAT SWEEPS, AND AGAINST WHAT.  The memory operand at RBX carries `c`
  -- and RAX carries `a` (see `mkPre`), so `addq %rax, (%rbx)` computes
  -- `a + c` and moves in both arguments -- D14's rule, which is why the
  -- register operand here is the accumulator and not RCX (RCX carries `c`
  -- too, and `c + c` is one test reported as eighty-two).
  --
  -- ⛔ THE THREE ROWS THIS BATCH DOES NOT TAKE, EACH FOR A MEASURED REASON:
  -- `movnti` (the oracle does not implement it -- 82/82 refused, against an
  -- identical-shape control that executed 82/82), the four `bt*` bit-string
  -- forms (D23) and the two `xchg` memory forms (D25).  See
  -- docs/DIFFERENTIAL-P1-BATCH20.md.
  , { id := "add_mi_b", mnemonic := "add", asm := "addb $0x5a, (%rbx)"
    , bytes := "80035a", instr := ⟨.bin .add .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "add_mr_b", mnemonic := "add", asm := "addb %al, (%rbx)"
    , bytes := "0003", instr := ⟨.bin .add .b (M .rbx) (R .rax), 2⟩ }
  , { id := "add_mi_w", mnemonic := "add", asm := "addw $0x1234, (%rbx)"
    , bytes := "6681033412", instr := ⟨.bin .add .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "add_mr_w", mnemonic := "add", asm := "addw %ax, (%rbx)"
    , bytes := "660103", instr := ⟨.bin .add .w (M .rbx) (R .rax), 3⟩ }
  , { id := "add_mi_l", mnemonic := "add", asm := "addl $0x12345678, (%rbx)"
    , bytes := "810378563412", instr := ⟨.bin .add .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "add_mr_l", mnemonic := "add", asm := "addl %eax, (%rbx)"
    , bytes := "0103", instr := ⟨.bin .add .d (M .rbx) (R .rax), 2⟩ }
  , { id := "add_mi_q", mnemonic := "add", asm := "addq $0x12345678, (%rbx)"
    , bytes := "48810378563412", instr := ⟨.bin .add .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "add_mr_q", mnemonic := "add", asm := "addq %rax, (%rbx)"
    , bytes := "480103", instr := ⟨.bin .add .q (M .rbx) (R .rax), 3⟩ }
  , { id := "sub_mi_b", mnemonic := "sub", asm := "subb $0x5a, (%rbx)"
    , bytes := "802b5a", instr := ⟨.bin .sub .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "sub_mr_b", mnemonic := "sub", asm := "subb %al, (%rbx)"
    , bytes := "2803", instr := ⟨.bin .sub .b (M .rbx) (R .rax), 2⟩ }
  , { id := "sub_mi_w", mnemonic := "sub", asm := "subw $0x1234, (%rbx)"
    , bytes := "66812b3412", instr := ⟨.bin .sub .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "sub_mr_w", mnemonic := "sub", asm := "subw %ax, (%rbx)"
    , bytes := "662903", instr := ⟨.bin .sub .w (M .rbx) (R .rax), 3⟩ }
  , { id := "sub_mi_l", mnemonic := "sub", asm := "subl $0x12345678, (%rbx)"
    , bytes := "812b78563412", instr := ⟨.bin .sub .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "sub_mr_l", mnemonic := "sub", asm := "subl %eax, (%rbx)"
    , bytes := "2903", instr := ⟨.bin .sub .d (M .rbx) (R .rax), 2⟩ }
  , { id := "sub_mi_q", mnemonic := "sub", asm := "subq $0x12345678, (%rbx)"
    , bytes := "48812b78563412", instr := ⟨.bin .sub .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "sub_mr_q", mnemonic := "sub", asm := "subq %rax, (%rbx)"
    , bytes := "482903", instr := ⟨.bin .sub .q (M .rbx) (R .rax), 3⟩ }
  , { id := "adc_mi_b", mnemonic := "adc", asm := "adcb $0x5a, (%rbx)"
    , bytes := "80135a", instr := ⟨.bin .adc .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "adc_mr_b", mnemonic := "adc", asm := "adcb %al, (%rbx)"
    , bytes := "1003", instr := ⟨.bin .adc .b (M .rbx) (R .rax), 2⟩ }
  , { id := "adc_mi_w", mnemonic := "adc", asm := "adcw $0x1234, (%rbx)"
    , bytes := "6681133412", instr := ⟨.bin .adc .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "adc_mr_w", mnemonic := "adc", asm := "adcw %ax, (%rbx)"
    , bytes := "661103", instr := ⟨.bin .adc .w (M .rbx) (R .rax), 3⟩ }
  , { id := "adc_mi_l", mnemonic := "adc", asm := "adcl $0x12345678, (%rbx)"
    , bytes := "811378563412", instr := ⟨.bin .adc .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "adc_mr_l", mnemonic := "adc", asm := "adcl %eax, (%rbx)"
    , bytes := "1103", instr := ⟨.bin .adc .d (M .rbx) (R .rax), 2⟩ }
  , { id := "adc_mi_q", mnemonic := "adc", asm := "adcq $0x12345678, (%rbx)"
    , bytes := "48811378563412", instr := ⟨.bin .adc .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "adc_mr_q", mnemonic := "adc", asm := "adcq %rax, (%rbx)"
    , bytes := "481103", instr := ⟨.bin .adc .q (M .rbx) (R .rax), 3⟩ }
  , { id := "sbb_mi_b", mnemonic := "sbb", asm := "sbbb $0x5a, (%rbx)"
    , bytes := "801b5a", instr := ⟨.bin .sbb .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "sbb_mr_b", mnemonic := "sbb", asm := "sbbb %al, (%rbx)"
    , bytes := "1803", instr := ⟨.bin .sbb .b (M .rbx) (R .rax), 2⟩ }
  , { id := "sbb_mi_w", mnemonic := "sbb", asm := "sbbw $0x1234, (%rbx)"
    , bytes := "66811b3412", instr := ⟨.bin .sbb .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "sbb_mr_w", mnemonic := "sbb", asm := "sbbw %ax, (%rbx)"
    , bytes := "661903", instr := ⟨.bin .sbb .w (M .rbx) (R .rax), 3⟩ }
  , { id := "sbb_mi_l", mnemonic := "sbb", asm := "sbbl $0x12345678, (%rbx)"
    , bytes := "811b78563412", instr := ⟨.bin .sbb .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "sbb_mr_l", mnemonic := "sbb", asm := "sbbl %eax, (%rbx)"
    , bytes := "1903", instr := ⟨.bin .sbb .d (M .rbx) (R .rax), 2⟩ }
  , { id := "sbb_mi_q", mnemonic := "sbb", asm := "sbbq $0x12345678, (%rbx)"
    , bytes := "48811b78563412", instr := ⟨.bin .sbb .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "sbb_mr_q", mnemonic := "sbb", asm := "sbbq %rax, (%rbx)"
    , bytes := "481903", instr := ⟨.bin .sbb .q (M .rbx) (R .rax), 3⟩ }
  , { id := "add_rm_b", mnemonic := "add", asm := "addb (%rbx), %al"
    , bytes := "0203", instr := ⟨.bin .add .b (R .rax) (M .rbx), 2⟩ }
  , { id := "add_rm_w", mnemonic := "add", asm := "addw (%rbx), %ax"
    , bytes := "660303", instr := ⟨.bin .add .w (R .rax) (M .rbx), 3⟩ }
  , { id := "add_rm_l", mnemonic := "add", asm := "addl (%rbx), %eax"
    , bytes := "0303", instr := ⟨.bin .add .d (R .rax) (M .rbx), 2⟩ }
  , { id := "add_rm_q", mnemonic := "add", asm := "addq (%rbx), %rax"
    , bytes := "480303", instr := ⟨.bin .add .q (R .rax) (M .rbx), 3⟩ }
  , { id := "sub_rm_b", mnemonic := "sub", asm := "subb (%rbx), %al"
    , bytes := "2a03", instr := ⟨.bin .sub .b (R .rax) (M .rbx), 2⟩ }
  , { id := "sub_rm_w", mnemonic := "sub", asm := "subw (%rbx), %ax"
    , bytes := "662b03", instr := ⟨.bin .sub .w (R .rax) (M .rbx), 3⟩ }
  , { id := "sub_rm_l", mnemonic := "sub", asm := "subl (%rbx), %eax"
    , bytes := "2b03", instr := ⟨.bin .sub .d (R .rax) (M .rbx), 2⟩ }
  , { id := "sub_rm_q", mnemonic := "sub", asm := "subq (%rbx), %rax"
    , bytes := "482b03", instr := ⟨.bin .sub .q (R .rax) (M .rbx), 3⟩ }
  , { id := "sub_ri_b", mnemonic := "sub", asm := "subb $0x5a, %cl"
    , bytes := "80e95a", instr := ⟨.bin .sub .b (R .rcx) (.imm 0x5a), 3⟩ }
  , { id := "sub_ri_w", mnemonic := "sub", asm := "subw $0x1234, %cx"
    , bytes := "6681e93412", instr := ⟨.bin .sub .w (R .rcx) (.imm 0x1234), 5⟩ }
  , { id := "sub_ri_l", mnemonic := "sub", asm := "subl $0x12345678, %ecx"
    , bytes := "81e978563412", instr := ⟨.bin .sub .d (R .rcx) (.imm 0x12345678), 6⟩ }
  , { id := "sub_ri_q", mnemonic := "sub", asm := "subq $0x12345678, %rcx"
    , bytes := "4881e978563412", instr := ⟨.bin .sub .q (R .rcx) (.imm 0x12345678), 7⟩ }
  , { id := "add_acc_b", mnemonic := "add", asm := "addb $0x5a, %al"
    , bytes := "045a", instr := ⟨.bin .add .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "add_acc_w", mnemonic := "add", asm := "addw $0x1234, %ax"
    , bytes := "66053412", instr := ⟨.bin .add .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "add_acc_l", mnemonic := "add", asm := "addl $0x12345678, %eax"
    , bytes := "0578563412", instr := ⟨.bin .add .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "add_acc_q", mnemonic := "add", asm := "addq $0x12345678, %rax"
    , bytes := "480578563412", instr := ⟨.bin .add .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "sub_acc_b", mnemonic := "sub", asm := "subb $0x5a, %al"
    , bytes := "2c5a", instr := ⟨.bin .sub .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "sub_acc_w", mnemonic := "sub", asm := "subw $0x1234, %ax"
    , bytes := "662d3412", instr := ⟨.bin .sub .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "sub_acc_l", mnemonic := "sub", asm := "subl $0x12345678, %eax"
    , bytes := "2d78563412", instr := ⟨.bin .sub .d (R .rax) (.imm 0x12345678), 5⟩ }
  , { id := "sub_acc_q", mnemonic := "sub", asm := "subq $0x12345678, %rax"
    , bytes := "482d78563412", instr := ⟨.bin .sub .q (R .rax) (.imm 0x12345678), 6⟩ }
  , { id := "mov_mi_b", mnemonic := "mov", asm := "movb $0x5a, (%rbx)"
    , bytes := "c6035a", instr := ⟨.mov .b (M .rbx) (.imm 0x5a), 3⟩ }
  , { id := "mov_mi_w", mnemonic := "mov", asm := "movw $0x1234, (%rbx)"
    , bytes := "66c7033412", instr := ⟨.mov .w (M .rbx) (.imm 0x1234), 5⟩ }
  , { id := "mov_mi_l", mnemonic := "mov", asm := "movl $0x12345678, (%rbx)"
    , bytes := "c70378563412", instr := ⟨.mov .d (M .rbx) (.imm 0x12345678), 6⟩ }
  , { id := "mov_mi_q", mnemonic := "mov", asm := "movq $0x12345678, (%rbx)"
    , bytes := "48c70378563412", instr := ⟨.mov .q (M .rbx) (.imm 0x12345678), 7⟩ }
  , { id := "neg_m_b", mnemonic := "neg", asm := "negb (%rbx)"
    , bytes := "f61b", instr := ⟨.un .neg .b (M .rbx), 2⟩ }
  , { id := "neg_m_w", mnemonic := "neg", asm := "negw (%rbx)"
    , bytes := "66f71b", instr := ⟨.un .neg .w (M .rbx), 3⟩ }
  , { id := "neg_m_l", mnemonic := "neg", asm := "negl (%rbx)"
    , bytes := "f71b", instr := ⟨.un .neg .d (M .rbx), 2⟩ }
  , { id := "neg_m_q", mnemonic := "neg", asm := "negq (%rbx)"
    , bytes := "48f71b", instr := ⟨.un .neg .q (M .rbx), 3⟩ }
  , { id := "not_m_b", mnemonic := "not", asm := "notb (%rbx)"
    , bytes := "f613", instr := ⟨.un .not .b (M .rbx), 2⟩ }
  , { id := "not_m_w", mnemonic := "not", asm := "notw (%rbx)"
    , bytes := "66f713", instr := ⟨.un .not .w (M .rbx), 3⟩ }
  , { id := "not_m_l", mnemonic := "not", asm := "notl (%rbx)"
    , bytes := "f713", instr := ⟨.un .not .d (M .rbx), 2⟩ }
  , { id := "not_m_q", mnemonic := "not", asm := "notq (%rbx)"
    , bytes := "48f713", instr := ⟨.un .not .q (M .rbx), 3⟩ }
  , { id := "push_i_q", mnemonic := "push", asm := "pushq $0x12345678"
    , bytes := "6878563412", instr := ⟨.push .q (.imm 0x12345678), 5⟩ }
  , { id := "push_m_q", mnemonic := "push", asm := "pushq (%rbx)"
    , bytes := "ff33", instr := ⟨.push .q (M .rbx), 2⟩ }
  , { id := "push_m_w", mnemonic := "push", asm := "pushw (%rbx)"
    , bytes := "66ff33", instr := ⟨.push .w (M .rbx), 3⟩ }
  , { id := "pop_m_q", mnemonic := "pop", asm := "popq (%rbx)"
    , bytes := "8f03", instr := ⟨.pop .q (M .rbx), 2⟩ }
  , { id := "pop_m_w", mnemonic := "pop", asm := "popw (%rbx)"
    , bytes := "668f03", instr := ⟨.pop .w (M .rbx), 3⟩ }
  , { id := "jmp_m",  mnemonic := "jmp", asm := "jmp *(%rbx)"
    , bytes := "ff23", instr := ⟨.jmp (.indirect (M .rbx)), 2⟩ }
  , { id := "call_m", mnemonic := "call", asm := "callq *(%rbx)"
    , bytes := "ff13", instr := ⟨.call (.indirect (M .rbx)), 2⟩ }
  -- ⭐⭐ THE FOUR VECTORS THAT MAKE THIS MODEL'S TWO ORDER CLAIMS VISIBLE.
  --
  -- `step`'s `.push` case says "the value is read BEFORE RSP moves, so `push
  -- rsp` pushes the OLD RSP", and its `.pop` case says "RSP is incremented
  -- BEFORE the destination's effective address is computed ... a `pop rsp`
  -- therefore ends with the LOADED value".  Both sentences have been in the
  -- semantics since P0 and NEITHER WAS TESTED BY ANYTHING, because every
  -- push/pop vector in this table names an operand that does not move with
  -- RSP: `push_r` pushes RAX, `pop_r` pops into RCX, and batch 20's own
  -- `push_m_q`/`pop_m_q` address memory through RBX.  Against all of those a
  -- model that read the source after the decrement, or computed the
  -- destination address before the increment, is BIT-IDENTICAL to this one.
  --
  -- ⇒ A CLAIM THE VECTORS CANNOT DISTINGUISH IS NOT TESTED BY THEM, however
  -- many of them there are and however green the run is.  The 71 vectors above
  -- passed the differential on the FIRST run, and this is what that green did
  -- not contain.  Each vector below is paired with an arm in `selftestArms`
  -- (`wrongPushValueAfterDecrement`, `wrongPopAddressBeforeIncrement`), so the
  -- pairing is checked rather than asserted.
  --
  -- ⚠️ EVERY ACCESS STAYS INSIDE THE WATCHED STACK WINDOW (0x7fe0..0x800f), and
  -- the two orders differ INSIDE it, which is what makes the difference
  -- observable rather than merely real: at RSP = 0x8000 the popped address is
  -- 0x8008 under this model and 0x8000 under the wrong one, and both are
  -- watched bytes.  An access that fell off the end of the window would make
  -- the wrong model agree by construction.
  , { id := "push_rsp", mnemonic := "push", asm := "pushq %rsp"
    , bytes := "54", instr := ⟨.push .q (R .rsp), 1⟩ }
  , { id := "pop_rsp",  mnemonic := "pop",  asm := "popq %rsp"
    , bytes := "5c", instr := ⟨.pop .q (R .rsp), 1⟩ }
  , { id := "push_m_rsp", mnemonic := "push", asm := "pushq (%rsp)"
    , bytes := "ff3424", instr := ⟨.push .q (M .rsp), 3⟩ }
  , { id := "pop_m_rsp",  mnemonic := "pop",  asm := "popq (%rsp)"
    , bytes := "8f0424", instr := ⟨.pop .q (M .rsp), 3⟩ }
  -- ⭐⭐ P1 BATCH 21: CMPXCHG8B, THE LAST CLAIMABLE ROSTER ROW — one vector,
  -- because the instruction has exactly one operand shape.
  --
  -- ⚠️ ONE VECTOR IS NOT ONE TEST HERE AND IS NOT EIGHTY-SIX EITHER.  Measured
  -- against the oracle before this form existed, `cmpxchg8b (%rbx)` executes at
  -- ALL 82 pre-states and reaches its EQUAL branch in exactly ONE of them —
  -- `mkPre a a 0` at `a = 0x00000000ffffffff`, where `a`'s high half happens to
  -- equal the low half of `~a`.  So without `cmpxchg8bStates` below, 81 of 82
  -- cases would exercise one branch and the other would be tested by an
  -- accident nobody chose.  See D64.
  , { id := "cmpxchg8b_m", mnemonic := "cmpxchg8b", asm := "cmpxchg8b (%rbx)"
    , bytes := "0fc70b", instr := ⟨.cmpxchg8b (M .rbx), 3⟩ }
  -- ⭐⭐⭐ P2 ITEM 1 (BATCH 22): THE FS/GS SEGMENT BASE.  Eight vectors, and the
  -- DISPLACEMENT IS 0x28 IN SEVEN OF THEM ON PURPOSE — that is the
  -- stack-protector load `movq %fs:0x28, %rax` that the census counts 29,943
  -- times in the assembly class, not a number chosen to be convenient.
  --
  -- ⛔⛔ WHAT MAKES 0x28 WORK IS THE BASE, AND THE BASE IS WHY THIS BATCH IS NOT
  -- ONE LINE.  `%fs:0x28` is address 0x28 unless a segment base is added, and
  -- 0x28 is outside BOTH watched windows — where our `Mem` reads 0 and the ACL2
  -- driver renders an unmapped byte as `00`.  A vector whose access lands there
  -- is batch 12's `leaveq` trap and batch 15's backward string step for the
  -- third time: **both models unobserved, and agreement that tested nothing.**
  -- So `fsBase` is 0x1fd8 and `gsBase` 0x1fe8 (see `mkPre`), chosen so that the
  -- REAL displacement lands on the swept operand at 0x2000 through FS and on
  -- the second swept operand at 0x2010 through GS — two DIFFERENT values, so a
  -- model that swapped the two bases differs too, not merely one that dropped
  -- them.
  --
  -- ⚠️ AND THE `lea` IS NOT DECORATION.  `leaq %fs:0x28, %rax` is the only
  -- vector in this repository that can distinguish `Ea.offset` from `Ea.addr`:
  -- LEA must write 0x28, and a model that added the segment base would write
  -- 0x2000 — in EVERY pre-state, which is what makes the claim testable rather
  -- than sampled.  Without this row the split into two functions would be an
  -- assertion no vector could contradict.
  , { id := "mov_fs_abs_q", mnemonic := "mov", asm := "movq %fs:0x28, %rax"
    , bytes := "64488b042528000000"
    , instr := ⟨.mov .q (R .rax) (.mem { disp := 0x28, seg := some .fs }), 9⟩ }
  , { id := "mov_gs_abs_q", mnemonic := "mov", asm := "movq %gs:0x28, %rax"
    , bytes := "65488b042528000000"
    , instr := ⟨.mov .q (R .rax) (.mem { disp := 0x28, seg := some .gs }), 9⟩ }
  , { id := "mov_fs_abs_d", mnemonic := "mov", asm := "movl %fs:0x28, %eax"
    , bytes := "648b042528000000"
    , instr := ⟨.mov .d (R .rax) (.mem { disp := 0x28, seg := some .fs }), 8⟩ }
  -- ⭐ THE BASE-REGISTER SHAPE, so the segment base is shown to be added to a
  -- COMPUTED effective address and not only to a bare displacement.  RBX is
  -- 0x2000 in every pre-state, so -0x1fd8 + 0x2000 + 0x1fd8 = 0x2000 again.
  , { id := "mov_fs_base_q", mnemonic := "mov", asm := "movq %fs:-0x1fd8(%rbx), %rax"
    , bytes := "64488b8328e0ffff"
    , instr := ⟨.mov .q (R .rax) (.mem { base := some .rbx, disp := 0xFFFFFFFFFFFFE028, seg := some .fs }), 8⟩ }
  , { id := "mov_fs_store_q", mnemonic := "mov", asm := "movq %rax, %fs:0x28"
    , bytes := "644889042528000000"
    , instr := ⟨.mov .q (.mem { disp := 0x28, seg := some .fs }) (R .rax), 9⟩ }
  -- ⭐ A NARROW STORE THROUGH THE SEGMENT: a model that got the address right
  -- and the width wrong writes eight bytes where one belongs, and the window's
  -- margin is what sees it.
  , { id := "mov_fs_store_b", mnemonic := "mov", asm := "movb %al, %fs:0x28"
    , bytes := "6488042528000000"
    , instr := ⟨.mov .b (.mem { disp := 0x28, seg := some .fs }) (R .rax), 8⟩ }
  -- ⭐ A READ-MODIFY-WRITE through one segmented address: the load and the store
  -- must resolve to the SAME linear address, which a form that only loads or
  -- only stores cannot say.
  , { id := "add_fs_rmw_q", mnemonic := "add", asm := "addq %rcx, %fs:0x28"
    , bytes := "6448010c2528000000"
    , instr := ⟨.bin .add .q (.mem { disp := 0x28, seg := some .fs }) (R .rcx), 9⟩ }
  -- ⭐ THE INERT PREFIX.  LEA writes the EFFECTIVE address: 0x28, never 0x2000.
  , { id := "lea_fs_abs_q", mnemonic := "lea", asm := "leaq %fs:0x28, %rax"
    , bytes := "64488d042528000000"
    , instr := ⟨.lea .q .rax { disp := 0x28, seg := some .fs }, 9⟩ }
  -- ⭐ D355: THE STACK-CANARY CHECK AND ITS NEIGHBOURS, the scalar remainder the
  -- census measured (sub 20,297 user-space + 9,898 kernel; cmp 240; xchg 4; test 1).
  -- The model already adds the base; these rows make the census able to SAY so.
  -- `%rax` reaches the intact-canary case (ZF=1) in every `diag` pre-state.
  , { id := "sub_fs_canary_rax", mnemonic := "sub", asm := "subq %fs:0x28, %rax"
    , bytes := "64482b042528000000"
    , instr := ⟨.bin .sub .q (R .rax) (.mem { disp := 0x28, seg := some .fs }), 9⟩ }
  , { id := "sub_fs_canary_rdx", mnemonic := "sub", asm := "subq %fs:0x28, %rdx"
    , bytes := "64482b142528000000"
    , instr := ⟨.bin .sub .q (R .rdx) (.mem { disp := 0x28, seg := some .fs }), 9⟩ }
  , { id := "sub_gs_canary_rax", mnemonic := "sub", asm := "subq %gs:0x28, %rax"
    , bytes := "65482b042528000000"
    , instr := ⟨.bin .sub .q (R .rax) (.mem { disp := 0x28, seg := some .gs }), 9⟩ }
  , { id := "sub_gs_canary_rdx", mnemonic := "sub", asm := "subq %gs:0x28, %rdx"
    , bytes := "65482b142528000000"
    , instr := ⟨.bin .sub .q (R .rdx) (.mem { disp := 0x28, seg := some .gs }), 9⟩ }
  -- glibc's errno test is `cmpl $N, %fs:(%reg)`; RBX + a displacement keeps the
  -- access on the swept operand (a swept base register would leave the window).
  , { id := "cmp_fs_errno_d", mnemonic := "cmp", asm := "cmpl $0x4, %fs:-0x1fd8(%rbx)"
    , bytes := "6483bb28e0ffff04"
    , instr := ⟨.bin .cmp .d (.mem { base := some .rbx, disp := 0xFFFFFFFFFFFFE028, seg := some .fs }) (.imm 4), 8⟩ }
  , { id := "cmp_fs_rm_d", mnemonic := "cmp", asm := "cmpl %fs:0x28, %eax"
    , bytes := "643b042528000000"
    , instr := ⟨.bin .cmp .d (R .rax) (.mem { disp := 0x28, seg := some .fs }), 8⟩ }
  , { id := "cmp_fs_mi_b", mnemonic := "cmp", asm := "cmpb $0x0, %fs:0x28"
    , bytes := "64803c252800000000"
    , instr := ⟨.bin .cmp .b (.mem { disp := 0x28, seg := some .fs }) (.imm 0), 9⟩ }
  , { id := "xchg_fs_d", mnemonic := "xchg", asm := "xchgl %eax, %fs:0x28"
    , bytes := "6487042528000000"
    , instr := ⟨.xchg .d (.mem { disp := 0x28, seg := some .fs }) (R .rax), 8⟩ }
  , { id := "test_gs_mi_b", mnemonic := "test", asm := "testb $-0x1, %gs:0x28"
    , bytes := "65f6042528000000ff"
    , instr := ⟨.bin .test .b (.mem { disp := 0x28, seg := some .gs }) (.imm 0xff), 9⟩ }
  -- ⭐ D355: THE KERNEL'S PER-CPU FORMS (`incl %gs:x(%rip)` and kin, 5,348 of its
  -- remainder). Most are SEGMENT + RIP-RELATIVE, the one composition of `Ea.addr`
  -- no row ran before: the displacement is chosen per instruction LENGTH so that
  -- `0x400000 + len + disp + gsBase = 0x2010`, the second swept operand.
  , { id := "inc_gs_rip_l", mnemonic := "inc", asm := "incl %gs:-0x3fffdf(%rip)"
    , bytes := "65ff052100c0ff"
    , instr := ⟨.un .inc .d (.mem { ripRel := true, disp := 0xffffffffffc00021, seg := some .gs }), 7⟩ }
  , { id := "dec_gs_rip_l", mnemonic := "dec", asm := "decl %gs:-0x3fffdf(%rip)"
    , bytes := "65ff0d2100c0ff"
    , instr := ⟨.un .dec .d (.mem { ripRel := true, disp := 0xffffffffffc00021, seg := some .gs }), 7⟩ }
  , { id := "inc_gs_base_q", mnemonic := "inc", asm := "incq %gs:-0x1fe8(%rbx)"
    , bytes := "6548ff8318e0ffff"
    , instr := ⟨.un .inc .q (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }), 8⟩ }
  , { id := "dec_gs_base_q", mnemonic := "dec", asm := "decq %gs:-0x1fe8(%rbx)"
    , bytes := "6548ff8b18e0ffff"
    , instr := ⟨.un .dec .q (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }), 8⟩ }
  , { id := "inc_gs_rip_w", mnemonic := "inc", asm := "incw %gs:-0x3fffe0(%rip)"
    , bytes := "6566ff052000c0ff"
    , instr := ⟨.un .inc .w (.mem { ripRel := true, disp := 0xffffffffffc00020, seg := some .gs }), 8⟩ }
  , { id := "xadd_gs_rip_l", mnemonic := "xadd", asm := "xaddl %eax, %gs:-0x3fffe0(%rip)"
    , bytes := "650fc1052000c0ff"
    , instr := ⟨.xadd .d (.mem { ripRel := true, disp := 0xffffffffffc00020, seg := some .gs }) .rax, 8⟩ }
  , { id := "xadd_gs_base_b", mnemonic := "xadd", asm := "xaddb %al, %gs:-0x1fe8(%rbx)"
    , bytes := "650fc08318e0ffff"
    , instr := ⟨.xadd .b (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }) .rax, 8⟩ }
  , { id := "and_gs_rip_l", mnemonic := "and", asm := "andl $0x7fffffff, %gs:-0x3fffe3(%rip)"
    , bytes := "6581251d00c0ffffffff7f"
    , instr := ⟨.bin .and .d (.mem { ripRel := true, disp := 0xffffffffffc0001d, seg := some .gs }) (.imm 0x7fffffff), 11⟩ }
  , { id := "or_gs_rip_w", mnemonic := "or", asm := "orw %ax, %gs:-0x3fffe0(%rip)"
    , bytes := "656609052000c0ff"
    , instr := ⟨.bin .or .w (.mem { ripRel := true, disp := 0xffffffffffc00020, seg := some .gs }) (R .rax), 8⟩ }
  , { id := "cmpxchg_gs_rip_l", mnemonic := "cmpxchg", asm := "cmpxchgl %edx, %gs:-0x3fffe0(%rip)"
    , bytes := "650fb1152000c0ff"
    , instr := ⟨.cmpxchg .d (.mem { ripRel := true, disp := 0xffffffffffc00020, seg := some .gs }) .rdx, 8⟩ }
  , { id := "cmpxchg_gs_base_b", mnemonic := "cmpxchg", asm := "cmpxchgb %dl, %gs:-0x1fe8(%rbx)"
    , bytes := "650fb09318e0ffff"
    , instr := ⟨.cmpxchg .b (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }) .rdx, 8⟩ }
  , { id := "bt_gs_q", mnemonic := "bt", asm := "btq %rcx, %gs:-0x1fe8(%rbx)"
    , bytes := "65480fa38b18e0ffff"
    , instr := ⟨.bit .bt .q (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }) (R .rcx), 9⟩ }
  , { id := "btr_gs_q", mnemonic := "btr", asm := "btrq %rcx, %gs:-0x1fe8(%rbx)"
    , bytes := "65480fb38b18e0ffff"
    , instr := ⟨.bit .btr .q (.mem { base := some .rbx, disp := 0xffffffffffffe018, seg := some .gs }) (R .rcx), 9⟩ }
  , { id := "push_gs_q", mnemonic := "push", asm := "pushq %gs:0x28"
    , bytes := "65ff342528000000"
    , instr := ⟨.push .q (.mem { disp := 0x28, seg := some .gs }), 8⟩ }
  -- ⭐⭐⭐ P2 ITEM 2 (BATCH 23): THE LOCK VOCABULARY.  Two things at once, and
  -- they are worth separating because only one of them is a new instruction.
  --
  -- (1) THE UN-DECLINED `xchg` AT MEMORY.  D25 refused it because its implicit
  -- LOCK is an atomicity claim the model had no vocabulary for; `Ea.lock` is
  -- that vocabulary, so the form executes and the two roster rows come back.
  -- ⚠️ NO `lock := true` HERE: `xchg` at memory asserts LOCK whether or not the
  -- prefix is written (SDM Vol. 2A, XCHG), so the flag would be recording a
  -- prefix the encoding does not carry — the bytes are `48 87 03`, no `f0`.
  , { id := "xchg_m_q", mnemonic := "xchg", asm := "xchgq %rax, (%rbx)"
    , bytes := "488703", instr := ⟨.xchg .q (M .rbx) (R .rax), 3⟩ }
  , { id := "xchg_m_d", mnemonic := "xchg", asm := "xchgl %eax, (%rbx)"
    , bytes := "8703", instr := ⟨.xchg .d (M .rbx) (R .rax), 2⟩ }
  , { id := "xchg_m_b", mnemonic := "xchg", asm := "xchgb %al, (%rbx)"
    , bytes := "8603", instr := ⟨.xchg .b (M .rbx) (R .rax), 2⟩ }
  , { id := "xchg_m_w", mnemonic := "xchg", asm := "xchgw %ax, (%rbx)"
    , bytes := "668703", instr := ⟨.xchg .w (M .rbx) (R .rax), 3⟩ }
  -- (2) THE PREFIX ITSELF, on eight of the nineteen forms the SDM lists.  Each
  -- computes exactly what its unlocked sibling computes — that is the point:
  -- a single-step semantics has no observation that distinguishes atomic from
  -- non-atomic, so what these vectors test is the DECODE-to-AST path and the
  -- well-formedness rule, not a new arithmetic.
  , { id := "lock_inc_m_d", mnemonic := "inc", asm := "lock incl (%rbx)"
    , bytes := "f0ff03", instr := ⟨.un .inc .d (.mem { base := some .rbx, lock := true }), 3⟩ }
  , { id := "lock_dec_m_d", mnemonic := "dec", asm := "lock decl (%rbx)"
    , bytes := "f0ff0b", instr := ⟨.un .dec .d (.mem { base := some .rbx, lock := true }), 3⟩ }
  , { id := "lock_add_m_q", mnemonic := "add", asm := "lock addq %rcx, (%rbx)"
    , bytes := "f048010b"
    , instr := ⟨.bin .add .q (.mem { base := some .rbx, lock := true }) (R .rcx), 4⟩ }
  , { id := "lock_or_m_q", mnemonic := "or", asm := "lock orq %rcx, (%rbx)"
    , bytes := "f048090b"
    , instr := ⟨.bin .or .q (.mem { base := some .rbx, lock := true }) (R .rcx), 4⟩ }
  , { id := "lock_not_m_q", mnemonic := "not", asm := "lock notq (%rbx)"
    , bytes := "f048f713", instr := ⟨.un .not .q (.mem { base := some .rbx, lock := true }), 4⟩ }
  , { id := "lock_neg_m_q", mnemonic := "neg", asm := "lock negq (%rbx)"
    , bytes := "f048f71b", instr := ⟨.un .neg .q (.mem { base := some .rbx, lock := true }), 4⟩ }
  , { id := "lock_bts_m_q", mnemonic := "bts", asm := "lock btsq $3, (%rbx)"
    , bytes := "f0480fba2b03"
    , instr := ⟨.bit .bts .q (.mem { base := some .rbx, lock := true }) (.imm 3), 6⟩ }
  , { id := "lock_xadd_m_q", mnemonic := "xadd", asm := "lock xaddq %rcx, (%rbx)"
    , bytes := "f0480fc10b"
    , instr := ⟨.xadd .q (.mem { base := some .rbx, lock := true }) .rcx, 5⟩ }
  , { id := "lock_cmpxchg_m_q", mnemonic := "cmpxchg", asm := "lock cmpxchgq %rcx, (%rbx)"
    , bytes := "f0480fb10b"
    , instr := ⟨.cmpxchg .q (.mem { base := some .rbx, lock := true }) .rcx, 5⟩ }
  , { id := "lock_cmpxchg8b_m", mnemonic := "cmpxchg8b", asm := "lock cmpxchg8b (%rbx)"
    , bytes := "f00fc70b"
    , instr := ⟨.cmpxchg8b (.mem { base := some .rbx, lock := true }), 4⟩ }
  -- ⛔⛔ (3) THE #UD ARM, AND IT IS THE ONE THIS BATCH IS ABOUT.  `mov` is NOT on
  -- the SDM's lockable list and `lock movq %rax, (%rbx)` is #UD on silicon — and
  -- it is the form a reader most expects to be lockable, because it looks
  -- exactly like the atomic store somebody wants.  The assembler accepts it, so
  -- it can be a vector; the model halts; x86isa raises #UD; the comparator's
  -- `refused` channel is where they meet.
  --
  -- ⚠️ AGREEMENT WHERE BOTH MODELS REFUSE IS AGREEMENT ABOUT NOTHING (batch 20),
  -- so the CONTROL is in the same run and was already there: `mov_mr`
  -- (`movq %rax, (%rbx)`, same operands, no prefix) EXECUTES in all 86 cases.
  -- The pair is what makes this row evidence rather than silence.
  , { id := "lock_mov_m_q_ud", mnemonic := "mov", asm := "lock movq %rax, (%rbx)"
    , bytes := "f0488903"
    , instr := ⟨.mov .q (.mem { base := some .rbx, lock := true }) (R .rax), 4⟩ }
  -- ⭐⭐ TWO MORE #UD ROWS, AND THEY ARE HERE BECAUSE THE FIRST SELFTEST RUN
  -- SHOWED TWO ARMS REPORTING THE SAME 60 DISAGREEMENTS IN THE SAME FIELD.
  --
  -- ⛔ "the lock prefix is ignored" and "the lockable list is widened to any
  -- memory destination" are different CLAIMS and were, on the vector set as it
  -- first stood, the same OBSERVATION: the only unlisted form carrying a lock
  -- was `mov`, so the arm that strips every lock and the arm that strips only
  -- `mov`'s were indistinguishable.  A claim the vectors cannot distinguish is
  -- a claim nothing tests ([[a-claim-the-vectors-cannot-distinguish]]), and two
  -- arms agreeing to the case is how that looks from outside.
  --
  -- ⇒ `lock leaq` and `lock shlq` give the wider arm a subject the narrower one
  -- does not touch: `lea` computes an address and writes no memory at all, and
  -- the shift group has a memory destination and is still not on the manual's
  -- list.  Both are #UD on silicon and both assemble.
  , { id := "lock_lea_ud", mnemonic := "lea", asm := "lock leaq (%rbx), %rax"
    , bytes := "f0488d03"
    , instr := ⟨.lea .q .rax { base := some .rbx, lock := true }, 4⟩ }
  , { id := "lock_shl_m_q_ud", mnemonic := "shl", asm := "lock shlq $3, (%rbx)"
    , bytes := "f048c12303"
    , instr := ⟨.shift .shl .q (.mem { base := some .rbx, lock := true }) (.imm8 3), 5⟩ }
  -- ⭐⭐⭐ P2 ITEM 3 (BATCH 24): `movabs`, THE 64-BIT IMMEDIATE MOVE.  Three
  -- vectors, and the batch's honesty depends on being clear about what they
  -- test and what they cannot.
  --
  -- ⛔ THE AST COULD ALWAYS EXPRESS THIS FORM.  `Operand.imm` carries a `Val`,
  -- which is a `BitVec 64`, and the decoder is trusted to have done any
  -- extension (X86/Syntax.lean's header).  So `movabsq $imm64, %r64` and
  -- `movq $imm32, %r64` reach `step` as the same shape with different values,
  -- and NO SEMANTICS CHANGE.  This is P1 batch 20's finding again — a shape the
  -- model could always express and had never been asked — and the same rule
  -- applies: what a green here does NOT contain has to be said out loud.
  --
  -- ⚠️ WHAT IT DOES TEST, in order of what could actually be wrong:
  --   * the LENGTH path.  Ten bytes is the longest encoding in this table, and
  --     `Instr.len` is a datum the model cannot check about itself; the
  --     assembler cross-check and the RIP the differential compares are what
  --     close it.
  --   * the DECODE-TRUST boundary, at the one place it is most tempting to
  --     re-derive: a decoder that reused the `imm32` path would sign-extend,
  --     and the two values below are chosen so that it MUST differ.
  --   * the demand, which is measured: 3,791 occurrences, 0.41% of the gap.
  --
  -- ⛔ IT CLAIMS NO NEW ROSTER ROW.  K files `mov r,imm` as ONE row with six
  -- variants and `blqw` widths; `mov_ri` already claims it.  Like the segment
  -- override and the LOCK prefix before it, this addition changes what the
  -- model can EXECUTE and not what it covers.
  , { id := "movabs_q", mnemonic := "mov", asm := "movabsq $0x1122334455667788, %rax"
    , bytes := "48b88877665544332211"
    , instr := ⟨.mov .q (R .rax) (.imm 0x1122334455667788), 10⟩ }
  -- ⭐⭐ THE TWO DISCRIMINATING VALUES, and they are the whole test.
  --
  -- `0x00000000ffffffff` is what a 32-bit immediate of `-1` SIGN-EXTENDS to
  -- `0xffffffffffffffff` from — so a model that took `movabs`'s low 32 bits
  -- through the `imm32` path writes all-ones where this writes 4 294 967 295.
  -- `0xffffffff00000000` is the mirror: its low 32 bits are ZERO, so the same
  -- wrong model writes 0.  Neither value can be reached by extending anything.
  , { id := "movabs_lo32_ones", mnemonic := "mov", asm := "movabsq $0x00000000ffffffff, %rax"
    , bytes := "48b8ffffffff00000000"
    , instr := ⟨.mov .q (R .rax) (.imm 0x00000000FFFFFFFF), 10⟩ }
  , { id := "movabs_hi32_ones", mnemonic := "mov", asm := "movabsq $0xffffffff00000000, %rbx"
    , bytes := "48bb00000000ffffffff"
    , instr := ⟨.mov .q (R .rbx) (.imm 0xFFFFFFFF00000000), 10⟩ }

  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 2 — THE FIRST VECTORS WHOSE INSTRUCTIONS WRITE
  -- AN XMM REGISTER.
  --
  -- Batch 0 built the sixteen-register channel and proved, honestly and
  -- narrowly, that it TRANSPORTS a value: both models report xmm0…xmm15, they
  -- agree, and a planted clobber is caught.  What it could not prove is that
  -- anything FLOWS through it, because no instruction in the roster could move a
  -- vector register — so the comparator was watching sixteen constants, and D27
  -- says a comparator watching a constant reports agreement it did not test.
  -- These rows are what close that gap.
  --
  -- ⚠️ EVERY ONE IS REGISTER-TO-REGISTER.  The memory forms need a 128-bit
  -- memory path and they are where `movdqa` and `movdqu` stop being the same
  -- instruction (an unaligned `movdqa` is #GP); that is a batch of its own.
  --
  -- ⚠️ `paddd_x2x3` IS NOT A DUPLICATE OF `paddd_x0x1`.  Every other row here
  -- writes xmm0 and reads xmm1, so a model that ignored the register FIELDS
  -- entirely — always reading xmm1 into xmm0 — would agree with the oracle on
  -- all of them.  One row at a different register pair is what makes the operand
  -- decoding observable, and it is the same reason the GPR vectors do not all
  -- use %rax.
  , { id := "movdqa_xx", mnemonic := "movdqa", asm := "movdqa %xmm1, %xmm0"
    , bytes := "660f6fc1", instr := ⟨.vmov .dqa .x0 .x1, 4⟩ }
  , { id := "movdqu_xx", mnemonic := "movdqu", asm := "movdqu %xmm1, %xmm0"
    , bytes := "f30f6fc1", instr := ⟨.vmov .dqu .x0 .x1, 4⟩ }
  , { id := "paddb_xx", mnemonic := "paddb", asm := "paddb %xmm1, %xmm0"
    , bytes := "660ffcc1", instr := ⟨.vbin .addb .x0 .x1, 4⟩ }
  , { id := "paddw_xx", mnemonic := "paddw", asm := "paddw %xmm1, %xmm0"
    , bytes := "660ffdc1", instr := ⟨.vbin .addw .x0 .x1, 4⟩ }
  , { id := "paddd_xx", mnemonic := "paddd", asm := "paddd %xmm1, %xmm0"
    , bytes := "660ffec1", instr := ⟨.vbin .addd .x0 .x1, 4⟩ }
  , { id := "paddq_xx", mnemonic := "paddq", asm := "paddq %xmm1, %xmm0"
    , bytes := "660fd4c1", instr := ⟨.vbin .addq .x0 .x1, 4⟩ }
  , { id := "psubb_xx", mnemonic := "psubb", asm := "psubb %xmm1, %xmm0"
    , bytes := "660ff8c1", instr := ⟨.vbin .subb .x0 .x1, 4⟩ }
  , { id := "psubw_xx", mnemonic := "psubw", asm := "psubw %xmm1, %xmm0"
    , bytes := "660ff9c1", instr := ⟨.vbin .subw .x0 .x1, 4⟩ }
  , { id := "psubd_xx", mnemonic := "psubd", asm := "psubd %xmm1, %xmm0"
    , bytes := "660ffac1", instr := ⟨.vbin .subd .x0 .x1, 4⟩ }
  , { id := "psubq_xx", mnemonic := "psubq", asm := "psubq %xmm1, %xmm0"
    , bytes := "660ffbc1", instr := ⟨.vbin .subq .x0 .x1, 4⟩ }
  , { id := "pxor_xx", mnemonic := "pxor", asm := "pxor %xmm1, %xmm0"
    , bytes := "660fefc1", instr := ⟨.vbin .xor .x0 .x1, 4⟩ }
  , { id := "pand_xx", mnemonic := "pand", asm := "pand %xmm1, %xmm0"
    , bytes := "660fdbc1", instr := ⟨.vbin .and .x0 .x1, 4⟩ }
  , { id := "por_xx", mnemonic := "por", asm := "por %xmm1, %xmm0"
    , bytes := "660febc1", instr := ⟨.vbin .or .x0 .x1, 4⟩ }
  , { id := "paddd_x2x3", mnemonic := "paddd", asm := "paddd %xmm3, %xmm2"
    , bytes := "660ffed3", instr := ⟨.vbin .addd .x2 .x3, 4⟩ }
  -- ⛔⛔ THESE TWO EXIST BECAUSE AN ARM FAILED, AND THE ARM WAS RIGHT.
  --
  -- `wrongVmovFixedRegisters` makes every `movdqa`/`movdqu` move xmm1 into xmm0
  -- whatever it encodes.  With only `movdqa_xx` and `movdqu_xx` in the table —
  -- BOTH of which move xmm1 into xmm0 — that wrong model is BIT-IDENTICAL to
  -- this one on every vector, and the comparator reported ZERO disagreements
  -- against a known-wrong model.  The register fields of `Op.vmov` were decoded
  -- by nothing.
  --
  -- ⚠️ AND THE COMMENT ON THAT ARM ASSERTED THE OPPOSITE.  It said the arm was
  -- caught by `paddd_x2x3` — which is a `.vbin`, not a `.vmov`, and therefore
  -- cannot exercise `vmov`'s operands at all.  A pairing was CLAIMED in prose
  -- and was false; the arm is what found it, exactly as P1 batch 20's three
  -- order claims were found by asking what a predicted green does not contain.
  , { id := "movdqa_x4x5", mnemonic := "movdqa", asm := "movdqa %xmm5, %xmm4"
    , bytes := "660f6fe5", instr := ⟨.vmov .dqa .x4 .x5, 4⟩ }
  , { id := "movdqu_x4x5", mnemonic := "movdqu", asm := "movdqu %xmm5, %xmm4"
    , bytes := "f30f6fe5", instr := ⟨.vmov .dqu .x4 .x5, 4⟩ }

  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 3 — THE MEMORY FORMS.  RBX is 0x2000 in every
  -- pre-state, which is 16-byte ALIGNED and sits inside the 64-byte data window
  -- at 0x1fe0, so a sixteen-byte access at `(%rbx)` is fully observable on both
  -- sides.  The low eight bytes sweep with `c`; the high eight are baseMem's
  -- 0xB8…0xBF — constant across pre-states but all DISTINCT and non-zero, so a
  -- model that read only eight bytes, or swapped the halves, differs.
  --
  -- ⛔⛔ THERE IS NO UNALIGNED `movdqa` VECTOR HERE, AND ITS ABSENCE IS THE
  -- BATCH'S CENTRAL FINDING RATHER THAN AN OMISSION.  An unaligned `movdqa` is
  -- #GP(0) in hardware (SDM Vol. 2B) and this model faults on it — but ACL2
  -- x86isa DOES NOT IMPLEMENT THE CHECK: measured, not assumed, by executing
  -- `movdqa 8(%rbx),%xmm0` at 0x2008 on the oracle with CR4.OSFXSR set, where it
  -- EXECUTES.  A vector for it would put a one-sided refusal into every
  -- pre-state, and `classify` rightly calls that the `refusal` class and counts
  -- it UNEXPLAINED.  So the rule is modelled and asserted by theorem
  -- (`vload_unaligned_faults`), and it is NOT differentially validated, because
  -- the oracle cannot validate it.  See D91 — and it is a concrete item for the
  -- hardware co-simulation lane, where real silicon IS the oracle for this.
  --
  -- ⚠️ `movdqu_load_unal` IS the unaligned case that CAN be validated: both
  -- models execute it, and it is what says the effective address is computed and
  -- used rather than the base register being read directly.
  , { id := "movdqa_load_m", mnemonic := "movdqa", asm := "movdqa (%rbx), %xmm0"
    , bytes := "660f6f03", instr := ⟨.vload .dqa .x0 { base := some .rbx }, 4⟩ }
  , { id := "movdqa_store_m", mnemonic := "movdqa", asm := "movdqa %xmm0, (%rbx)"
    , bytes := "660f7f03", instr := ⟨.vstore .dqa { base := some .rbx } .x0, 4⟩ }
  , { id := "movdqu_load_m", mnemonic := "movdqu", asm := "movdqu (%rbx), %xmm0"
    , bytes := "f30f6f03", instr := ⟨.vload .dqu .x0 { base := some .rbx }, 4⟩ }
  , { id := "movdqu_store_m", mnemonic := "movdqu", asm := "movdqu %xmm0, (%rbx)"
    , bytes := "f30f7f03", instr := ⟨.vstore .dqu { base := some .rbx } .x0, 4⟩ }
  , { id := "movdqu_load_unal", mnemonic := "movdqu", asm := "movdqu 8(%rbx), %xmm0"
    , bytes := "f30f6f4308"
    , instr := ⟨.vload .dqu .x0 { base := some .rbx, disp := 8 }, 5⟩ }

  -- ⭐⭐ P2 BATCH 20 — MOVHPS, the high-quadword move.  3,672 instructions.
  --
  -- ⛔ WHAT MAKES THIS GROUP DISCRIMINATING IS THE HALF THAT DOES **NOT** MOVE.
  -- A model that CLEARS `dst[63:0]` instead of preserving it is bit-identical to
  -- the right one at every pre-state whose low quadword is already zero, so the
  -- arm is only worth anything because `xmmPattern` gives xmm0 a non-zero low
  -- half.  That is the mirror of D93's finding: there the oracle MERGED what the
  -- SDM clears; here the SDM PRESERVES, so the wrong model is the one that zeroes.
  --
  -- ⚠️ THE UNALIGNED FORMS ARE AT disp 4, NOT 8, ON PURPOSE.  Eight would still
  -- be 8-byte aligned and could not tell "no alignment rule at all" from "an
  -- 8-byte rule".  0x2004 is aligned to 4 and to nothing more, and both models
  -- execute it — measured on the oracle before this vector was written, in a run
  -- where `pand 0x8(%rbx)` REFUSES and `pand (%rbx)` EXECUTES, so the harness
  -- demonstrably CAN see an alignment refusal.  Both addresses are inside the
  -- watched window (0x1fe0 + 64), checked rather than assumed.
  --
  -- ⚠️ AND TWO OF THE SIX USE %xmm5, for D90's reason: every vector of batch 5
  -- moved xmm1 into xmm0, so a model with FIXED registers was bit-identical to
  -- the real one and the register fields were decoded by nothing.
  , { id := "movhps_load_m", mnemonic := "movhps", asm := "movhps (%rbx), %xmm0"
    , bytes := "0f1603", instr := ⟨.vloadq .hi .ps .x0 { base := some .rbx }, 3⟩ }
  , { id := "movhps_load_unal4", mnemonic := "movhps", asm := "movhps 4(%rbx), %xmm0"
    , bytes := "0f164304"
    , instr := ⟨.vloadq .hi .ps .x0 { base := some .rbx, disp := 4 }, 4⟩ }
  , { id := "movhps_store_m", mnemonic := "movhps", asm := "movhps %xmm0, (%rbx)"
    , bytes := "0f1703", instr := ⟨.vstoreq .hi .ps { base := some .rbx } .x0, 3⟩ }
  , { id := "movhps_store_unal4", mnemonic := "movhps", asm := "movhps %xmm0, 4(%rbx)"
    , bytes := "0f174304"
    , instr := ⟨.vstoreq .hi .ps { base := some .rbx, disp := 4 } .x0, 4⟩ }
  , { id := "movhps_load_x5", mnemonic := "movhps", asm := "movhps (%rbx), %xmm5"
    , bytes := "0f162b", instr := ⟨.vloadq .hi .ps .x5 { base := some .rbx }, 3⟩ }
  , { id := "movhps_store_x5", mnemonic := "movhps", asm := "movhps %xmm5, 8(%rbx)"
    , bytes := "0f176b08"
    , instr := ⟨.vstoreq .hi .ps { base := some .rbx, disp := 8 } .x5, 4⟩ }

  -- ⭐⭐ P2 BATCH 36 — THE REST OF THE HALF-MOVES AND THE TWO CROSS MOVES.
  --
  -- ⛔ EVERY `bytes` BELOW CAME FROM `clang -target x86_64-unknown-linux-gnu`,
  -- disassembled; none was typed.  That is a THIRD independent measurement of
  -- QUEUE 2b's encoding table, and it agreed with both earlier ones exactly.
  --
  -- ⚠️ THE UNALIGNED DISPLACEMENT IS FOUR AND NOT EIGHT, for D119's reason: an
  -- 8-byte displacement is still 8-byte aligned and so cannot tell `no alignment
  -- rule at all` from `an 8-byte rule`.
  --
  -- ⭐ WHAT MAKES THESE VECTORS WITNESSES rather than decoration: `xmmPattern`
  -- gives every register a non-zero value in BOTH halves and fills per register
  -- INDEX, so xmm0 ≠ xmm1 in every pre-state.  A model that zeroes the preserved
  -- half, or that reads the destination's own half instead of the source's,
  -- differs here — on a table that zeroed either half both would score 0 and the
  -- run would report green about a model that destroys half a register.
  , { id := "movlps_load_m", mnemonic := "movlps", asm := "movlps (%rbx), %xmm0"
    , bytes := "0f1203", instr := ⟨.vloadq .lo .ps .x0 { base := some .rbx }, 3⟩ }
  , { id := "movlps_load_unal4", mnemonic := "movlps", asm := "movlps 4(%rbx), %xmm0"
    , bytes := "0f124304"
    , instr := ⟨.vloadq .lo .ps .x0 { base := some .rbx, disp := 4 }, 4⟩ }
  , { id := "movlps_store_m", mnemonic := "movlps", asm := "movlps %xmm0, (%rbx)"
    , bytes := "0f1303", instr := ⟨.vstoreq .lo .ps { base := some .rbx } .x0, 3⟩ }
  , { id := "movlps_store_x5", mnemonic := "movlps", asm := "movlps %xmm5, 8(%rbx)"
    , bytes := "0f136b08"
    , instr := ⟨.vstoreq .lo .ps { base := some .rbx, disp := 8 } .x5, 4⟩ }
  -- ⚠️ THE `pd` SPELLINGS ARE HERE FOR THE ENCODING GATE, NOT FOR THE
  -- DIFFERENTIAL.  They are bit-identical to their `ps` siblings on K, so a
  -- model that decoded `66 0f 12` as `movlps` would score the same on every
  -- case; `check_encodings.py` compares the BYTES, and the `66` is the byte.
  , { id := "movlpd_load_m", mnemonic := "movlpd", asm := "movlpd (%rbx), %xmm0"
    , bytes := "660f1203", instr := ⟨.vloadq .lo .pd .x0 { base := some .rbx }, 4⟩ }
  , { id := "movlpd_store_m", mnemonic := "movlpd", asm := "movlpd %xmm0, (%rbx)"
    , bytes := "660f1303", instr := ⟨.vstoreq .lo .pd { base := some .rbx } .x0, 4⟩ }
  -- ⭐ D358: the %xmm9 twin (see `movss_store_x9`).
  , { id := "movlpd_store_x9", mnemonic := "movlpd", asm := "movlpd %xmm9, (%rbx)"
    , bytes := "66440f130b", instr := ⟨.vstoreq .lo .pd { base := some .rbx } .x9, 5⟩ }
  , { id := "movhpd_load_m", mnemonic := "movhpd", asm := "movhpd (%rbx), %xmm0"
    , bytes := "660f1603", instr := ⟨.vloadq .hi .pd .x0 { base := some .rbx }, 4⟩ }
  , { id := "movhpd_store_m", mnemonic := "movhpd", asm := "movhpd %xmm0, (%rbx)"
    , bytes := "660f1703", instr := ⟨.vstoreq .hi .pd { base := some .rbx } .x0, 4⟩ }
  -- ⭐ THE CROSS MOVES.  Two registers each, and %xmm5 as a second source for
  -- D90's reason: a model with FIXED register fields is bit-identical to the
  -- real one on a table where every vector moves xmm1 into xmm0.
  , { id := "movhlps_x1", mnemonic := "movhlps", asm := "movhlps %xmm1, %xmm0"
    , bytes := "0f12c1", instr := ⟨.vmovhl .lo .x0 .x1, 3⟩ }
  , { id := "movhlps_x5", mnemonic := "movhlps", asm := "movhlps %xmm5, %xmm0"
    , bytes := "0f12c5", instr := ⟨.vmovhl .lo .x0 .x5, 3⟩ }
  , { id := "movlhps_x1", mnemonic := "movlhps", asm := "movlhps %xmm1, %xmm0"
    , bytes := "0f16c1", instr := ⟨.vmovhl .hi .x0 .x1, 3⟩ }
  , { id := "movlhps_x5", mnemonic := "movlhps", asm := "movlhps %xmm5, %xmm0"
    , bytes := "0f16c5", instr := ⟨.vmovhl .hi .x0 .x5, 3⟩ }
  , { id := "movddup_r", mnemonic := "movddup", asm := "movddup %xmm1, %xmm0"
    , bytes := "f20f12c1", instr := ⟨.vddupR .x0 .x1, 4⟩ }
  , { id := "movddup_m", mnemonic := "movddup", asm := "movddup (%rbx), %xmm0"
    , bytes := "f20f1203", instr := ⟨.vddupM .x0 { base := some .rbx }, 4⟩ }
  , { id := "movddup_m8_x5", mnemonic := "movddup", asm := "movddup 8(%rbx), %xmm5"
    , bytes := "f20f126b08"
    , instr := ⟨.vddupM .x5 { base := some .rbx, disp := 8 }, 5⟩ }

  -- ⭐⭐ P2 BATCH 22 — PREFETCHh.  466 instructions (nta 315, t0 151).
  --
  -- ⚠️⚠️ WHAT THESE VECTORS PROVE IS NARROW, AND SAYING SO IS THE POINT.  The form
  -- changes no architectural state, so the differential can witness only that
  -- BOTH models leave every watched register, flag and memory window alone and
  -- advance RIP by the right length.  That is worth having — it is exactly the
  -- claim `prefetch` makes, and a model that read the memory, faulted on it, or
  -- mis-computed the length would break it — but it is NOT evidence about the
  -- hint.  ⛔ NO ARM IS PLANTED FOR THE HINT FIELD: it is architecturally
  -- invisible, so an arm for it could never fire, and an arm no vector can
  -- distinguish is a FALSE ENTRY in the gate's own inventory (D91).  The four
  -- spellings are held apart by `check_encodings.py`, which assembles each `asm`
  -- and compares bytes — the instrument that can actually see a `/reg` field.
  --
  -- ⚠️ Both modelled mnemonics appear because both are roster ROWS and every row
  -- must be exercised by a vector; the two DISPLACEMENTS are what exercise the
  -- length path, which is the part a wrong model can actually get wrong.
  , { id := "prefetchnta_m", mnemonic := "prefetchnta", asm := "prefetchnta (%rbx)"
    , bytes := "0f1803", instr := ⟨.prefetch .nta { base := some .rbx }, 3⟩ }
  , { id := "prefetchnta_d8", mnemonic := "prefetchnta", asm := "prefetchnta 8(%rbx)"
    , bytes := "0f184308"
    , instr := ⟨.prefetch .nta { base := some .rbx, disp := 8 }, 4⟩ }
  , { id := "prefetcht0_m", mnemonic := "prefetcht0", asm := "prefetcht0 (%rbx)"
    , bytes := "0f180b", instr := ⟨.prefetch .t0 { base := some .rbx }, 3⟩ }
  , { id := "prefetcht0_d4", mnemonic := "prefetcht0", asm := "prefetcht0 4(%rbx)"
    , bytes := "0f184b04"
    , instr := ⟨.prefetch .t0 { base := some .rbx, disp := 4 }, 4⟩ }

  -- ⭐⭐ P2 BATCH 23 — PMOVMSKB, the last measured form needing no new vocabulary.
  --
  -- ⚠️ TWO VECTORS AT DIFFERENT REGISTER PAIRS, for D90's reason: a model with
  -- FIXED register fields is bit-identical to the real one whenever every vector
  -- names the same pair, and that is how batch 5 shipped an arm that could not
  -- fire.  `%xmm5 -> %ecx` shares no register with `%xmm1 -> %eax`.
  --
  -- ⚠️ NO r64 VECTOR, and its absence is a MEASUREMENT rather than an omission:
  -- `pmovmskb %xmm1,%rax` assembles to the SAME BYTES as the r32 spelling
  -- (660fd7c1), so a second vector would be the first one under another name —
  -- a duplicate born in agreement, not a second test.
  , { id := "pmovmskb_x1_eax", mnemonic := "pmovmskb", asm := "pmovmskb %xmm1, %eax"
    , bytes := "660fd7c1", instr := ⟨.vmovmsk .b .rax .x1, 4⟩ }
  , { id := "pmovmskb_x5_ecx", mnemonic := "pmovmskb", asm := "pmovmskb %xmm5, %ecx"
    , bytes := "660fd7cd", instr := ⟨.vmovmsk .b .rcx .x5, 4⟩ }

  -- ⭐⭐⭐ P2 BATCH 32 — THE FP COMPARES, the first floating-point vectors here.
  --
  -- ⚠️ WHAT THE PRE-STATES CAN AND CANNOT REACH, MEASURED BEFORE THE RUN rather
  -- than read off the green afterwards.  `xmmPattern` gives register `i` the low
  -- quadword `c ^^^ (i * 0x1111111111111111)`, so xmm0 and xmm1 differ by a FIXED
  -- non-zero XOR in every pre-state.  Over the 60 structured pre-states that
  -- yields, for `comisd %xmm1,%xmm0`, lt 45 · gt 9 · unord 6 —
  -- ⛔ AND `eq` NEVER, IN EITHER FORMAT.  Two operands that always differ cannot
  -- compare equal, so the rule's `eq` branch would have been carried by a
  -- differential that never once entered it, and the run would have reported
  -- full agreement about it ([[feedback-unobserved-regions-report-agreement]]).
  -- ⇒ `comisd_x0_x0` compares a register WITH ITSELF, which forces `eq` on every
  -- non-NaN pre-state and `unord` on the NaN ones.  It is not a duplicate of the
  -- others: it is the only vector here that reaches that arm.
  --
  -- ⛔ AND ONE ARM STAYS UNREACHED, WHICH IS SAID HERE RATHER THAN LEFT QUIET:
  -- `+0 = -0` needs two operands differing ONLY in the sign bit, and no pre-state
  -- produces that — the XOR pattern cannot make one.  That branch is covered by
  -- `fcmp_ieee_binary64`/`fcmp_ieee_binary32` in `Tests/Anchors.lean` (D254), not
  -- by this table, and the two are different evidence.  ⛔ This line cited D140's
  -- "818-case kernel differential" until 2026-09-15; that run was never kept.
  -- ⚠️ AND IT WAS NOT ONE ARM: no register pair below xmm8 presents OPPOSITE signs
  -- either (D253 §3), so every mixed-sign comparison is carried there too.
  --
  -- ⚠️ FOUR MNEMONICS AND TWO REGISTER PAIRS (D90: a model with FIXED register
  -- fields is bit-identical to the real one when every vector names one pair).
  , { id := "comisd_x1_x0", mnemonic := "comisd", asm := "comisd %xmm1, %xmm0"
    , bytes := "660f2fc1", instr := ⟨.vcomis true .q .x0 .x1, 4⟩ }
  , { id := "comiss_x1_x0", mnemonic := "comiss", asm := "comiss %xmm1, %xmm0"
    , bytes := "0f2fc1", instr := ⟨.vcomis true .d .x0 .x1, 3⟩ }
  , { id := "ucomisd_x1_x0", mnemonic := "ucomisd", asm := "ucomisd %xmm1, %xmm0"
    , bytes := "660f2ec1", instr := ⟨.vcomis false .q .x0 .x1, 4⟩ }
  , { id := "ucomiss_x1_x0", mnemonic := "ucomiss", asm := "ucomiss %xmm1, %xmm0"
    , bytes := "0f2ec1", instr := ⟨.vcomis false .d .x0 .x1, 3⟩ }
  -- the `eq` arm, reachable no other way
  , { id := "comisd_x0_x0", mnemonic := "comisd", asm := "comisd %xmm0, %xmm0"
    , bytes := "660f2fc0", instr := ⟨.vcomis true .q .x0 .x0, 4⟩ }
  -- the second register pair, sharing no register with the first
  , { id := "comiss_x5_x3", mnemonic := "comiss", asm := "comiss %xmm5, %xmm3"
    , bytes := "0f2fdd", instr := ⟨.vcomis true .d .x3 .x5, 3⟩ }
  , { id := "ucomisd_x5_x3", mnemonic := "ucomisd", asm := "ucomisd %xmm5, %xmm3"
    , bytes := "660f2edd", instr := ⟨.vcomis false .q .x3 .x5, 4⟩ }
  , { id := "ucomiss_x3_x5", mnemonic := "ucomiss", asm := "ucomiss %xmm3, %xmm5"
    , bytes := "0f2eeb", instr := ⟨.vcomis false .d .x5 .x3, 3⟩ }
  -- ⭐ D357: THE MEMORY SOURCE. ⛔ Not %xmm0: its low quadword IS the quadword at 0x2000 in every
  -- pre-state (D356), so the comparison would read EQUAL in all 88 cases.
  , { id := "comiss_m_x1", mnemonic := "comiss", asm := "comiss (%rbx), %xmm1"
    , bytes := "0f2f0b", instr := ⟨.vcomism true .d .x1 { base := some .rbx }, 3⟩ }
  , { id := "comiss_m_x9", mnemonic := "comiss", asm := "comiss (%rbx), %xmm9"
    , bytes := "440f2f0b", instr := ⟨.vcomism true .d .x9 { base := some .rbx }, 4⟩ }
  , { id := "comisd_m_x1", mnemonic := "comisd", asm := "comisd (%rbx), %xmm1"
    , bytes := "660f2f0b", instr := ⟨.vcomism true .q .x1 { base := some .rbx }, 4⟩ }
  , { id := "comisd_m_x9", mnemonic := "comisd", asm := "comisd (%rbx), %xmm9"
    , bytes := "66440f2f0b", instr := ⟨.vcomism true .q .x9 { base := some .rbx }, 5⟩ }
  , { id := "ucomiss_m_x1", mnemonic := "ucomiss", asm := "ucomiss (%rbx), %xmm1"
    , bytes := "0f2e0b", instr := ⟨.vcomism false .d .x1 { base := some .rbx }, 3⟩ }
  , { id := "ucomiss_m_x9", mnemonic := "ucomiss", asm := "ucomiss (%rbx), %xmm9"
    , bytes := "440f2e0b", instr := ⟨.vcomism false .d .x9 { base := some .rbx }, 4⟩ }
  , { id := "ucomisd_m_x1", mnemonic := "ucomisd", asm := "ucomisd (%rbx), %xmm1"
    , bytes := "660f2e0b", instr := ⟨.vcomism false .q .x1 { base := some .rbx }, 4⟩ }
  , { id := "ucomisd_m_x9", mnemonic := "ucomisd", asm := "ucomisd (%rbx), %xmm9"
    , bytes := "66440f2e0b", instr := ⟨.vcomism false .q .x9 { base := some .rbx }, 5⟩ }

  -- ⭐⭐⭐ P2 BATCH 38 — MIN / MAX (D253).  WHAT EACH VECTOR REACHES WAS COMPUTED
  -- FROM THE 88 PRE-STATES BEFORE ANY WAS WRITTEN, and the table is shaped by it.
  --
  -- ⛔ A REGISTER PAIR FROM x0..x7 NEVER PRESENTS OPPOSITE SIGNS.  `xmmPattern`
  -- makes the XOR of two registers' low quadwords `(i^^^j)` in every nibble, and
  -- the sign is bit 3 of the top nibble, so it differs only when `i^^^j ≥ 8` —
  -- impossible below x8.  Measured: `x1,x0` and `x5,x3` reach same-sign pairs
  -- only, at both formats.  ⇒ the second register pair is `x9,x1` (`i^^^j = 8`),
  -- which reaches opposite signs in all 88 states.
  --
  -- ⭐ THE MEMORY SOURCE IS AT `0x10(%rbx)` = 0x2010, WHICH HOLDS `a ^^^ c`, NOT
  -- `c`.  Against xmm0's low lane (`c`) the XOR is `a` itself — a swept value,
  -- not a nibble pattern — so this is the one vector shape here that reaches two
  -- ZEROS (`c = a = 0x8000…` gives dst −0, src +0: the SOURCE-on-±0 rule), two
  -- NaNs, and NaN against zero.  ⚠️ It reaches the ±0 rule in ONE direction only
  -- (dst −0, src +0), and no vector HERE reaches ±∞ or a signalling NaN; those
  -- are carried by the kernel differential in D253, never pooled with this table.
  , { id := "minsd_x1_x0", mnemonic := "minsd", asm := "minsd %xmm1, %xmm0"
    , bytes := "f20f5dc1", instr := ⟨.vminmax false .q .x0 .x1, 4⟩ }
  , { id := "minss_x1_x0", mnemonic := "minss", asm := "minss %xmm1, %xmm0"
    , bytes := "f30f5dc1", instr := ⟨.vminmax false .d .x0 .x1, 4⟩ }
  , { id := "maxsd_x1_x0", mnemonic := "maxsd", asm := "maxsd %xmm1, %xmm0"
    , bytes := "f20f5fc1", instr := ⟨.vminmax true .q .x0 .x1, 4⟩ }
  , { id := "maxss_x1_x0", mnemonic := "maxss", asm := "maxss %xmm1, %xmm0"
    , bytes := "f30f5fc1", instr := ⟨.vminmax true .d .x0 .x1, 4⟩ }
  -- the second register pair: opposite signs, and REX.B on the source
  , { id := "minsd_x9_x1", mnemonic := "minsd", asm := "minsd %xmm9, %xmm1"
    , bytes := "f2410f5dc9", instr := ⟨.vminmax false .q .x1 .x9, 5⟩ }
  , { id := "maxss_x9_x1", mnemonic := "maxss", asm := "maxss %xmm9, %xmm1"
    , bytes := "f3410f5fc9", instr := ⟨.vminmax true .d .x1 .x9, 5⟩ }
  -- the memory source: zeros, NaN pairs, opposite signs
  , { id := "minsd_m", mnemonic := "minsd", asm := "minsd 0x10(%rbx), %xmm0"
    , bytes := "f20f5d4310", instr := ⟨.vminmaxm false .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  , { id := "minss_m", mnemonic := "minss", asm := "minss 0x10(%rbx), %xmm0"
    , bytes := "f30f5d4310", instr := ⟨.vminmaxm false .d .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  , { id := "maxsd_m", mnemonic := "maxsd", asm := "maxsd 0x10(%rbx), %xmm0"
    , bytes := "f20f5f4310", instr := ⟨.vminmaxm true .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  , { id := "maxss_m", mnemonic := "maxss", asm := "maxss 0x10(%rbx), %xmm0"
    , bytes := "f30f5f4310", instr := ⟨.vminmaxm true .d .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- the packed binary32 pair, at the same three shapes
  , { id := "minps_x1_x0", mnemonic := "minps", asm := "minps %xmm1, %xmm0"
    , bytes := "0f5dc1", instr := ⟨.vbin .minps .x0 .x1, 3⟩ }
  , { id := "maxps_x1_x0", mnemonic := "maxps", asm := "maxps %xmm1, %xmm0"
    , bytes := "0f5fc1", instr := ⟨.vbin .maxps .x0 .x1, 3⟩ }
  , { id := "minps_x9_x1", mnemonic := "minps", asm := "minps %xmm9, %xmm1"
    , bytes := "410f5dc9", instr := ⟨.vbin .minps .x1 .x9, 4⟩ }
  , { id := "minps_m", mnemonic := "minps", asm := "minps 0x10(%rbx), %xmm0"
    , bytes := "0f5d4310", instr := ⟨.vbinm .minps .x0 { base := some .rbx, disp := 0x10 }, 4⟩ }
  , { id := "maxps_m", mnemonic := "maxps", asm := "maxps 0x10(%rbx), %xmm0"
    , bytes := "0f5f4310", instr := ⟨.vbinm .maxps .x0 { base := some .rbx, disp := 0x10 }, 4⟩ }

  -- ⭐⭐⭐ P2 BATCH 39 — THE EXACT WIDENINGS (D258).  THE SOURCES ARE CHOSEN FROM
  -- A REACHABILITY TABLE OVER EVERY REGISTER AND EVERY MEMORY OFFSET OF THE 88
  -- PRE-STATES, and by one constraint that is not about x86 at all:
  --
  -- ⛔⛔ x86isa's `cvtss2sd` AT A ±0 SOURCE IS AN ACL2 GUARD VIOLATION
  -- (`RTL::SSE-POST-COMP` requires a non-zero rational, D98), AND INSIDE
  -- `x86l-run-all` IT ABORTS THE WHOLE RUN — every case after it is never
  -- executed (driven 2026-09-16 on a three-case file, in both orders).  So every
  -- `cvtss2sd` source below is NON-ZERO IN ALL 88 STATES: x1, x9, and the
  -- unaligned offsets.  `(%rbx)`, `0x10(%rbx)`, x0, x5, x10 and x15 all reach a
  -- zero and would have truncated the run.  ±0 is carried by the kernel
  -- differential in D258, where the oracle cannot go.
  --
  -- ⭐ A SCALAR OPERAND HAS NO ALIGNMENT RULE, so any offset in the window is a
  -- source: `-0x3(%rbx)` holds a SIGNALLING NaN in 28 of 88 states and
  -- `0xe(%rbx)` a denormal in 36 (three of them negative) and a quiet NaN in 21.
  -- Nothing reaches ±∞.
  , { id := "cvtss2sd_x1_x0", mnemonic := "cvtss2sd", asm := "cvtss2sd %xmm1, %xmm0"
    , bytes := "f30f5ac1", instr := ⟨.vcvtss2sd .x0 .x1, 4⟩ }
  -- REX.B on the source; x9 is non-zero and of either sign in every state
  , { id := "cvtss2sd_x9_x1", mnemonic := "cvtss2sd", asm := "cvtss2sd %xmm9, %xmm1"
    , bytes := "f3410f5ac9", instr := ⟨.vcvtss2sd .x1 .x9, 5⟩ }
  -- one register as both operands: the low lane is read before it is replaced
  , { id := "cvtss2sd_x1_x1", mnemonic := "cvtss2sd", asm := "cvtss2sd %xmm1, %xmm1"
    , bytes := "f30f5ac9", instr := ⟨.vcvtss2sd .x1 .x1, 4⟩ }
  -- the signalling NaNs (28 of 88)
  , { id := "cvtss2sd_mN3", mnemonic := "cvtss2sd", asm := "cvtss2sd -0x3(%rbx), %xmm0"
    , bytes := "f30f5a43fd", instr := ⟨.vcvtss2sdm .x0 { base := some .rbx, disp := -3 }, 5⟩ }
  -- the denormals (36 of 88) and quiet NaNs with varied payloads (21 of 88)
  , { id := "cvtss2sd_mE", mnemonic := "cvtss2sd", asm := "cvtss2sd 0xe(%rbx), %xmm0"
    , bytes := "f30f5a430e", instr := ⟨.vcvtss2sdm .x0 { base := some .rbx, disp := 0xe }, 5⟩ }
  -- ⚠️ THE INT32 SOURCES MAY BE ZERO: `cvtsi2sd` takes another path through
  -- x86isa (`sse-cvt-int-to-fp`) and a zero source executes (driven, same file).
  -- `%ecx` reaches zero 14 · INT32_MIN 3 · negative 23 · positive 48; its upper
  -- half differs from the sign extension in 40 states, which is what refutes a
  -- model that converts the whole register.  `%edx` is negative in 57.
  , { id := "cvtsi2sdl_ecx_x0", mnemonic := "cvtsi2sdl", asm := "cvtsi2sdl %ecx, %xmm0"
    , bytes := "f20f2ac1", instr := ⟨.vcvtsi2 true false .x0 .rcx, 4⟩ }
  , { id := "cvtsi2sdl_edx_x0", mnemonic := "cvtsi2sdl", asm := "cvtsi2sdl %edx, %xmm0"
    , bytes := "f20f2ac2", instr := ⟨.vcvtsi2 true false .x0 .rdx, 4⟩ }
  -- REX.R on the destination
  , { id := "cvtsi2sdl_ecx_x9", mnemonic := "cvtsi2sdl", asm := "cvtsi2sdl %ecx, %xmm9"
    , bytes := "f2440f2ac9", instr := ⟨.vcvtsi2 true false .x9 .rcx, 5⟩ }
  -- the memory source at two offsets (negative in 26 and 38 states)
  , { id := "cvtsi2sdl_m", mnemonic := "cvtsi2sdl", asm := "cvtsi2sdl (%rbx), %xmm0"
    , bytes := "f20f2a03", instr := ⟨.vcvtsi2m true false .x0 { base := some .rbx }, 4⟩ }
  , { id := "cvtsi2sdl_mN3", mnemonic := "cvtsi2sdl", asm := "cvtsi2sdl -0x3(%rbx), %xmm0"
    , bytes := "f20f2a43fd", instr := ⟨.vcvtsi2m true false .x0 { base := some .rbx, disp := -3 }, 5⟩ }
  -- ⭐⭐⭐ B4's THREE REMAINING PAIRINGS.  The fold made them STATABLE and claimed
  -- no coverage for them, because no vector spelled them; these are that claim.
  --
  -- ⚠️ EVERY ENCODING BELOW WAS MEASURED, NOT DERIVED — `clang -target
  -- x86_64-linux-gnu` then `objdump -d`, with the three LANDED bytes above used as
  -- the control that the method reads the same language this file does.  The rule
  -- is (F2|F3)(REX.W?)(0f 2a)(modrm), and REX.W sits AFTER the mandatory prefix.
  -- `scripts/check_encodings.py` re-drives all of it from each `asm` string.
  --
  -- ⭐ WHY `%rcx` IS THE WIDE SOURCE: this file already records that `%ecx`'s upper
  -- half differs from the sign extension of its lower in 40 of the 88 states.  That
  -- is the population separating `cvt converts the whole 64-bit source register`
  -- (correct at `wide`) from `cvt ignores REX.W` (wrong at `wide`) — so the two
  -- REX.W arms are distinguishable here, which is the whole reason to spell it.
  --
  -- ⚠️ `-0x1e(%rbx)` IS REUSED DELIBERATELY: it is the offset `cvttsd2si_mN1e_rax`
  -- already reads EIGHT bytes from, so a wide memory read is known to land inside
  -- the window rather than hoped to.
  , { id := "cvtsi2sdq_rcx_x0", mnemonic := "cvtsi2sdq", asm := "cvtsi2sdq %rcx, %xmm0"
    , bytes := "f2480f2ac1", instr := ⟨.vcvtsi2 true true .x0 .rcx, 5⟩ }
  , { id := "cvtsi2sdq_mN1e", mnemonic := "cvtsi2sdq", asm := "cvtsi2sdq -0x1e(%rbx), %xmm0"
    , bytes := "f2480f2a43e2", instr := ⟨.vcvtsi2m true true .x0 { base := some .rbx, disp := -0x1e }, 6⟩ }
  -- dbl=FALSE: the destination lane is 32 bits and everything above bit 31 is KEPT,
  -- which is the geometry no landed vector exercises at all.
  , { id := "cvtsi2ssl_ecx_x0", mnemonic := "cvtsi2ssl", asm := "cvtsi2ssl %ecx, %xmm0"
    , bytes := "f30f2ac1", instr := ⟨.vcvtsi2 false false .x0 .rcx, 4⟩ }
  , { id := "cvtsi2ssl_m", mnemonic := "cvtsi2ssl", asm := "cvtsi2ssl (%rbx), %xmm0"
    , bytes := "f30f2a03", instr := ⟨.vcvtsi2m false false .x0 { base := some .rbx }, 4⟩ }
  , { id := "cvtsi2ssq_rcx_x0", mnemonic := "cvtsi2ssq", asm := "cvtsi2ssq %rcx, %xmm0"
    , bytes := "f3480f2ac1", instr := ⟨.vcvtsi2 false true .x0 .rcx, 5⟩ }
  , { id := "cvtsi2ssq_mN1e", mnemonic := "cvtsi2ssq", asm := "cvtsi2ssq -0x1e(%rbx), %xmm0"
    , bytes := "f3480f2a43e2", instr := ⟨.vcvtsi2m false true .x0 { base := some .rbx, disp := -0x1e }, 6⟩ }

  -- ⭐⭐⭐ P2 BATCH 40 — SUB-GROUP A′, THE TRUNCATIONS (D261).  The sources come
  -- from a reachability table over every register and every memory offset of the
  -- 88 pre-states, classed by each source's truncation at both widths:
  --
  -- ⛔ NO SOURCE ANYWHERE REACHES THE RANGE BOUNDARY (a result of INT_MIN or
  -- INT_MAX), and a NON-ZERO in-range binary64 result is reached in 3 states of
  -- one register.  The random lanes are fractions (→ 0) or out of range (→ the
  -- indefinite).  So those two rules are carried by the kernel differential in
  -- D261, and the binary64 vectors below test the indefinite and the zero.
  -- ✅ x86isa truncates at EVERY source, zeros included (driven on thirteen
  -- special cases, 2026-09-16), unlike its `cvtss2sd` (D258 §2), so no source
  -- here had to be chosen to avoid one.
  --
  -- binary32: `xmm4` and `xmm12` are in range in 55 states each, with a fraction
  -- ≥ ½ in 6 and 5 (a rounding model differs there) and a negative fraction in 3
  -- and 5 (a flooring model differs there)
  , { id := "cvttss2si_x4_eax", mnemonic := "cvttss2si", asm := "cvttss2si %xmm4, %eax"
    , bytes := "f30f2cc4", instr := ⟨.vcvtt2si false false .rax .x4, 4⟩ }
  -- REX.B on the source, and a 32-bit destination whose upper half the write must clear
  , { id := "cvttss2si_x12_ecx", mnemonic := "cvttss2si", asm := "cvttss2si %xmm12, %ecx"
    , bytes := "f3410f2ccc", instr := ⟨.vcvtt2si false false .rcx .x12, 5⟩ }
  -- quiet and signalling NaNs (15 of 88) and zeros
  , { id := "cvttss2si_x0_eax", mnemonic := "cvttss2si", asm := "cvttss2si %xmm0, %eax"
    , bytes := "f30f2cc0", instr := ⟨.vcvtt2si false false .rax .x0, 4⟩ }
  -- REX.W: in range in 19 states, 16 of them past what an int32 holds
  , { id := "cvttss2si_x3_rax", mnemonic := "cvttss2si", asm := "cvttss2si %xmm3, %rax"
    , bytes := "f3480f2cc3", instr := ⟨.vcvtt2si false true .rax .x3, 5⟩ }
  -- REX.W + REX.R: in range in 56 states, 55 of them past what an int32 holds
  , { id := "cvttss2si_x5_r9", mnemonic := "cvttss2si", asm := "cvttss2si %xmm5, %r9"
    , bytes := "f34c0f2ccd", instr := ⟨.vcvtt2si false true .r9 .x5, 5⟩ }
  -- the memory source, at both widths (NaN in 21 states each)
  , { id := "cvttss2si_m10_rax", mnemonic := "cvttss2si", asm := "cvttss2si 0x10(%rbx), %rax"
    , bytes := "f3480f2c4310", instr := ⟨.vcvtt2sim false true .rax { base := some .rbx, disp := 0x10 }, 6⟩ }
  , { id := "cvttss2si_mN1a_eax", mnemonic := "cvttss2si", asm := "cvttss2si -0x1a(%rbx), %eax"
    , bytes := "f30f2c43e6", instr := ⟨.vcvtt2sim false false .rax { base := some .rbx, disp := -0x1a }, 5⟩ }
  -- binary64: NaN in 9, out of range in 11 (both signs), zero in 68
  , { id := "cvttsd2si_x0_eax", mnemonic := "cvttsd2si", asm := "cvttsd2si %xmm0, %eax"
    , bytes := "f20f2cc0", instr := ⟨.vcvtt2si true false .rax .x0, 4⟩ }
  -- REX.W: the only register in range anywhere (3 states), out of range in 17
  , { id := "cvttsd2si_x3_rax", mnemonic := "cvttsd2si", asm := "cvttsd2si %xmm3, %rax"
    , bytes := "f2480f2cc3", instr := ⟨.vcvtt2si true true .rax .x3, 5⟩ }
  -- REX.R on a 32-bit destination: positive and out of range in 60 states
  , { id := "cvttsd2si_x5_r10d", mnemonic := "cvttsd2si", asm := "cvttsd2si %xmm5, %r10d"
    , bytes := "f2440f2cd5", instr := ⟨.vcvtt2si true false .r10 .x5, 5⟩ }
  -- REX.W + REX.B
  , { id := "cvttsd2si_x9_rdx", mnemonic := "cvttsd2si", asm := "cvttsd2si %xmm9, %rdx"
    , bytes := "f2490f2cd1", instr := ⟨.vcvtt2si true true .rdx .x9, 5⟩ }
  -- the memory source, at both widths (NaN in 21 and 15 states)
  , { id := "cvttsd2si_mN1e_rax", mnemonic := "cvttsd2si", asm := "cvttsd2si -0x1e(%rbx), %rax"
    , bytes := "f2480f2c43e2", instr := ⟨.vcvtt2sim true true .rax { base := some .rbx, disp := -0x1e }, 6⟩ }
  , { id := "cvttsd2si_mN1d_eax", mnemonic := "cvttsd2si", asm := "cvttsd2si -0x1d(%rbx), %eax"
    , bytes := "f20f2c43e3", instr := ⟨.vcvtt2sim true false .rax { base := some .rbx, disp := -0x1d }, 5⟩ }

  -- ⭐⭐⭐ SUB-GROUP B1 — MULSS / MULSD, THE FIRST ROUNDING RULE (D268).  WHAT EACH
  -- VECTOR REACHES WAS COMPUTED FROM THE 88 PRE-STATES FIRST, by `hwprobe/mk_rows.py`'s
  -- multiply rule over every register pair and every offset in the window, and the
  -- table is the smallest set writing xmm0 that covers what any such vector reaches.
  -- RC is `i mod 4` (`mxcsrFor`), so every vector meets all four modes.
  --
  -- ⭐ THE RANDOM LANES DO THE ROUNDING WORK.  Their exponents are spread, so a product
  -- overflows, underflows or rounds in most states: `x1,x0` is inexact in 68 of 88 at
  -- binary64, tiny (UE) in 52, and a mode other than nearest moves the value in 22.
  -- ⛔ NOTHING HERE REACHES ±∞ (so ∞ × 0, and the indefinite's sign, never meet a
  -- vector), and NO STATE SEPARATES TININESS BEFORE ROUNDING FROM AFTER.  Both are
  -- kernel pins in `Tests/Anchors.lean`.  A carry out of an inexact significand is
  -- reached by no vector writing xmm0 either.
  --
  -- binary64
  , { id := "mulsd_x1_x0", mnemonic := "mulsd", asm := "mulsd %xmm1, %xmm0"
    , bytes := "f20f59c1", instr := ⟨.varith .mul .q .x0 .x1, 4⟩ }
  -- REX.B on the source, and opposite signs in all 88 states (`i^^^j = 8`)
  , { id := "mulsd_x8_x0", mnemonic := "mulsd", asm := "mulsd %xmm8, %xmm0"
    , bytes := "f2410f59c0", instr := ⟨.varith .mul .q .x0 .x8, 5⟩ }
  -- zeros, NaN pairs with different payloads (4), overflow to ∞ at nearest
  , { id := "mulsd_m10", mnemonic := "mulsd", asm := "mulsd 0x10(%rbx), %xmm0"
    , bytes := "f20f594310", instr := ⟨.varithm .mul .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- an unaligned source: the one binary64 signalling NaN (IE), and a QNaN beside a denormal
  , { id := "mulsd_m0a", mnemonic := "mulsd", asm := "mulsd 0xa(%rbx), %xmm0"
    , bytes := "f20f59430a", instr := ⟨.varithm .mul .q .x0 { base := some .rbx, disp := 0xa }, 5⟩ }
  -- an exact tie, and overflow in 10 states (at round-up among them)
  , { id := "mulsd_m18", mnemonic := "mulsd", asm := "mulsd 0x18(%rbx), %xmm0"
    , bytes := "f20f594318", instr := ⟨.varithm .mul .q .x0 { base := some .rbx, disp := 0x18 }, 5⟩ }
  -- binary32
  , { id := "mulss_x1_x0", mnemonic := "mulss", asm := "mulss %xmm1, %xmm0"
    , bytes := "f30f59c1", instr := ⟨.varith .mul .d .x0 .x1, 4⟩ }
  , { id := "mulss_x8_x0", mnemonic := "mulss", asm := "mulss %xmm8, %xmm0"
    , bytes := "f3410f59c0", instr := ⟨.varith .mul .d .x0 .x8, 5⟩ }
  -- zeros, NaN pairs, overflow to ∞
  , { id := "mulss_m13", mnemonic := "mulss", asm := "mulss 0x13(%rbx), %xmm0"
    , bytes := "f30f594313", instr := ⟨.varithm .mul .d .x0 { base := some .rbx, disp := 0x13 }, 5⟩ }
  -- signalling NaNs (IE in 22 states), beside a normal, a QNaN, a zero and a denormal
  , { id := "mulss_m0d", mnemonic := "mulss", asm := "mulss 0xd(%rbx), %xmm0"
    , bytes := "f30f59430d", instr := ⟨.varithm .mul .d .x0 { base := some .rbx, disp := 0xd }, 5⟩ }
  -- an exact tie, and overflow at nearest and at round-up
  , { id := "mulss_m18", mnemonic := "mulss", asm := "mulss 0x18(%rbx), %xmm0"
    , bytes := "f30f594318", instr := ⟨.varithm .mul .d .x0 { base := some .rbx, disp := 0x18 }, 5⟩ }
  -- an EXACT subnormal result (3 states): tiny, and no UE, because nothing was lost
  , { id := "mulss_m05", mnemonic := "mulss", asm := "mulss 0x5(%rbx), %xmm0"
    , bytes := "f30f594305", instr := ⟨.varithm .mul .d .x0 { base := some .rbx, disp := 0x5 }, 5⟩ }
  -- ⭐⭐⭐ SUB-GROUP B2 — ADDS?/SUBS?/DIVS? (D271).  CHOSEN BY B1's RULE (D268 §2), UNCHANGED:
  -- what each candidate reaches was computed from the 88 pre-states by `hwprobe/mk_rows.py`'s
  -- `arith` rule over every register pair and every offset in the window, and each form's rows
  -- are the greedy cover over candidates writing xmm0, starting from `x1,x0`.  29 vectors.
  -- ⭐ REACHED HERE AND BY NO EARLIER FORM: x/0 (ZE), 0/0, a DENORMAL DIVIDEND OVER ZERO (ZE and
  -- NOT DE — ZE-BEFORE-DE, which D269 read on two processors), and cancellation to -0 at
  -- round-down.  ⛔ NOTHING HERE REACHES ±∞ (so ∞ - ∞, x/∞ and DE-WITH-INF never meet a vector),
  -- a binary64 SNaN beside a normal or a QNaN, or `addss` cancellation at round-up: those are
  -- kernel pins in `Tests/Anchors.lean`.
  -- the random lanes: inexact in every mode, and a mode other than nearest moves the value
  , { id := "addsd_x1_x0", mnemonic := "addsd", asm := "addsd %xmm1, %xmm0"
    , bytes := "f20f58c1", instr := ⟨.varith .add .q .x0 .x1, 4⟩ }
  -- zeros of both signs, x + (-x) = +0 at nearest (cancellation), NaN pairs with different payloads
  , { id := "addsd_m10", mnemonic := "addsd", asm := "addsd 0x10(%rbx), %xmm0"
    , bytes := "f20f584310", instr := ⟨.varithm .add .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- the binary64 signalling NaN (IE), a QNaN beside a denormal, and an exact tie
  , { id := "addsd_m0a", mnemonic := "addsd", asm := "addsd 0xa(%rbx), %xmm0"
    , bytes := "f20f58430a", instr := ⟨.varithm .add .q .x0 { base := some .rbx, disp := 0xa }, 5⟩ }
  -- a carry out of the rounded significand
  , { id := "addsd_mN17", mnemonic := "addsd", asm := "addsd -0x17(%rbx), %xmm0"
    , bytes := "f20f5843e9", instr := ⟨.varithm .add .q .x0 { base := some .rbx, disp := -0x17 }, 5⟩ }
  -- the random lanes
  , { id := "subsd_x1_x0", mnemonic := "subsd", asm := "subsd %xmm1, %xmm0"
    , bytes := "f20f5cc1", instr := ⟨.varith .sub .q .x0 .x1, 4⟩ }
  -- zeros, x - x = +0 at nearest, NaN pairs
  , { id := "subsd_m10", mnemonic := "subsd", asm := "subsd 0x10(%rbx), %xmm0"
    , bytes := "f20f5c4310", instr := ⟨.varithm .sub .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- x - x at round-down (-0), round-up and toward zero: cancellation's sign in every mode
  , { id := "subsd_mN18", mnemonic := "subsd", asm := "subsd -0x18(%rbx), %xmm0"
    , bytes := "f20f5c43e8", instr := ⟨.varithm .sub .q .x0 { base := some .rbx, disp := -0x18 }, 5⟩ }
  -- the signalling NaN (IE), a QNaN beside a denormal
  , { id := "subsd_m0a", mnemonic := "subsd", asm := "subsd 0xa(%rbx), %xmm0"
    , bytes := "f20f5c430a", instr := ⟨.varithm .sub .q .x0 { base := some .rbx, disp := 0xa }, 5⟩ }
  -- a carry out of the rounded significand
  , { id := "subsd_m11", mnemonic := "subsd", asm := "subsd 0x11(%rbx), %xmm0"
    , bytes := "f20f5c4311", instr := ⟨.varithm .sub .q .x0 { base := some .rbx, disp := 0x11 }, 5⟩ }
  -- an exact tie
  , { id := "subsd_m0c", mnemonic := "subsd", asm := "subsd 0xc(%rbx), %xmm0"
    , bytes := "f20f5c430c", instr := ⟨.varithm .sub .q .x0 { base := some .rbx, disp := 0xc }, 5⟩ }
  -- the random lanes: overflow, tiny (UE) and inexact quotients
  , { id := "divsd_x1_x0", mnemonic := "divsd", asm := "divsd %xmm1, %xmm0"
    , bytes := "f20f5ec1", instr := ⟨.varith .div .q .x0 .x1, 4⟩ }
  -- x/0 (ZE), 0/0 (IE, the indefinite), a denormal over zero (ZE and NOT DE), overflow, NaN pairs
  , { id := "divsd_m10", mnemonic := "divsd", asm := "divsd 0x10(%rbx), %xmm0"
    , bytes := "f20f5e4310", instr := ⟨.varithm .div .q .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- overflow to the largest finite value (toward zero and away), REX.B on the source
  , { id := "divsd_x13_x0", mnemonic := "divsd", asm := "divsd %xmm13, %xmm0"
    , bytes := "f2410f5ec5", instr := ⟨.varith .div .q .x0 .x13, 5⟩ }
  -- the signalling NaN beside a denormal, a QNaN beside a denormal
  , { id := "divsd_m0a", mnemonic := "divsd", asm := "divsd 0xa(%rbx), %xmm0"
    , bytes := "f20f5e430a", instr := ⟨.varithm .div .q .x0 { base := some .rbx, disp := 0xa }, 5⟩ }
  -- the random lanes
  , { id := "addss_x1_x0", mnemonic := "addss", asm := "addss %xmm1, %xmm0"
    , bytes := "f30f58c1", instr := ⟨.varith .add .d .x0 .x1, 4⟩ }
  -- zeros, cancellation at nearest, NaN pairs
  , { id := "addss_m10", mnemonic := "addss", asm := "addss 0x10(%rbx), %xmm0"
    , bytes := "f30f584310", instr := ⟨.varithm .add .d .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- signalling NaNs (IE) beside a normal, a QNaN, a zero and a denormal
  , { id := "addss_m0d", mnemonic := "addss", asm := "addss 0xd(%rbx), %xmm0"
    , bytes := "f30f58430d", instr := ⟨.varithm .add .d .x0 { base := some .rbx, disp := 0xd }, 5⟩ }
  -- a QNaN beside a denormal, and a carry out of the rounded significand
  , { id := "addss_mN17", mnemonic := "addss", asm := "addss -0x17(%rbx), %xmm0"
    , bytes := "f30f5843e9", instr := ⟨.varithm .add .d .x0 { base := some .rbx, disp := -0x17 }, 5⟩ }
  -- an exact tie
  , { id := "addss_mN1a", mnemonic := "addss", asm := "addss -0x1a(%rbx), %xmm0"
    , bytes := "f30f5843e6", instr := ⟨.varithm .add .d .x0 { base := some .rbx, disp := -0x1a }, 5⟩ }
  -- the random lanes
  , { id := "subss_x1_x0", mnemonic := "subss", asm := "subss %xmm1, %xmm0"
    , bytes := "f30f5cc1", instr := ⟨.varith .sub .d .x0 .x1, 4⟩ }
  -- zeros, x - x at nearest, round-up and toward zero, NaN pairs
  , { id := "subss_m14", mnemonic := "subss", asm := "subss 0x14(%rbx), %xmm0"
    , bytes := "f30f5c4314", instr := ⟨.varithm .sub .d .x0 { base := some .rbx, disp := 0x14 }, 5⟩ }
  -- signalling NaNs (IE)
  , { id := "subss_m0d", mnemonic := "subss", asm := "subss 0xd(%rbx), %xmm0"
    , bytes := "f30f5c430d", instr := ⟨.varithm .sub .d .x0 { base := some .rbx, disp := 0xd }, 5⟩ }
  -- x - x at round-down (-0), and a QNaN beside a denormal
  , { id := "subss_mN16", mnemonic := "subss", asm := "subss -0x16(%rbx), %xmm0"
    , bytes := "f30f5c43ea", instr := ⟨.varithm .sub .d .x0 { base := some .rbx, disp := -0x16 }, 5⟩ }
  -- an exact tie
  , { id := "subss_mN1b", mnemonic := "subss", asm := "subss -0x1b(%rbx), %xmm0"
    , bytes := "f30f5c43e5", instr := ⟨.varithm .sub .d .x0 { base := some .rbx, disp := -0x1b }, 5⟩ }
  -- a carry out of the rounded significand
  , { id := "subss_m15", mnemonic := "subss", asm := "subss 0x15(%rbx), %xmm0"
    , bytes := "f30f5c4315", instr := ⟨.varithm .sub .d .x0 { base := some .rbx, disp := 0x15 }, 5⟩ }
  -- the random lanes
  , { id := "divss_x1_x0", mnemonic := "divss", asm := "divss %xmm1, %xmm0"
    , bytes := "f30f5ec1", instr := ⟨.varith .div .d .x0 .x1, 4⟩ }
  -- x/0, 0/0, a denormal over zero (ZE and NOT DE), overflow, underflow, NaN pairs
  , { id := "divss_m12", mnemonic := "divss", asm := "divss 0x12(%rbx), %xmm0"
    , bytes := "f30f5e4312", instr := ⟨.varithm .div .d .x0 { base := some .rbx, disp := 0x12 }, 5⟩ }
  -- signalling NaNs (IE)
  , { id := "divss_m0d", mnemonic := "divss", asm := "divss 0xd(%rbx), %xmm0"
    , bytes := "f30f5e430d", instr := ⟨.varithm .div .d .x0 { base := some .rbx, disp := 0xd }, 5⟩ }
  -- overflow to infinity at nearest, round-down and round-up, REX.B on the source
  , { id := "divss_x13_x0", mnemonic := "divss", asm := "divss %xmm13, %xmm0"
    , bytes := "f3410f5ec5", instr := ⟨.varith .div .d .x0 .x13, 5⟩ }
  -- ⭐⭐⭐ SUB-GROUP B3 (D273) — CVTSD2SS, the first conversion that rounds under MXCSR.RC.
  -- Three vectors, chosen by B1's greedy dst-xmm0 cover over the 88 pre-states, classified
  -- by `hwprobe/mk_rows.py`'s `cvtsd2ss` and never by the model.  Every source is NON-ZERO
  -- in all 88: x86isa aborts the whole run at a ±0 source (D258 §2, D272 §3).
  -- ties at every mode, overflow in every mode, tiny and underflow-to-zero results, DE
  , { id := "cvtsd2ss_x1_x0", mnemonic := "cvtsd2ss", asm := "cvtsd2ss %xmm1, %xmm0"
    , bytes := "f20f5ac1", instr := ⟨.vcvtsd2ss .x0 .x1, 4⟩ }
  -- quiet and signalling NaNs (IE), negative NaN payloads the narrowing truncates
  , { id := "cvtsd2ss_m0a", mnemonic := "cvtsd2ss", asm := "cvtsd2ss 0xa(%rbx), %xmm0"
    , bytes := "f20f5a430a", instr := ⟨.vcvtsd2ssm .x0 { base := some .rbx, disp := 0xa }, 5⟩ }
  -- exact normal and exact subnormal results (no PE, no UE)
  , { id := "cvtsd2ss_m01", mnemonic := "cvtsd2ss", asm := "cvtsd2ss 0x1(%rbx), %xmm0"
    , bytes := "f20f5a4301", instr := ⟨.vcvtsd2ssm .x0 { base := some .rbx, disp := 0x1 }, 5⟩ }

  -- ⭐⭐⭐ SUB-GROUP B5 — THE PACKED ARITHMETIC (D282, D283): mulps/mulpd, addps/addpd, subps/subpd, divps/divpd.
  -- CHOSEN BY A REACH CENSUS OVER THE 88 PRE-STATES, not by hand: per mnemonic, a greedy cover of every flag the
  -- candidates reach, BOTH wrong models D281 names being VISIBLE (flags from lane 0 alone; DE suppressed across lanes
  -- by a NaN in another), MXCSR.RC mattering, one aligned m128 source and one REX.B source.  ⛔ EVERY SOURCE HERE
  -- REACHES NO INDEFINITE: x86isa's has no sign bit (D265) and `knownDivergences`' pair form excuses a LOW lane only,
  -- so a packed indefinite in lanes 1-3 is inexpressible there.  `divps` pays for it: its only indefinite-free
  -- source is `m-16`, so its IE, UE and ZE stay on D281's pins.  Every m128 address is 16-byte aligned: x86isa does
  -- not implement the alignment check (D91), so a misaligned vector would disagree by construction.
  -- `reach:` is the census line for the vector below it: flags reached over the 88 states, and in how many states
  -- each wrong model would differ (lane0, gDE) and the rounding mode matters (rcSens).
  -- reach: flags=DOUP lane0=62 gDE=49 rcSens=62 indef=0
  , { id := "mulps_x15_x0", mnemonic := "mulps", asm := "mulps %xmm15, %xmm0"
    , bytes := "410f59c7", instr := ⟨.vparith .mul false .x0 .x15, 4⟩ }
  -- reach: flags=IDOUP lane0=58 gDE=16 rcSens=64 indef=0
  , { id := "mulps_x7_x0", mnemonic := "mulps", asm := "mulps %xmm7, %xmm0"
    , bytes := "0f59c7", instr := ⟨.vparith .mul false .x0 .x7, 3⟩ }
  -- reach: flags=DOUP lane0=34 gDE=7 rcSens=56 indef=0
  , { id := "mulps_m10", mnemonic := "mulps", asm := "mulps 0x10(%rbx), %xmm0"
    , bytes := "0f594310", instr := ⟨.vparithm .mul false .x0 { base := some .rbx, disp := 0x10 }, 4⟩ }
  -- reach: flags=DOUP lane0=61 gDE=51 rcSens=69 indef=0
  , { id := "mulpd_x15_x0", mnemonic := "mulpd", asm := "mulpd %xmm15, %xmm0"
    , bytes := "66410f59c7", instr := ⟨.vparith .mul true .x0 .x15, 5⟩ }
  -- reach: flags=DOUP lane0=43 gDE=2 rcSens=63 indef=0
  , { id := "mulpd_mN20", mnemonic := "mulpd", asm := "mulpd -0x20(%rbx), %xmm0"
    , bytes := "660f5943e0", instr := ⟨.vparithm .mul true .x0 { base := some .rbx, disp := -32 }, 5⟩ }
  -- reach: flags=DP lane0=56 gDE=49 rcSens=29 indef=0
  , { id := "addps_x15_x0", mnemonic := "addps", asm := "addps %xmm15, %xmm0"
    , bytes := "410f58c7", instr := ⟨.vparith .add false .x0 .x15, 4⟩ }
  -- reach: flags=DP lane0=60 gDE=9 rcSens=59 indef=0
  , { id := "addps_m0", mnemonic := "addps", asm := "addps (%rbx), %xmm0"
    , bytes := "0f5803", instr := ⟨.vparithm .add false .x0 { base := some .rbx }, 3⟩ }
  -- reach: flags=IDP lane0=26 gDE=16 rcSens=60 indef=0
  , { id := "addps_x7_x0", mnemonic := "addps", asm := "addps %xmm7, %xmm0"
    , bytes := "0f58c7", instr := ⟨.vparith .add false .x0 .x7, 3⟩ }
  -- reach: flags=DP lane0=57 gDE=51 rcSens=29 indef=0
  , { id := "addpd_x15_x0", mnemonic := "addpd", asm := "addpd %xmm15, %xmm0"
    , bytes := "66410f58c7", instr := ⟨.vparith .add true .x0 .x15, 5⟩ }
  -- reach: flags=DP lane0=68 gDE=5 rcSens=68 indef=0
  , { id := "addpd_m0", mnemonic := "addpd", asm := "addpd (%rbx), %xmm0"
    , bytes := "660f5803", instr := ⟨.vparithm .add true .x0 { base := some .rbx }, 4⟩ }
  -- reach: flags=DP lane0=52 gDE=49 rcSens=77 indef=0
  , { id := "subps_x15_x0", mnemonic := "subps", asm := "subps %xmm15, %xmm0"
    , bytes := "410f5cc7", instr := ⟨.vparith .sub false .x0 .x15, 4⟩ }
  -- reach: flags=DP lane0=60 gDE=9 rcSens=82 indef=0
  , { id := "subps_m0", mnemonic := "subps", asm := "subps (%rbx), %xmm0"
    , bytes := "0f5c03", instr := ⟨.vparithm .sub false .x0 { base := some .rbx }, 3⟩ }
  -- reach: flags=IDP lane0=25 gDE=16 rcSens=80 indef=0
  , { id := "subps_x2_x0", mnemonic := "subps", asm := "subps %xmm2, %xmm0"
    , bytes := "0f5cc2", instr := ⟨.vparith .sub false .x0 .x2, 3⟩ }
  -- reach: flags=DP lane0=53 gDE=51 rcSens=25 indef=0
  , { id := "subpd_x15_x0", mnemonic := "subpd", asm := "subpd %xmm15, %xmm0"
    , bytes := "66410f5cc7", instr := ⟨.vparith .sub true .x0 .x15, 5⟩ }
  -- reach: flags=DP lane0=68 gDE=5 rcSens=82 indef=0
  , { id := "subpd_m0", mnemonic := "subpd", asm := "subpd (%rbx), %xmm0"
    , bytes := "660f5c03", instr := ⟨.vparithm .sub true .x0 { base := some .rbx }, 4⟩ }
  -- reach: flags=DOP lane0=13 gDE=9 rcSens=68 indef=0
  , { id := "divps_mN10", mnemonic := "divps", asm := "divps -0x10(%rbx), %xmm0"
    , bytes := "0f5e43f0", instr := ⟨.vparithm .div false .x0 { base := some .rbx, disp := -16 }, 4⟩ }
  -- reach: flags=DOUP lane0=57 gDE=51 rcSens=63 indef=0
  , { id := "divpd_x15_x0", mnemonic := "divpd", asm := "divpd %xmm15, %xmm0"
    , bytes := "66410f5ec7", instr := ⟨.vparith .div true .x0 .x15, 5⟩ }
  -- reach: flags=DZOUP lane0=19 gDE=10 rcSens=73 indef=0
  , { id := "divpd_x5_x0", mnemonic := "divpd", asm := "divpd %xmm5, %xmm0"
    , bytes := "660f5ec5", instr := ⟨.vparith .div true .x0 .x5, 4⟩ }
  -- reach: flags=DOP lane0=9 gDE=5 rcSens=74 indef=0
  , { id := "divpd_mN10", mnemonic := "divpd", asm := "divpd -0x10(%rbx), %xmm0"
    , bytes := "660f5e43f0", instr := ⟨.vparithm .div true .x0 { base := some .rbx, disp := -16 }, 5⟩ }

  -- ⭐⭐⭐ SUB-GROUP B6a — CVTSD2SI / CVTSS2SI, THE ROUNDING CONVERSION TO AN INTEGER (D288, D289).  THREE SOURCES
  -- PER FORM, from a reach census over the 88 pre-states by `mk_rows.cvt2si`: %xmm0 (the only register holding
  -- denormals, so the DE arm is visible there), -0x10(%rbx) (the memory form; the mode matters in all 88 states) and
  -- %xmm11 (REX.B; the most mode-sensitive register).  Destinations include a REX.R one, and every 32-bit one checks
  -- the zero-extension.  `reach:` is the census line: flags reached, and in how many states the mode matters
  -- (rcSens), a TRUNCATING model and a NEAREST-ONLY model would differ, the source is a denormal (den), IE and PE.
  -- reach: flags=IP rcSens=57 trunc=17 near=17 den=43 IE=20 PE=57 inrange=57
  , { id := "cvtsd2si_x0_eax", mnemonic := "cvtsd2si", asm := "cvtsd2si %xmm0, %eax"
    , bytes := "f20f2dc0", instr := ⟨.vcvt2si true false .rax .x0, 4⟩ }
  -- reach: flags=IP rcSens=68 trunc=17 near=17 den= 0 IE=20 PE=68 inrange=68
  , { id := "cvtsd2si_x11_r9d", mnemonic := "cvtsd2si", asm := "cvtsd2si %xmm11, %r9d"
    , bytes := "f2450f2dcb", instr := ⟨.vcvt2si true false .r9 .x11, 5⟩ }
  -- reach: flags=P rcSens=88 trunc=22 near=22 den= 0 IE= 0 PE=88 inrange=88
  , { id := "cvtsd2si_mN10_ecx", mnemonic := "cvtsd2si", asm := "cvtsd2si -0x10(%rbx), %ecx"
    , bytes := "f20f2d4bf0", instr := ⟨.vcvt2sim true false .rcx { base := some .rbx, disp := -0x10 }, 5⟩ }
  -- reach: flags=IP rcSens=57 trunc=17 near=17 den=43 IE=20 PE=57 inrange=57
  , { id := "cvtsd2si_x0_rax", mnemonic := "cvtsd2si", asm := "cvtsd2si %xmm0, %rax"
    , bytes := "f2480f2dc0", instr := ⟨.vcvt2si true true .rax .x0, 5⟩ }
  -- reach: flags=IP rcSens=68 trunc=17 near=17 den= 0 IE=20 PE=68 inrange=68
  , { id := "cvtsd2si_x11_r9", mnemonic := "cvtsd2si", asm := "cvtsd2si %xmm11, %r9"
    , bytes := "f24d0f2dcb", instr := ⟨.vcvt2si true true .r9 .x11, 5⟩ }
  -- reach: flags=P rcSens=88 trunc=22 near=22 den= 0 IE= 0 PE=88 inrange=88
  , { id := "cvtsd2si_mN10_rdx", mnemonic := "cvtsd2si", asm := "cvtsd2si -0x10(%rbx), %rdx"
    , bytes := "f2480f2d53f0", instr := ⟨.vcvt2sim true true .rdx { base := some .rbx, disp := -0x10 }, 6⟩ }
  -- reach: flags=IP rcSens=47 trunc=13 near=13 den=33 IE=24 PE=47 inrange=47
  , { id := "cvtss2si_x0_eax", mnemonic := "cvtss2si", asm := "cvtss2si %xmm0, %eax"
    , bytes := "f30f2dc0", instr := ⟨.vcvt2si false false .rax .x0, 4⟩ }
  -- reach: flags=IP rcSens=79 trunc=19 near=20 den= 0 IE= 6 PE=79 inrange=82
  , { id := "cvtss2si_x11_r9d", mnemonic := "cvtss2si", asm := "cvtss2si %xmm11, %r9d"
    , bytes := "f3450f2dcb", instr := ⟨.vcvt2si false false .r9 .x11, 5⟩ }
  -- reach: flags=P rcSens=88 trunc=22 near=22 den= 0 IE= 0 PE=88 inrange=88
  , { id := "cvtss2si_mN10_ecx", mnemonic := "cvtss2si", asm := "cvtss2si -0x10(%rbx), %ecx"
    , bytes := "f30f2d4bf0", instr := ⟨.vcvt2sim false false .rcx { base := some .rbx, disp := -0x10 }, 5⟩ }
  -- reach: flags=IP rcSens=47 trunc=13 near=13 den=33 IE=19 PE=47 inrange=52
  , { id := "cvtss2si_x0_rax", mnemonic := "cvtss2si", asm := "cvtss2si %xmm0, %rax"
    , bytes := "f3480f2dc0", instr := ⟨.vcvt2si false true .rax .x0, 5⟩ }
  -- reach: flags=IP rcSens=79 trunc=19 near=20 den= 0 IE= 6 PE=79 inrange=82
  , { id := "cvtss2si_x11_r9", mnemonic := "cvtss2si", asm := "cvtss2si %xmm11, %r9"
    , bytes := "f34d0f2dcb", instr := ⟨.vcvt2si false true .r9 .x11, 5⟩ }
  -- reach: flags=P rcSens=88 trunc=22 near=22 den= 0 IE= 0 PE=88 inrange=88
  , { id := "cvtss2si_mN10_rdx", mnemonic := "cvtss2si", asm := "cvtss2si -0x10(%rbx), %rdx"
    , bytes := "f3480f2d53f0", instr := ⟨.vcvt2sim false true .rdx { base := some .rbx, disp := -0x10 }, 6⟩ }

  -- ⭐⭐⭐ SUB-GROUP B6b — SQRTSD / SQRTSS (D291, D292).  THREE SOURCES PER FORMAT, from a reach census over the 88
  -- pre-states by `mk_rows.fsqrt`: %xmm0 (the source holding denormals, so IE and DE are reached), -0x20(%rbx) (the
  -- memory form, with no negative source in any state, and RC matters in all 88) and %xmm15 (REX.B).  The destinations
  -- are %xmm1, %xmm9 (REX.R) and %xmm2, whose upper bits the form must keep.  ⛔ A NEGATIVE SOURCE meets x86isa's
  -- sign-less indefinite (D265, D287 §4) in the LOW lane only, so the %xmm0 and %xmm15 vectors carry a declared
  -- `pair` in `knownDivergences` (D292 §2); the memory vector never meets one.  `reach:` is the census line.
  -- reach: flags=IDP rcSens=47 near=21 den=43 NEG=12
  , { id := "sqrtsd_x0_x1", mnemonic := "sqrtsd", asm := "sqrtsd %xmm0, %xmm1"
    , bytes := "f20f51c8", instr := ⟨.vsqrt .q .x1 .x0, 4⟩ }
  -- reach: flags=P rcSens=88 near=44 den= 0 NEG= 0
  , { id := "sqrtsd_mN20_x9", mnemonic := "sqrtsd", asm := "sqrtsd -0x20(%rbx), %xmm9"
    , bytes := "f2440f514be0", instr := ⟨.vsqrtm .q .x9 { base := some .rbx, disp := -0x20 }, 6⟩ }
  -- reach: flags=IP rcSens=12 near= 4 den= 0 NEG=13
  , { id := "sqrtsd_x15_x2", mnemonic := "sqrtsd", asm := "sqrtsd %xmm15, %xmm2"
    , bytes := "f2410f51d7", instr := ⟨.vsqrt .q .x2 .x15, 5⟩ }
  -- reach: flags=IDP rcSens=36 near=13 den=33 NEG=11
  , { id := "sqrtss_x0_x1", mnemonic := "sqrtss", asm := "sqrtss %xmm0, %xmm1"
    , bytes := "f30f51c8", instr := ⟨.vsqrt .d .x1 .x0, 4⟩ }
  -- reach: flags=P rcSens=88 near=44 den= 0 NEG= 0
  , { id := "sqrtss_mN20_x9", mnemonic := "sqrtss", asm := "sqrtss -0x20(%rbx), %xmm9"
    , bytes := "f3440f514be0", instr := ⟨.vsqrtm .d .x9 { base := some .rbx, disp := -0x20 }, 6⟩ }
  -- reach: flags=IP rcSens=11 near= 5 den= 0 NEG=12
  , { id := "sqrtss_x15_x2", mnemonic := "sqrtss", asm := "sqrtss %xmm15, %xmm2"
    , bytes := "f3410f51d7", instr := ⟨.vsqrt .d .x2 .x15, 5⟩ }

  -- ⭐⭐⭐ SUB-GROUP B7 — CVTPD2PS (D294, D295).  THREE SOURCES, from a census over the 88 pre-states: each has NO zero
  -- binary64 lane in any state, because x86isa aborts the whole run on a zero narrowing (D258, D272), and no pre-state
  -- presets OE, so D294's preset-OE defect cannot fire.  %xmm2 → %xmm1, %xmm9 → %xmm10 (REX.R + REX.B) and the aligned
  -- -0x10(%rbx) → %xmm1.  ⛔ SQRTPS HAS NO VECTOR: every source meets a negative lane above lane 0, where x86isa's
  -- sign-less indefinite cannot be declared (D295 §2).
  -- reach: flags=DOUP rcSens=88 zero-lane=0
  , { id := "cvtpd2ps_x2_x1", mnemonic := "cvtpd2ps", asm := "cvtpd2ps %xmm2, %xmm1"
    , bytes := "660f5aca", instr := ⟨.vcvtpd2ps .x1 .x2, 4⟩ }
  -- reach: flags=DOUP rcSens=88 zero-lane=0
  , { id := "cvtpd2ps_x9_x10", mnemonic := "cvtpd2ps", asm := "cvtpd2ps %xmm9, %xmm10"
    , bytes := "66450f5ad1", instr := ⟨.vcvtpd2ps .x10 .x9, 5⟩ }
  -- reach: flags=UP rcSens=88 zero-lane=0
  , { id := "cvtpd2ps_mN10_x1", mnemonic := "cvtpd2ps", asm := "cvtpd2ps -0x10(%rbx), %xmm1"
    , bytes := "660f5a4bf0", instr := ⟨.vcvtpd2psm .x1 { base := some .rbx, disp := -0x10 }, 5⟩ }

  -- ⭐ D441 §13 — SQRTPS / SQRTPD, register forms. Every source register has a negative lane above lane 0 in some
  -- pre-state, where x86isa's indefinite is sign-less: declared LANE-WISE (`KnownDivergence.anyLane`) at the derived
  -- states, so every other lane of those states is still compared. `%xmm0` and `%xmm0, %xmm0` are the corpus's sqrtps
  -- shapes; sqrtpd at `%xmm0` (negative in 16 states) and at the corpus's `%xmm10, %xmm13` (REX.R + REX.B, 76).
  , { id := "sqrtps_x0_x1", mnemonic := "sqrtps", asm := "sqrtps %xmm0, %xmm1"
    , bytes := "0f51c8", instr := ⟨.vsqrtps .x1 .x0, 3⟩ }
  , { id := "sqrtps_x0_x0", mnemonic := "sqrtps", asm := "sqrtps %xmm0, %xmm0"
    , bytes := "0f51c0", instr := ⟨.vsqrtps .x0 .x0, 3⟩ }
  , { id := "sqrtpd_x0_x1", mnemonic := "sqrtpd", asm := "sqrtpd %xmm0, %xmm1"
    , bytes := "660f51c8", instr := ⟨.vsqrtpd .x1 .x0, 4⟩ }
  , { id := "sqrtpd_x10_x13", mnemonic := "sqrtpd", asm := "sqrtpd %xmm10, %xmm13"
    , bytes := "66450f51ea", instr := ⟨.vsqrtpd .x13 .x10, 5⟩ }

  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 5 — MOVD / MOVQ ACROSS THE REGISTER FILES.
  -- Rank 4 and rank 8 of the measured demand list.  Both directions of each
  -- width, so the zeroing is observable in BOTH files:
  --   * `movd %ecx,%xmm0` must clear xmm0's bits 127:32, not merge into them —
  --     and the XMM pre-state pattern is deliberately NON-ZERO (batch 0), which
  --     is the only reason a model that preserved them could be caught;
  --   * `movd %xmm0,%ecx` is an ordinary 32-bit GPR write and must zero-extend
  --     to 64, the rule every other form here already obeys.
  -- ⚠️ `movq_xx` is NOT `movdqa` at 64 bits: it moves the low quadword and ZEROES
  -- the upper one (objdump says so itself: `xmm0 = xmm1[0],zero`).
  -- ⭐⭐⭐ THE TWO INTO-XMM VECTORS ARE BACK, AND THE ROUND TRIP IS THE POINT.
  -- They were written, run, and REMOVED at batch 5 because ACL2 x86isa MERGES
  -- the destination's upper bits where the SDM and K both say CLEAR — 81 of 86
  -- and 78 of 86 unexplained `spec` disagreements. Removing them kept the run
  -- green and stopped the test PERMANENTLY AND SILENTLY: if x86isa were fixed
  -- tomorrow, nothing would notice.
  --
  -- They are restored under `knownDivergences` (Main.lean), which compares them
  -- on every run, reports them in their own class, and — the half that makes it
  -- safe — FAILS if either stops diverging. See D95.
  , { id := "movd_to_x", mnemonic := "movd", asm := "movd %ecx, %xmm0"
    , bytes := "660f6ec1", instr := ⟨.vmovg true .d .x0 .rcx, 4⟩ }
  , { id := "movq_to_x", mnemonic := "movq", asm := "movq %rcx, %xmm0"
    , bytes := "66480f6ec1", instr := ⟨.vmovg true .q .x0 .rcx, 5⟩ }
  , { id := "movd_from_x", mnemonic := "movd", asm := "movd %xmm0, %ecx"
    , bytes := "660f7ec1", instr := ⟨.vmovg false .d .x0 .rcx, 4⟩ }
  , { id := "movq_from_x", mnemonic := "movq", asm := "movq %xmm0, %rax"
    , bytes := "66480f7ec0", instr := ⟨.vmovg false .q .x0 .rax, 5⟩ }
  , { id := "movq_xx", mnemonic := "movq", asm := "movq %xmm1, %xmm0"
    , bytes := "f30f7ec1", instr := ⟨.vmovq .x0 .x1, 4⟩ }
  -- ⭐ D356: THE MEMORY FORMS, the census's largest unmodelled memory remainder (`movq` 33,591,
  -- `movd` 7,752). Each width, each direction, at a low and a high register. ⛔ The two `movd`
  -- loads go through x86isa's `66 0f 6e`, which MERGES (D93): their xmm field is declared.
  , { id := "movd_ld_x0", mnemonic := "movd", asm := "movd (%rbx), %xmm0"
    , bytes := "660f6e03", instr := ⟨.vmovgld .d .x0 { base := some .rbx }, 4⟩ }
  , { id := "movd_ld_x9", mnemonic := "movd", asm := "movd (%rbx), %xmm9"
    , bytes := "66440f6e0b", instr := ⟨.vmovgld .d .x9 { base := some .rbx }, 5⟩ }
  , { id := "movd_st_x0", mnemonic := "movd", asm := "movd %xmm0, (%rbx)"
    , bytes := "660f7e03", instr := ⟨.vmovgst .d { base := some .rbx } .x0, 4⟩ }
  , { id := "movd_st_x9", mnemonic := "movd", asm := "movd %xmm9, (%rbx)"
    , bytes := "66440f7e0b", instr := ⟨.vmovgst .d { base := some .rbx } .x9, 5⟩ }
  , { id := "movq_ld_x0", mnemonic := "movq", asm := "movq (%rbx), %xmm0"
    , bytes := "f30f7e03", instr := ⟨.vmovgld .q .x0 { base := some .rbx }, 4⟩ }
  , { id := "movq_ld_x9", mnemonic := "movq", asm := "movq (%rbx), %xmm9"
    , bytes := "f3440f7e0b", instr := ⟨.vmovgld .q .x9 { base := some .rbx }, 5⟩ }
  , { id := "movq_st_x0", mnemonic := "movq", asm := "movq %xmm0, (%rbx)"
    , bytes := "660fd603", instr := ⟨.vmovgst .q { base := some .rbx } .x0, 4⟩ }
  , { id := "movq_st_x9", mnemonic := "movq", asm := "movq %xmm9, (%rbx)"
    , bytes := "66440fd60b", instr := ⟨.vmovgst .q { base := some .rbx } .x9, 5⟩ }
  -- ⭐⭐ D402 — THE MMX MOVES (row 77 batch 1), both directions, a low and a high register.
  -- ⛔ The REX.W `0f 6e`/`0f 7e` MEMORY spellings have no vector: clang spells `movq` between MMX
  -- and memory as `0f 6f`/`0f 7f`, and this table's bytes come from an assembler.
  , { id := "mmx_movd_to", mnemonic := "movd", asm := "movd %ecx, %mm0"
    , bytes := "0f6ec1", instr := ⟨.mmovg true .d .m0 .rcx, 3⟩ }
  , { id := "mmx_movd_to_m7", mnemonic := "movd", asm := "movd %ecx, %mm7"
    , bytes := "0f6ef9", instr := ⟨.mmovg true .d .m7 .rcx, 3⟩ }
  , { id := "mmx_movq_to", mnemonic := "movq", asm := "movq %rcx, %mm0"
    , bytes := "480f6ec1", instr := ⟨.mmovg true .q .m0 .rcx, 4⟩ }
  , { id := "mmx_movd_from", mnemonic := "movd", asm := "movd %mm0, %ecx"
    , bytes := "0f7ec1", instr := ⟨.mmovg false .d .m0 .rcx, 3⟩ }
  , { id := "mmx_movq_from", mnemonic := "movq", asm := "movq %mm0, %rax"
    , bytes := "480f7ec0", instr := ⟨.mmovg false .q .m0 .rax, 4⟩ }
  , { id := "mmx_movd_ld", mnemonic := "movd", asm := "movd (%rbx), %mm0"
    , bytes := "0f6e03", instr := ⟨.mmovgld .d .m0 { base := some .rbx }, 3⟩ }
  , { id := "mmx_movd_st", mnemonic := "movd", asm := "movd %mm0, (%rbx)"
    , bytes := "0f7e03", instr := ⟨.mmovgst .d { base := some .rbx } .m0, 3⟩ }
  , { id := "mmx_movq_ld", mnemonic := "movq", asm := "movq (%rbx), %mm5"
    , bytes := "0f6f2b", instr := ⟨.mmovqld .m5 { base := some .rbx }, 3⟩ }
  , { id := "mmx_movq_st", mnemonic := "movq", asm := "movq %mm3, (%rbx)"
    , bytes := "0f7f1b", instr := ⟨.mmovqst { base := some .rbx } .m3, 3⟩ }
  , { id := "mmx_movq_mm", mnemonic := "movq", asm := "movq %mm1, %mm0"
    , bytes := "0f6fc1", instr := ⟨.mmovq .m0 .m1, 3⟩ }
  , { id := "mmx_movq_mm_hi", mnemonic := "movq", asm := "movq %mm6, %mm2"
    , bytes := "0f6fd6", instr := ⟨.mmovq .m2 .m6, 3⟩ }
  -- ⭐⭐ D404 d1 — PACKED MMX BINARY OPERATIONS, register (mm1 into mm0) and memory (m64 into mm2) for each kind.
  , { id := "mmx_paddb_rr", mnemonic := "paddb", asm := "paddb %mm1, %mm0"
    , bytes := "0ffcc1", instr := ⟨.mmbin .addb .m0 .m1, 3⟩ }
  , { id := "mmx_paddb_rm", mnemonic := "paddb", asm := "paddb (%rbx), %mm2"
    , bytes := "0ffc13", instr := ⟨.mmbinm .addb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddw_rr", mnemonic := "paddw", asm := "paddw %mm1, %mm0"
    , bytes := "0ffdc1", instr := ⟨.mmbin .addw .m0 .m1, 3⟩ }
  , { id := "mmx_paddw_rm", mnemonic := "paddw", asm := "paddw (%rbx), %mm2"
    , bytes := "0ffd13", instr := ⟨.mmbinm .addw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddd_rr", mnemonic := "paddd", asm := "paddd %mm1, %mm0"
    , bytes := "0ffec1", instr := ⟨.mmbin .addd .m0 .m1, 3⟩ }
  , { id := "mmx_paddd_rm", mnemonic := "paddd", asm := "paddd (%rbx), %mm2"
    , bytes := "0ffe13", instr := ⟨.mmbinm .addd .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubb_rr", mnemonic := "psubb", asm := "psubb %mm1, %mm0"
    , bytes := "0ff8c1", instr := ⟨.mmbin .subb .m0 .m1, 3⟩ }
  , { id := "mmx_psubb_rm", mnemonic := "psubb", asm := "psubb (%rbx), %mm2"
    , bytes := "0ff813", instr := ⟨.mmbinm .subb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubw_rr", mnemonic := "psubw", asm := "psubw %mm1, %mm0"
    , bytes := "0ff9c1", instr := ⟨.mmbin .subw .m0 .m1, 3⟩ }
  , { id := "mmx_psubw_rm", mnemonic := "psubw", asm := "psubw (%rbx), %mm2"
    , bytes := "0ff913", instr := ⟨.mmbinm .subw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubd_rr", mnemonic := "psubd", asm := "psubd %mm1, %mm0"
    , bytes := "0ffac1", instr := ⟨.mmbin .subd .m0 .m1, 3⟩ }
  , { id := "mmx_psubd_rm", mnemonic := "psubd", asm := "psubd (%rbx), %mm2"
    , bytes := "0ffa13", instr := ⟨.mmbinm .subd .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pxor_rr", mnemonic := "pxor", asm := "pxor %mm1, %mm0"
    , bytes := "0fefc1", instr := ⟨.mmbin .xor .m0 .m1, 3⟩ }
  , { id := "mmx_pxor_rm", mnemonic := "pxor", asm := "pxor (%rbx), %mm2"
    , bytes := "0fef13", instr := ⟨.mmbinm .xor .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pand_rr", mnemonic := "pand", asm := "pand %mm1, %mm0"
    , bytes := "0fdbc1", instr := ⟨.mmbin .and .m0 .m1, 3⟩ }
  , { id := "mmx_pand_rm", mnemonic := "pand", asm := "pand (%rbx), %mm2"
    , bytes := "0fdb13", instr := ⟨.mmbinm .and .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_por_rr", mnemonic := "por", asm := "por %mm1, %mm0"
    , bytes := "0febc1", instr := ⟨.mmbin .or .m0 .m1, 3⟩ }
  , { id := "mmx_por_rm", mnemonic := "por", asm := "por (%rbx), %mm2"
    , bytes := "0feb13", instr := ⟨.mmbinm .or .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pandn_rr", mnemonic := "pandn", asm := "pandn %mm1, %mm0"
    , bytes := "0fdfc1", instr := ⟨.mmbin .andn .m0 .m1, 3⟩ }
  , { id := "mmx_pandn_rm", mnemonic := "pandn", asm := "pandn (%rbx), %mm2"
    , bytes := "0fdf13", instr := ⟨.mmbinm .andn .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpeqb_rr", mnemonic := "pcmpeqb", asm := "pcmpeqb %mm1, %mm0"
    , bytes := "0f74c1", instr := ⟨.mmbin .cmpeqb .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpeqb_rm", mnemonic := "pcmpeqb", asm := "pcmpeqb (%rbx), %mm2"
    , bytes := "0f7413", instr := ⟨.mmbinm .cmpeqb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpeqw_rr", mnemonic := "pcmpeqw", asm := "pcmpeqw %mm1, %mm0"
    , bytes := "0f75c1", instr := ⟨.mmbin .cmpeqw .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpeqw_rm", mnemonic := "pcmpeqw", asm := "pcmpeqw (%rbx), %mm2"
    , bytes := "0f7513", instr := ⟨.mmbinm .cmpeqw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpeqd_rr", mnemonic := "pcmpeqd", asm := "pcmpeqd %mm1, %mm0"
    , bytes := "0f76c1", instr := ⟨.mmbin .cmpeqd .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpeqd_rm", mnemonic := "pcmpeqd", asm := "pcmpeqd (%rbx), %mm2"
    , bytes := "0f7613", instr := ⟨.mmbinm .cmpeqd .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpgtb_rr", mnemonic := "pcmpgtb", asm := "pcmpgtb %mm1, %mm0"
    , bytes := "0f64c1", instr := ⟨.mmbin .cmpgtb .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpgtb_rm", mnemonic := "pcmpgtb", asm := "pcmpgtb (%rbx), %mm2"
    , bytes := "0f6413", instr := ⟨.mmbinm .cmpgtb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpgtw_rr", mnemonic := "pcmpgtw", asm := "pcmpgtw %mm1, %mm0"
    , bytes := "0f65c1", instr := ⟨.mmbin .cmpgtw .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpgtw_rm", mnemonic := "pcmpgtw", asm := "pcmpgtw (%rbx), %mm2"
    , bytes := "0f6513", instr := ⟨.mmbinm .cmpgtw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pcmpgtd_rr", mnemonic := "pcmpgtd", asm := "pcmpgtd %mm1, %mm0"
    , bytes := "0f66c1", instr := ⟨.mmbin .cmpgtd .m0 .m1, 3⟩ }
  , { id := "mmx_pcmpgtd_rm", mnemonic := "pcmpgtd", asm := "pcmpgtd (%rbx), %mm2"
    , bytes := "0f6613", instr := ⟨.mmbinm .cmpgtd .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_punpcklbw_rr", mnemonic := "punpcklbw", asm := "punpcklbw %mm1, %mm0"
    , bytes := "0f60c1", instr := ⟨.mmbin .unpcklb .m0 .m1, 3⟩ }
  , { id := "mmx_punpcklbw_rm", mnemonic := "punpcklbw", asm := "punpcklbw (%rbx), %mm2"
    , bytes := "0f6013", instr := ⟨.mmbinm .unpcklb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_punpcklwd_rr", mnemonic := "punpcklwd", asm := "punpcklwd %mm1, %mm0"
    , bytes := "0f61c1", instr := ⟨.mmbin .unpcklw .m0 .m1, 3⟩ }
  , { id := "mmx_punpcklwd_rm", mnemonic := "punpcklwd", asm := "punpcklwd (%rbx), %mm2"
    , bytes := "0f6113", instr := ⟨.mmbinm .unpcklw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_punpckldq_rr", mnemonic := "punpckldq", asm := "punpckldq %mm1, %mm0"
    , bytes := "0f62c1", instr := ⟨.mmbin .unpckld .m0 .m1, 3⟩ }
  , { id := "mmx_punpckldq_rm", mnemonic := "punpckldq", asm := "punpckldq (%rbx), %mm2"
    , bytes := "0f6213", instr := ⟨.mmbinm .unpckld .m2 { base := some .rbx }, 3⟩ }
  -- ⭐⭐ D404 d2 — the high unpacks and the pack, each with its own 64-bit placement (`mmxApply`).
  , { id := "mmx_punpckhbw_rr", mnemonic := "punpckhbw", asm := "punpckhbw %mm1, %mm0"
    , bytes := "0f68c1", instr := ⟨.mmbin .unpckhb .m0 .m1, 3⟩ }
  , { id := "mmx_punpckhbw_rm", mnemonic := "punpckhbw", asm := "punpckhbw (%rbx), %mm2"
    , bytes := "0f6813", instr := ⟨.mmbinm .unpckhb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_punpckhwd_rr", mnemonic := "punpckhwd", asm := "punpckhwd %mm1, %mm0"
    , bytes := "0f69c1", instr := ⟨.mmbin .unpckhw .m0 .m1, 3⟩ }
  , { id := "mmx_punpckhwd_rm", mnemonic := "punpckhwd", asm := "punpckhwd (%rbx), %mm2"
    , bytes := "0f6913", instr := ⟨.mmbinm .unpckhw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_punpckhdq_rr", mnemonic := "punpckhdq", asm := "punpckhdq %mm1, %mm0"
    , bytes := "0f6ac1", instr := ⟨.mmbin .unpckhd .m0 .m1, 3⟩ }
  , { id := "mmx_punpckhdq_rm", mnemonic := "punpckhdq", asm := "punpckhdq (%rbx), %mm2"
    , bytes := "0f6a13", instr := ⟨.mmbinm .unpckhd .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_packuswb_rr", mnemonic := "packuswb", asm := "packuswb %mm1, %mm0"
    , bytes := "0f67c1", instr := ⟨.mmbin .packuswb .m0 .m1, 3⟩ }
  , { id := "mmx_packuswb_rm", mnemonic := "packuswb", asm := "packuswb (%rbx), %mm2"
    , bytes := "0f6713", instr := ⟨.mmbinm .packuswb .m2 { base := some .rbx }, 3⟩ }
  -- ⭐⭐ D406 — THE MMX SHIFTS BY IMMEDIATE (NP 0F 71/72/73 /2 /4 /6 ib), each at an in-range count and at the lane width.
  , { id := "mmx_psllw_i", mnemonic := "psllw", asm := "psllw $0x3, %mm0"
    , bytes := "0f71f003", instr := ⟨.mmshifti .sll .w16 .m0 0x3, 4⟩ }
  , { id := "mmx_psllw_isat", mnemonic := "psllw", asm := "psllw $0x10, %mm0"
    , bytes := "0f71f010", instr := ⟨.mmshifti .sll .w16 .m0 0x10, 4⟩ }
  , { id := "mmx_pslld_i", mnemonic := "pslld", asm := "pslld $0x3, %mm0"
    , bytes := "0f72f003", instr := ⟨.mmshifti .sll .w32 .m0 0x3, 4⟩ }
  , { id := "mmx_pslld_isat", mnemonic := "pslld", asm := "pslld $0x20, %mm0"
    , bytes := "0f72f020", instr := ⟨.mmshifti .sll .w32 .m0 0x20, 4⟩ }
  , { id := "mmx_psllq_i", mnemonic := "psllq", asm := "psllq $0x3, %mm0"
    , bytes := "0f73f003", instr := ⟨.mmshifti .sll .w64 .m0 0x3, 4⟩ }
  , { id := "mmx_psllq_isat", mnemonic := "psllq", asm := "psllq $0x40, %mm0"
    , bytes := "0f73f040", instr := ⟨.mmshifti .sll .w64 .m0 0x40, 4⟩ }
  , { id := "mmx_psrlw_i", mnemonic := "psrlw", asm := "psrlw $0x3, %mm0"
    , bytes := "0f71d003", instr := ⟨.mmshifti .srl .w16 .m0 0x3, 4⟩ }
  , { id := "mmx_psrlw_isat", mnemonic := "psrlw", asm := "psrlw $0x10, %mm0"
    , bytes := "0f71d010", instr := ⟨.mmshifti .srl .w16 .m0 0x10, 4⟩ }
  , { id := "mmx_psrld_i", mnemonic := "psrld", asm := "psrld $0x3, %mm0"
    , bytes := "0f72d003", instr := ⟨.mmshifti .srl .w32 .m0 0x3, 4⟩ }
  , { id := "mmx_psrld_isat", mnemonic := "psrld", asm := "psrld $0x20, %mm0"
    , bytes := "0f72d020", instr := ⟨.mmshifti .srl .w32 .m0 0x20, 4⟩ }
  , { id := "mmx_psrlq_i", mnemonic := "psrlq", asm := "psrlq $0x3, %mm0"
    , bytes := "0f73d003", instr := ⟨.mmshifti .srl .w64 .m0 0x3, 4⟩ }
  , { id := "mmx_psrlq_isat", mnemonic := "psrlq", asm := "psrlq $0x40, %mm0"
    , bytes := "0f73d040", instr := ⟨.mmshifti .srl .w64 .m0 0x40, 4⟩ }
  , { id := "mmx_psraw_i", mnemonic := "psraw", asm := "psraw $0x3, %mm0"
    , bytes := "0f71e003", instr := ⟨.mmshifti .sra .w16 .m0 0x3, 4⟩ }
  , { id := "mmx_psraw_isat", mnemonic := "psraw", asm := "psraw $0x10, %mm0"
    , bytes := "0f71e010", instr := ⟨.mmshifti .sra .w16 .m0 0x10, 4⟩ }
  , { id := "mmx_psrad_i", mnemonic := "psrad", asm := "psrad $0x3, %mm0"
    , bytes := "0f72e003", instr := ⟨.mmshifti .sra .w32 .m0 0x3, 4⟩ }
  , { id := "mmx_psrad_isat", mnemonic := "psrad", asm := "psrad $0x20, %mm0"
    , bytes := "0f72e020", instr := ⟨.mmshifti .sra .w32 .m0 0x20, 4⟩ }
  -- ⭐⭐ D416 — THE MMX SHIFTS BY A REGISTER OR m64 COUNT (NP 0F D1-D3 / E1-E2 / F1-F3 /r), each kind with the count in mm1
  -- and at (%rbx). The count is the whole 64-bit source; bytes from clang -arch x86_64.
  , { id := "mmx_psllw_rr", mnemonic := "psllw", asm := "psllw %mm1, %mm0"
    , bytes := "0ff1c1", instr := ⟨.mmshiftx .sll .w16 .m0 .m1, 3⟩ }
  , { id := "mmx_psllw_rm", mnemonic := "psllw", asm := "psllw (%rbx), %mm2"
    , bytes := "0ff113", instr := ⟨.mmshiftm .sll .w16 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pslld_rr", mnemonic := "pslld", asm := "pslld %mm1, %mm0"
    , bytes := "0ff2c1", instr := ⟨.mmshiftx .sll .w32 .m0 .m1, 3⟩ }
  , { id := "mmx_pslld_rm", mnemonic := "pslld", asm := "pslld (%rbx), %mm2"
    , bytes := "0ff213", instr := ⟨.mmshiftm .sll .w32 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psllq_rr", mnemonic := "psllq", asm := "psllq %mm1, %mm0"
    , bytes := "0ff3c1", instr := ⟨.mmshiftx .sll .w64 .m0 .m1, 3⟩ }
  , { id := "mmx_psllq_rm", mnemonic := "psllq", asm := "psllq (%rbx), %mm2"
    , bytes := "0ff313", instr := ⟨.mmshiftm .sll .w64 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psrlw_rr", mnemonic := "psrlw", asm := "psrlw %mm1, %mm0"
    , bytes := "0fd1c1", instr := ⟨.mmshiftx .srl .w16 .m0 .m1, 3⟩ }
  , { id := "mmx_psrlw_rm", mnemonic := "psrlw", asm := "psrlw (%rbx), %mm2"
    , bytes := "0fd113", instr := ⟨.mmshiftm .srl .w16 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psrld_rr", mnemonic := "psrld", asm := "psrld %mm1, %mm0"
    , bytes := "0fd2c1", instr := ⟨.mmshiftx .srl .w32 .m0 .m1, 3⟩ }
  , { id := "mmx_psrld_rm", mnemonic := "psrld", asm := "psrld (%rbx), %mm2"
    , bytes := "0fd213", instr := ⟨.mmshiftm .srl .w32 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psrlq_rr", mnemonic := "psrlq", asm := "psrlq %mm1, %mm0"
    , bytes := "0fd3c1", instr := ⟨.mmshiftx .srl .w64 .m0 .m1, 3⟩ }
  , { id := "mmx_psrlq_rm", mnemonic := "psrlq", asm := "psrlq (%rbx), %mm2"
    , bytes := "0fd313", instr := ⟨.mmshiftm .srl .w64 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psraw_rr", mnemonic := "psraw", asm := "psraw %mm1, %mm0"
    , bytes := "0fe1c1", instr := ⟨.mmshiftx .sra .w16 .m0 .m1, 3⟩ }
  , { id := "mmx_psraw_rm", mnemonic := "psraw", asm := "psraw (%rbx), %mm2"
    , bytes := "0fe113", instr := ⟨.mmshiftm .sra .w16 .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psrad_rr", mnemonic := "psrad", asm := "psrad %mm1, %mm0"
    , bytes := "0fe2c1", instr := ⟨.mmshiftx .sra .w32 .m0 .m1, 3⟩ }
  , { id := "mmx_psrad_rm", mnemonic := "psrad", asm := "psrad (%rbx), %mm2"
    , bytes := "0fe213", instr := ⟨.mmshiftm .sra .w32 .m2 { base := some .rbx }, 3⟩ }

  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 7 — THE UNPACK (INTERLEAVE) GROUP.  The first
  -- vector operations here that are a PERMUTATION rather than lane-wise
  -- arithmetic: half the lanes of each operand, interleaved, destination first.
  -- ⚠️ `punpckl` and `punpckh` read DISJOINT halves of their inputs, so a
  -- pre-state whose two halves agreed could not tell them apart — the arm below
  -- is what measures whether these pre-states actually do.
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 11 — THE MOVE FAMILY COMPLETED.  Ranks 2, 5, 6
  -- and 11 of the measured demand list (`movaps` 21,011 · `movss` 16,067 ·
  -- `movups` 13,587 · `movsd` 9,175 — 59,840 instructions, 11.2% of the gap).
  --
  -- ⭐ ALL FOUR WERE MEASURED EXECUTING ON THE ORACLE BEFORE ONE LINE OF THIS
  -- BATCH WAS WRITTEN, and that measurement is the reason this batch exists
  -- rather than the one the candidate list ranked first: `pmaddwd` (rank 1) and
  -- `psubusw` (rank 3) REFUSE on x86isa, in the same run in which `movaps`
  -- beside them executes.  A roster ranks demand; it does not rank buildability.
  --
  -- ⭐⭐ AND "EXECUTES" WAS NOT TAKEN FOR "IMPLEMENTS".  The merge rule below was
  -- probed on the oracle directly — xmm0 all-ones, xmm1 a byte ramp, memory a
  -- second ramp — with three controls covering the three candidate behaviours
  -- (`movdqa` full copy · `movd` merge, its known defect D93 · `movq %xmm,%xmm`
  -- zero).  x86isa returned the SDM's answer in all four discriminating cases.
  -- That is what makes this batch differentially validatable where batch 5's
  -- `movd` was not.

  -- `movaps`/`movups` between registers.  ⚠️ `movaps_x4x5` exists for the reason
  -- `movdqa_x4x5` does — with only x0←x1 vectors, a model that ignored the
  -- register fields entirely would be bit-identical to this one (batch 5's
  -- finding, and it is not re-learned here).
  , { id := "movaps_xx", mnemonic := "movaps", asm := "movaps %xmm1, %xmm0"
    , bytes := "0f28c1", instr := ⟨.vmov .aps .x0 .x1, 3⟩ }
  , { id := "movaps_x4x5", mnemonic := "movaps", asm := "movaps %xmm5, %xmm4"
    , bytes := "0f28e5", instr := ⟨.vmov .aps .x4 .x5, 3⟩ }
  , { id := "movups_xx", mnemonic := "movups", asm := "movups %xmm1, %xmm0"
    , bytes := "0f10c1", instr := ⟨.vmov .ups .x0 .x1, 3⟩ }
  -- The memory forms.  RBX is 0x2000, 16-byte aligned, so `movaps` does not
  -- fault here.  ⛔ THERE IS NO UNALIGNED `movaps` VECTOR, for exactly the reason
  -- there is no unaligned `movdqa` one: the oracle does not implement the check
  -- (D91).  `movups_load_unal` is the unaligned case that CAN be validated.
  , { id := "movaps_load_m", mnemonic := "movaps", asm := "movaps (%rbx), %xmm0"
    , bytes := "0f2803", instr := ⟨.vload .aps .x0 { base := some .rbx }, 3⟩ }
  , { id := "movaps_store_m", mnemonic := "movaps", asm := "movaps %xmm0, (%rbx)"
    , bytes := "0f2903", instr := ⟨.vstore .aps { base := some .rbx } .x0, 3⟩ }
  , { id := "movups_load_m", mnemonic := "movups", asm := "movups (%rbx), %xmm0"
    , bytes := "0f1003", instr := ⟨.vload .ups .x0 { base := some .rbx }, 3⟩ }
  , { id := "movups_store_m", mnemonic := "movups", asm := "movups %xmm0, (%rbx)"
    , bytes := "0f1103", instr := ⟨.vstore .ups { base := some .rbx } .x0, 3⟩ }
  , { id := "movups_load_unal", mnemonic := "movups", asm := "movups 8(%rbx), %xmm0"
    , bytes := "0f104308"
    , instr := ⟨.vload .ups .x0 { base := some .rbx, disp := 8 }, 4⟩ }

  -- ⭐⭐ P2 BATCH 35 — `movapd`/`movupd`, THE `66` SPELLINGS.
  --
  -- ⚠️ WHAT THESE VECTORS CAN AND CANNOT WITNESS, said here because the answer
  -- is "less than it looks".  `movapd` and `movaps` move the same 128 bits under
  -- the same alignment rule, so NO DIFFERENTIAL VECTOR DISTINGUISHES THEM — a
  -- model that decoded `66 0f 28` as `movaps` would agree with this one on every
  -- case here.  What holds the spellings apart is `check_encodings.py`, which
  -- assembles each `asm` and compares BYTES, and the `66` is exactly the byte it
  -- compares.  Same instrument, same reason, as the `movdqa`/`movaps` pair
  -- (batch 11) and the four `PREFETCHh` hints (batch 22).
  -- ⛔ The shapes are carried in FULL anyway — register, load, store, unaligned
  -- load — rather than one token vector per mnemonic, because the roster claims
  -- three shapes for each and a claimed shape with no vector is the under-claim
  -- this repository does not police ([[feedback-under-claims-are-unpoliced]]).
  -- ⛔ AND THERE IS NO UNALIGNED `movapd` VECTOR, for the reason there is no
  -- unaligned `movaps` one: the oracle does not implement the #GP check (D91),
  -- so such a vector would test the harness rather than the model.
  , { id := "movapd_xx", mnemonic := "movapd", asm := "movapd %xmm1, %xmm0"
    , bytes := "660f28c1", instr := ⟨.vmov .apd .x0 .x1, 4⟩ }
  , { id := "movapd_x4x5", mnemonic := "movapd", asm := "movapd %xmm5, %xmm4"
    , bytes := "660f28e5", instr := ⟨.vmov .apd .x4 .x5, 4⟩ }
  , { id := "movupd_xx", mnemonic := "movupd", asm := "movupd %xmm1, %xmm0"
    , bytes := "660f10c1", instr := ⟨.vmov .upd .x0 .x1, 4⟩ }
  , { id := "movapd_load_m", mnemonic := "movapd", asm := "movapd (%rbx), %xmm0"
    , bytes := "660f2803", instr := ⟨.vload .apd .x0 { base := some .rbx }, 4⟩ }
  , { id := "movapd_store_m", mnemonic := "movapd", asm := "movapd %xmm0, (%rbx)"
    , bytes := "660f2903", instr := ⟨.vstore .apd { base := some .rbx } .x0, 4⟩ }
  , { id := "movupd_load_m", mnemonic := "movupd", asm := "movupd (%rbx), %xmm0"
    , bytes := "660f1003", instr := ⟨.vload .upd .x0 { base := some .rbx }, 4⟩ }
  , { id := "movupd_store_m", mnemonic := "movupd", asm := "movupd %xmm0, (%rbx)"
    , bytes := "660f1103", instr := ⟨.vstore .upd { base := some .rbx } .x0, 4⟩ }
  , { id := "movupd_load_unal", mnemonic := "movupd", asm := "movupd 8(%rbx), %xmm0"
    , bytes := "660f104308"
    , instr := ⟨.vload .upd .x0 { base := some .rbx, disp := 8 }, 5⟩ }

  -- ⛔⛔ MOVSS / MOVSD — AND BOTH SHAPES MUST BE HERE OR NEITHER RULE IS TESTED.
  -- The register form PRESERVES the destination's upper bits and the memory form
  -- CLEARS them; a model that always merged and a model that always zeroed are
  -- each bit-identical to this one on half of these vectors, and BOTH are
  -- indistinguishable from it at any pre-state whose destination is zero.  The
  -- XMM pattern is deliberately non-zero (batch 0) and the two arms in Main.lean
  -- plant exactly those two wrong models — so this is a measurement, not a hope.
  , { id := "movss_xx", mnemonic := "movss", asm := "movss %xmm1, %xmm0"
    , bytes := "f30f10c1", instr := ⟨.vmovs .d .x0 .x1, 4⟩ }
  , { id := "movss_x4x5", mnemonic := "movss", asm := "movss %xmm5, %xmm4"
    , bytes := "f30f10e5", instr := ⟨.vmovs .d .x4 .x5, 4⟩ }
  , { id := "movss_load_m", mnemonic := "movss", asm := "movss (%rbx), %xmm0"
    , bytes := "f30f1003", instr := ⟨.vmovsld .d .x0 { base := some .rbx }, 4⟩ }
  , { id := "movss_store_m", mnemonic := "movss", asm := "movss %xmm0, (%rbx)"
    , bytes := "f30f1103", instr := ⟨.vmovsst .d { base := some .rbx } .x0, 4⟩ }
  -- ⭐ D358: the %xmm9 twin. xmm0's low lane IS the value at 0x2000 in every pre-state, so the row above
  -- cannot see a dropped store; this one differs in all 88.
  , { id := "movss_store_x9", mnemonic := "movss", asm := "movss %xmm9, (%rbx)"
    , bytes := "f3440f110b", instr := ⟨.vmovsst .d { base := some .rbx } .x9, 5⟩ }
  , { id := "movsd_xx", mnemonic := "movsd", asm := "movsd %xmm1, %xmm0"
    , bytes := "f20f10c1", instr := ⟨.vmovs .q .x0 .x1, 4⟩ }
  , { id := "movsd_x4x5", mnemonic := "movsd", asm := "movsd %xmm5, %xmm4"
    , bytes := "f20f10e5", instr := ⟨.vmovs .q .x4 .x5, 4⟩ }
  , { id := "movsd_load_m", mnemonic := "movsd", asm := "movsd (%rbx), %xmm0"
    , bytes := "f20f1003", instr := ⟨.vmovsld .q .x0 { base := some .rbx }, 4⟩ }
  , { id := "movsd_store_m", mnemonic := "movsd", asm := "movsd %xmm0, (%rbx)"
    , bytes := "f20f1103", instr := ⟨.vmovsst .q { base := some .rbx } .x0, 4⟩ }
  -- ⭐ D358: the %xmm9 twin (see `movss_store_x9`).
  , { id := "movsd_store_x9", mnemonic := "movsd", asm := "movsd %xmm9, (%rbx)"
    , bytes := "f2440f110b", instr := ⟨.vmovsst .q { base := some .rbx } .x9, 5⟩ }

  , { id := "punpcklbw_xx", mnemonic := "punpcklbw", asm := "punpcklbw %xmm1, %xmm0"
    , bytes := "660f60c1", instr := ⟨.vbin .unpcklb .x0 .x1, 4⟩ }
  , { id := "punpcklwd_xx", mnemonic := "punpcklwd", asm := "punpcklwd %xmm1, %xmm0"
    , bytes := "660f61c1", instr := ⟨.vbin .unpcklw .x0 .x1, 4⟩ }
  , { id := "punpckldq_xx", mnemonic := "punpckldq", asm := "punpckldq %xmm1, %xmm0"
    , bytes := "660f62c1", instr := ⟨.vbin .unpckld .x0 .x1, 4⟩ }
  , { id := "punpcklqdq_xx", mnemonic := "punpcklqdq", asm := "punpcklqdq %xmm1, %xmm0"
    , bytes := "660f6cc1", instr := ⟨.vbin .unpcklq .x0 .x1, 4⟩ }
  , { id := "unpcklps_xx", mnemonic := "unpcklps", asm := "unpcklps %xmm1, %xmm0"
    , bytes := "0f14c1", instr := ⟨.vbin .unpcklps .x0 .x1, 3⟩ }
  , { id := "unpckhps_xx", mnemonic := "unpckhps", asm := "unpckhps %xmm1, %xmm0"
    , bytes := "0f15c1", instr := ⟨.vbin .unpckhps .x0 .x1, 3⟩ }
  , { id := "unpcklpd_xx", mnemonic := "unpcklpd", asm := "unpcklpd %xmm1, %xmm0"
    , bytes := "660f14c1", instr := ⟨.vbin .unpcklpd .x0 .x1, 4⟩ }
  , { id := "unpckhpd_xx", mnemonic := "unpckhpd", asm := "unpckhpd %xmm1, %xmm0"
    , bytes := "660f15c1", instr := ⟨.vbin .unpckhpd .x0 .x1, 4⟩ }
  , { id := "punpckhbw_xx", mnemonic := "punpckhbw", asm := "punpckhbw %xmm1, %xmm0"
    , bytes := "660f68c1", instr := ⟨.vbin .unpckhb .x0 .x1, 4⟩ }
  , { id := "punpckhwd_xx", mnemonic := "punpckhwd", asm := "punpckhwd %xmm1, %xmm0"
    , bytes := "660f69c1", instr := ⟨.vbin .unpckhw .x0 .x1, 4⟩ }
  , { id := "punpckhdq_xx", mnemonic := "punpckhdq", asm := "punpckhdq %xmm1, %xmm0"
    , bytes := "660f6ac1", instr := ⟨.vbin .unpckhd .x0 .x1, 4⟩ }
  , { id := "punpckhqdq_xx", mnemonic := "punpckhqdq", asm := "punpckhqdq %xmm1, %xmm0"
    , bytes := "660f6dc1", instr := ⟨.vbin .unpckhq .x0 .x1, 4⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 13 — THE PACKED SHIFT GROUP.
  --
  -- ⛔⛔ EVERY (operation, lane) PAIR APPEARS AT AN IN-RANGE COUNT **AND AT ITS
  -- OWN SATURATION BOUNDARY**, and the second of those is the batch.  A model
  -- taking the count modulo the lane width is bit-identical to this one at every
  -- in-range count, so a vector table carrying only `$3` would report a green run
  -- against a known-wrong model — the same silence `wrongVmovFixedRegisters`
  -- found in batch 2, one level down.
  --
  -- ⚠️ THE BOUNDARY IS PER LANE WIDTH AND THE VECTORS SAY SO: `$0x10` for the
  -- word forms, `$0x20` for the doubleword, `$0x40` for the quadword.  A model
  -- that saturated at a single constant would pass eight of these and fail the
  -- other sixteen, which is why the boundary is not written once.
  --
  -- ⚠️ THE `_x` AND `_m` SHAPES TAKE THEIR COUNT FROM THE SWEPT PRE-STATE, so
  -- their count is whatever `c` and `xmmPattern` produce — overwhelmingly a huge
  -- 64-bit value, i.e. the SATURATING regime.  `shiftCountStates` is what puts
  -- them in the OTHER regime, and `shift_count_reaches_both_regimes` is the gate
  -- that says so; without it these twelve vectors would test one branch twelve
  -- times and read as twelve tests.
  , { id := "psllw_i", mnemonic := "psllw", asm := "psllw $0x3, %xmm0"
    , bytes := "660f71f003", instr := ⟨.vshifti .sll .w16 .x0 0x3, 5⟩ }
  , { id := "psllw_isat", mnemonic := "psllw", asm := "psllw $0x10, %xmm0"
    , bytes := "660f71f010", instr := ⟨.vshifti .sll .w16 .x0 0x10, 5⟩ }
  , { id := "psllw_x", mnemonic := "psllw", asm := "psllw %xmm1, %xmm0"
    , bytes := "660ff1c1", instr := ⟨.vshiftx .sll .w16 .x0 .x1, 4⟩ }
  , { id := "psllw_m", mnemonic := "psllw", asm := "psllw (%rbx), %xmm0"
    , bytes := "660ff103", instr := ⟨.vshiftm .sll .w16 .x0 { base := some .rbx }, 4⟩ }
  , { id := "pslld_i", mnemonic := "pslld", asm := "pslld $0x3, %xmm0"
    , bytes := "660f72f003", instr := ⟨.vshifti .sll .w32 .x0 0x3, 5⟩ }
  , { id := "pslld_isat", mnemonic := "pslld", asm := "pslld $0x20, %xmm0"
    , bytes := "660f72f020", instr := ⟨.vshifti .sll .w32 .x0 0x20, 5⟩ }
  , { id := "pslld_x", mnemonic := "pslld", asm := "pslld %xmm1, %xmm0"
    , bytes := "660ff2c1", instr := ⟨.vshiftx .sll .w32 .x0 .x1, 4⟩ }
  , { id := "pslld_m", mnemonic := "pslld", asm := "pslld (%rbx), %xmm0"
    , bytes := "660ff203", instr := ⟨.vshiftm .sll .w32 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psllq_i", mnemonic := "psllq", asm := "psllq $0x3, %xmm0"
    , bytes := "660f73f003", instr := ⟨.vshifti .sll .w64 .x0 0x3, 5⟩ }
  , { id := "psllq_isat", mnemonic := "psllq", asm := "psllq $0x40, %xmm0"
    , bytes := "660f73f040", instr := ⟨.vshifti .sll .w64 .x0 0x40, 5⟩ }
  , { id := "psllq_x", mnemonic := "psllq", asm := "psllq %xmm1, %xmm0"
    , bytes := "660ff3c1", instr := ⟨.vshiftx .sll .w64 .x0 .x1, 4⟩ }
  , { id := "psllq_m", mnemonic := "psllq", asm := "psllq (%rbx), %xmm0"
    , bytes := "660ff303", instr := ⟨.vshiftm .sll .w64 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psrlw_i", mnemonic := "psrlw", asm := "psrlw $0x3, %xmm0"
    , bytes := "660f71d003", instr := ⟨.vshifti .srl .w16 .x0 0x3, 5⟩ }
  , { id := "psrlw_isat", mnemonic := "psrlw", asm := "psrlw $0x10, %xmm0"
    , bytes := "660f71d010", instr := ⟨.vshifti .srl .w16 .x0 0x10, 5⟩ }
  , { id := "psrlw_x", mnemonic := "psrlw", asm := "psrlw %xmm1, %xmm0"
    , bytes := "660fd1c1", instr := ⟨.vshiftx .srl .w16 .x0 .x1, 4⟩ }
  , { id := "psrlw_m", mnemonic := "psrlw", asm := "psrlw (%rbx), %xmm0"
    , bytes := "660fd103", instr := ⟨.vshiftm .srl .w16 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psrld_i", mnemonic := "psrld", asm := "psrld $0x3, %xmm0"
    , bytes := "660f72d003", instr := ⟨.vshifti .srl .w32 .x0 0x3, 5⟩ }
  , { id := "psrld_isat", mnemonic := "psrld", asm := "psrld $0x20, %xmm0"
    , bytes := "660f72d020", instr := ⟨.vshifti .srl .w32 .x0 0x20, 5⟩ }
  , { id := "psrld_x", mnemonic := "psrld", asm := "psrld %xmm1, %xmm0"
    , bytes := "660fd2c1", instr := ⟨.vshiftx .srl .w32 .x0 .x1, 4⟩ }
  , { id := "psrld_m", mnemonic := "psrld", asm := "psrld (%rbx), %xmm0"
    , bytes := "660fd203", instr := ⟨.vshiftm .srl .w32 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psrlq_i", mnemonic := "psrlq", asm := "psrlq $0x3, %xmm0"
    , bytes := "660f73d003", instr := ⟨.vshifti .srl .w64 .x0 0x3, 5⟩ }
  , { id := "psrlq_isat", mnemonic := "psrlq", asm := "psrlq $0x40, %xmm0"
    , bytes := "660f73d040", instr := ⟨.vshifti .srl .w64 .x0 0x40, 5⟩ }
  , { id := "psrlq_x", mnemonic := "psrlq", asm := "psrlq %xmm1, %xmm0"
    , bytes := "660fd3c1", instr := ⟨.vshiftx .srl .w64 .x0 .x1, 4⟩ }
  , { id := "psrlq_m", mnemonic := "psrlq", asm := "psrlq (%rbx), %xmm0"
    , bytes := "660fd303", instr := ⟨.vshiftm .srl .w64 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psraw_i", mnemonic := "psraw", asm := "psraw $0x3, %xmm0"
    , bytes := "660f71e003", instr := ⟨.vshifti .sra .w16 .x0 0x3, 5⟩ }
  , { id := "psraw_isat", mnemonic := "psraw", asm := "psraw $0x10, %xmm0"
    , bytes := "660f71e010", instr := ⟨.vshifti .sra .w16 .x0 0x10, 5⟩ }
  , { id := "psraw_x", mnemonic := "psraw", asm := "psraw %xmm1, %xmm0"
    , bytes := "660fe1c1", instr := ⟨.vshiftx .sra .w16 .x0 .x1, 4⟩ }
  , { id := "psraw_m", mnemonic := "psraw", asm := "psraw (%rbx), %xmm0"
    , bytes := "660fe103", instr := ⟨.vshiftm .sra .w16 .x0 { base := some .rbx }, 4⟩ }
  , { id := "psrad_i", mnemonic := "psrad", asm := "psrad $0x3, %xmm0"
    , bytes := "660f72e003", instr := ⟨.vshifti .sra .w32 .x0 0x3, 5⟩ }
  , { id := "psrad_isat", mnemonic := "psrad", asm := "psrad $0x20, %xmm0"
    , bytes := "660f72e020", instr := ⟨.vshifti .sra .w32 .x0 0x20, 5⟩ }
  , { id := "psrad_x", mnemonic := "psrad", asm := "psrad %xmm1, %xmm0"
    , bytes := "660fe2c1", instr := ⟨.vshiftx .sra .w32 .x0 .x1, 4⟩ }
  , { id := "psrad_m", mnemonic := "psrad", asm := "psrad (%rbx), %xmm0"
    , bytes := "660fe203", instr := ⟨.vshiftm .sra .w32 .x0 { base := some .rbx }, 4⟩ }
  -- ⛔ AND THE TWO THAT ARE NOT PACKED: the whole register, by BYTES.  Their
  -- saturation is at 16 BYTES, not at the lane width — `$0x14` zeroes the
  -- register — and they share an opcode byte with `psllq`/`psrlq`, differing only
  -- in the ModRM `/r` field, so a decoder or a model that confused the two would
  -- be confusing a lane-wise shift with a whole-register one.
  , { id := "pslldq_i", mnemonic := "pslldq", asm := "pslldq $0x3, %xmm0"
    , bytes := "660f73f803", instr := ⟨.vshiftdq true .x0 0x3, 5⟩ }
  , { id := "pslldq_isat", mnemonic := "pslldq", asm := "pslldq $0x14, %xmm0"
    , bytes := "660f73f814", instr := ⟨.vshiftdq true .x0 0x14, 5⟩ }
  , { id := "psrldq_i", mnemonic := "psrldq", asm := "psrldq $0x3, %xmm0"
    , bytes := "660f73d803", instr := ⟨.vshiftdq false .x0 0x3, 5⟩ }
  , { id := "psrldq_isat", mnemonic := "psrldq", asm := "psrldq $0x14, %xmm0"
    , bytes := "660f73d814", instr := ⟨.vshiftdq false .x0 0x14, 5⟩ }
  -- ⭐⭐ THE THREE THAT MOVE THE REGISTER FIELDS OFF xmm0/xmm1, for the reason
  -- `movdqa_x2x3` exists: with every vector reading xmm1 into xmm0, a model that
  -- ignored the register fields entirely would be bit-identical to this one and
  -- the comparator would report zero disagreements against it (batch 2 measured
  -- exactly that and the arm was right).  One per constructor that HAS register
  -- fields to get wrong.
  , { id := "psrad_x2x3", mnemonic := "psrad", asm := "psrad %xmm3, %xmm2"
    , bytes := "660fe2d3", instr := ⟨.vshiftx .sra .w32 .x2 .x3, 4⟩ }
  , { id := "psrld_i_x4", mnemonic := "psrld", asm := "psrld $0x5, %xmm4"
    , bytes := "660f72d405", instr := ⟨.vshifti .srl .w32 .x4 0x5, 5⟩ }
  -- ⚠️ AND ONE AT A DISPLACEMENT, WHOSE COUNT IS A CONSTANT — SAID, NOT HIDDEN.
  -- Only the eight bytes at 0x2000 sweep (`memory_operand_mirrors_rcx`), so a
  -- displaced load reads a fixed window and its count never moves.  This vector
  -- therefore tests `vshiftm`'s ADDRESS COMPUTATION and nothing about the count
  -- rule; reporting it as a second count test would be D14's defect ("a form
  -- whose source operand never moves is one test reported as many").
  --
  -- ⛔⛔⛔ **THIS VECTOR WAS `0x8(%rbx)` AND THAT ADDRESS IS NOT 16-BYTE ALIGNED**
  -- (P2 batch 14, D110).  It is moved to `0x10(%rbx)` = 0x2010 — still a
  -- displacement, still inside the watched window, still a constant count, so
  -- everything it was written to test it still tests.
  --
  -- ⭐⭐ AND ITS OLD ADDRESS IS THE BATCH'S SHARPEST FINDING, because it means the
  -- missing `#GP` was **NOT** invisible for want of a vector.  The vector existed,
  -- it was added in the SAME COMMIT as the defect, and it PASSED — 88 pre-states,
  -- zero disagreements — because THE MODEL'S MISSING CHECK AND THE ORACLE'S
  -- MISSING CHECK ARE THE SAME OMISSION.  x86isa implements the 16-byte rule in
  -- one file of its whole tree (`logical.lisp`) and not in `pshift.lisp`, so the
  -- differential compared a model that should have faulted against an oracle that
  -- also does not fault, and reported agreement.
  --
  -- ⇒ 🔑 **TWO DEFECTS THAT CANCEL SURVIVE EVERY GREEN RUN THAT COMPARES THEM TO
  -- EACH OTHER.**  What broke the tie was not a vector and not the oracle: it was
  -- the SDM read for a DIFFERENT group, one screen away, plus x86isa's own source
  -- contradicting its own behaviour.  A differential is blind to exactly the
  -- errors its two sides share, and nothing inside it can report that.
  --
  -- ⚠️ The unaligned form is therefore NOT re-added under the divergence channel.
  -- That channel is for an oracle that computes a WRONG VALUE with a third source
  -- naming the right one (D95); here the oracle omits a FAULT, which is D91's
  -- case, and D91's answer is no vector.  The rule is `vshiftm_unaligned_faults`.
  , { id := "psraw_m_disp", mnemonic := "psraw", asm := "psraw 0x10(%rbx), %xmm5"
    , bytes := "660fe16b10", instr := ⟨.vshiftm .sra .w16 .x5 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 14 — THE PERMUTE GROUP (`pshufd`, `pshuflw`,
  -- `pshufhw`): 12,064 buildable instructions of the census's `asm` class
  -- (9,049 + 2,660 + 355), plus `pshufw`'s 642, which are 642/642 MMX-register
  -- forms this model has no register file for and are DECLINED, not covered.
  --
  -- ⭐⭐ THE TABLE IS BUILT FROM A MEASURED DISCRIMINATION, NOT FROM A GUESS AT
  -- ONE.  Every form below was run on the oracle against THREE models — the SDM,
  -- the reversed-field one, and the identity — over all 88 pre-states, and the
  -- counts are recorded per form because they are NOT uniform:
  --
  --   pshufd  $0x1b %xmm1        88 of 88 discriminating   76 distinct sources
  --   pshufd  $0x93 %xmm1        88                        76
  --   pshufd  $0xe4 %xmm1        88 vs the reversal, 0 vs the identity  ⚠️
  --   pshuflw $0x1b %xmm1        60 of 88  ⚠️                76
  --   pshufhw $0x1b %xmm1        82 of 88                  76
  --   pshuflw $0x1b (%rbx)       60 of 88  ⚠️                33
  --   pshuflw $0x1b -16(%rbx)    88 of 88                   1  ⚠️
  --
  -- ⛔⛔ `pshuflw` AT A REGISTER SOURCE IS BLIND IN 28 OF 88 PRE-STATES, and the
  -- reason is structural rather than unlucky: `xmmPattern`'s low quadword is
  -- `c ^^^ (i * 0x1111111111111111)`, whose four WORDS are identical wherever
  -- `c`'s are — which is every adversarial constant in the sweep.  A word-level
  -- permutation is the first operation in this model whose correctness is
  -- invisible unless the source's LANES DIFFER, and these pre-states were built
  -- for arithmetic, where lane uniformity costs nothing.
  --
  -- ⭐ THE FIX NEEDED NO NEW PRE-STATE.  `-16(%rbx)` is 0x1ff0: 16-byte aligned,
  -- inside the watched data window, and `baseMem` fills it with 0xA0…0xAF —
  -- sixteen DISTINCT bytes, so all four words of either quadword differ and the
  -- permutation is fully observable.  ⚠️ AND IT IS CONSTANT ACROSS PRE-STATES,
  -- which is D14's "one test reported as eighty-eight".  So the two sources are
  -- BOTH here and each is read for what it prices: `(%rbx)` varies and
  -- discriminates weakly, `-16(%rbx)` discriminates completely and does not vary.
  -- Neither alone is enough and the pairing is the claim.
  , { id := "pshufd_x_rev", mnemonic := "pshufd", asm := "pshufd $0x1b, %xmm1, %xmm0"
    , bytes := "660f70c11b", instr := ⟨.vshuf .d .x0 .x1 0x1b, 5⟩ }
  -- ⚠️ `$0x93` IS HERE BECAUSE `$0x1b` IS A PALINDROME.  0x1b selects (3,2,1,0),
  -- so a model reading the immediate's fields BACKWARDS returns the identity —
  -- a plausible-looking register rather than a scrambled one.  0x93 selects
  -- (3,0,1,2), which no reversal of it produces.
  , { id := "pshufd_x_asym", mnemonic := "pshufd", asm := "pshufd $0x93, %xmm1, %xmm0"
    , bytes := "660f70c193", instr := ⟨.vshuf .d .x0 .x1 0x93, 5⟩ }
  -- ⚠️ THE IDENTITY SELECTOR, AND WHAT IT PRICES IS STATED RATHER THAN COUNTED.
  -- `$0xe4` selects (0,1,2,3), so this vector CANNOT distinguish this model from
  -- one that ignores the immediate and copies — 88 of 88 agree with the identity.
  -- It discriminates the FIELD ORDER completely (the reversal gives (3,2,1,0)
  -- here, and disagrees at all 88), and that is the only thing it is counted for.
  , { id := "pshufd_x_id", mnemonic := "pshufd", asm := "pshufd $0xe4, %xmm1, %xmm0"
    , bytes := "660f70c1e4", instr := ⟨.vshuf .d .x0 .x1 0xe4, 5⟩ }
  -- ⭐⭐ THE REGISTER FIELDS MOVED OFF x0/x1, and here it does more than it did
  -- for `movdqa_x4x5`: with `dst` and `src` DISTINCT it is also what separates
  -- this model from one that permutes the destination in place, which is the
  -- shape every packed constructor before this batch has.
  , { id := "pshufd_x2x3", mnemonic := "pshufd", asm := "pshufd $0x1b, %xmm3, %xmm2"
    , bytes := "660f70d31b", instr := ⟨.vshuf .d .x2 .x3 0x1b, 5⟩ }
  , { id := "pshuflw_x_rev", mnemonic := "pshuflw", asm := "pshuflw $0x1b, %xmm1, %xmm0"
    , bytes := "f20f70c11b", instr := ⟨.vshuf .lw .x0 .x1 0x1b, 5⟩ }
  , { id := "pshufhw_x_rev", mnemonic := "pshufhw", asm := "pshufhw $0x1b, %xmm1, %xmm0"
    , bytes := "f30f70c11b", instr := ⟨.vshuf .hw .x0 .x1 0x1b, 5⟩ }
  , { id := "pshufhw_x_asym", mnemonic := "pshufhw", asm := "pshufhw $0x93, %xmm1, %xmm0"
    , bytes := "f30f70c193", instr := ⟨.vshuf .hw .x0 .x1 0x93, 5⟩ }
  -- ⛔⛔ EVERY MEMORY VECTOR BELOW IS AT A 16-BYTE-ALIGNED ADDRESS, AND THERE IS
  -- NO UNALIGNED ONE — for the reason `movdqa` has none (D91), re-measured for
  -- this group rather than inherited: `pshufd 8(%rbx),%xmm0` EXECUTES on the
  -- oracle at all 88 pre-states while this model faults it, so a vector would be
  -- a one-sided refusal counted UNEXPLAINED.  ⭐ The refusal IS visible to this
  -- harness — `pand 8(%rbx),%xmm0` is refused by the oracle at all 88 in the
  -- same run — so "the oracle cannot see it" is excluded by a positive control
  -- rather than assumed.  The rule is `vshufm_unaligned_faults`.
  -- ⭐⭐⭐ P2 BATCH 37 — the two-source shuffles at both operand shapes.
  -- ⚠️ `0x1b` is LLVM's own example immediate, so the anchors in `Tests.Anchors`
  -- can quote a THIRD source for the expected answer instead of re-deriving it.
  , { id := "shufps_xx", mnemonic := "shufps", asm := "shufps $0x1b, %xmm1, %xmm0"
    , bytes := "0fc6c11b", instr := ⟨.vshufp .ps .x0 .x1 0x1b, 4⟩ }
  , { id := "shufpd_xx", mnemonic := "shufpd", asm := "shufpd $0x1, %xmm1, %xmm0"
    , bytes := "660fc6c101", instr := ⟨.vshufp .pd .x0 .x1 0x1, 5⟩ }
  , { id := "shufps_m", mnemonic := "shufps", asm := "shufps $0x1b, (%rbx), %xmm0"
    , bytes := "0fc6031b", instr := ⟨.vshufpm .ps .x0 { base := some .rbx } 0x1b, 4⟩ }
  , { id := "shufpd_m", mnemonic := "shufpd", asm := "shufpd $0x1, (%rbx), %xmm0"
    , bytes := "660fc60301", instr := ⟨.vshufpm .pd .x0 { base := some .rbx } 0x1, 5⟩ }
  , { id := "pshufd_m_rev", mnemonic := "pshufd", asm := "pshufd $0x1b, (%rbx), %xmm0"
    , bytes := "660f70031b", instr := ⟨.vshufm .d .x0 { base := some .rbx } 0x1b, 5⟩ }
  , { id := "pshufd_mw_rev", mnemonic := "pshufd", asm := "pshufd $0x1b, -16(%rbx), %xmm0"
    , bytes := "660f7043f01b"
    , instr := ⟨.vshufm .d .x0 { base := some .rbx, disp := -16 } 0x1b, 6⟩ }
  -- ⭐ THE VARYING-SOURCE `pshuflw`, kept even though it discriminates in only 60
  -- of 88: it is the only `pshuflw` vector whose source MOVES, and the one below
  -- it is the only one whose source's lanes all differ.
  , { id := "pshuflw_m_rev", mnemonic := "pshuflw", asm := "pshuflw $0x1b, (%rbx), %xmm0"
    , bytes := "f20f70031b", instr := ⟨.vshufm .lw .x0 { base := some .rbx } 0x1b, 5⟩ }
  , { id := "pshuflw_mw_rev", mnemonic := "pshuflw", asm := "pshuflw $0x1b, -16(%rbx), %xmm0"
    , bytes := "f20f7043f01b"
    , instr := ⟨.vshufm .lw .x0 { base := some .rbx, disp := -16 } 0x1b, 6⟩ }
  , { id := "pshuflw_mw_asym", mnemonic := "pshuflw", asm := "pshuflw $0x93, -16(%rbx), %xmm0"
    , bytes := "f20f7043f093"
    , instr := ⟨.vshufm .lw .x0 { base := some .rbx, disp := -16 } 0x93, 6⟩ }
  , { id := "pshufhw_mw_rev", mnemonic := "pshufhw", asm := "pshufhw $0x1b, -16(%rbx), %xmm0"
    , bytes := "f30f7043f01b"
    , instr := ⟨.vshufm .hw .x0 { base := some .rbx, disp := -16 } 0x1b, 6⟩ }
  , { id := "pshufhw_m_asym", mnemonic := "pshufhw", asm := "pshufhw $0x93, (%rbx), %xmm0"
    , bytes := "f30f700393", instr := ⟨.vshufm .hw .x0 { base := some .rbx } 0x93, 5⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 15 — THE PACKED BINARY GROUP AT A MEMORY SOURCE.
  --
  -- ⛔⛔ THIS BATCH ADDS NO CENSUS COVERAGE, AND THAT IS WHY IT IS WORTH DOING.
  -- The census counts by MNEMONIC, so all 182,286 instructions of these nineteen
  -- are ALREADY counted as covered — including the **7,705** whose source is
  -- memory, which this model could not execute at all.  The published number does
  -- not move; what moves is a 4.63% silent over-claim, the same trade `vshiftm`
  -- made at 0.85% (D107) one order of magnitude up.
  --
  -- ⭐ ALL NINETEEN WERE MEASURED ON THE ORACLE AT THIS SHAPE BEFORE A LINE WAS
  -- WRITTEN, and "the oracle executes this mnemonic" was NOT inherited from the
  -- register shape: D108 established that oracle support is a fact about a
  -- (mnemonic, SHAPE) pair.  All nineteen execute and return this model's value
  -- at all 88 pre-states, with the discriminating count recorded per form (65-88;
  -- `pand` is lowest at 65 because AND with a source that shares bits is the
  -- likeliest to leave the destination unchanged).
  , { id := "pand_m", mnemonic := "pand", asm := "pand (%rbx), %xmm0"
    , bytes := "660fdb03", instr := ⟨.vbinm .and .x0 { base := some .rbx }, 4⟩ }
  , { id := "por_m", mnemonic := "por", asm := "por (%rbx), %xmm0"
    , bytes := "660feb03", instr := ⟨.vbinm .or .x0 { base := some .rbx }, 4⟩ }
  , { id := "pxor_m", mnemonic := "pxor", asm := "pxor (%rbx), %xmm0"
    , bytes := "660fef03", instr := ⟨.vbinm .xor .x0 { base := some .rbx }, 4⟩ }
  , { id := "paddb_m", mnemonic := "paddb", asm := "paddb (%rbx), %xmm0"
    , bytes := "660ffc03", instr := ⟨.vbinm .addb .x0 { base := some .rbx }, 4⟩ }
  , { id := "paddw_m", mnemonic := "paddw", asm := "paddw (%rbx), %xmm0"
    , bytes := "660ffd03", instr := ⟨.vbinm .addw .x0 { base := some .rbx }, 4⟩ }
  , { id := "paddd_m", mnemonic := "paddd", asm := "paddd (%rbx), %xmm0"
    , bytes := "660ffe03", instr := ⟨.vbinm .addd .x0 { base := some .rbx }, 4⟩ }
  , { id := "paddq_m", mnemonic := "paddq", asm := "paddq (%rbx), %xmm0"
    , bytes := "660fd403", instr := ⟨.vbinm .addq .x0 { base := some .rbx }, 4⟩ }
  , { id := "psubb_m", mnemonic := "psubb", asm := "psubb (%rbx), %xmm0"
    , bytes := "660ff803", instr := ⟨.vbinm .subb .x0 { base := some .rbx }, 4⟩ }
  , { id := "psubw_m", mnemonic := "psubw", asm := "psubw (%rbx), %xmm0"
    , bytes := "660ff903", instr := ⟨.vbinm .subw .x0 { base := some .rbx }, 4⟩ }
  , { id := "psubd_m", mnemonic := "psubd", asm := "psubd (%rbx), %xmm0"
    , bytes := "660ffa03", instr := ⟨.vbinm .subd .x0 { base := some .rbx }, 4⟩ }
  , { id := "psubq_m", mnemonic := "psubq", asm := "psubq (%rbx), %xmm0"
    , bytes := "660ffb03", instr := ⟨.vbinm .subq .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpcklbw_m", mnemonic := "punpcklbw", asm := "punpcklbw (%rbx), %xmm0"
    , bytes := "660f6003", instr := ⟨.vbinm .unpcklb .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpcklwd_m", mnemonic := "punpcklwd", asm := "punpcklwd (%rbx), %xmm0"
    , bytes := "660f6103", instr := ⟨.vbinm .unpcklw .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpckldq_m", mnemonic := "punpckldq", asm := "punpckldq (%rbx), %xmm0"
    , bytes := "660f6203", instr := ⟨.vbinm .unpckld .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpcklqdq_m", mnemonic := "punpcklqdq", asm := "punpcklqdq (%rbx), %xmm0"
    , bytes := "660f6c03", instr := ⟨.vbinm .unpcklq .x0 { base := some .rbx }, 4⟩ }
  , { id := "unpcklps_m", mnemonic := "unpcklps", asm := "unpcklps (%rbx), %xmm0"
    , bytes := "0f1403", instr := ⟨.vbinm .unpcklps .x0 { base := some .rbx }, 3⟩ }
  , { id := "unpckhps_m", mnemonic := "unpckhps", asm := "unpckhps (%rbx), %xmm0"
    , bytes := "0f1503", instr := ⟨.vbinm .unpckhps .x0 { base := some .rbx }, 3⟩ }
  , { id := "unpcklpd_m", mnemonic := "unpcklpd", asm := "unpcklpd (%rbx), %xmm0"
    , bytes := "660f1403", instr := ⟨.vbinm .unpcklpd .x0 { base := some .rbx }, 4⟩ }
  , { id := "unpckhpd_m", mnemonic := "unpckhpd", asm := "unpckhpd (%rbx), %xmm0"
    , bytes := "660f1503", instr := ⟨.vbinm .unpckhpd .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpckhbw_m", mnemonic := "punpckhbw", asm := "punpckhbw (%rbx), %xmm0"
    , bytes := "660f6803", instr := ⟨.vbinm .unpckhb .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpckhwd_m", mnemonic := "punpckhwd", asm := "punpckhwd (%rbx), %xmm0"
    , bytes := "660f6903", instr := ⟨.vbinm .unpckhw .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpckhdq_m", mnemonic := "punpckhdq", asm := "punpckhdq (%rbx), %xmm0"
    , bytes := "660f6a03", instr := ⟨.vbinm .unpckhd .x0 { base := some .rbx }, 4⟩ }
  , { id := "punpckhqdq_m", mnemonic := "punpckhqdq", asm := "punpckhqdq (%rbx), %xmm0"
    , bytes := "660f6d03", instr := ⟨.vbinm .unpckhq .x0 { base := some .rbx }, 4⟩ }
  -- ⭐⭐⭐ AND THE THREE THE ORACLE CAN JUDGE — the first vectors in this
  -- repository that TEST THE 16-BYTE ALIGNMENT RULE AGAINST A RUN.
  --
  -- D91 recorded that no such vector could exist: the oracle executes where this
  -- model faults, so a vector would be a one-sided refusal counted UNEXPLAINED.
  -- D110 found why, and found the exception: x86isa implements the check in
  -- exactly ONE file of its tree, `logical.lisp`, which is `pand`/`por`/`pxor`.
  -- At those three an unaligned address makes BOTH models refuse, `bothRefused`
  -- reports agreement, and the rule is finally carried by evidence.
  --
  -- ⚠️⚠️ AND AGREEMENT BY MUTUAL REFUSAL IS SILENCE UNLESS SOMETHING PRICES IT.
  -- Both sides refusing looks identical to both sides being broken, so the arm
  -- `wrongVbinmIgnoresAlignment` is planted for exactly this: a model that
  -- executes here disagrees in `refused` and is caught.  That is the arm D91
  -- recorded as DELIBERATELY ABSENT because no vector could distinguish it —
  -- it can now, for three of the nineteen.
  , { id := "pand_m_unal", mnemonic := "pand", asm := "pand 0x8(%rbx), %xmm0"
    , bytes := "660fdb4308", instr := ⟨.vbinm .and .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  , { id := "por_m_unal", mnemonic := "por", asm := "por 0x8(%rbx), %xmm0"
    , bytes := "660feb4308", instr := ⟨.vbinm .or .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  , { id := "pxor_m_unal", mnemonic := "pxor", asm := "pxor 0x8(%rbx), %xmm0"
    , bytes := "660fef4308", instr := ⟨.vbinm .xor .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  -- ⭐⭐⭐ D478 (record 58): SIX MORE THE ORACLE JUDGES BY RUN, the reference-model functions D456 found refusing ONLY
  -- when unaligned (ADDPS, ADDPD, SQRTPS, CMPPS, CMPPD, CVTPD2PS), one vector per function, every address 0x8(%rbx) =
  -- 0x2008 (RBX is 0x2000 at every state). Both sides refuse, and four plants price that agreement in `refused`
  -- (`wrongVparithmIgnoresAlignment` and its three siblings in Main.lean). Byte strings from clang.
  , { id := "addps_m_unal", mnemonic := "addps", asm := "addps 0x8(%rbx), %xmm0"
    , bytes := "0f584308", instr := ⟨.vparithm .add false .x0 { base := some .rbx, disp := 8 }, 4⟩ }
  , { id := "addpd_m_unal", mnemonic := "addpd", asm := "addpd 0x8(%rbx), %xmm0"
    , bytes := "660f584308", instr := ⟨.vparithm .add true .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  , { id := "sqrtps_m_unal", mnemonic := "sqrtps", asm := "sqrtps 0x8(%rbx), %xmm0"
    , bytes := "0f514308", instr := ⟨.vsqrtpsm .x0 { base := some .rbx, disp := 8 }, 4⟩ }
  , { id := "cmpps_m_unal", mnemonic := "cmpeqps", asm := "cmpeqps 0x8(%rbx), %xmm0"
    , bytes := "0fc2430800", instr := ⟨.vcmpm false false 0 .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  , { id := "cmppd_m_unal", mnemonic := "cmpeqpd", asm := "cmpeqpd 0x8(%rbx), %xmm0"
    , bytes := "660fc2430800", instr := ⟨.vcmpm false true 0 .x0 { base := some .rbx, disp := 8 }, 6⟩ }
  , { id := "cvtpd2ps_m_unal", mnemonic := "cvtpd2ps", asm := "cvtpd2ps 0x8(%rbx), %xmm1"
    , bytes := "660f5a4b08", instr := ⟨.vcvtpd2psm .x1 { base := some .rbx, disp := 8 }, 5⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 17 — THE PACKED COMPARES, and the group was
  -- PICKED FROM A MEASUREMENT RATHER THAN FROM A RANK (D115).  Every other
  -- candidate of this size in the residue REFUSES on the oracle: the whole
  -- saturating add/subtract family, both averages, the unsigned min/max pair,
  -- four multiplies, and both SIGNED packs.  7,454 buildable instructions.
  --
  -- ⛔⛔ WHAT EACH VECTOR PRICES IS NOT UNIFORM, AND POOLING THEM WOULD LIE.
  -- Measured on the oracle against three wrong models, per form, over 88
  -- pre-states:
  --
  --   pcmpeqb %xmm1,%xmm0     unsigned=88  boolean= 9  swapped=88
  --   pcmpeqd %xmm1,%xmm0     unsigned=88  boolean=12  swapped=88
  --   pcmpgtb %xmm1,%xmm0     unsigned=61  boolean=34  swapped= 0
  --   pcmpgtd %xmm1,%xmm0     unsigned=73  boolean=53  swapped= 0
  --   pcmpeqb (%rbx),%xmm0    unsigned=88  boolean= 0  swapped=88
  --   pcmpgtw (%rbx),%xmm0    unsigned=15  boolean= 8  swapped= 0
  --
  -- ⚠️ `pcmpeq` PRICES NOTHING ABOUT SIGNEDNESS OR OPERAND ORDER — equality is
  -- the same relation either way, so `unsigned` and `swapped` agree with it at
  -- ALL 88 by construction.  Only `pcmpgt` carries those two rules, and only the
  -- MASK-vs-flag rule is common to both halves.
  , { id := "pcmpeqb_x", mnemonic := "pcmpeqb", asm := "pcmpeqb %xmm1, %xmm0"
    , bytes := "660f74c1", instr := ⟨.vbin .cmpeqb .x0 .x1, 4⟩ }
  , { id := "pcmpeqw_x", mnemonic := "pcmpeqw", asm := "pcmpeqw %xmm1, %xmm0"
    , bytes := "660f75c1", instr := ⟨.vbin .cmpeqw .x0 .x1, 4⟩ }
  , { id := "pcmpeqd_x", mnemonic := "pcmpeqd", asm := "pcmpeqd %xmm1, %xmm0"
    , bytes := "660f76c1", instr := ⟨.vbin .cmpeqd .x0 .x1, 4⟩ }
  , { id := "pcmpgtb_x", mnemonic := "pcmpgtb", asm := "pcmpgtb %xmm1, %xmm0"
    , bytes := "660f64c1", instr := ⟨.vbin .cmpgtb .x0 .x1, 4⟩ }
  , { id := "pcmpgtw_x", mnemonic := "pcmpgtw", asm := "pcmpgtw %xmm1, %xmm0"
    , bytes := "660f65c1", instr := ⟨.vbin .cmpgtw .x0 .x1, 4⟩ }
  , { id := "pcmpgtd_x", mnemonic := "pcmpgtd", asm := "pcmpgtd %xmm1, %xmm0"
    , bytes := "660f66c1", instr := ⟨.vbin .cmpgtd .x0 .x1, 4⟩ }
  -- ⛔⛔ THE REGISTER-FIELD CONTROL IS **BLIND TO THE SIGNEDNESS RULE**, and that
  -- is measured rather than suspected: `pcmpgtb %xmm3,%xmm2` agrees with the
  -- UNSIGNED model at ALL 88 pre-states, where `pcmpgtb %xmm1,%xmm0` agrees at
  -- only 61.  `xmmPattern` gives xmm2 and xmm3 byte lanes that never differ in
  -- sign in a discriminating way.
  --
  -- ⇒ 🔑 A CONTROL CAN SHARE THE BLIND SPOT OF THE THING IT CONTROLS.  This
  -- vector exists for the reason `movdqa_x4x5` does — to stop a model that
  -- ignores the register FIELDS — and it prices exactly that and nothing else.
  -- Both vectors are needed and neither substitutes for the other.
  , { id := "pcmpgtb_x2x3", mnemonic := "pcmpgtb", asm := "pcmpgtb %xmm3, %xmm2"
    , bytes := "660f64d3", instr := ⟨.vbin .cmpgtb .x2 .x3, 4⟩ }
  -- The memory shape, free from `Op.vbinm` (batch 15) and carrying the same
  -- 16-byte alignment rule.  ⭐ It discriminates the `boolean` model BEST — 0 of
  -- 88 for `pcmpeqb` against 9 at the register shape — because the memory source
  -- varies where `xmm1` is a fixed pattern.
  , { id := "pcmpeqb_m", mnemonic := "pcmpeqb", asm := "pcmpeqb (%rbx), %xmm0"
    , bytes := "660f7403", instr := ⟨.vbinm .cmpeqb .x0 { base := some .rbx }, 4⟩ }
  , { id := "pcmpeqw_m", mnemonic := "pcmpeqw", asm := "pcmpeqw (%rbx), %xmm0"
    , bytes := "660f7503", instr := ⟨.vbinm .cmpeqw .x0 { base := some .rbx }, 4⟩ }
  , { id := "pcmpeqd_m", mnemonic := "pcmpeqd", asm := "pcmpeqd (%rbx), %xmm0"
    , bytes := "660f7603", instr := ⟨.vbinm .cmpeqd .x0 { base := some .rbx }, 4⟩ }
  , { id := "pcmpgtb_m", mnemonic := "pcmpgtb", asm := "pcmpgtb (%rbx), %xmm0"
    , bytes := "660f6403", instr := ⟨.vbinm .cmpgtb .x0 { base := some .rbx }, 4⟩ }
  , { id := "pcmpgtw_m", mnemonic := "pcmpgtw", asm := "pcmpgtw (%rbx), %xmm0"
    , bytes := "660f6503", instr := ⟨.vbinm .cmpgtw .x0 { base := some .rbx }, 4⟩ }
  , { id := "pcmpgtd_m", mnemonic := "pcmpgtd", asm := "pcmpgtd (%rbx), %xmm0"
    , bytes := "660f6603", instr := ⟨.vbinm .cmpgtd .x0 { base := some .rbx }, 4⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 18 — `packuswb`, THE ONE MEMBER OF THE PACK GROUP
  -- THE ORACLE CAN EXECUTE.  5,105 buildable instructions (6,230 total, 18.1% of
  -- them MMX-register and declined).
  --
  -- ⛔ ITS TWO SIGNED SIBLINGS REFUSE AT EVERY PRE-STATE (D115): `packssdw` is
  -- roster rank 15 at 5,613 instructions and `packsswb` is not in the ranked
  -- table at all.  A batch sampled at THIS mnemonic — the group's own natural
  -- representative — would have been written against an oracle that cannot run
  -- two thirds of it.
  --
  -- ⭐ THE SATURATION IS ASYMMETRIC AND MEASURED, not assumed: the source lanes
  -- are SIGNED and the result lanes UNSIGNED, so a negative word saturates to 0
  -- and one above 255 to 255.  Against the oracle, 88 of 88 at both shapes, with
  -- three wrong models refuted:
  --
  --   packuswb %xmm1,%xmm0    trunc=0  unsigned-source=32  swapped=20
  --   packuswb (%rbx),%xmm0   trunc=0  unsigned-source= 0  swapped=38
  --
  -- ⚠️ TRUNCATION IS THE MODEL TO FEAR: keeping the low byte is bit-identical at
  -- every IN-RANGE value, which is every value a casual vector table contains.
  -- It survives 0 of 88 here only because `adversarial` reaches out of range.
  , { id := "packuswb_x", mnemonic := "packuswb", asm := "packuswb %xmm1, %xmm0"
    , bytes := "660f67c1", instr := ⟨.vbin .packuswb .x0 .x1, 4⟩ }
  , { id := "packuswb_m", mnemonic := "packuswb", asm := "packuswb (%rbx), %xmm0"
    , bytes := "660f6703", instr := ⟨.vbinm .packuswb .x0 { base := some .rbx }, 4⟩ }
  -- ⭐⭐⭐ P2 VECTOR WAVE, BATCH 34 — THE BITWISE COMPLEMENT.  Nine mnemonics,
  -- both operand shapes each.
  --
  -- ⛔⛔ AND THE FIRST THING WRITTEN HERE WAS FALSE, CAUGHT BY READING THE
  -- FUNCTION THAT BUILDS THE STATES.  It said: *"the DIAGONAL pre-states cannot
  -- see `ANDN`'s asymmetry — `diag` sets xmm0 = xmm1, where `(NOT a) AND a` and
  -- `a AND (NOT a)` are both zero — so read a score below 88 as that, and not as
  -- a weak rule."*  Every clause of that is wrong, and it was ready to explain a
  -- number before the number existed.
  --
  -- `diag` is `mkPre a a 0`: it makes the two GENERAL-PURPOSE operand values
  -- equal.  The XMM file is not built from them directly — `xmmPattern` gives
  -- register `r` the value `(a + r.index) : (c XOR r.index * 0x1111…)`, so the
  -- registers differ BY INDEX, by construction, precisely so that a model
  -- ignoring its operand fields is catchable.  Computed over all twenty diagonal
  -- states: xmm0 = xmm1 in ZERO of them, and the swapped model disagrees with
  -- this one in all twenty.
  -- ⇒ the swap is expected to be caught at EVERY pre-state, and a score below 88
  -- would be a finding about the harness rather than a fact about the diagonal.
  -- 🔑 A sentence that explains a measurement you have not taken will fit
  -- whatever arrives.  [[feedback-a-confirmed-prediction-is-not-a-checked-statistic]]
  , { id := "pandn_xx", mnemonic := "pandn", asm := "pandn %xmm1, %xmm0"
    , bytes := "660fdfc1", instr := ⟨.vbin .andn .x0 .x1, 4⟩ }
  , { id := "andnps_xx", mnemonic := "andnps", asm := "andnps %xmm1, %xmm0"
    , bytes := "0f55c1", instr := ⟨.vbin .andnps .x0 .x1, 3⟩ }
  , { id := "andnpd_xx", mnemonic := "andnpd", asm := "andnpd %xmm1, %xmm0"
    , bytes := "660f55c1", instr := ⟨.vbin .andnpd .x0 .x1, 4⟩ }
  , { id := "andps_xx", mnemonic := "andps", asm := "andps %xmm1, %xmm0"
    , bytes := "0f54c1", instr := ⟨.vbin .andps .x0 .x1, 3⟩ }
  , { id := "andpd_xx", mnemonic := "andpd", asm := "andpd %xmm1, %xmm0"
    , bytes := "660f54c1", instr := ⟨.vbin .andpd .x0 .x1, 4⟩ }
  , { id := "orps_xx", mnemonic := "orps", asm := "orps %xmm1, %xmm0"
    , bytes := "0f56c1", instr := ⟨.vbin .orps .x0 .x1, 3⟩ }
  , { id := "orpd_xx", mnemonic := "orpd", asm := "orpd %xmm1, %xmm0"
    , bytes := "660f56c1", instr := ⟨.vbin .orpd .x0 .x1, 4⟩ }
  , { id := "xorps_xx", mnemonic := "xorps", asm := "xorps %xmm1, %xmm0"
    , bytes := "0f57c1", instr := ⟨.vbin .xorps .x0 .x1, 3⟩ }
  , { id := "xorpd_xx", mnemonic := "xorpd", asm := "xorpd %xmm1, %xmm0"
    , bytes := "660f57c1", instr := ⟨.vbin .xorpd .x0 .x1, 4⟩ }
  -- ⚠️ A SECOND REGISTER PAIR, for the reason `paddd_x2x3` exists: with every
  -- vector moving xmm1 into xmm0, a model that ignores its operand fields is
  -- bit-identical to this one.  `pandn` carries it because it is the member
  -- whose operands are not interchangeable.
  , { id := "pandn_x2x3", mnemonic := "pandn", asm := "pandn %xmm3, %xmm2"
    , bytes := "660fdfd3", instr := ⟨.vbin .andn .x2 .x3, 4⟩ }
  , { id := "pandn_m", mnemonic := "pandn", asm := "pandn (%rbx), %xmm0"
    , bytes := "660fdf03", instr := ⟨.vbinm .andn .x0 { base := some .rbx }, 4⟩ }
  , { id := "andnps_m", mnemonic := "andnps", asm := "andnps (%rbx), %xmm0"
    , bytes := "0f5503", instr := ⟨.vbinm .andnps .x0 { base := some .rbx }, 3⟩ }
  , { id := "andnpd_m", mnemonic := "andnpd", asm := "andnpd (%rbx), %xmm0"
    , bytes := "660f5503", instr := ⟨.vbinm .andnpd .x0 { base := some .rbx }, 4⟩ }
  , { id := "andps_m", mnemonic := "andps", asm := "andps (%rbx), %xmm0"
    , bytes := "0f5403", instr := ⟨.vbinm .andps .x0 { base := some .rbx }, 3⟩ }
  , { id := "andpd_m", mnemonic := "andpd", asm := "andpd (%rbx), %xmm0"
    , bytes := "660f5403", instr := ⟨.vbinm .andpd .x0 { base := some .rbx }, 4⟩ }
  , { id := "orps_m", mnemonic := "orps", asm := "orps (%rbx), %xmm0"
    , bytes := "0f5603", instr := ⟨.vbinm .orps .x0 { base := some .rbx }, 3⟩ }
  , { id := "orpd_m", mnemonic := "orpd", asm := "orpd (%rbx), %xmm0"
    , bytes := "660f5603", instr := ⟨.vbinm .orpd .x0 { base := some .rbx }, 4⟩ }
  , { id := "xorps_m", mnemonic := "xorps", asm := "xorps (%rbx), %xmm0"
    , bytes := "0f5703", instr := ⟨.vbinm .xorps .x0 { base := some .rbx }, 3⟩ }
  , { id := "xorpd_m", mnemonic := "xorpd", asm := "xorpd (%rbx), %xmm0"
    , bytes := "660f5703", instr := ⟨.vbinm .xorpd .x0 { base := some .rbx }, 4⟩ }
  -- ⭐⭐ AND THE ALIGNMENT RULE GAINS EVIDENCE AT A SECOND PREFIX CLASS.  D110
  -- could price the 16-byte `#GP` against a RUN at exactly three forms, because
  -- x86isa implements the check in one file — `logical.lisp` — which it read as
  -- `pand`/`por`/`pxor`.  ⭐ That file's function is
  -- `x86-andp?/andnp?/orp?/xorp?/pand/pandn/por/pxor-Op/En-RM`, ONE body serving
  -- all twelve of these mnemonics, and the `:memory-address-is-not-16-byte-
  -- aligned` branch is inside it — read in the body, not off its doc comment.
  --
  -- ⛔ SO WHY ONLY TWO MORE, AND NOT NINE.  Both sides share their rule: the
  -- Lean branch is `.vbinm`'s, taken before `vbinApply` and independent of the
  -- kind, and the ACL2 branch is that one function's.  Nine unaligned vectors
  -- would be one test wearing nine names.  What DOES vary is the opcode dispatch
  -- reaching that body, and its live dimension is the mandatory prefix — so the
  -- two carried here are one prefixed (`66 0f df`) and one bare (`0f 55`).
  -- [[feedback-a-control-can-share-the-blind-spot]]
  , { id := "pandn_m_unal", mnemonic := "pandn", asm := "pandn 0x8(%rbx), %xmm0"
    , bytes := "660fdf4308", instr := ⟨.vbinm .andn .x0 { base := some .rbx, disp := 8 }, 5⟩ }
  , { id := "andnps_m_unal", mnemonic := "andnps", asm := "andnps 0x8(%rbx), %xmm0"
    , bytes := "0f554308", instr := ⟨.vbinm .andnps .x0 { base := some .rbx, disp := 8 }, 4⟩ }
  -- ⭐⭐⭐ S1 (desk `PE`, council 2026-09-21 — the Captain: "fire v1 as priced").
  -- THE FIVE FORMS THE CRC-32 ROUTINE EXECUTES AND NO VECTOR COVERED.
  --
  -- PROPOSAL v1 §1.3 measured the gap and this block closes it.  x86lean's
  -- coverage gate binds at the MNEMONIC (`Tests/Coverage.lean:16-17`), so every
  -- mnemonic the routine uses already had a row while four of its FORMS had no
  -- differential evidence at all.  Re-measured here at the object before writing
  -- a line, over all 1,107 entries with a firing control on each needle:
  --
  --   mov .d reg <- imm        0 entries   (only the `.q` reg-imm form is vectored)
  --   un .not .d               1 entry, `not_m_l` — MEMORY only; the register form is absent
  --   mem with index, no base  0 entries   (the one `index :=` vector is a `lea` WITH a base)
  --   ripRel                   1 entry, `cmp_rip_q` — and its disp is NEGATIVE
  --
  -- ⛔ THE ADDRESS IS RBX-INDEXED, NOT RCX-INDEXED, AND THAT IS FORCED.  The
  -- routine's own form is `xor eax, [rcx*4 + disp]`, where RCX is a table index
  -- bounded to 0..255 by the `movzx`/`xor cl,al` pair that precedes it.  In this
  -- harness RCX carries a swept ADVERSARIAL 64-bit value (`mkPre`), so `rcx*4 +
  -- disp` addresses wild memory in every pre-state and lands outside both watched
  -- windows — where our `Mem` reads 0 for an unwritten byte and the ACL2 driver
  -- renders an unmapped read as `00`, so BOTH MODELS WOULD AGREE ON ZEROES and
  -- the vector would pass by construction.  That is the batch-12 `leaveq` trap
  -- and P1 batch 15's DF trap, arriving a third time.
  -- ⇒ The index is RBX (fixed at 0x2000 in every pre-state, like RSP/RSI/RDI) and
  -- the displacement COMPENSATES: 0x2000*4 = 0x8000, less 0x6000, is 0x2000 — the
  -- swept data word `[0x2000] = RCX`, inside the data window (0x1fe0, 64 bytes).
  -- So the ADDRESS is constant across pre-states and the VALUE LOADED SWEEPS,
  -- which is exactly the shape every existing `M .rbx` vector already has.
  -- ⭐ AND THE SCALE IS LOAD-BEARING AT 4: a model that read the index as a BASE
  -- agrees with this one at scale 1 and disagrees here; one that dropped the
  -- displacement reads 0x8000, which is the STACK window and therefore watched;
  -- one that dropped the scale reads 0x2000-0x6000, far outside both.  All three
  -- wrong readings are observable, which is what makes the green mean something.
  -- ⛔ AND THE DISP IS NOT A SECOND SPELLING OF THE SAME TEST: `cmp_rip_q` already
  -- carries a NEGATIVE rip-relative displacement, so `lea_rip_q` below carries a
  -- POSITIVE one.  Two vectors, two signs, one sign-extension rule.
  --
  -- ⭐ THE BYTES AND LENGTHS ARE CLANG'S, read out of `objdump -d` on the same
  -- `-target x86_64-unknown-linux-gnu` recipe `scripts/check_encodings.py` uses to
  -- re-derive them in CI.  Nothing in this block was typed from the SDM.
  , { id := "mov_ri_d", mnemonic := "mov", asm := "movl $0xffffffff, %eax"
    , bytes := "b8ffffffff"
    , instr := ⟨.mov .d (R .rax) (.imm 0xffffffff), 5⟩ }
  -- ⚠️ THE CONTENT OF THIS ONE IS THE WRITE, NOT THE READ.  `readOperand` truncates
  -- an immediate to the operand size (`Value.trunc sz v`), so the `.imm` field's
  -- upper bits are inert and the vector cannot be wrong about them.  What it tests
  -- is that a `.d` destination ZERO-EXTENDS to 64 bits: v1 §1.3 records that the
  -- §1.4 execution probe reads `getReg .d .rax` from a zero start and is therefore
  -- STRUCTURALLY BLIND to a `.d` write that fails to zero-extend.  Only the
  -- differential sees that class, and only through a form like this one.
  , { id := "not_r_d", mnemonic := "not", asm := "notl %eax"
    , bytes := "f7d0", instr := ⟨.un .not .d (R .rax), 2⟩ }
  , { id := "xor_rm_sib_nobase_d", mnemonic := "xor", asm := "xorl -0x6000(,%rbx,4), %eax"
    , bytes := "33049d00a0ffff"
    , instr := ⟨.bin .xor .d (R .rax)
                (.mem { index := some .rbx, scale := .s4, disp := 0xffffffffffffa000 }), 7⟩ }
  -- ⚠️ THE DESTINATION IS `%rax`, NOT THE `%r8` THE ROUTINE USES, AND THE REASON IS AN
  -- INSTRUMENT LIMIT WORTH STATING RATHER THAN WORKING AROUND SILENTLY.
  -- `scripts/claimed_forms.py` spans a ModR/M register field by PERTURBING it across
  -- `BANKS`, whose indices are 1..5 — so the three bits of the field are operand bits
  -- and ANY of the sixteen low encodings matches, `%rax` included.  `%r8` needs REX.R,
  -- which is a bit in the REX PREFIX BYTE that no bank moves, so it stays frozen in
  -- every skeleton and a vector carrying it resolves to NO ROSTER ROW.  Measured: of
  -- 1,112 vectors exactly TWO name an extended register, and the other (`cvttss2si_x5_r9`)
  -- passes only because SIMD forms are EXEMPT from this P1 gate — so no scalar vector
  -- has ever exercised REX.R, and this one would have been the first.
  -- ⇒ The content v1 §1.3 asked for here is the RIP-RELATIVE ADDRESS, which `%rax`
  -- carries in full.  The extended-register dimension is a DIFFERENT axis, it is
  -- genuinely uncovered for scalar forms, and widening `RIDX`/`BANKS` to reach it is a
  -- change to a load-bearing gate that this batch does not need.  Declared, not hidden.
  , { id := "lea_rip_q", mnemonic := "lea", asm := "leaq 0x1234(%rip), %rax"
    , bytes := "488d0534120000"
    , instr := ⟨.lea .q .rax { ripRel := true, disp := 0x1234 }, 7⟩ }
  , { id := "mov_mr_sib_nobase_d", mnemonic := "mov", asm := "movl %eax, -0x6000(,%rbx,4)"
    , bytes := "89049d00a0ffff"
    , instr := ⟨.mov .d (.mem { index := some .rbx, scale := .s4, disp := 0xffffffffffffa000 })
                (R .rax), 7⟩ }
  -- ⭐⭐ THE SIX WIDTH SIBLINGS THE PRIMITIVE CENSUS NAMED (docs/PRIMITIVE-CENSUS.md).
  --
  -- `scripts/primitive_census.py` measured 57 public scalar primitives against the
  -- vectors' FORMS and found that almost every gap in the scalar rows is a form this
  -- table already tests AT ANOTHER WIDTH: the same mnemonic, the same operand shape,
  -- a different size.  These six close the ones that complete the most candidates —
  -- `cmovbq` alone completes ten — taking the census from 23 ALL COVERED to 40.
  --
  --   cmovb_rr_q · cmovae_rr_q    `cmov` is vectored at `.d` for all sixteen
  --                               predicates and at `.q` for `e`/`ne` only; the
  --                               census keys a form by its printed mnemonic, so
  --                               the predicate is part of the form
  --   add_d · sub_d               register-register at `.d`; `.b` and `.q` existed
  --   neg_d                       `.b` and `.q` existed
  --   shr_r_one_d                 the by-one shift at `.d`; `.b` and `.q` existed
  --
  -- ⚠️ NO SEMANTICS CHANGES, AND THAT IS THE CLAIM THE DIFFERENTIAL TESTS: every one
  -- of these constructors already takes the size as an argument, so the run is the
  -- whole check that the size is threaded through.  The `.d` destinations carry the
  -- one content `not_r_d` was added for — a 32-bit write ZERO-EXTENDS to 64 — which
  -- only a differential sees.  The two `.q` cmovs are the other side of the note on
  -- the `cmov` block above: at `.q` a false condition leaves RAX exactly as it was,
  -- where the `.d` forms clear its upper half.
  -- Bytes and lengths are clang's (`-target x86_64-unknown-linux-gnu`, `objdump -d`),
  -- the recipe `scripts/check_encodings.py` re-derives in CI.
  , { id := "cmovb_rr_q", mnemonic := "cmovcc", asm := "cmovbq %rcx, %rax"
    , bytes := "480f42c1", instr := ⟨.cmov .b .q .rax (R .rcx), 4⟩ }
  , { id := "cmovae_rr_q", mnemonic := "cmovcc", asm := "cmovaeq %rcx, %rax"
    , bytes := "480f43c1", instr := ⟨.cmov .ae .q .rax (R .rcx), 4⟩ }
  , { id := "add_d", mnemonic := "add", asm := "addl %ecx, %eax", bytes := "01c8"
    , instr := ⟨.bin .add .d (R .rax) (R .rcx), 2⟩ }
  , { id := "sub_d", mnemonic := "sub", asm := "subl %ecx, %eax", bytes := "29c8"
    , instr := ⟨.bin .sub .d (R .rax) (R .rcx), 2⟩ }
  , { id := "neg_d", mnemonic := "neg", asm := "negl %eax", bytes := "f7d8"
    , instr := ⟨.un .neg .d (R .rax), 2⟩ }
  , { id := "shr_r_one_d", mnemonic := "shr", asm := "shrl %eax"
    , bytes := "d1e8", instr := ⟨.shift .shr .d (R .rax) (.imm8 1), 2⟩ }
  -- ⭐⭐ THE FOUR REMAINING WIDTH SIBLINGS THE PRIMITIVE CENSUS NAMED (D329).
  --
  -- After D327 the census's table of not-covered forms carried exactly four marked
  -- † (tested at another width): these.  Each is the same constructor as a vector
  -- above at a different size, so they add RUNS and no coverage ROW.
  --
  --   mov_ri_b        `movb $imm, %r8` (opcode B0+r); `.d` and `.q` existed.  The
  --                   content is the one an 8-bit write carries: bits 8..63 of RAX
  --                   are KEPT, where the `.d` form clears them
  --   rol_r_one_d     the by-one rotate at `.d`; `.b` and `.q` existed (and the
  --                   by-five form at `.d`).  Count 1 is the one count whose OF is
  --                   DEFINED
  --   imul3_ml        three-operand `imul` with a MEMORY source at `.d`; `.q`
  --                   existed (and the register source at `.d`).  The immediate is
  --                   XXH32's PRIME32_1, the constant the census's candidate
  --                   multiplies by
  --   cmovns_rr_q     `cmovns` at `.q`; `.d` existed — the `cmov` note above, the
  --                   other way round: at `.q` a false condition leaves RAX intact
  --
  -- ⚠️ NO SEMANTICS CHANGES; the run is the whole check that the size is threaded
  -- through.  Bytes and lengths are clang's (`-target x86_64-unknown-linux-gnu`,
  -- `objdump -d`), the recipe `scripts/check_encodings.py` re-derives in CI.
  , { id := "mov_ri_b", mnemonic := "mov", asm := "movb $0x5a, %al"
    , bytes := "b05a", instr := ⟨.mov .b (R .rax) (.imm 0x5a), 2⟩ }
  , { id := "rol_r_one_d", mnemonic := "rol", asm := "roll %eax"
    , bytes := "d1c0", instr := ⟨.rot .rol .d (R .rax) (.imm8 1), 2⟩ }
  , { id := "imul3_ml", mnemonic := "imul", asm := "imull $0x9e3779b1, (%rbx), %eax"
    , bytes := "6903b179379e", instr := ⟨.imulr .d .rax (M .rbx) (some 0x9e3779b1), 6⟩ }
  , { id := "cmovns_rr_q", mnemonic := "cmovcc", asm := "cmovnsq %rcx, %rax"
    , bytes := "480f49c1", instr := ⟨.cmov .ns .q .rax (R .rcx), 4⟩ }
  -- ⭐ D330 (W1b): ADCX AND ADOX, the two ADX forms the primitive census needs
  -- (`adcxq`/`adoxq` at `r64,r64` and `m,r64`) and their `.d` siblings.
  --
  -- ⚠️ THE CONTENT IS THE FLAGS THEY LEAVE ALONE.  Each reads one carry and writes
  -- one flag. CF and OF stand in all four combinations in `flagStates` (D651), so an
  -- `adcx` that read OF, or an `adox` that wrote CF, differs there. (Until D651 this
  -- said that the shared states do it. They never hold CF = 0 with OF = 1, and SF = OF
  -- in all of them, so an `adox` that added SF agreed everywhere.)  The `.d` forms carry the
  -- 32-bit zero-extension.  x86isa executes both (`oracle_availability.py`, 88/88).
  , { id := "adcx_rr_q", mnemonic := "adcx", asm := "adcxq %rcx, %rax"
    , bytes := "66480f38f6c1", instr := ⟨.adx false .q .rax (R .rcx), 6⟩ }
  , { id := "adcx_rm_q", mnemonic := "adcx", asm := "adcxq (%rbx), %rax"
    , bytes := "66480f38f603", instr := ⟨.adx false .q .rax (M .rbx), 6⟩ }
  , { id := "adcx_rr_d", mnemonic := "adcx", asm := "adcxl %ecx, %eax"
    , bytes := "660f38f6c1", instr := ⟨.adx false .d .rax (R .rcx), 5⟩ }
  , { id := "adcx_rm_d", mnemonic := "adcx", asm := "adcxl (%rbx), %eax"
    , bytes := "660f38f603", instr := ⟨.adx false .d .rax (M .rbx), 5⟩ }
  , { id := "adox_rr_q", mnemonic := "adox", asm := "adoxq %rcx, %rax"
    , bytes := "f3480f38f6c1", instr := ⟨.adx true .q .rax (R .rcx), 6⟩ }
  , { id := "adox_rm_q", mnemonic := "adox", asm := "adoxq (%rbx), %rax"
    , bytes := "f3480f38f603", instr := ⟨.adx true .q .rax (M .rbx), 6⟩ }
  , { id := "adox_rr_d", mnemonic := "adox", asm := "adoxl %ecx, %eax"
    , bytes := "f30f38f6c1", instr := ⟨.adx true .d .rax (R .rcx), 5⟩ }
  , { id := "adox_rm_d", mnemonic := "adox", asm := "adoxl (%rbx), %eax"
    , bytes := "f30f38f603", instr := ⟨.adx true .d .rax (M .rbx), 5⟩ }
  -- ⭐⭐ THE BIT STRING (D331, reversing D23): a memory base with a REGISTER offset.
  -- The offset is signed and moves the byte address, so these vectors are chosen for
  -- WHERE the bit lands, not for what the operand holds.  Three groups:
  --   · offset RCX, base (%rbx) — the forms that claim the four roster rows.  RCX sweeps
  --     `adversarial`: in-word offsets where D23's modulo rule happens to agree, the word
  --     boundaries 15/16 and 127/128, far positive offsets, and negative ones at width
  --     (0xFFFF is −1 at `.w`, 0xFFFFFFFF at `.l`).
  --   · offset RDX = ~RAX, base 0x10(%rbx) — the small RAX values make −1, −2, −3, −16,
  --     −17, −128, −129, −256: below the base, several words away, inside the window.
  --   · three FIXED far offsets with a displacement that brings the bit back to 0x2000:
  --     SP = 0x8000 is −32768 at 16 bits (−4096 bytes) and +32768 at 32 (+4096 bytes);
  --     RBX = 0x2000 is +1024 bytes at 64.
  -- ⚠️ Out of the window a read is 0 on both sides and a write is unobserved, so those
  -- cases agree by construction; D331 counts the in-window cases per vector.
  -- Bytes and lengths are clang's (`-target x86_64-unknown-linux-gnu`, `objdump -d`).
  , { id := "bt_mr_w", mnemonic := "bt", asm := "btw %cx, (%rbx)", bytes := "660fa30b"
    , instr := ⟨.bit .bt .w (M .rbx) (R .rcx), 4⟩ }
  , { id := "bt_mr_l", mnemonic := "bt", asm := "btl %ecx, (%rbx)", bytes := "0fa30b"
    , instr := ⟨.bit .bt .d (M .rbx) (R .rcx), 3⟩ }
  , { id := "bt_mr_q", mnemonic := "bt", asm := "btq %rcx, (%rbx)", bytes := "480fa30b"
    , instr := ⟨.bit .bt .q (M .rbx) (R .rcx), 4⟩ }
  , { id := "bts_mr_w", mnemonic := "bts", asm := "btsw %cx, (%rbx)", bytes := "660fab0b"
    , instr := ⟨.bit .bts .w (M .rbx) (R .rcx), 4⟩ }
  , { id := "bts_mr_l", mnemonic := "bts", asm := "btsl %ecx, (%rbx)", bytes := "0fab0b"
    , instr := ⟨.bit .bts .d (M .rbx) (R .rcx), 3⟩ }
  , { id := "bts_mr_q", mnemonic := "bts", asm := "btsq %rcx, (%rbx)", bytes := "480fab0b"
    , instr := ⟨.bit .bts .q (M .rbx) (R .rcx), 4⟩ }
  , { id := "btr_mr_w", mnemonic := "btr", asm := "btrw %cx, (%rbx)", bytes := "660fb30b"
    , instr := ⟨.bit .btr .w (M .rbx) (R .rcx), 4⟩ }
  , { id := "btr_mr_l", mnemonic := "btr", asm := "btrl %ecx, (%rbx)", bytes := "0fb30b"
    , instr := ⟨.bit .btr .d (M .rbx) (R .rcx), 3⟩ }
  , { id := "btr_mr_q", mnemonic := "btr", asm := "btrq %rcx, (%rbx)", bytes := "480fb30b"
    , instr := ⟨.bit .btr .q (M .rbx) (R .rcx), 4⟩ }
  , { id := "btc_mr_w", mnemonic := "btc", asm := "btcw %cx, (%rbx)", bytes := "660fbb0b"
    , instr := ⟨.bit .btc .w (M .rbx) (R .rcx), 4⟩ }
  , { id := "btc_mr_l", mnemonic := "btc", asm := "btcl %ecx, (%rbx)", bytes := "0fbb0b"
    , instr := ⟨.bit .btc .d (M .rbx) (R .rcx), 3⟩ }
  , { id := "btc_mr_q", mnemonic := "btc", asm := "btcq %rcx, (%rbx)", bytes := "480fbb0b"
    , instr := ⟨.bit .btc .q (M .rbx) (R .rcx), 4⟩ }
  , { id := "bt_mr_neg_w", mnemonic := "bt", asm := "btw %dx, 0x10(%rbx)", bytes := "660fa35310"
    , instr := ⟨.bit .bt .w (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "bt_mr_neg_l", mnemonic := "bt", asm := "btl %edx, 0x10(%rbx)", bytes := "0fa35310"
    , instr := ⟨.bit .bt .d (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 4⟩ }
  , { id := "bt_mr_neg_q", mnemonic := "bt", asm := "btq %rdx, 0x10(%rbx)", bytes := "480fa35310"
    , instr := ⟨.bit .bt .q (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "bts_mr_neg_w", mnemonic := "bts", asm := "btsw %dx, 0x10(%rbx)", bytes := "660fab5310"
    , instr := ⟨.bit .bts .w (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "bts_mr_neg_l", mnemonic := "bts", asm := "btsl %edx, 0x10(%rbx)", bytes := "0fab5310"
    , instr := ⟨.bit .bts .d (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 4⟩ }
  , { id := "bts_mr_neg_q", mnemonic := "bts", asm := "btsq %rdx, 0x10(%rbx)", bytes := "480fab5310"
    , instr := ⟨.bit .bts .q (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "btr_mr_neg_w", mnemonic := "btr", asm := "btrw %dx, 0x10(%rbx)", bytes := "660fb35310"
    , instr := ⟨.bit .btr .w (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "btr_mr_neg_l", mnemonic := "btr", asm := "btrl %edx, 0x10(%rbx)", bytes := "0fb35310"
    , instr := ⟨.bit .btr .d (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 4⟩ }
  , { id := "btr_mr_neg_q", mnemonic := "btr", asm := "btrq %rdx, 0x10(%rbx)", bytes := "480fb35310"
    , instr := ⟨.bit .btr .q (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "btc_mr_neg_w", mnemonic := "btc", asm := "btcw %dx, 0x10(%rbx)", bytes := "660fbb5310"
    , instr := ⟨.bit .btc .w (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "btc_mr_neg_l", mnemonic := "btc", asm := "btcl %edx, 0x10(%rbx)", bytes := "0fbb5310"
    , instr := ⟨.bit .btc .d (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 4⟩ }
  , { id := "btc_mr_neg_q", mnemonic := "btc", asm := "btcq %rdx, 0x10(%rbx)", bytes := "480fbb5310"
    , instr := ⟨.bit .btc .q (.mem { base := some .rbx, disp := 0x10 }) (R .rdx), 5⟩ }
  , { id := "btsw_far_neg", mnemonic := "bts", asm := "btsw %sp, 0x1000(%rbx)"
    , bytes := "660faba300100000"
    , instr := ⟨.bit .bts .w (.mem { base := some .rbx, disp := 0x1000 }) (R .rsp), 8⟩ }
  , { id := "btcl_far_pos", mnemonic := "btc", asm := "btcl %esp, -0x1000(%rbx)"
    , bytes := "0fbba300f0ffff"
    , instr := ⟨.bit .btc .d (.mem { base := some .rbx, disp := 0xFFFFFFFFFFFFF000 }) (R .rsp), 7⟩ }
  , { id := "btrq_far_pos", mnemonic := "btr", asm := "btrq %rbx, -0x400(%rbx)"
    , bytes := "480fb39b00fcffff"
    , instr := ⟨.bit .btr .q (.mem { base := some .rbx, disp := 0xFFFFFFFFFFFFFC00 }) (R .rbx), 8⟩ }
  , { id := "lock_btsl_neg", mnemonic := "bts", asm := "lock btsl %edx, 0x10(%rbx)"
    , bytes := "f00fab5310"
    , instr := ⟨.bit .bts .d (.mem { base := some .rbx, disp := 0x10, lock := true }) (R .rdx), 5⟩ }
  -- ⭐⭐ D432 part A — THE MXCSR MOVES, at both shapes the census reads, `(r64)` and `d(r64)`. A load reads the m32 at
  -- RBX (`c`'s low dword) or RBX+4 (its high dword); a store writes the pre-state's MXCSR there. These four vectors
  -- ALONE also run `mxcsrLoadStates` (D432 F4 (C), `statesFor`), the designed states the 88 cannot supply.
  , { id := "ldmxcsr_m", mnemonic := "ldmxcsr", asm := "ldmxcsr (%rbx)"
    , bytes := "0fae13", instr := ⟨.mxcsr false { base := some .rbx }, 3⟩ }
  , { id := "ldmxcsr_m4", mnemonic := "ldmxcsr", asm := "ldmxcsr 0x4(%rbx)"
    , bytes := "0fae5304", instr := ⟨.mxcsr false { base := some .rbx, disp := 4 }, 4⟩ }
  , { id := "stmxcsr_m", mnemonic := "stmxcsr", asm := "stmxcsr (%rbx)"
    , bytes := "0fae1b", instr := ⟨.mxcsr true { base := some .rbx }, 3⟩ }
  , { id := "stmxcsr_m4", mnemonic := "stmxcsr", asm := "stmxcsr 0x4(%rbx)"
    , bytes := "0fae5b04", instr := ⟨.mxcsr true { base := some .rbx, disp := 4 }, 4⟩ }
  -- ⭐⭐⭐ D436 part A — THE LEGACY COMPARES at predicates 0-7 (imm8 bits 2:0), every format, refereed by the DIFFERENTIAL.
  -- GENERATED (seat shelf `paris-d436-partA-gen.py.txt`: bytes through `oracle_availability.encode_forms`, and clang's
  -- imm8 checked equal to the predicate for every form). Four shapes per mnemonic (F7 (A)): `%xmm1, %xmm0` (the first
  -- pair), `%xmm0, %xmm0` (the same register: `eq` in every lane), `(%rbx), %xmm0` (the memory form; legacy m128 at RBX is
  -- aligned) and `%xmm9, %xmm1` (the second pair, D90; x1 against x9 presents OPPOSITE signs in every lane, D253 §3, and
  -- REX.B). These vectors ALONE also run `cmpStates` (D436 F7 (A)), the SNaN, denormal-beside-a-NaN, ±0 and two-negative
  -- lanes the 88 never supply.
  , { id := "cmpeqps_x1_x0", mnemonic := "cmpeqps", asm := "cmpeqps %xmm1, %xmm0"
    , bytes := "0fc2c100", instr := ⟨.vcmp false false 0 .x0 .x1, 4⟩ }
  , { id := "cmpeqps_x0_x0", mnemonic := "cmpeqps", asm := "cmpeqps %xmm0, %xmm0"
    , bytes := "0fc2c000", instr := ⟨.vcmp false false 0 .x0 .x0, 4⟩ }
  , { id := "cmpeqps_m_x0", mnemonic := "cmpeqps", asm := "cmpeqps (%rbx), %xmm0"
    , bytes := "0fc20300", instr := ⟨.vcmpm false false 0 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpeqps_x9_x1", mnemonic := "cmpeqps", asm := "cmpeqps %xmm9, %xmm1"
    , bytes := "410fc2c900", instr := ⟨.vcmp false false 0 .x1 .x9, 5⟩ }
  , { id := "cmpeqpd_x1_x0", mnemonic := "cmpeqpd", asm := "cmpeqpd %xmm1, %xmm0"
    , bytes := "660fc2c100", instr := ⟨.vcmp false true 0 .x0 .x1, 5⟩ }
  , { id := "cmpeqpd_x0_x0", mnemonic := "cmpeqpd", asm := "cmpeqpd %xmm0, %xmm0"
    , bytes := "660fc2c000", instr := ⟨.vcmp false true 0 .x0 .x0, 5⟩ }
  , { id := "cmpeqpd_m_x0", mnemonic := "cmpeqpd", asm := "cmpeqpd (%rbx), %xmm0"
    , bytes := "660fc20300", instr := ⟨.vcmpm false true 0 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpeqpd_x9_x1", mnemonic := "cmpeqpd", asm := "cmpeqpd %xmm9, %xmm1"
    , bytes := "66410fc2c900", instr := ⟨.vcmp false true 0 .x1 .x9, 6⟩ }
  , { id := "cmpeqss_x1_x0", mnemonic := "cmpeqss", asm := "cmpeqss %xmm1, %xmm0"
    , bytes := "f30fc2c100", instr := ⟨.vcmp true false 0 .x0 .x1, 5⟩ }
  , { id := "cmpeqss_x0_x0", mnemonic := "cmpeqss", asm := "cmpeqss %xmm0, %xmm0"
    , bytes := "f30fc2c000", instr := ⟨.vcmp true false 0 .x0 .x0, 5⟩ }
  , { id := "cmpeqss_m_x0", mnemonic := "cmpeqss", asm := "cmpeqss (%rbx), %xmm0"
    , bytes := "f30fc20300", instr := ⟨.vcmpm true false 0 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpeqss_x9_x1", mnemonic := "cmpeqss", asm := "cmpeqss %xmm9, %xmm1"
    , bytes := "f3410fc2c900", instr := ⟨.vcmp true false 0 .x1 .x9, 6⟩ }
  , { id := "cmpeqsd_x1_x0", mnemonic := "cmpeqsd", asm := "cmpeqsd %xmm1, %xmm0"
    , bytes := "f20fc2c100", instr := ⟨.vcmp true true 0 .x0 .x1, 5⟩ }
  , { id := "cmpeqsd_x0_x0", mnemonic := "cmpeqsd", asm := "cmpeqsd %xmm0, %xmm0"
    , bytes := "f20fc2c000", instr := ⟨.vcmp true true 0 .x0 .x0, 5⟩ }
  , { id := "cmpeqsd_m_x0", mnemonic := "cmpeqsd", asm := "cmpeqsd (%rbx), %xmm0"
    , bytes := "f20fc20300", instr := ⟨.vcmpm true true 0 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpeqsd_x9_x1", mnemonic := "cmpeqsd", asm := "cmpeqsd %xmm9, %xmm1"
    , bytes := "f2410fc2c900", instr := ⟨.vcmp true true 0 .x1 .x9, 6⟩ }
  , { id := "cmpltps_x1_x0", mnemonic := "cmpltps", asm := "cmpltps %xmm1, %xmm0"
    , bytes := "0fc2c101", instr := ⟨.vcmp false false 1 .x0 .x1, 4⟩ }
  , { id := "cmpltps_x0_x0", mnemonic := "cmpltps", asm := "cmpltps %xmm0, %xmm0"
    , bytes := "0fc2c001", instr := ⟨.vcmp false false 1 .x0 .x0, 4⟩ }
  , { id := "cmpltps_m_x0", mnemonic := "cmpltps", asm := "cmpltps (%rbx), %xmm0"
    , bytes := "0fc20301", instr := ⟨.vcmpm false false 1 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpltps_x9_x1", mnemonic := "cmpltps", asm := "cmpltps %xmm9, %xmm1"
    , bytes := "410fc2c901", instr := ⟨.vcmp false false 1 .x1 .x9, 5⟩ }
  , { id := "cmpltpd_x1_x0", mnemonic := "cmpltpd", asm := "cmpltpd %xmm1, %xmm0"
    , bytes := "660fc2c101", instr := ⟨.vcmp false true 1 .x0 .x1, 5⟩ }
  , { id := "cmpltpd_x0_x0", mnemonic := "cmpltpd", asm := "cmpltpd %xmm0, %xmm0"
    , bytes := "660fc2c001", instr := ⟨.vcmp false true 1 .x0 .x0, 5⟩ }
  , { id := "cmpltpd_m_x0", mnemonic := "cmpltpd", asm := "cmpltpd (%rbx), %xmm0"
    , bytes := "660fc20301", instr := ⟨.vcmpm false true 1 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpltpd_x9_x1", mnemonic := "cmpltpd", asm := "cmpltpd %xmm9, %xmm1"
    , bytes := "66410fc2c901", instr := ⟨.vcmp false true 1 .x1 .x9, 6⟩ }
  , { id := "cmpltss_x1_x0", mnemonic := "cmpltss", asm := "cmpltss %xmm1, %xmm0"
    , bytes := "f30fc2c101", instr := ⟨.vcmp true false 1 .x0 .x1, 5⟩ }
  , { id := "cmpltss_x0_x0", mnemonic := "cmpltss", asm := "cmpltss %xmm0, %xmm0"
    , bytes := "f30fc2c001", instr := ⟨.vcmp true false 1 .x0 .x0, 5⟩ }
  , { id := "cmpltss_m_x0", mnemonic := "cmpltss", asm := "cmpltss (%rbx), %xmm0"
    , bytes := "f30fc20301", instr := ⟨.vcmpm true false 1 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpltss_x9_x1", mnemonic := "cmpltss", asm := "cmpltss %xmm9, %xmm1"
    , bytes := "f3410fc2c901", instr := ⟨.vcmp true false 1 .x1 .x9, 6⟩ }
  , { id := "cmpltsd_x1_x0", mnemonic := "cmpltsd", asm := "cmpltsd %xmm1, %xmm0"
    , bytes := "f20fc2c101", instr := ⟨.vcmp true true 1 .x0 .x1, 5⟩ }
  , { id := "cmpltsd_x0_x0", mnemonic := "cmpltsd", asm := "cmpltsd %xmm0, %xmm0"
    , bytes := "f20fc2c001", instr := ⟨.vcmp true true 1 .x0 .x0, 5⟩ }
  , { id := "cmpltsd_m_x0", mnemonic := "cmpltsd", asm := "cmpltsd (%rbx), %xmm0"
    , bytes := "f20fc20301", instr := ⟨.vcmpm true true 1 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpltsd_x9_x1", mnemonic := "cmpltsd", asm := "cmpltsd %xmm9, %xmm1"
    , bytes := "f2410fc2c901", instr := ⟨.vcmp true true 1 .x1 .x9, 6⟩ }
  , { id := "cmpleps_x1_x0", mnemonic := "cmpleps", asm := "cmpleps %xmm1, %xmm0"
    , bytes := "0fc2c102", instr := ⟨.vcmp false false 2 .x0 .x1, 4⟩ }
  , { id := "cmpleps_x0_x0", mnemonic := "cmpleps", asm := "cmpleps %xmm0, %xmm0"
    , bytes := "0fc2c002", instr := ⟨.vcmp false false 2 .x0 .x0, 4⟩ }
  , { id := "cmpleps_m_x0", mnemonic := "cmpleps", asm := "cmpleps (%rbx), %xmm0"
    , bytes := "0fc20302", instr := ⟨.vcmpm false false 2 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpleps_x9_x1", mnemonic := "cmpleps", asm := "cmpleps %xmm9, %xmm1"
    , bytes := "410fc2c902", instr := ⟨.vcmp false false 2 .x1 .x9, 5⟩ }
  , { id := "cmplepd_x1_x0", mnemonic := "cmplepd", asm := "cmplepd %xmm1, %xmm0"
    , bytes := "660fc2c102", instr := ⟨.vcmp false true 2 .x0 .x1, 5⟩ }
  , { id := "cmplepd_x0_x0", mnemonic := "cmplepd", asm := "cmplepd %xmm0, %xmm0"
    , bytes := "660fc2c002", instr := ⟨.vcmp false true 2 .x0 .x0, 5⟩ }
  , { id := "cmplepd_m_x0", mnemonic := "cmplepd", asm := "cmplepd (%rbx), %xmm0"
    , bytes := "660fc20302", instr := ⟨.vcmpm false true 2 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmplepd_x9_x1", mnemonic := "cmplepd", asm := "cmplepd %xmm9, %xmm1"
    , bytes := "66410fc2c902", instr := ⟨.vcmp false true 2 .x1 .x9, 6⟩ }
  , { id := "cmpless_x1_x0", mnemonic := "cmpless", asm := "cmpless %xmm1, %xmm0"
    , bytes := "f30fc2c102", instr := ⟨.vcmp true false 2 .x0 .x1, 5⟩ }
  , { id := "cmpless_x0_x0", mnemonic := "cmpless", asm := "cmpless %xmm0, %xmm0"
    , bytes := "f30fc2c002", instr := ⟨.vcmp true false 2 .x0 .x0, 5⟩ }
  , { id := "cmpless_m_x0", mnemonic := "cmpless", asm := "cmpless (%rbx), %xmm0"
    , bytes := "f30fc20302", instr := ⟨.vcmpm true false 2 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpless_x9_x1", mnemonic := "cmpless", asm := "cmpless %xmm9, %xmm1"
    , bytes := "f3410fc2c902", instr := ⟨.vcmp true false 2 .x1 .x9, 6⟩ }
  , { id := "cmplesd_x1_x0", mnemonic := "cmplesd", asm := "cmplesd %xmm1, %xmm0"
    , bytes := "f20fc2c102", instr := ⟨.vcmp true true 2 .x0 .x1, 5⟩ }
  , { id := "cmplesd_x0_x0", mnemonic := "cmplesd", asm := "cmplesd %xmm0, %xmm0"
    , bytes := "f20fc2c002", instr := ⟨.vcmp true true 2 .x0 .x0, 5⟩ }
  , { id := "cmplesd_m_x0", mnemonic := "cmplesd", asm := "cmplesd (%rbx), %xmm0"
    , bytes := "f20fc20302", instr := ⟨.vcmpm true true 2 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmplesd_x9_x1", mnemonic := "cmplesd", asm := "cmplesd %xmm9, %xmm1"
    , bytes := "f2410fc2c902", instr := ⟨.vcmp true true 2 .x1 .x9, 6⟩ }
  , { id := "cmpunordps_x1_x0", mnemonic := "cmpunordps", asm := "cmpunordps %xmm1, %xmm0"
    , bytes := "0fc2c103", instr := ⟨.vcmp false false 3 .x0 .x1, 4⟩ }
  , { id := "cmpunordps_x0_x0", mnemonic := "cmpunordps", asm := "cmpunordps %xmm0, %xmm0"
    , bytes := "0fc2c003", instr := ⟨.vcmp false false 3 .x0 .x0, 4⟩ }
  , { id := "cmpunordps_m_x0", mnemonic := "cmpunordps", asm := "cmpunordps (%rbx), %xmm0"
    , bytes := "0fc20303", instr := ⟨.vcmpm false false 3 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpunordps_x9_x1", mnemonic := "cmpunordps", asm := "cmpunordps %xmm9, %xmm1"
    , bytes := "410fc2c903", instr := ⟨.vcmp false false 3 .x1 .x9, 5⟩ }
  , { id := "cmpunordpd_x1_x0", mnemonic := "cmpunordpd", asm := "cmpunordpd %xmm1, %xmm0"
    , bytes := "660fc2c103", instr := ⟨.vcmp false true 3 .x0 .x1, 5⟩ }
  , { id := "cmpunordpd_x0_x0", mnemonic := "cmpunordpd", asm := "cmpunordpd %xmm0, %xmm0"
    , bytes := "660fc2c003", instr := ⟨.vcmp false true 3 .x0 .x0, 5⟩ }
  , { id := "cmpunordpd_m_x0", mnemonic := "cmpunordpd", asm := "cmpunordpd (%rbx), %xmm0"
    , bytes := "660fc20303", instr := ⟨.vcmpm false true 3 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpunordpd_x9_x1", mnemonic := "cmpunordpd", asm := "cmpunordpd %xmm9, %xmm1"
    , bytes := "66410fc2c903", instr := ⟨.vcmp false true 3 .x1 .x9, 6⟩ }
  , { id := "cmpunordss_x1_x0", mnemonic := "cmpunordss", asm := "cmpunordss %xmm1, %xmm0"
    , bytes := "f30fc2c103", instr := ⟨.vcmp true false 3 .x0 .x1, 5⟩ }
  , { id := "cmpunordss_x0_x0", mnemonic := "cmpunordss", asm := "cmpunordss %xmm0, %xmm0"
    , bytes := "f30fc2c003", instr := ⟨.vcmp true false 3 .x0 .x0, 5⟩ }
  , { id := "cmpunordss_m_x0", mnemonic := "cmpunordss", asm := "cmpunordss (%rbx), %xmm0"
    , bytes := "f30fc20303", instr := ⟨.vcmpm true false 3 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpunordss_x9_x1", mnemonic := "cmpunordss", asm := "cmpunordss %xmm9, %xmm1"
    , bytes := "f3410fc2c903", instr := ⟨.vcmp true false 3 .x1 .x9, 6⟩ }
  , { id := "cmpunordsd_x1_x0", mnemonic := "cmpunordsd", asm := "cmpunordsd %xmm1, %xmm0"
    , bytes := "f20fc2c103", instr := ⟨.vcmp true true 3 .x0 .x1, 5⟩ }
  , { id := "cmpunordsd_x0_x0", mnemonic := "cmpunordsd", asm := "cmpunordsd %xmm0, %xmm0"
    , bytes := "f20fc2c003", instr := ⟨.vcmp true true 3 .x0 .x0, 5⟩ }
  , { id := "cmpunordsd_m_x0", mnemonic := "cmpunordsd", asm := "cmpunordsd (%rbx), %xmm0"
    , bytes := "f20fc20303", instr := ⟨.vcmpm true true 3 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpunordsd_x9_x1", mnemonic := "cmpunordsd", asm := "cmpunordsd %xmm9, %xmm1"
    , bytes := "f2410fc2c903", instr := ⟨.vcmp true true 3 .x1 .x9, 6⟩ }
  , { id := "cmpneqps_x1_x0", mnemonic := "cmpneqps", asm := "cmpneqps %xmm1, %xmm0"
    , bytes := "0fc2c104", instr := ⟨.vcmp false false 4 .x0 .x1, 4⟩ }
  , { id := "cmpneqps_x0_x0", mnemonic := "cmpneqps", asm := "cmpneqps %xmm0, %xmm0"
    , bytes := "0fc2c004", instr := ⟨.vcmp false false 4 .x0 .x0, 4⟩ }
  , { id := "cmpneqps_m_x0", mnemonic := "cmpneqps", asm := "cmpneqps (%rbx), %xmm0"
    , bytes := "0fc20304", instr := ⟨.vcmpm false false 4 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpneqps_x9_x1", mnemonic := "cmpneqps", asm := "cmpneqps %xmm9, %xmm1"
    , bytes := "410fc2c904", instr := ⟨.vcmp false false 4 .x1 .x9, 5⟩ }
  , { id := "cmpneqpd_x1_x0", mnemonic := "cmpneqpd", asm := "cmpneqpd %xmm1, %xmm0"
    , bytes := "660fc2c104", instr := ⟨.vcmp false true 4 .x0 .x1, 5⟩ }
  , { id := "cmpneqpd_x0_x0", mnemonic := "cmpneqpd", asm := "cmpneqpd %xmm0, %xmm0"
    , bytes := "660fc2c004", instr := ⟨.vcmp false true 4 .x0 .x0, 5⟩ }
  , { id := "cmpneqpd_m_x0", mnemonic := "cmpneqpd", asm := "cmpneqpd (%rbx), %xmm0"
    , bytes := "660fc20304", instr := ⟨.vcmpm false true 4 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpneqpd_x9_x1", mnemonic := "cmpneqpd", asm := "cmpneqpd %xmm9, %xmm1"
    , bytes := "66410fc2c904", instr := ⟨.vcmp false true 4 .x1 .x9, 6⟩ }
  , { id := "cmpneqss_x1_x0", mnemonic := "cmpneqss", asm := "cmpneqss %xmm1, %xmm0"
    , bytes := "f30fc2c104", instr := ⟨.vcmp true false 4 .x0 .x1, 5⟩ }
  , { id := "cmpneqss_x0_x0", mnemonic := "cmpneqss", asm := "cmpneqss %xmm0, %xmm0"
    , bytes := "f30fc2c004", instr := ⟨.vcmp true false 4 .x0 .x0, 5⟩ }
  , { id := "cmpneqss_m_x0", mnemonic := "cmpneqss", asm := "cmpneqss (%rbx), %xmm0"
    , bytes := "f30fc20304", instr := ⟨.vcmpm true false 4 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpneqss_x9_x1", mnemonic := "cmpneqss", asm := "cmpneqss %xmm9, %xmm1"
    , bytes := "f3410fc2c904", instr := ⟨.vcmp true false 4 .x1 .x9, 6⟩ }
  , { id := "cmpneqsd_x1_x0", mnemonic := "cmpneqsd", asm := "cmpneqsd %xmm1, %xmm0"
    , bytes := "f20fc2c104", instr := ⟨.vcmp true true 4 .x0 .x1, 5⟩ }
  , { id := "cmpneqsd_x0_x0", mnemonic := "cmpneqsd", asm := "cmpneqsd %xmm0, %xmm0"
    , bytes := "f20fc2c004", instr := ⟨.vcmp true true 4 .x0 .x0, 5⟩ }
  , { id := "cmpneqsd_m_x0", mnemonic := "cmpneqsd", asm := "cmpneqsd (%rbx), %xmm0"
    , bytes := "f20fc20304", instr := ⟨.vcmpm true true 4 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpneqsd_x9_x1", mnemonic := "cmpneqsd", asm := "cmpneqsd %xmm9, %xmm1"
    , bytes := "f2410fc2c904", instr := ⟨.vcmp true true 4 .x1 .x9, 6⟩ }
  , { id := "cmpnltps_x1_x0", mnemonic := "cmpnltps", asm := "cmpnltps %xmm1, %xmm0"
    , bytes := "0fc2c105", instr := ⟨.vcmp false false 5 .x0 .x1, 4⟩ }
  , { id := "cmpnltps_x0_x0", mnemonic := "cmpnltps", asm := "cmpnltps %xmm0, %xmm0"
    , bytes := "0fc2c005", instr := ⟨.vcmp false false 5 .x0 .x0, 4⟩ }
  , { id := "cmpnltps_m_x0", mnemonic := "cmpnltps", asm := "cmpnltps (%rbx), %xmm0"
    , bytes := "0fc20305", instr := ⟨.vcmpm false false 5 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpnltps_x9_x1", mnemonic := "cmpnltps", asm := "cmpnltps %xmm9, %xmm1"
    , bytes := "410fc2c905", instr := ⟨.vcmp false false 5 .x1 .x9, 5⟩ }
  , { id := "cmpnltpd_x1_x0", mnemonic := "cmpnltpd", asm := "cmpnltpd %xmm1, %xmm0"
    , bytes := "660fc2c105", instr := ⟨.vcmp false true 5 .x0 .x1, 5⟩ }
  , { id := "cmpnltpd_x0_x0", mnemonic := "cmpnltpd", asm := "cmpnltpd %xmm0, %xmm0"
    , bytes := "660fc2c005", instr := ⟨.vcmp false true 5 .x0 .x0, 5⟩ }
  , { id := "cmpnltpd_m_x0", mnemonic := "cmpnltpd", asm := "cmpnltpd (%rbx), %xmm0"
    , bytes := "660fc20305", instr := ⟨.vcmpm false true 5 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnltpd_x9_x1", mnemonic := "cmpnltpd", asm := "cmpnltpd %xmm9, %xmm1"
    , bytes := "66410fc2c905", instr := ⟨.vcmp false true 5 .x1 .x9, 6⟩ }
  , { id := "cmpnltss_x1_x0", mnemonic := "cmpnltss", asm := "cmpnltss %xmm1, %xmm0"
    , bytes := "f30fc2c105", instr := ⟨.vcmp true false 5 .x0 .x1, 5⟩ }
  , { id := "cmpnltss_x0_x0", mnemonic := "cmpnltss", asm := "cmpnltss %xmm0, %xmm0"
    , bytes := "f30fc2c005", instr := ⟨.vcmp true false 5 .x0 .x0, 5⟩ }
  , { id := "cmpnltss_m_x0", mnemonic := "cmpnltss", asm := "cmpnltss (%rbx), %xmm0"
    , bytes := "f30fc20305", instr := ⟨.vcmpm true false 5 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnltss_x9_x1", mnemonic := "cmpnltss", asm := "cmpnltss %xmm9, %xmm1"
    , bytes := "f3410fc2c905", instr := ⟨.vcmp true false 5 .x1 .x9, 6⟩ }
  , { id := "cmpnltsd_x1_x0", mnemonic := "cmpnltsd", asm := "cmpnltsd %xmm1, %xmm0"
    , bytes := "f20fc2c105", instr := ⟨.vcmp true true 5 .x0 .x1, 5⟩ }
  , { id := "cmpnltsd_x0_x0", mnemonic := "cmpnltsd", asm := "cmpnltsd %xmm0, %xmm0"
    , bytes := "f20fc2c005", instr := ⟨.vcmp true true 5 .x0 .x0, 5⟩ }
  , { id := "cmpnltsd_m_x0", mnemonic := "cmpnltsd", asm := "cmpnltsd (%rbx), %xmm0"
    , bytes := "f20fc20305", instr := ⟨.vcmpm true true 5 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnltsd_x9_x1", mnemonic := "cmpnltsd", asm := "cmpnltsd %xmm9, %xmm1"
    , bytes := "f2410fc2c905", instr := ⟨.vcmp true true 5 .x1 .x9, 6⟩ }
  , { id := "cmpnleps_x1_x0", mnemonic := "cmpnleps", asm := "cmpnleps %xmm1, %xmm0"
    , bytes := "0fc2c106", instr := ⟨.vcmp false false 6 .x0 .x1, 4⟩ }
  , { id := "cmpnleps_x0_x0", mnemonic := "cmpnleps", asm := "cmpnleps %xmm0, %xmm0"
    , bytes := "0fc2c006", instr := ⟨.vcmp false false 6 .x0 .x0, 4⟩ }
  , { id := "cmpnleps_m_x0", mnemonic := "cmpnleps", asm := "cmpnleps (%rbx), %xmm0"
    , bytes := "0fc20306", instr := ⟨.vcmpm false false 6 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpnleps_x9_x1", mnemonic := "cmpnleps", asm := "cmpnleps %xmm9, %xmm1"
    , bytes := "410fc2c906", instr := ⟨.vcmp false false 6 .x1 .x9, 5⟩ }
  , { id := "cmpnlepd_x1_x0", mnemonic := "cmpnlepd", asm := "cmpnlepd %xmm1, %xmm0"
    , bytes := "660fc2c106", instr := ⟨.vcmp false true 6 .x0 .x1, 5⟩ }
  , { id := "cmpnlepd_x0_x0", mnemonic := "cmpnlepd", asm := "cmpnlepd %xmm0, %xmm0"
    , bytes := "660fc2c006", instr := ⟨.vcmp false true 6 .x0 .x0, 5⟩ }
  , { id := "cmpnlepd_m_x0", mnemonic := "cmpnlepd", asm := "cmpnlepd (%rbx), %xmm0"
    , bytes := "660fc20306", instr := ⟨.vcmpm false true 6 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnlepd_x9_x1", mnemonic := "cmpnlepd", asm := "cmpnlepd %xmm9, %xmm1"
    , bytes := "66410fc2c906", instr := ⟨.vcmp false true 6 .x1 .x9, 6⟩ }
  , { id := "cmpnless_x1_x0", mnemonic := "cmpnless", asm := "cmpnless %xmm1, %xmm0"
    , bytes := "f30fc2c106", instr := ⟨.vcmp true false 6 .x0 .x1, 5⟩ }
  , { id := "cmpnless_x0_x0", mnemonic := "cmpnless", asm := "cmpnless %xmm0, %xmm0"
    , bytes := "f30fc2c006", instr := ⟨.vcmp true false 6 .x0 .x0, 5⟩ }
  , { id := "cmpnless_m_x0", mnemonic := "cmpnless", asm := "cmpnless (%rbx), %xmm0"
    , bytes := "f30fc20306", instr := ⟨.vcmpm true false 6 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnless_x9_x1", mnemonic := "cmpnless", asm := "cmpnless %xmm9, %xmm1"
    , bytes := "f3410fc2c906", instr := ⟨.vcmp true false 6 .x1 .x9, 6⟩ }
  , { id := "cmpnlesd_x1_x0", mnemonic := "cmpnlesd", asm := "cmpnlesd %xmm1, %xmm0"
    , bytes := "f20fc2c106", instr := ⟨.vcmp true true 6 .x0 .x1, 5⟩ }
  , { id := "cmpnlesd_x0_x0", mnemonic := "cmpnlesd", asm := "cmpnlesd %xmm0, %xmm0"
    , bytes := "f20fc2c006", instr := ⟨.vcmp true true 6 .x0 .x0, 5⟩ }
  , { id := "cmpnlesd_m_x0", mnemonic := "cmpnlesd", asm := "cmpnlesd (%rbx), %xmm0"
    , bytes := "f20fc20306", instr := ⟨.vcmpm true true 6 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpnlesd_x9_x1", mnemonic := "cmpnlesd", asm := "cmpnlesd %xmm9, %xmm1"
    , bytes := "f2410fc2c906", instr := ⟨.vcmp true true 6 .x1 .x9, 6⟩ }
  , { id := "cmpordps_x1_x0", mnemonic := "cmpordps", asm := "cmpordps %xmm1, %xmm0"
    , bytes := "0fc2c107", instr := ⟨.vcmp false false 7 .x0 .x1, 4⟩ }
  , { id := "cmpordps_x0_x0", mnemonic := "cmpordps", asm := "cmpordps %xmm0, %xmm0"
    , bytes := "0fc2c007", instr := ⟨.vcmp false false 7 .x0 .x0, 4⟩ }
  , { id := "cmpordps_m_x0", mnemonic := "cmpordps", asm := "cmpordps (%rbx), %xmm0"
    , bytes := "0fc20307", instr := ⟨.vcmpm false false 7 .x0 { base := some .rbx }, 4⟩ }
  , { id := "cmpordps_x9_x1", mnemonic := "cmpordps", asm := "cmpordps %xmm9, %xmm1"
    , bytes := "410fc2c907", instr := ⟨.vcmp false false 7 .x1 .x9, 5⟩ }
  , { id := "cmpordpd_x1_x0", mnemonic := "cmpordpd", asm := "cmpordpd %xmm1, %xmm0"
    , bytes := "660fc2c107", instr := ⟨.vcmp false true 7 .x0 .x1, 5⟩ }
  , { id := "cmpordpd_x0_x0", mnemonic := "cmpordpd", asm := "cmpordpd %xmm0, %xmm0"
    , bytes := "660fc2c007", instr := ⟨.vcmp false true 7 .x0 .x0, 5⟩ }
  , { id := "cmpordpd_m_x0", mnemonic := "cmpordpd", asm := "cmpordpd (%rbx), %xmm0"
    , bytes := "660fc20307", instr := ⟨.vcmpm false true 7 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpordpd_x9_x1", mnemonic := "cmpordpd", asm := "cmpordpd %xmm9, %xmm1"
    , bytes := "66410fc2c907", instr := ⟨.vcmp false true 7 .x1 .x9, 6⟩ }
  , { id := "cmpordss_x1_x0", mnemonic := "cmpordss", asm := "cmpordss %xmm1, %xmm0"
    , bytes := "f30fc2c107", instr := ⟨.vcmp true false 7 .x0 .x1, 5⟩ }
  , { id := "cmpordss_x0_x0", mnemonic := "cmpordss", asm := "cmpordss %xmm0, %xmm0"
    , bytes := "f30fc2c007", instr := ⟨.vcmp true false 7 .x0 .x0, 5⟩ }
  , { id := "cmpordss_m_x0", mnemonic := "cmpordss", asm := "cmpordss (%rbx), %xmm0"
    , bytes := "f30fc20307", instr := ⟨.vcmpm true false 7 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpordss_x9_x1", mnemonic := "cmpordss", asm := "cmpordss %xmm9, %xmm1"
    , bytes := "f3410fc2c907", instr := ⟨.vcmp true false 7 .x1 .x9, 6⟩ }
  , { id := "cmpordsd_x1_x0", mnemonic := "cmpordsd", asm := "cmpordsd %xmm1, %xmm0"
    , bytes := "f20fc2c107", instr := ⟨.vcmp true true 7 .x0 .x1, 5⟩ }
  , { id := "cmpordsd_x0_x0", mnemonic := "cmpordsd", asm := "cmpordsd %xmm0, %xmm0"
    , bytes := "f20fc2c007", instr := ⟨.vcmp true true 7 .x0 .x0, 5⟩ }
  , { id := "cmpordsd_m_x0", mnemonic := "cmpordsd", asm := "cmpordsd (%rbx), %xmm0"
    , bytes := "f20fc20307", instr := ⟨.vcmpm true true 7 .x0 { base := some .rbx }, 5⟩ }
  , { id := "cmpordsd_x9_x1", mnemonic := "cmpordsd", asm := "cmpordsd %xmm9, %xmm1"
    , bytes := "f2410fc2c907", instr := ⟨.vcmp true true 7 .x1 .x9, 6⟩ }
  -- ⭐⭐⭐ D436 part A — CVTPS2PD's register form (the memory form: x86isa gives no reading, D436 §1; set AI's silicon
  -- referees it). Bytes from clang (`encode_forms`). ⛔ x86isa ABORTS THE WHOLE RUN at a ±0 source lane (D258's guard), so
  -- each source is ZERO-FREE in lanes 1:0 at all 88 (x2 and x9, by the reach census of D436 §19), where the 88 reach one
  -- SNaN or one denormal at most; these two vectors ALONE also run `cvtps2pdStates`, which supply them.
  , { id := "cvtps2pd_x2_x1", mnemonic := "cvtps2pd", asm := "cvtps2pd %xmm2, %xmm1"
    , bytes := "0f5aca", instr := ⟨.vcvtpk .ps2pd .x1 .x2, 3⟩ }
  , { id := "cvtps2pd_x9_x10", mnemonic := "cvtps2pd", asm := "cvtps2pd %xmm9, %xmm10"
    , bytes := "450f5ad1", instr := ⟨.vcvtpk .ps2pd .x10 .x9, 4⟩ }
  -- ⭐⭐⭐ D437 part A — MINPD/MAXPD at binary64, minps' shapes (batch 38): `%xmm1, %xmm0`, `%xmm9, %xmm1` (opposite signs,
  -- REX.B) and `0x10(%rbx), %xmm0` (0x2010 holds `a ^^^ c`: the 88's only NaN source, D437 §12). maxpd at minps'
  -- maxps pair: no demand reads maxpd's memory form, but its row claims `x,m`, so a vector exercises it. These five ALONE
  -- also run `minmaxStates` (D437 §12's REC), the SNaN, NaN-source, two-payload, ±0 and lane-1-only cases the 88 never
  -- present.
  , { id := "minpd_x1_x0", mnemonic := "minpd", asm := "minpd %xmm1, %xmm0"
    , bytes := "660f5dc1", instr := ⟨.vbin .minpd .x0 .x1, 4⟩ }
  , { id := "maxpd_x1_x0", mnemonic := "maxpd", asm := "maxpd %xmm1, %xmm0"
    , bytes := "660f5fc1", instr := ⟨.vbin .maxpd .x0 .x1, 4⟩ }
  , { id := "minpd_x9_x1", mnemonic := "minpd", asm := "minpd %xmm9, %xmm1"
    , bytes := "66410f5dc9", instr := ⟨.vbin .minpd .x1 .x9, 5⟩ }
  , { id := "minpd_m", mnemonic := "minpd", asm := "minpd 0x10(%rbx), %xmm0"
    , bytes := "660f5d4310", instr := ⟨.vbinm .minpd .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  , { id := "maxpd_m", mnemonic := "maxpd", asm := "maxpd 0x10(%rbx), %xmm0"
    , bytes := "660f5f4310", instr := ⟨.vbinm .maxpd .x0 { base := some .rbx, disp := 0x10 }, 5⟩ }
  -- ⭐ D437 part A — PREFETCHT1/T2, batch 22's reading: RIP only, so the vectors witness the length path and that nothing
  -- else moves; no arm for the hint (D91). A base and a displacement each, as the landed pair.
  , { id := "prefetcht1_m", mnemonic := "prefetcht1", asm := "prefetcht1 (%rbx)"
    , bytes := "0f1813", instr := ⟨.prefetch .t1 { base := some .rbx }, 3⟩ }
  , { id := "prefetcht1_d16", mnemonic := "prefetcht1", asm := "prefetcht1 0x10(%rbx)"
    , bytes := "0f185310", instr := ⟨.prefetch .t1 { base := some .rbx, disp := 0x10 }, 4⟩ }
  , { id := "prefetcht2_m", mnemonic := "prefetcht2", asm := "prefetcht2 (%rbx)"
    , bytes := "0f181b", instr := ⟨.prefetch .t2 { base := some .rbx }, 3⟩ }
  , { id := "prefetcht2_d24", mnemonic := "prefetcht2", asm := "prefetcht2 0x18(%rbx)"
    , bytes := "0f185b18", instr := ⟨.prefetch .t2 { base := some .rbx, disp := 0x18 }, 4⟩ }
  -- ⭐ D437 part A — SFENCE, LFENCE, PAUSE (F2 (A), `Op.hintop`): RIP only in a single-threaded model. MFENCE is not here:
  -- x86isa refuses it (D437 §1), so it is `siliconTable`'s row.
  , { id := "sfence", mnemonic := "sfence", asm := "sfence"
    , bytes := "0faef8", instr := ⟨.hintop .sfence, 3⟩ }
  , { id := "lfence", mnemonic := "lfence", asm := "lfence"
    , bytes := "0faee8", instr := ⟨.hintop .lfence, 3⟩ }
  , { id := "pause", mnemonic := "pause", asm := "pause"
    , bytes := "f390", instr := ⟨.hintop .pause, 2⟩ }
  -- ⭐ D413: THE INTEGER FORMS AT THE REGISTERS NO VECTOR NAMED (rbp, rsi, rdi, r8–r15, and the REX byte
  -- registers spl/bpl/sil/dil). Every byte string is the assembler's (D413 §2); `extRegStates` gives these
  -- registers nonzero, distinct values, without which `addq %r9, %r8` adds 0 to 0.
  , { id := "xr_mov_r8_r9", mnemonic := "mov", asm := "movq %r9, %r8"
    , bytes := "4d89c8", instr := ⟨.mov .q (R .r8) (R .r9), 3⟩ }
  , { id := "xr_add_r10_r11", mnemonic := "add", asm := "addq %r11, %r10"
    , bytes := "4d01da", instr := ⟨.bin .add .q (R .r10) (R .r11), 3⟩ }
  , { id := "xr_sub_r12_r13", mnemonic := "sub", asm := "subq %r13, %r12"
    , bytes := "4d29ec", instr := ⟨.bin .sub .q (R .r12) (R .r13), 3⟩ }
  , { id := "xr_and_r14_r15", mnemonic := "and", asm := "andq %r15, %r14"
    , bytes := "4d21fe", instr := ⟨.bin .and .q (R .r14) (R .r15), 3⟩ }
  , { id := "xr_or_r9_r8", mnemonic := "or", asm := "orq %r8, %r9"
    , bytes := "4d09c1", instr := ⟨.bin .or .q (R .r9) (R .r8), 3⟩ }
  , { id := "xr_xor_r11_r10", mnemonic := "xor", asm := "xorq %r10, %r11"
    , bytes := "4d31d3", instr := ⟨.bin .xor .q (R .r11) (R .r10), 3⟩ }
  , { id := "xr_cmp_r13_r12", mnemonic := "cmp", asm := "cmpq %r12, %r13"
    , bytes := "4d39e5", instr := ⟨.bin .cmp .q (R .r13) (R .r12), 3⟩ }
  , { id := "xr_test_r15_r14", mnemonic := "test", asm := "testq %r14, %r15"
    , bytes := "4d85f7", instr := ⟨.bin .test .q (R .r15) (R .r14), 3⟩ }
  , { id := "xr_mov_rbp_rsi", mnemonic := "mov", asm := "movq %rsi, %rbp"
    , bytes := "4889f5", instr := ⟨.mov .q (R .rbp) (R .rsi), 3⟩ }
  , { id := "xr_add_rdi_rbp", mnemonic := "add", asm := "addq %rbp, %rdi"
    , bytes := "4801ef", instr := ⟨.bin .add .q (R .rdi) (R .rbp), 3⟩ }
  , { id := "xr_sub_rsi_rdi", mnemonic := "sub", asm := "subq %rdi, %rsi"
    , bytes := "4829fe", instr := ⟨.bin .sub .q (R .rsi) (R .rdi), 3⟩ }
  , { id := "xr_and_rbp_r8", mnemonic := "and", asm := "andq %r8, %rbp"
    , bytes := "4c21c5", instr := ⟨.bin .and .q (R .rbp) (R .r8), 3⟩ }
  , { id := "xr_or_r9_rdi", mnemonic := "or", asm := "orq %rdi, %r9"
    , bytes := "4909f9", instr := ⟨.bin .or .q (R .r9) (R .rdi), 3⟩ }
  , { id := "xr_xor_rsi_rbp", mnemonic := "xor", asm := "xorq %rbp, %rsi"
    , bytes := "4831ee", instr := ⟨.bin .xor .q (R .rsi) (R .rbp), 3⟩ }
  , { id := "xr_cmp_rdi_rsi", mnemonic := "cmp", asm := "cmpq %rsi, %rdi"
    , bytes := "4839f7", instr := ⟨.bin .cmp .q (R .rdi) (R .rsi), 3⟩ }
  , { id := "xr_test_rbp_rdi", mnemonic := "test", asm := "testq %rdi, %rbp"
    , bytes := "4885fd", instr := ⟨.bin .test .q (R .rbp) (R .rdi), 3⟩ }
  , { id := "xr_imul_r12_r9", mnemonic := "imul", asm := "imulq %r9, %r12"
    , bytes := "4d0fafe1", instr := ⟨.imulr .q .r12 (R .r9) none, 4⟩ }
  , { id := "xr_imul_rsi_rbp", mnemonic := "imul", asm := "imulq %rbp, %rsi"
    , bytes := "480faff5", instr := ⟨.imulr .q .rsi (R .rbp) none, 4⟩ }
  , { id := "xr_cmp_r11_i8", mnemonic := "cmp", asm := "cmpq $-1, %r11"
    , bytes := "4983fbff", instr := ⟨.bin .cmp .q (R .r11) (.imm 0xffffffffffffffff), 4⟩ }
  , { id := "xr_cmp_r12_i32", mnemonic := "cmp", asm := "cmpq $0x12345678, %r12"
    , bytes := "4981fc78563412", instr := ⟨.bin .cmp .q (R .r12) (.imm 0x12345678), 7⟩ }
  , { id := "xr_movabs_r15", mnemonic := "mov", asm := "movabsq $0x1122334455667788, %r15"
    , bytes := "49bf8877665544332211", instr := ⟨.mov .q (R .r15) (.imm 0x1122334455667788), 10⟩ }
  , { id := "xr_mov_r10_i32", mnemonic := "mov", asm := "movq $0x12345678, %r10"
    , bytes := "49c7c278563412", instr := ⟨.mov .q (R .r10) (.imm 0x12345678), 7⟩ }
  , { id := "xr_neg_r13", mnemonic := "neg", asm := "negq %r13"
    , bytes := "49f7dd", instr := ⟨.un .neg .q (R .r13), 3⟩ }
  , { id := "xr_not_r14", mnemonic := "not", asm := "notq %r14"
    , bytes := "49f7d6", instr := ⟨.un .not .q (R .r14), 3⟩ }
  , { id := "xr_mul_r15", mnemonic := "mul", asm := "mulq %r15"
    , bytes := "49f7e7", instr := ⟨.muldiv .mul .q (R .r15), 3⟩ }
  , { id := "xr_div_r15", mnemonic := "div", asm := "divq %r15"
    , bytes := "49f7f7", instr := ⟨.muldiv .div .q (R .r15), 3⟩ }
  , { id := "xr_idiv_r14", mnemonic := "idiv", asm := "idivq %r14"
    , bytes := "49f7fe", instr := ⟨.muldiv .idiv .q (R .r14), 3⟩ }
  , { id := "xr_neg_rbp", mnemonic := "neg", asm := "negq %rbp"
    , bytes := "48f7dd", instr := ⟨.un .neg .q (R .rbp), 3⟩ }
  , { id := "xr_not_rsi", mnemonic := "not", asm := "notq %rsi"
    , bytes := "48f7d6", instr := ⟨.un .not .q (R .rsi), 3⟩ }
  , { id := "xr_mul_rdi", mnemonic := "mul", asm := "mulq %rdi"
    , bytes := "48f7e7", instr := ⟨.muldiv .mul .q (R .rdi), 3⟩ }
  , { id := "xr_div_rbp", mnemonic := "div", asm := "divq %rbp"
    , bytes := "48f7f5", instr := ⟨.muldiv .div .q (R .rbp), 3⟩ }
  , { id := "xr_idiv_rsi", mnemonic := "idiv", asm := "idivq %rsi"
    , bytes := "48f7fe", instr := ⟨.muldiv .idiv .q (R .rsi), 3⟩ }
  , { id := "xr_shl_r8_i5", mnemonic := "shl", asm := "shlq $5, %r8"
    , bytes := "49c1e005", instr := ⟨.shift .shl .q (R .r8) (.imm8 5), 4⟩ }
  , { id := "xr_shr_r9_i5", mnemonic := "shr", asm := "shrq $5, %r9"
    , bytes := "49c1e905", instr := ⟨.shift .shr .q (R .r9) (.imm8 5), 4⟩ }
  , { id := "xr_sar_r10_i5", mnemonic := "sar", asm := "sarq $5, %r10"
    , bytes := "49c1fa05", instr := ⟨.shift .sar .q (R .r10) (.imm8 5), 4⟩ }
  , { id := "xr_shl_r11_one", mnemonic := "shl", asm := "shlq %r11"
    , bytes := "49d1e3", instr := ⟨.shift .shl .q (R .r11) (.imm8 1), 3⟩ }
  , { id := "xr_shr_r12_one", mnemonic := "shr", asm := "shrq %r12"
    , bytes := "49d1ec", instr := ⟨.shift .shr .q (R .r12) (.imm8 1), 3⟩ }
  , { id := "xr_sar_r13_one", mnemonic := "sar", asm := "sarq %r13"
    , bytes := "49d1fd", instr := ⟨.shift .sar .q (R .r13) (.imm8 1), 3⟩ }
  , { id := "xr_shl_r14_cl", mnemonic := "shl", asm := "shlq %cl, %r14"
    , bytes := "49d3e6", instr := ⟨.shift .shl .q (R .r14) .cl, 3⟩ }
  , { id := "xr_shr_r15_cl", mnemonic := "shr", asm := "shrq %cl, %r15"
    , bytes := "49d3ef", instr := ⟨.shift .shr .q (R .r15) .cl, 3⟩ }
  , { id := "xr_sar_r8_cl", mnemonic := "sar", asm := "sarq %cl, %r8"
    , bytes := "49d3f8", instr := ⟨.shift .sar .q (R .r8) .cl, 3⟩ }
  , { id := "xr_shl_rbp_i3", mnemonic := "shl", asm := "shlq $3, %rbp"
    , bytes := "48c1e503", instr := ⟨.shift .shl .q (R .rbp) (.imm8 3), 4⟩ }
  , { id := "xr_shr_rsi_i3", mnemonic := "shr", asm := "shrq $3, %rsi"
    , bytes := "48c1ee03", instr := ⟨.shift .shr .q (R .rsi) (.imm8 3), 4⟩ }
  , { id := "xr_sar_rdi_i3", mnemonic := "sar", asm := "sarq $3, %rdi"
    , bytes := "48c1ff03", instr := ⟨.shift .sar .q (R .rdi) (.imm8 3), 4⟩ }
  , { id := "xr_sete_sil", mnemonic := "setcc", asm := "sete %sil"
    , bytes := "400f94c6", instr := ⟨.setcc .e (R .rsi), 4⟩ }
  , { id := "xr_setb_dil", mnemonic := "setcc", asm := "setb %dil"
    , bytes := "400f92c7", instr := ⟨.setcc .b (R .rdi), 4⟩ }
  , { id := "xr_setbe_bpl", mnemonic := "setcc", asm := "setbe %bpl"
    , bytes := "400f96c5", instr := ⟨.setcc .be (R .rbp), 4⟩ }
  , { id := "xr_setl_spl", mnemonic := "setcc", asm := "setl %spl"
    , bytes := "400f9cc4", instr := ⟨.setcc .l (R .rsp), 4⟩ }
  , { id := "xr_setle_r8b", mnemonic := "setcc", asm := "setle %r8b"
    , bytes := "410f9ec0", instr := ⟨.setcc .le (R .r8), 4⟩ }
  , { id := "xr_setne_r15b", mnemonic := "setcc", asm := "setne %r15b"
    , bytes := "410f95c7", instr := ⟨.setcc .ne (R .r15), 4⟩ }
  , { id := "xr_jo_back32", mnemonic := "jcc", asm := "jo .-200"
    , bytes := "0f8032ffffff", instr := ⟨.jcc .o 0xffffffffffffff32, 6⟩ }
  , { id := "xr_jb_back32", mnemonic := "jcc", asm := "jb .-200"
    , bytes := "0f8232ffffff", instr := ⟨.jcc .b 0xffffffffffffff32, 6⟩ }
  , { id := "xr_jae_back32", mnemonic := "jcc", asm := "jae .-200"
    , bytes := "0f8332ffffff", instr := ⟨.jcc .ae 0xffffffffffffff32, 6⟩ }
  , { id := "xr_je_back32", mnemonic := "jcc", asm := "je .-200"
    , bytes := "0f8432ffffff", instr := ⟨.jcc .e 0xffffffffffffff32, 6⟩ }
  , { id := "xr_jne_back32", mnemonic := "jcc", asm := "jne .-200"
    , bytes := "0f8532ffffff", instr := ⟨.jcc .ne 0xffffffffffffff32, 6⟩ }
  , { id := "xr_mov_r12_spm8", mnemonic := "mov", asm := "movq -8(%rsp), %r12"
    , bytes := "4c8b6424f8", instr := ⟨.mov .q (R .r12) (.mem { base := some .rsp, disp := 0xfffffffffffffff8 }), 5⟩ }
  , { id := "xr_mov_spm8_r13", mnemonic := "mov", asm := "movq %r13, -8(%rsp)"
    , bytes := "4c896c24f8", instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0xfffffffffffffff8 }) (R .r13), 5⟩ }
  , { id := "xr_mov_r14_bx16", mnemonic := "mov", asm := "movq 0x10(%rbx), %r14"
    , bytes := "4c8b7310", instr := ⟨.mov .q (R .r14) (.mem { base := some .rbx, disp := 0x10 }), 4⟩ }
  , { id := "xr_mov_bx8_r9", mnemonic := "mov", asm := "movq %r9, 8(%rbx)"
    , bytes := "4c894b08", instr := ⟨.mov .q (.mem { base := some .rbx, disp := 8 }) (R .r9), 4⟩ }
  -- ⭐⭐ D600 (row 311): THE OPERAND SHAPES AND THE ADDRESS KINDS THE CORPUS USES AND NO VECTOR RAN (docs/FORM-COVERAGE.md). The first twelve are LEAs over the
  -- swept RCX and RDX, one an address kind. A memory operand's address is 0x2000, the swept quadword, reached through RSP and RBX, the two registers fixed in EVERY pre-state (RSI and RDI move in two).
  , { id := "fm_lea_bi1", mnemonic := "lea", asm := "leaq (%rcx,%rdx,1), %rax"
    , bytes := "488d0411", instr := ⟨.lea .q .rax { base := some .rcx, index := some .rdx, scale := .s1 }, 4⟩ }
  , { id := "fm_lea_bi1d", mnemonic := "lea", asm := "leaq 0x12345678(%rcx,%rdx,1), %rax"
    , bytes := "488d841178563412", instr := ⟨.lea .q .rax { base := some .rcx, index := some .rdx, scale := .s1, disp := 0x12345678 }, 8⟩ }
  , { id := "fm_lea_bi2", mnemonic := "lea", asm := "leaq (%rcx,%rdx,2), %rax"
    , bytes := "488d0451", instr := ⟨.lea .q .rax { base := some .rcx, index := some .rdx, scale := .s2 }, 4⟩ }
  , { id := "fm_lea_bi2d", mnemonic := "lea", asm := "leaq -0x11(%rdx,%rcx,2), %rax"
    , bytes := "488d444aef", instr := ⟨.lea .q .rax { base := some .rdx, index := some .rcx, scale := .s2, disp := 0xffffffffffffffef }, 5⟩ }
  , { id := "fm_lea_bi4", mnemonic := "lea", asm := "leaq (%rdx,%rcx,4), %rax"
    , bytes := "488d048a", instr := ⟨.lea .q .rax { base := some .rdx, index := some .rcx, scale := .s4 }, 4⟩ }
  , { id := "fm_lea_bi8", mnemonic := "lea", asm := "leaq (%rcx,%rdx,8), %rax"
    , bytes := "488d04d1", instr := ⟨.lea .q .rax { base := some .rcx, index := some .rdx, scale := .s8 }, 4⟩ }
  , { id := "fm_lea_bi8d", mnemonic := "lea", asm := "leaq 0x7f(%rdx,%rcx,8), %rax"
    , bytes := "488d44ca7f", instr := ⟨.lea .q .rax { base := some .rdx, index := some .rcx, scale := .s8, disp := 0x7f }, 5⟩ }
  , { id := "fm_lea_i4", mnemonic := "lea", asm := "leaq (,%rcx,4), %rax"
    , bytes := "488d048d00000000", instr := ⟨.lea .q .rax { index := some .rcx, scale := .s4 }, 8⟩ }
  , { id := "fm_lea_i8", mnemonic := "lea", asm := "leaq (,%rcx,8), %rax"
    , bytes := "488d04cd00000000", instr := ⟨.lea .q .rax { index := some .rcx, scale := .s8 }, 8⟩ }
  , { id := "fm_lea_i8d", mnemonic := "lea", asm := "leaq -0x12345678(,%rdx,8), %rax"
    , bytes := "488d04d588a9cbed", instr := ⟨.lea .q .rax { index := some .rdx, scale := .s8, disp := 0xffffffffedcba988 }, 8⟩ }
  , { id := "fm_lea_abs0", mnemonic := "lea", asm := "leaq 0x0, %rax"
    , bytes := "488d042500000000", instr := ⟨.lea .q .rax { disp := 0 }, 8⟩ }
  , { id := "fm_lea_abs", mnemonic := "lea", asm := "leaq 0x2010, %rax"
    , bytes := "488d042510200000", instr := ⟨.lea .q .rax { disp := 0x2010 }, 8⟩ }
  , { id := "fm_mov_mr_w", mnemonic := "mov", asm := "movw %ax, -0xa000(%rsp,%rbx,2)"
    , bytes := "6689845c0060ffff", instr := ⟨.mov .w (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) (R .rax), 8⟩ }
  , { id := "fm_mov_rm_w", mnemonic := "mov", asm := "movw -0x8000(%rsp,%rbx,1), %ax"
    , bytes := "668b841c0080ffff", instr := ⟨.mov .w (R .rax) (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 8⟩ }
  , { id := "fm_mov_rm_b", mnemonic := "mov", asm := "movb -0x8000(%rsp,%rbx,1), %al"
    , bytes := "8a841c0080ffff", instr := ⟨.mov .b (R .rax) (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 7⟩ }
  , { id := "fm_mov_mh_b", mnemonic := "mov", asm := "movb %ah, (%rbx)"
    , bytes := "8823", instr := ⟨.mov .b (.mem { base := some .rbx }) (H .rax), 2⟩ }
  , { id := "fm_mov_hm_b", mnemonic := "mov", asm := "movb -0x16000(%rsp,%rbx,8), %ah"
    , bytes := "8aa4dc00a0feff", instr := ⟨.mov .b (H .rax) (.mem { base := some .rsp, index := some .rbx, scale := .s8, disp := 0xfffffffffffea000 }), 7⟩ }
  , { id := "fm_mov_hr_b", mnemonic := "mov", asm := "movb %cl, %ah"
    , bytes := "88cc", instr := ⟨.mov .b (H .rax) (R .rcx), 2⟩ }
  , { id := "fm_mov_rh_b", mnemonic := "mov", asm := "movb %ch, %al"
    , bytes := "88e8", instr := ⟨.mov .b (R .rax) (H .rcx), 2⟩ }
  , { id := "fm_mov_hh_b", mnemonic := "mov", asm := "movb %ch, %ah"
    , bytes := "88ec", instr := ⟨.mov .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_mov_hi_b", mnemonic := "mov", asm := "movb $0x5a, %ah"
    , bytes := "b45a", instr := ⟨.mov .b (H .rax) (.imm 0x5a), 2⟩ }
  , { id := "fm_mov_ri_w", mnemonic := "mov", asm := "movw $0x1234, %ax"
    , bytes := "66b83412", instr := ⟨.mov .w (R .rax) (.imm 0x1234), 4⟩ }
  , { id := "fm_movabs_rm", mnemonic := "mov", asm := "movabsq 0x2000, %rax"
    , bytes := "48a10020000000000000", instr := ⟨.mov .q (R .rax) (.mem { disp := 0x2000 }), 10⟩ }
  , { id := "fm_movsx_rm_wl", mnemonic := "movsx", asm := "movswl -0xa000(%rsp,%rbx,2), %eax"
    , bytes := "0fbf845c0060ffff", instr := ⟨.movx .sign .d .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 8⟩ }
  , { id := "fm_movsx_rm_bq", mnemonic := "movsx", asm := "movsbq -0x8000(%rsp,%rbx,1), %rax"
    , bytes := "480fbe841c0080ffff", instr := ⟨.movx .sign .q .b .rax (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 9⟩ }
  , { id := "fm_movsx_rm_bw", mnemonic := "movsx", asm := "movsbw -0xe000(%rsp,%rbx,4), %ax"
    , bytes := "660fbe849c0020ffff", instr := ⟨.movx .sign .w .b .rax (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_movsx_rh_bl", mnemonic := "movsx", asm := "movsbl %ch, %eax"
    , bytes := "0fbec5", instr := ⟨.movx .sign .d .b .rax (H .rcx), 3⟩ }
  , { id := "fm_movzx_rm_wq", mnemonic := "movzx", asm := "movzwq -0xe000(,%rbx,8), %rax"
    , bytes := "480fb704dd0020ffff", instr := ⟨.movx .zero .q .w .rax (.mem { index := some .rbx, scale := .s8, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_shl_r_cl_l", mnemonic := "shl", asm := "shll %cl, %eax"
    , bytes := "d3e0", instr := ⟨.shift .shl .d (R .rax) .cl, 2⟩ }
  , { id := "fm_shl_r_one_l", mnemonic := "shl", asm := "shll %eax"
    , bytes := "d1e0", instr := ⟨.shift .shl .d (R .rax) (.imm8 1), 2⟩ }
  , { id := "fm_shl_m_cl_l", mnemonic := "shl", asm := "shll %cl, -0xe000(%rsp,%rbx,4)"
    , bytes := "d3a49c0020ffff", instr := ⟨.shift .shl .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) .cl, 7⟩ }
  , { id := "fm_shl_m_one_l", mnemonic := "shl", asm := "shll -0xe000(%rsp,%rbx,4)"
    , bytes := "d1a49c0020ffff", instr := ⟨.shift .shl .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) (.imm8 1), 7⟩ }
  , { id := "fm_shl_m_one_w", mnemonic := "shl", asm := "shlw -0xa000(%rsp,%rbx,2)"
    , bytes := "66d1a45c0060ffff", instr := ⟨.shift .shl .w (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) (.imm8 1), 8⟩ }
  , { id := "fm_shl_h_one_b", mnemonic := "shl", asm := "shlb %ah"
    , bytes := "d0e4", instr := ⟨.shift .shl .b (H .rax) (.imm8 1), 2⟩ }
  , { id := "fm_shr_r_cl_l", mnemonic := "shr", asm := "shrl %cl, %eax"
    , bytes := "d3e8", instr := ⟨.shift .shr .d (R .rax) .cl, 2⟩ }
  , { id := "fm_shr_r_one_w", mnemonic := "shr", asm := "shrw %ax"
    , bytes := "66d1e8", instr := ⟨.shift .shr .w (R .rax) (.imm8 1), 3⟩ }
  , { id := "fm_shr_m_one_l", mnemonic := "shr", asm := "shrl -0xe000(%rsp,%rbx,4)"
    , bytes := "d1ac9c0020ffff", instr := ⟨.shift .shr .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) (.imm8 1), 7⟩ }
  , { id := "fm_sar_r_one_l", mnemonic := "sar", asm := "sarl %eax"
    , bytes := "d1f8", instr := ⟨.shift .sar .d (R .rax) (.imm8 1), 2⟩ }
  , { id := "fm_sar_r_cl_l", mnemonic := "sar", asm := "sarl %cl, %eax"
    , bytes := "d3f8", instr := ⟨.shift .sar .d (R .rax) .cl, 2⟩ }
  , { id := "fm_sar_r_one_w", mnemonic := "sar", asm := "sarw %ax"
    , bytes := "66d1f8", instr := ⟨.shift .sar .w (R .rax) (.imm8 1), 3⟩ }
  , { id := "fm_sar_m_cl_l", mnemonic := "sar", asm := "sarl %cl, -0xe000(%rsp,%rbx,4)"
    , bytes := "d3bc9c0020ffff", instr := ⟨.shift .sar .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) .cl, 7⟩ }
  , { id := "fm_sar_m_one_l", mnemonic := "sar", asm := "sarl -0xe000(%rsp,%rbx,4)"
    , bytes := "d1bc9c0020ffff", instr := ⟨.shift .sar .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) (.imm8 1), 7⟩ }
  , { id := "fm_sar_m_one_w", mnemonic := "sar", asm := "sarw -0xa000(%rsp,%rbx,2)"
    , bytes := "66d1bc5c0060ffff", instr := ⟨.shift .sar .w (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) (.imm8 1), 8⟩ }
  , { id := "fm_rol_m_i5_w", mnemonic := "rol", asm := "rolw $5, -0xa000(%rsp,%rbx,2)"
    , bytes := "66c1845c0060ffff05", instr := ⟨.rot .rol .w (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) (.imm8 5), 9⟩ }
  , { id := "fm_rol_r_cl_l", mnemonic := "rol", asm := "roll %cl, %eax"
    , bytes := "d3c0", instr := ⟨.rot .rol .d (R .rax) .cl, 2⟩ }
  , { id := "fm_ror_r_one_l", mnemonic := "ror", asm := "rorl %eax"
    , bytes := "d1c8", instr := ⟨.rot .ror .d (R .rax) (.imm8 1), 2⟩ }
  , { id := "fm_ror_r_one_w", mnemonic := "ror", asm := "rorw %ax"
    , bytes := "66d1c8", instr := ⟨.rot .ror .w (R .rax) (.imm8 1), 3⟩ }
  , { id := "fm_test_ih", mnemonic := "test", asm := "testb $0x5a, %ah"
    , bytes := "f6c45a", instr := ⟨.bin .test .b (H .rax) (.imm 0x5a), 3⟩ }
  , { id := "fm_test_hh", mnemonic := "test", asm := "testb %ch, %ah"
    , bytes := "84ec", instr := ⟨.bin .test .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_and_ih", mnemonic := "and", asm := "andb $0x5a, %ah"
    , bytes := "80e45a", instr := ⟨.bin .and .b (H .rax) (.imm 0x5a), 3⟩ }
  , { id := "fm_and_hh", mnemonic := "and", asm := "andb %ch, %ah"
    , bytes := "20ec", instr := ⟨.bin .and .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_or_ih", mnemonic := "or", asm := "orb $0x5a, %ah"
    , bytes := "80cc5a", instr := ⟨.bin .or .b (H .rax) (.imm 0x5a), 3⟩ }
  , { id := "fm_xor_ih", mnemonic := "xor", asm := "xorb $0x5a, %ah"
    , bytes := "80f45a", instr := ⟨.bin .xor .b (H .rax) (.imm 0x5a), 3⟩ }
  , { id := "fm_xor_hh", mnemonic := "xor", asm := "xorb %ch, %ah"
    , bytes := "30ec", instr := ⟨.bin .xor .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_cmp_ih", mnemonic := "cmp", asm := "cmpb $0x5a, %ah"
    , bytes := "80fc5a", instr := ⟨.bin .cmp .b (H .rax) (.imm 0x5a), 3⟩ }
  , { id := "fm_add_hr", mnemonic := "add", asm := "addb %ch, %al"
    , bytes := "00e8", instr := ⟨.bin .add .b (R .rax) (H .rcx), 2⟩ }
  , { id := "fm_add_hh", mnemonic := "add", asm := "addb %ch, %ah"
    , bytes := "00ec", instr := ⟨.bin .add .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_add_hm", mnemonic := "add", asm := "addb %ah, (%rbx)"
    , bytes := "0023", instr := ⟨.bin .add .b (.mem { base := some .rbx }) (H .rax), 2⟩ }
  , { id := "fm_add_ww", mnemonic := "add", asm := "addw %cx, %ax"
    , bytes := "6601c8", instr := ⟨.bin .add .w (R .rax) (R .rcx), 3⟩ }
  , { id := "fm_sub_hr", mnemonic := "sub", asm := "subb %ch, %al"
    , bytes := "28e8", instr := ⟨.bin .sub .b (R .rax) (H .rcx), 2⟩ }
  , { id := "fm_sub_hh", mnemonic := "sub", asm := "subb %ch, %ah"
    , bytes := "28ec", instr := ⟨.bin .sub .b (H .rax) (H .rcx), 2⟩ }
  , { id := "fm_sub_ww", mnemonic := "sub", asm := "subw %cx, %ax"
    , bytes := "6629c8", instr := ⟨.bin .sub .w (R .rax) (R .rcx), 3⟩ }
  , { id := "fm_neg_w", mnemonic := "neg", asm := "negw %ax"
    , bytes := "66f7d8", instr := ⟨.un .neg .w (R .rax), 3⟩ }
  , { id := "fm_not_w", mnemonic := "not", asm := "notw %ax"
    , bytes := "66f7d0", instr := ⟨.un .not .w (R .rax), 3⟩ }
  , { id := "fm_dec_h", mnemonic := "dec", asm := "decb %ah"
    , bytes := "fecc", instr := ⟨.un .dec .b (H .rax), 2⟩ }
  , { id := "fm_xchg_rh_b", mnemonic := "xchg", asm := "xchgb %al, %ch"
    , bytes := "86e8", instr := ⟨.xchg .b (H .rcx) (R .rax), 2⟩ }
  , { id := "fm_imul2_rm_l", mnemonic := "imul", asm := "imull -0xe000(%rsp,%rbx,4), %eax"
    , bytes := "0faf849c0020ffff", instr := ⟨.imulr .d .rax (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }) none, 8⟩ }
  , { id := "fm_imul2_rm_w", mnemonic := "imul", asm := "imulw -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "660faf845c0060ffff", instr := ⟨.imulr .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) none, 9⟩ }
  , { id := "fm_imul3_rm_w", mnemonic := "imul", asm := "imulw $0x1234, -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "6669845c0060ffff3412", instr := ⟨.imulr .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) (some 0x1234), 10⟩ }
  , { id := "fm_idiv_m_l", mnemonic := "idiv", asm := "idivl -0xe000(%rsp,%rbx,4)"
    , bytes := "f7bc9c0020ffff", instr := ⟨.muldiv .idiv .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 7⟩ }
  , { id := "fm_div_m_l", mnemonic := "div", asm := "divl -0xe000(%rsp,%rbx,4)"
    , bytes := "f7b49c0020ffff", instr := ⟨.muldiv .div .d (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 7⟩ }
  , { id := "fm_div_m_w", mnemonic := "div", asm := "divw -0xa000(%rsp,%rbx,2)"
    , bytes := "66f7b45c0060ffff", instr := ⟨.muldiv .div .w (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 8⟩ }
  , { id := "fm_cmovg_rr_q", mnemonic := "cmovcc", asm := "cmovgq %rcx, %rax"
    , bytes := "480f4fc1", instr := ⟨.cmov .g .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovle_rr_q", mnemonic := "cmovcc", asm := "cmovleq %rcx, %rax"
    , bytes := "480f4ec1", instr := ⟨.cmov .le .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovs_rr_q", mnemonic := "cmovcc", asm := "cmovsq %rcx, %rax"
    , bytes := "480f48c1", instr := ⟨.cmov .s .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmova_rr_q", mnemonic := "cmovcc", asm := "cmovaq %rcx, %rax"
    , bytes := "480f47c1", instr := ⟨.cmov .a .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovbe_rr_q", mnemonic := "cmovcc", asm := "cmovbeq %rcx, %rax"
    , bytes := "480f46c1", instr := ⟨.cmov .be .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovl_rr_q", mnemonic := "cmovcc", asm := "cmovlq %rcx, %rax"
    , bytes := "480f4cc1", instr := ⟨.cmov .l .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovge_rr_q", mnemonic := "cmovcc", asm := "cmovgeq %rcx, %rax"
    , bytes := "480f4dc1", instr := ⟨.cmov .ge .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovp_rr_q", mnemonic := "cmovcc", asm := "cmovpq %rcx, %rax"
    , bytes := "480f4ac1", instr := ⟨.cmov .p .q .rax (R .rcx), 4⟩ }
  , { id := "fm_cmovne_rm_q", mnemonic := "cmovcc", asm := "cmovneq %fs:-0xffd8(,%rbx,8), %rax"
    , bytes := "64480f4504dd2800ffff", instr := ⟨.cmov .ne .q .rax (.mem { index := some .rbx, scale := .s8, disp := 0xffffffffffff0028, seg := some .fs }), 10⟩ }
  , { id := "fm_cmove_rm_q", mnemonic := "cmovcc", asm := "cmoveq -0xe000(%rsp,%rbx,4), %rax"
    , bytes := "480f44849c0020ffff", instr := ⟨.cmov .e .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovae_rm_q", mnemonic := "cmovcc", asm := "cmovaeq -0xe000(,%rbx,8), %rax"
    , bytes := "480f4304dd0020ffff", instr := ⟨.cmov .ae .q .rax (.mem { index := some .rbx, scale := .s8, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovns_rm_q", mnemonic := "cmovcc", asm := "cmovnsq -0x8000(%rsp,%rbx,1), %rax"
    , bytes := "480f49841c0080ffff", instr := ⟨.cmov .ns .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 9⟩ }
  , { id := "fm_cmovb_rm_q", mnemonic := "cmovcc", asm := "cmovbq -0x16000(%rsp,%rbx,8), %rax"
    , bytes := "480f4284dc00a0feff", instr := ⟨.cmov .b .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s8, disp := 0xfffffffffffea000 }), 9⟩ }
  , { id := "fm_cmova_rm_q", mnemonic := "cmovcc", asm := "cmovaq -0xe000(%rsp,%rbx,4), %rax"
    , bytes := "480f47849c0020ffff", instr := ⟨.cmov .a .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovs_rm_q", mnemonic := "cmovcc", asm := "cmovsq -0xe000(,%rbx,8), %rax"
    , bytes := "480f4804dd0020ffff", instr := ⟨.cmov .s .q .rax (.mem { index := some .rbx, scale := .s8, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovg_rm_q", mnemonic := "cmovcc", asm := "cmovgq -0x8000(%rsp,%rbx,1), %rax"
    , bytes := "480f4f841c0080ffff", instr := ⟨.cmov .g .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 9⟩ }
  , { id := "fm_cmovbe_rm_q", mnemonic := "cmovcc", asm := "cmovbeq -0x16000(%rsp,%rbx,8), %rax"
    , bytes := "480f4684dc00a0feff", instr := ⟨.cmov .be .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s8, disp := 0xfffffffffffea000 }), 9⟩ }
  , { id := "fm_cmovl_rm_q", mnemonic := "cmovcc", asm := "cmovlq -0xe000(%rsp,%rbx,4), %rax"
    , bytes := "480f4c849c0020ffff", instr := ⟨.cmov .l .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s4, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovge_rm_q", mnemonic := "cmovcc", asm := "cmovgeq -0xe000(,%rbx,8), %rax"
    , bytes := "480f4d04dd0020ffff", instr := ⟨.cmov .ge .q .rax (.mem { index := some .rbx, scale := .s8, disp := 0xffffffffffff2000 }), 9⟩ }
  , { id := "fm_cmovp_rm_q", mnemonic := "cmovcc", asm := "cmovpq -0x8000(%rsp,%rbx,1), %rax"
    , bytes := "480f4a841c0080ffff", instr := ⟨.cmov .p .q .rax (.mem { base := some .rsp, index := some .rbx, scale := .s1, disp := 0xffffffffffff8000 }), 9⟩ }
  , { id := "fm_cmovns_rm_w", mnemonic := "cmovcc", asm := "cmovnsw -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "660f49845c0060ffff", instr := ⟨.cmov .ns .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 9⟩ }
  , { id := "fm_cmovs_rm_w", mnemonic := "cmovcc", asm := "cmovsw -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "660f48845c0060ffff", instr := ⟨.cmov .s .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 9⟩ }
  , { id := "fm_cmove_rm_w", mnemonic := "cmovcc", asm := "cmovew -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "660f44845c0060ffff", instr := ⟨.cmov .e .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 9⟩ }
  , { id := "fm_cmovne_rm_w", mnemonic := "cmovcc", asm := "cmovnew -0xa000(%rsp,%rbx,2), %ax"
    , bytes := "660f45845c0060ffff", instr := ⟨.cmov .ne .w .rax (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 9⟩ }
  , { id := "fm_divps_rr", mnemonic := "divps", asm := "divps %xmm1, %xmm0"
    , bytes := "0f5ec1", instr := ⟨.vparith .div false .x0 .x1, 3⟩ }
  , { id := "fm_rep_retq", mnemonic := "retq", asm := "rep retq"
    , bytes := "f3c3", instr := ⟨.ret, 2⟩ }
  -- ⭐ D600 §5 (row 314): FS with NO displacement, the two address kinds left. They run in their own states (`fsBareBase`, `statesFor`), FS's base moved so that both read 0x2010.
  , { id := "fm_mov_fs_b", mnemonic := "mov", asm := "movq %fs:(%rbx), %rax"
    , bytes := "64488b03", instr := ⟨.mov .q (R .rax) (.mem { base := some .rbx, seg := some .fs }), 4⟩ }
  , { id := "fm_mov_fs_0", mnemonic := "mov", asm := "movq %fs:0x0, %rax"
    , bytes := "64488b042500000000", instr := ⟨.mov .q (R .rax) (.mem { seg := some .fs }), 9⟩ }
  -- ⭐ D619 (row 340): the 15 locked forms of the corpus that only an unlocked vector had (D618 §1), one vector a form, each its unlocked sibling's with the prefix.
  , { id := "lock_cmpxchg_m_l", mnemonic := "cmpxchg", asm := "lock cmpxchgl %edx, (%rbx)"
    , bytes := "f00fb113", instr := ⟨.cmpxchg .d (.mem { base := some .rbx, lock := true }) .rdx, 4⟩ }
  , { id := "lock_xadd_m_l", mnemonic := "xadd", asm := "lock xaddl %ecx, (%rbx)"
    , bytes := "f00fc10b", instr := ⟨.xadd .d (.mem { base := some .rbx, lock := true }) .rcx, 4⟩ }
  , { id := "lock_xadd_m_b", mnemonic := "xadd", asm := "lock xaddb %cl, (%rbx)"
    , bytes := "f00fc00b", instr := ⟨.xadd .b (.mem { base := some .rbx, lock := true }) .rcx, 4⟩ }
  , { id := "lock_add_mi_l", mnemonic := "add", asm := "lock addl $0x12345678, (%rbx)"
    , bytes := "f0810378563412", instr := ⟨.bin .add .d (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 7⟩ }
  , { id := "lock_sub_mi_l", mnemonic := "sub", asm := "lock subl $0x12345678, (%rbx)"
    , bytes := "f0812b78563412", instr := ⟨.bin .sub .d (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 7⟩ }
  , { id := "lock_add_mi_q", mnemonic := "add", asm := "lock addq $0x12345678, (%rbx)"
    , bytes := "f048810378563412", instr := ⟨.bin .add .q (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 8⟩ }
  , { id := "lock_or_mi_q", mnemonic := "or", asm := "lock orq $0x12345678, (%rbx)"
    , bytes := "f048810b78563412", instr := ⟨.bin .or .q (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 8⟩ }
  , { id := "lock_sub_mi_q", mnemonic := "sub", asm := "lock subq $0x12345678, (%rbx)"
    , bytes := "f048812b78563412", instr := ⟨.bin .sub .q (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 8⟩ }
  , { id := "lock_and_mi_l", mnemonic := "and", asm := "lock andl $0x12345678, (%rbx)"
    , bytes := "f0812378563412", instr := ⟨.bin .and .d (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 7⟩ }
  , { id := "lock_or_mi_l", mnemonic := "or", asm := "lock orl $0x12345678, (%rbx)"
    , bytes := "f0810b78563412", instr := ⟨.bin .or .d (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 7⟩ }
  , { id := "lock_add_mi_b", mnemonic := "add", asm := "lock addb $0x5a, (%rbx)"
    , bytes := "f080035a", instr := ⟨.bin .add .b (.mem { base := some .rbx, lock := true }) (.imm 0x5a), 4⟩ }
  , { id := "lock_or_mr_l", mnemonic := "or", asm := "lock orl %ecx, (%rbx)"
    , bytes := "f0090b", instr := ⟨.bin .or .d (.mem { base := some .rbx, lock := true }) (R .rcx), 3⟩ }
  , { id := "lock_add_mr_l", mnemonic := "add", asm := "lock addl %ecx, (%rbx)"
    , bytes := "f0010b", instr := ⟨.bin .add .d (.mem { base := some .rbx, lock := true }) (R .rcx), 3⟩ }
  , { id := "lock_sub_mr_l", mnemonic := "sub", asm := "lock subl %ecx, (%rbx)"
    , bytes := "f0290b", instr := ⟨.bin .sub .d (.mem { base := some .rbx, lock := true }) (R .rcx), 3⟩ }
  , { id := "lock_bts_mi_l", mnemonic := "bts", asm := "lock btsl $5, (%rbx)"
    , bytes := "f00fba2b05", instr := ⟨.bit .bts .d (.mem { base := some .rbx, lock := true }) (.imm 5), 5⟩ }
  -- ⭐ D619 §4: the 16 locked forms of the kernel that only an unlocked vector had.
  , { id := "lock_or_mi_b", mnemonic := "or", asm := "lock orb $0x5a, (%rbx)"
    , bytes := "f0800b5a", instr := ⟨.bin .or .b (.mem { base := some .rbx, lock := true }) (.imm 0x5a), 4⟩ }
  , { id := "lock_and_mi_b", mnemonic := "and", asm := "lock andb $0x5a, (%rbx)"
    , bytes := "f080235a", instr := ⟨.bin .and .b (.mem { base := some .rbx, lock := true }) (.imm 0x5a), 4⟩ }
  , { id := "lock_bts_mr_q", mnemonic := "bts", asm := "lock btsq %rcx, (%rbx)"
    , bytes := "f0480fab0b", instr := ⟨.bit .bts .q (.mem { base := some .rbx, lock := true }) (R .rcx), 5⟩ }
  , { id := "lock_btr_mr_q", mnemonic := "btr", asm := "lock btrq %rcx, (%rbx)"
    , bytes := "f0480fb30b", instr := ⟨.bit .btr .q (.mem { base := some .rbx, lock := true }) (R .rcx), 5⟩ }
  , { id := "lock_inc_m_q", mnemonic := "inc", asm := "lock incq (%rbx)"
    , bytes := "f048ff03", instr := ⟨.un .inc .q (.mem { base := some .rbx, lock := true }), 4⟩ }
  , { id := "lock_dec_m_q", mnemonic := "dec", asm := "lock decq (%rbx)"
    , bytes := "f048ff0b", instr := ⟨.un .dec .q (.mem { base := some .rbx, lock := true }), 4⟩ }
  , { id := "lock_btr_mi_q", mnemonic := "btr", asm := "lock btrq $5, (%rbx)"
    , bytes := "f0480fba3305", instr := ⟨.bit .btr .q (.mem { base := some .rbx, lock := true }) (.imm 5), 6⟩ }
  , { id := "lock_sub_mr_q", mnemonic := "sub", asm := "lock subq %rcx, (%rbx)"
    , bytes := "f048290b", instr := ⟨.bin .sub .q (.mem { base := some .rbx, lock := true }) (R .rcx), 4⟩ }
  , { id := "lock_and_mr_q", mnemonic := "and", asm := "lock andq %rcx, (%rbx)"
    , bytes := "f048210b", instr := ⟨.bin .and .q (.mem { base := some .rbx, lock := true }) (R .rcx), 4⟩ }
  , { id := "lock_and_mi_q", mnemonic := "and", asm := "lock andq $0x12345678, (%rbx)"
    , bytes := "f048812378563412", instr := ⟨.bin .and .q (.mem { base := some .rbx, lock := true }) (.imm 0x12345678), 8⟩ }
  , { id := "lock_and_mr_l", mnemonic := "and", asm := "lock andl %ecx, (%rbx)"
    , bytes := "f0210b", instr := ⟨.bin .and .d (.mem { base := some .rbx, lock := true }) (R .rcx), 3⟩ }
  , { id := "lock_xor_mr_l", mnemonic := "xor", asm := "lock xorl %ecx, (%rbx)"
    , bytes := "f0310b", instr := ⟨.bin .xor .d (.mem { base := some .rbx, lock := true }) (R .rcx), 3⟩ }
  , { id := "lock_xor_mr_q", mnemonic := "xor", asm := "lock xorq %rcx, (%rbx)"
    , bytes := "f048310b", instr := ⟨.bin .xor .q (.mem { base := some .rbx, lock := true }) (R .rcx), 4⟩ }
  , { id := "lock_xor_mi_b", mnemonic := "xor", asm := "lock xorb $0x5a, (%rbx)"
    , bytes := "f080335a", instr := ⟨.bin .xor .b (.mem { base := some .rbx, lock := true }) (.imm 0x5a), 4⟩ }
  , { id := "lock_cmpxchg_m_b", mnemonic := "cmpxchg", asm := "lock cmpxchgb %dl, (%rbx)"
    , bytes := "f00fb013", instr := ⟨.cmpxchg .b (.mem { base := some .rbx, lock := true }) .rdx, 4⟩ }
  , { id := "lock_cmpxchg_m_w", mnemonic := "cmpxchg", asm := "lock cmpxchgw %dx, (%rbx)"
    , bytes := "66f00fb113", instr := ⟨.cmpxchg .w (.mem { base := some .rbx, lock := true }) .rdx, 5⟩ }
  -- ⭐ D653 (row 387): a count from CL at the ten pairs of operation and width that no vector had. The roster's rows (`r,cl blqw`) named them already.
  , { id := "shl_r_cl_w", mnemonic := "shl", asm := "shlw %cl, %ax"
    , bytes := "66d3e0", instr := ⟨.shift .shl .w (R .rax) .cl, 3⟩ }
  , { id := "shr_r_cl_w", mnemonic := "shr", asm := "shrw %cl, %ax"
    , bytes := "66d3e8", instr := ⟨.shift .shr .w (R .rax) .cl, 3⟩ }
  , { id := "sar_r_cl_w", mnemonic := "sar", asm := "sarw %cl, %ax"
    , bytes := "66d3f8", instr := ⟨.shift .sar .w (R .rax) .cl, 3⟩ }
  , { id := "rol_r_cl_w", mnemonic := "rol", asm := "rolw %cl, %ax"
    , bytes := "66d3c0", instr := ⟨.rot .rol .w (R .rax) .cl, 3⟩ }
  , { id := "ror_r_cl_w", mnemonic := "ror", asm := "rorw %cl, %ax"
    , bytes := "66d3c8", instr := ⟨.rot .ror .w (R .rax) .cl, 3⟩ }
  , { id := "rcl_r_cl_w", mnemonic := "rcl", asm := "rclw %cl, %ax"
    , bytes := "66d3d0", instr := ⟨.rot .rcl .w (R .rax) .cl, 3⟩ }
  , { id := "rcr_r_cl_w", mnemonic := "rcr", asm := "rcrw %cl, %ax"
    , bytes := "66d3d8", instr := ⟨.rot .rcr .w (R .rax) .cl, 3⟩ }
  , { id := "ror_r_cl_l", mnemonic := "ror", asm := "rorl %cl, %eax"
    , bytes := "d3c8", instr := ⟨.rot .ror .d (R .rax) .cl, 2⟩ }
  , { id := "rcl_r_cl_l", mnemonic := "rcl", asm := "rcll %cl, %eax"
    , bytes := "d3d0", instr := ⟨.rot .rcl .d (R .rax) .cl, 2⟩ }
  , { id := "rcr_r_cl_l", mnemonic := "rcr", asm := "rcrl %cl, %eax"
    , bytes := "d3d8", instr := ⟨.rot .rcr .d (R .rax) .cl, 2⟩ }
  -- ⭐ D677 (row 427): operands that are ONE register, or a register that the form also reads or writes by itself. 212 of 252 families had no
  -- such vector, and D676's defect (XADD and XCHG stored at the address that they had just loaded) stood behind that. The forms with two
  -- writes, an implied register, a count from CL or RSP come first, for there an order can matter.
  , { id := "xadd_same_q", mnemonic := "xadd", asm := "xaddq %rax, %rax"
    , bytes := "480fc1c0", instr := ⟨.xadd .q (R .rax) .rax, 4⟩ }
  , { id := "xadd_same_l", mnemonic := "xadd", asm := "xaddl %ecx, %ecx"
    , bytes := "0fc1c9", instr := ⟨.xadd .d (R .rcx) .rcx, 3⟩ }
  , { id := "xadd_same_b", mnemonic := "xadd", asm := "xaddb %cl, %cl"
    , bytes := "0fc0c9", instr := ⟨.xadd .b (R .rcx) .rcx, 3⟩ }
  , { id := "xadd_al_ah", mnemonic := "xadd", asm := "xaddb %al, %ah"
    , bytes := "0fc0c4", instr := ⟨.xadd .b (H .rax) .rax, 3⟩ }
  , { id := "xadd_own_base_q", mnemonic := "xadd", asm := "xaddq %rbx, (%rbx)"
    , bytes := "480fc11b", instr := ⟨.xadd .q (M .rbx) .rbx, 4⟩ }
  , { id := "xadd_own_base_b", mnemonic := "xadd", asm := "xaddb %bl, (%rbx)"
    , bytes := "0fc01b", instr := ⟨.xadd .b (M .rbx) .rbx, 3⟩ }
  , { id := "lock_xadd_own_base_l", mnemonic := "xadd", asm := "lock xaddl %ebx, (%rbx)"
    , bytes := "f00fc11b", instr := ⟨.xadd .d (.mem { base := some .rbx, lock := true }) .rbx, 4⟩ }
  , { id := "xadd_own_index_q", mnemonic := "xadd", asm := "xaddq %rbx, -0xa000(%rsp,%rbx,2)"
    , bytes := "480fc19c5c0060ffff", instr := ⟨.xadd .q (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }) .rbx, 9⟩ }
  , { id := "xchg_same_w", mnemonic := "xchg", asm := "xchgw %cx, %cx"
    , bytes := "6687c9", instr := ⟨.xchg .w (R .rcx) (R .rcx), 3⟩ }
  , { id := "xchg_al_ah", mnemonic := "xchg", asm := "xchgb %al, %ah"
    , bytes := "86e0", instr := ⟨.xchg .b (H .rax) (R .rax), 2⟩ }
  , { id := "xchg_own_base_q", mnemonic := "xchg", asm := "xchgq %rbx, (%rbx)"
    , bytes := "48871b", instr := ⟨.xchg .q (M .rbx) (R .rbx), 3⟩ }
  -- The next three name the register FIRST in the AST; the bytes are the ones of the other order. It is the order that D676 mended.
  , { id := "xchg_own_base_ar_q", mnemonic := "xchg", asm := "xchgq %rbx, (%rbx)"
    , bytes := "48871b", instr := ⟨.xchg .q (R .rbx) (M .rbx), 3⟩ }
  , { id := "xchg_own_base_ar_l", mnemonic := "xchg", asm := "xchgl %ebx, (%rbx)"
    , bytes := "871b", instr := ⟨.xchg .d (R .rbx) (M .rbx), 2⟩ }
  , { id := "xchg_own_index_ar_q", mnemonic := "xchg", asm := "xchgq %rbx, -0xa000(%rsp,%rbx,2)"
    , bytes := "48879c5c0060ffff", instr := ⟨.xchg .q (R .rbx) (.mem { base := some .rsp, index := some .rbx, scale := .s2, disp := 0xffffffffffff6000 }), 8⟩ }
  -- RAX as the destination is compared with itself: ZF is 1 in every state, and what is asked is that the source arrives.
  , { id := "cmpxchg_acc_dst_q", mnemonic := "cmpxchg", asm := "cmpxchgq %rcx, %rax"
    , bytes := "480fb1c8", instr := ⟨.cmpxchg .q (R .rax) .rcx, 4⟩ }
  , { id := "cmpxchg_acc_dst_l", mnemonic := "cmpxchg", asm := "cmpxchgl %ecx, %eax"
    , bytes := "0fb1c8", instr := ⟨.cmpxchg .d (R .rax) .rcx, 3⟩ }
  , { id := "cmpxchg_acc_src_q", mnemonic := "cmpxchg", asm := "cmpxchgq %rax, %rcx"
    , bytes := "480fb1c1", instr := ⟨.cmpxchg .q (R .rcx) .rax, 4⟩ }
  , { id := "cmpxchg_acc_src_l", mnemonic := "cmpxchg", asm := "cmpxchgl %eax, %ecx"
    , bytes := "0fb1c1", instr := ⟨.cmpxchg .d (R .rcx) .rax, 3⟩ }
  , { id := "cmpxchg_acc_src_m", mnemonic := "cmpxchg", asm := "cmpxchgq %rax, (%rbx)"
    , bytes := "480fb103", instr := ⟨.cmpxchg .q (M .rbx) .rax, 4⟩ }
  , { id := "cmpxchg_same_l", mnemonic := "cmpxchg", asm := "cmpxchgl %ecx, %ecx"
    , bytes := "0fb1c9", instr := ⟨.cmpxchg .d (R .rcx) .rcx, 3⟩ }
  , { id := "cmpxchg_own_base_q", mnemonic := "cmpxchg", asm := "cmpxchgq %rbx, (%rbx)"
    , bytes := "480fb11b", instr := ⟨.cmpxchg .q (M .rbx) .rbx, 4⟩ }
  , { id := "mul_rax_q", mnemonic := "mul", asm := "mulq %rax"
    , bytes := "48f7e0", instr := ⟨.muldiv .mul .q (R .rax), 3⟩ }
  , { id := "mul_rdx_q", mnemonic := "mul", asm := "mulq %rdx"
    , bytes := "48f7e2", instr := ⟨.muldiv .mul .q (R .rdx), 3⟩ }
  , { id := "mul_al_b", mnemonic := "mul", asm := "mulb %al"
    , bytes := "f6e0", instr := ⟨.muldiv .mul .b (R .rax), 2⟩ }
  , { id := "mul_ah_b", mnemonic := "mul", asm := "mulb %ah"
    , bytes := "f6e4", instr := ⟨.muldiv .mul .b (H .rax), 2⟩ }
  , { id := "imul1_rax_l", mnemonic := "imul", asm := "imull %eax"
    , bytes := "f7e8", instr := ⟨.muldiv .imul .d (R .rax), 2⟩ }
  , { id := "imul1_rdx_q", mnemonic := "imul", asm := "imulq %rdx"
    , bytes := "48f7ea", instr := ⟨.muldiv .imul .q (R .rdx), 3⟩ }
  , { id := "imul_same_q", mnemonic := "imul", asm := "imulq %rax, %rax"
    , bytes := "480fafc0", instr := ⟨.imulr .q .rax (R .rax) none, 4⟩ }
  , { id := "imul3_same_l", mnemonic := "imul", asm := "imull $0x7, %ecx, %ecx"
    , bytes := "6bc907", instr := ⟨.imulr .d .rcx (R .rcx) (some 7), 3⟩ }
  , { id := "div_rax_q", mnemonic := "div", asm := "divq %rax"
    , bytes := "48f7f0", instr := ⟨.muldiv .div .q (R .rax), 3⟩ }
  , { id := "div_al_b", mnemonic := "div", asm := "divb %al"
    , bytes := "f6f0", instr := ⟨.muldiv .div .b (R .rax), 2⟩ }
  , { id := "idiv_rdx_l", mnemonic := "idiv", asm := "idivl %edx"
    , bytes := "f7fa", instr := ⟨.muldiv .idiv .d (R .rdx), 2⟩ }
  , { id := "shl_cl_rcx_q", mnemonic := "shl", asm := "shlq %cl, %rcx"
    , bytes := "48d3e1", instr := ⟨.shift .shl .q (R .rcx) .cl, 3⟩ }
  , { id := "shr_cl_cl_b", mnemonic := "shr", asm := "shrb %cl, %cl"
    , bytes := "d2e9", instr := ⟨.shift .shr .b (R .rcx) .cl, 2⟩ }
  , { id := "sar_cl_ecx_l", mnemonic := "sar", asm := "sarl %cl, %ecx"
    , bytes := "d3f9", instr := ⟨.shift .sar .d (R .rcx) .cl, 2⟩ }
  , { id := "rol_cl_rcx_q", mnemonic := "rol", asm := "rolq %cl, %rcx"
    , bytes := "48d3c1", instr := ⟨.rot .rol .q (R .rcx) .cl, 3⟩ }
  , { id := "ror_cl_ch_b", mnemonic := "ror", asm := "rorb %cl, %ch"
    , bytes := "d2cd", instr := ⟨.rot .ror .b (H .rcx) .cl, 2⟩ }
  , { id := "rcl_cl_rcx_q", mnemonic := "rcl", asm := "rclq %cl, %rcx"
    , bytes := "48d3d1", instr := ⟨.rot .rcl .q (R .rcx) .cl, 3⟩ }
  , { id := "rcr_cl_cx_w", mnemonic := "rcr", asm := "rcrw %cl, %cx"
    , bytes := "66d3d9", instr := ⟨.rot .rcr .w (R .rcx) .cl, 3⟩ }
  , { id := "shld_cl_rcx_q", mnemonic := "shld", asm := "shldq %cl, %rcx, %rcx"
    , bytes := "480fa5c9", instr := ⟨.dshift .shld .q (R .rcx) .rcx .cl, 4⟩ }
  , { id := "shrd_cl_src_q", mnemonic := "shrd", asm := "shrdq %cl, %rcx, %rax"
    , bytes := "480fadc8", instr := ⟨.dshift .shrd .q (R .rax) .rcx .cl, 4⟩ }
  , { id := "shrd_same_l", mnemonic := "shrd", asm := "shrdl $0x5, %eax, %eax"
    , bytes := "0facc005", instr := ⟨.dshift .shrd .d (R .rax) .rax (.imm8 5), 4⟩ }
  , { id := "shlx_same_q", mnemonic := "shlx", asm := "shlxq %rcx, %rcx, %rcx"
    , bytes := "c4e2f1f7c9", instr := ⟨.shiftx .shl .q .rcx (R .rcx) .rcx, 5⟩ }
  , { id := "call_rsp", mnemonic := "call", asm := "callq *%rsp"
    , bytes := "ffd4", instr := ⟨.call (.indirect (R .rsp)), 2⟩ }
  , { id := "call_m_rsp", mnemonic := "call", asm := "callq *(%rsp)"
    , bytes := "ff1424", instr := ⟨.call (.indirect (M .rsp)), 3⟩ }
  , { id := "push_m8_rsp", mnemonic := "push", asm := "pushq 8(%rsp)"
    , bytes := "ff742408", instr := ⟨.push .q (.mem { base := some .rsp, disp := 8 }), 4⟩ }
  , { id := "pop_m8_rsp", mnemonic := "pop", asm := "popq 8(%rsp)"
    , bytes := "8f442408", instr := ⟨.pop .q (.mem { base := some .rsp, disp := 8 }), 4⟩ }
  , { id := "mov_own_base_q", mnemonic := "mov", asm := "movq (%rbx), %rbx"
    , bytes := "488b1b", instr := ⟨.mov .q (R .rbx) (M .rbx), 3⟩ }
  , { id := "lea_same_q", mnemonic := "lea", asm := "leaq (%rcx,%rcx,2), %rcx"
    , bytes := "488d0c49", instr := ⟨.lea .q .rcx { base := some .rcx, index := some .rcx, scale := .s2 }, 4⟩ }
  , { id := "xor_same_l", mnemonic := "xor", asm := "xorl %eax, %eax"
    , bytes := "31c0", instr := ⟨.bin .xor .d (R .rax) (R .rax), 2⟩ }
  , { id := "sbb_same_l", mnemonic := "sbb", asm := "sbbl %eax, %eax"
    , bytes := "19c0", instr := ⟨.bin .sbb .d (R .rax) (R .rax), 2⟩ }
  ]


/-- ⭐⭐⭐ V3 (D341): THE VEX.128 REGISTER TWINS' VECTORS — the differential vectors of
`X86.vexTable`, kept apart from `vectors` exactly as that table is kept apart from `tableP0`
(its doc says why). The differential runs `allVectors`, so these are emitted, run on the oracle
and compared like every other vector; `check_encodings.py` re-assembles their `asm` too. -/
def vexVectors : List Vec :=
  -- ⭐⭐⭐ V3 (D341): THE 33 VEX.128 REGISTER TWINS. Bytes are clang's (`scripts/check_encodings.py`
  -- re-assembles each `asm`). The six trailing rows move the operands off xmm0/1/2: the C4 form
  -- (VEX.B / VEX.R̄ for xmm8-15) and the store-form opcode clang picks for a high source register.
  -- ⛔ Every pre-state seeds bits 255:128 NON-ZERO (`ymmHiPattern`), so a twin that forgot to
  -- zero them, or a legacy write that zeroed them, disagrees with the oracle on every case.
  [ { id := "vmovdqa_xx", mnemonic := "vmovdqa", asm := "vmovdqa %xmm1, %xmm0"
    , bytes := "c5f96fc1", instr := ⟨.vex (.vexmov .dqa .x0 .x1), 4⟩ }
  , { id := "vmovdqu_xx", mnemonic := "vmovdqu", asm := "vmovdqu %xmm1, %xmm0"
    , bytes := "c5fa6fc1", instr := ⟨.vex (.vexmov .dqu .x0 .x1), 4⟩ }
  , { id := "vmovaps_xx", mnemonic := "vmovaps", asm := "vmovaps %xmm1, %xmm0"
    , bytes := "c5f828c1", instr := ⟨.vex (.vexmov .aps .x0 .x1), 4⟩ }
  , { id := "vmovups_xx", mnemonic := "vmovups", asm := "vmovups %xmm1, %xmm0"
    , bytes := "c5f810c1", instr := ⟨.vex (.vexmov .ups .x0 .x1), 4⟩ }
  , { id := "vmovapd_xx", mnemonic := "vmovapd", asm := "vmovapd %xmm1, %xmm0"
    , bytes := "c5f928c1", instr := ⟨.vex (.vexmov .apd .x0 .x1), 4⟩ }
  , { id := "vmovupd_xx", mnemonic := "vmovupd", asm := "vmovupd %xmm1, %xmm0"
    , bytes := "c5f910c1", instr := ⟨.vex (.vexmov .upd .x0 .x1), 4⟩ }
  , { id := "vmovddup_xx", mnemonic := "vmovddup", asm := "vmovddup %xmm1, %xmm0"
    , bytes := "c5fb12c1", instr := ⟨.vex (.vexddup .x0 .x1), 4⟩ }
  , { id := "vpaddb_xxx", mnemonic := "vpaddb", asm := "vpaddb %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9fcc1", instr := ⟨.vex (.vexbin .addb .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddw_xxx", mnemonic := "vpaddw", asm := "vpaddw %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9fdc1", instr := ⟨.vex (.vexbin .addw .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddd_xxx", mnemonic := "vpaddd", asm := "vpaddd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9fec1", instr := ⟨.vex (.vexbin .addd .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddq_xxx", mnemonic := "vpaddq", asm := "vpaddq %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9d4c1", instr := ⟨.vex (.vexbin .addq .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubb_xxx", mnemonic := "vpsubb", asm := "vpsubb %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9f8c1", instr := ⟨.vex (.vexbin .subb .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubw_xxx", mnemonic := "vpsubw", asm := "vpsubw %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9f9c1", instr := ⟨.vex (.vexbin .subw .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubd_xxx", mnemonic := "vpsubd", asm := "vpsubd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9fac1", instr := ⟨.vex (.vexbin .subd .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubq_xxx", mnemonic := "vpsubq", asm := "vpsubq %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9fbc1", instr := ⟨.vex (.vexbin .subq .x0 .x2 .x1), 4⟩ }
  , { id := "vpand_xxx", mnemonic := "vpand", asm := "vpand %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9dbc1", instr := ⟨.vex (.vexbin .and .x0 .x2 .x1), 4⟩ }
  , { id := "vpandn_xxx", mnemonic := "vpandn", asm := "vpandn %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9dfc1", instr := ⟨.vex (.vexbin .andn .x0 .x2 .x1), 4⟩ }
  , { id := "vpor_xxx", mnemonic := "vpor", asm := "vpor %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9ebc1", instr := ⟨.vex (.vexbin .or .x0 .x2 .x1), 4⟩ }
  , { id := "vpxor_xxx", mnemonic := "vpxor", asm := "vpxor %xmm1, %xmm2, %xmm0"
    , bytes := "c5e9efc1", instr := ⟨.vex (.vexbin .xor .x0 .x2 .x1), 4⟩ }
  , { id := "vandps_xxx", mnemonic := "vandps", asm := "vandps %xmm1, %xmm2, %xmm0"
    , bytes := "c5e854c1", instr := ⟨.vex (.vexbin .andps .x0 .x2 .x1), 4⟩ }
  , { id := "vandpd_xxx", mnemonic := "vandpd", asm := "vandpd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e954c1", instr := ⟨.vex (.vexbin .andpd .x0 .x2 .x1), 4⟩ }
  , { id := "vandnps_xxx", mnemonic := "vandnps", asm := "vandnps %xmm1, %xmm2, %xmm0"
    , bytes := "c5e855c1", instr := ⟨.vex (.vexbin .andnps .x0 .x2 .x1), 4⟩ }
  , { id := "vandnpd_xxx", mnemonic := "vandnpd", asm := "vandnpd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e955c1", instr := ⟨.vex (.vexbin .andnpd .x0 .x2 .x1), 4⟩ }
  , { id := "vorps_xxx", mnemonic := "vorps", asm := "vorps %xmm1, %xmm2, %xmm0"
    , bytes := "c5e856c1", instr := ⟨.vex (.vexbin .orps .x0 .x2 .x1), 4⟩ }
  , { id := "vorpd_xxx", mnemonic := "vorpd", asm := "vorpd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e956c1", instr := ⟨.vex (.vexbin .orpd .x0 .x2 .x1), 4⟩ }
  , { id := "vxorps_xxx", mnemonic := "vxorps", asm := "vxorps %xmm1, %xmm2, %xmm0"
    , bytes := "c5e857c1", instr := ⟨.vex (.vexbin .xorps .x0 .x2 .x1), 4⟩ }
  , { id := "vxorpd_xxx", mnemonic := "vxorpd", asm := "vxorpd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e957c1", instr := ⟨.vex (.vexbin .xorpd .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqb_xxx", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %xmm1, %xmm2, %xmm0"
    , bytes := "c5e974c1", instr := ⟨.vex (.vexbin .cmpeqb .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqw_xxx", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %xmm1, %xmm2, %xmm0"
    , bytes := "c5e975c1", instr := ⟨.vex (.vexbin .cmpeqw .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqd_xxx", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e976c1", instr := ⟨.vex (.vexbin .cmpeqd .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtb_xxx", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm1, %xmm2, %xmm0"
    , bytes := "c5e964c1", instr := ⟨.vex (.vexbin .cmpgtb .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtw_xxx", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %xmm1, %xmm2, %xmm0"
    , bytes := "c5e965c1", instr := ⟨.vex (.vexbin .cmpgtw .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtd_xxx", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %xmm1, %xmm2, %xmm0"
    , bytes := "c5e966c1", instr := ⟨.vex (.vexbin .cmpgtd .x0 .x2 .x1), 4⟩ }
  , { id := "vmovdqa_x4x9", mnemonic := "vmovdqa", asm := "vmovdqa %xmm9, %xmm4"
    , bytes := "c5797fcc", instr := ⟨.vex (.vexmov .dqa .x4 .x9), 4⟩ }
  , { id := "vmovdqu_x12x5", mnemonic := "vmovdqu", asm := "vmovdqu %xmm5, %xmm12"
    , bytes := "c57a6fe5", instr := ⟨.vex (.vexmov .dqu .x12 .x5), 4⟩ }
  , { id := "vmovddup_x3x11", mnemonic := "vmovddup", asm := "vmovddup %xmm11, %xmm3"
    , bytes := "c4c17b12db", instr := ⟨.vex (.vexddup .x3 .x11), 5⟩ }
  -- ⭐ D359: the memory source.
  , { id := "vmovddup_x3m", mnemonic := "vmovddup", asm := "vmovddup (%rbx), %xmm3"
    , bytes := "c5fb121b", instr := ⟨.vex (.vexddupm .x3 { base := some .rbx }), 4⟩ }
  , { id := "vmovddup_x11m", mnemonic := "vmovddup", asm := "vmovddup (%rbx), %xmm11"
    , bytes := "c57b121b", instr := ⟨.vex (.vexddupm .x11 { base := some .rbx }), 4⟩ }
  , { id := "vpsubd_x7x10x13", mnemonic := "vpsubd", asm := "vpsubd %xmm13, %xmm10, %xmm7"
    , bytes := "c4c129fafd", instr := ⟨.vex (.vexbin .subd .x7 .x10 .x13), 5⟩ }
  , { id := "vpandn_x9x14x3", mnemonic := "vpandn", asm := "vpandn %xmm3, %xmm14, %xmm9"
    , bytes := "c509dfcb", instr := ⟨.vex (.vexbin .andn .x9 .x14 .x3), 4⟩ }
  , { id := "vpcmpgtb_x15x5x8", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm8, %xmm5, %xmm15"
    , bytes := "c4415164f8", instr := ⟨.vex (.vexbin .cmpgtb .x15 .x5 .x8), 5⟩ }
  -- ⭐⭐ V4 (D342, part (b)): `vpxor m,xmm,xmm`, which the oracle EXECUTES (88 of 88). The first row
  -- takes the legacy `pxor_m` shape (`(%rbx)`, the swept eight bytes at 0x2000). The second is the
  -- one rule where the VEX memory form DEPARTS from the legacy one: a misaligned m128 (0x2001, inside
  -- the data window) does not fault under VEX, where `pxor_m` at that address is #GP(0) — and it
  -- moves the operands to xmm9/xmm13 (VEX.R̄ and VEX.vvvv's high bit).
  , { id := "vpxor_xxm", mnemonic := "vpxor", asm := "vpxor (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9ef03", instr := ⟨.vex (.vexbinm .xor .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpxor_x9x13m_u", mnemonic := "vpxor", asm := "vpxor 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511ef4b01", instr := ⟨.vex (.vexbinm .xor .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  -- ⭐⭐ D369: vzeroupper, the VEX-only row; every pre-state's sixteen upper halves are non-zero, so it is not vacuous.
  , { id := "vzeroupper", mnemonic := "vzeroupper", asm := "vzeroupper"
    , bytes := "c5f877", instr := ⟨.vex .vexzeroupper, 3⟩ }
  -- ⭐ D441 §13: VPCMPEQQ at VEX.128 (x86isa executes it; its legacy twin it refuses, `vexTwinRefused`).
  , { id := "vpcmpeqq_xxx", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %xmm1, %xmm2, %xmm0"
    , bytes := "c4e26929c1", instr := ⟨.vex (.vexbin .cmpeqq .x0 .x2 .x1), 5⟩ }
  ]

/-- ⭐⭐⭐ V6 (D344): THE 39 VEX.256 (VEX.L = 1) REGISTER TWINS — V3's 39 register rows, operand for operand,
with every `%xmm` an `%ymm`. Bytes are clang's (`scripts/check_encodings.py` re-assembles each `asm`); each
differs from its V3 row only in VEX.L. ⛔ Every pre-state seeds bits 255:128 NON-ZERO and distinct per register
(`ymmHiPattern`), so a rule that zeroed or preserved the destination's upper half, or computed it from the low
lane, disagrees with the oracle. -/
def vex256Vectors : List Vec :=
  [ { id := "vmovdqa_yy", mnemonic := "vmovdqa", asm := "vmovdqa %ymm1, %ymm0"
    , bytes := "c5fd6fc1", instr := ⟨.vex (.vexmov256 .dqa .x0 .x1), 4⟩ }
  , { id := "vmovdqu_yy", mnemonic := "vmovdqu", asm := "vmovdqu %ymm1, %ymm0"
    , bytes := "c5fe6fc1", instr := ⟨.vex (.vexmov256 .dqu .x0 .x1), 4⟩ }
  , { id := "vmovaps_yy", mnemonic := "vmovaps", asm := "vmovaps %ymm1, %ymm0"
    , bytes := "c5fc28c1", instr := ⟨.vex (.vexmov256 .aps .x0 .x1), 4⟩ }
  , { id := "vmovups_yy", mnemonic := "vmovups", asm := "vmovups %ymm1, %ymm0"
    , bytes := "c5fc10c1", instr := ⟨.vex (.vexmov256 .ups .x0 .x1), 4⟩ }
  , { id := "vmovapd_yy", mnemonic := "vmovapd", asm := "vmovapd %ymm1, %ymm0"
    , bytes := "c5fd28c1", instr := ⟨.vex (.vexmov256 .apd .x0 .x1), 4⟩ }
  , { id := "vmovupd_yy", mnemonic := "vmovupd", asm := "vmovupd %ymm1, %ymm0"
    , bytes := "c5fd10c1", instr := ⟨.vex (.vexmov256 .upd .x0 .x1), 4⟩ }
  , { id := "vmovddup_yy", mnemonic := "vmovddup", asm := "vmovddup %ymm1, %ymm0"
    , bytes := "c5ff12c1", instr := ⟨.vex (.vexddup256 .x0 .x1), 4⟩ }
  , { id := "vpaddb_yyy", mnemonic := "vpaddb", asm := "vpaddb %ymm1, %ymm2, %ymm0"
    , bytes := "c5edfcc1", instr := ⟨.vex (.vexbin256 .addb .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddw_yyy", mnemonic := "vpaddw", asm := "vpaddw %ymm1, %ymm2, %ymm0"
    , bytes := "c5edfdc1", instr := ⟨.vex (.vexbin256 .addw .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddd_yyy", mnemonic := "vpaddd", asm := "vpaddd %ymm1, %ymm2, %ymm0"
    , bytes := "c5edfec1", instr := ⟨.vex (.vexbin256 .addd .x0 .x2 .x1), 4⟩ }
  , { id := "vpaddq_yyy", mnemonic := "vpaddq", asm := "vpaddq %ymm1, %ymm2, %ymm0"
    , bytes := "c5edd4c1", instr := ⟨.vex (.vexbin256 .addq .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubb_yyy", mnemonic := "vpsubb", asm := "vpsubb %ymm1, %ymm2, %ymm0"
    , bytes := "c5edf8c1", instr := ⟨.vex (.vexbin256 .subb .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubw_yyy", mnemonic := "vpsubw", asm := "vpsubw %ymm1, %ymm2, %ymm0"
    , bytes := "c5edf9c1", instr := ⟨.vex (.vexbin256 .subw .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubd_yyy", mnemonic := "vpsubd", asm := "vpsubd %ymm1, %ymm2, %ymm0"
    , bytes := "c5edfac1", instr := ⟨.vex (.vexbin256 .subd .x0 .x2 .x1), 4⟩ }
  , { id := "vpsubq_yyy", mnemonic := "vpsubq", asm := "vpsubq %ymm1, %ymm2, %ymm0"
    , bytes := "c5edfbc1", instr := ⟨.vex (.vexbin256 .subq .x0 .x2 .x1), 4⟩ }
  , { id := "vpand_yyy", mnemonic := "vpand", asm := "vpand %ymm1, %ymm2, %ymm0"
    , bytes := "c5eddbc1", instr := ⟨.vex (.vexbin256 .and .x0 .x2 .x1), 4⟩ }
  , { id := "vpandn_yyy", mnemonic := "vpandn", asm := "vpandn %ymm1, %ymm2, %ymm0"
    , bytes := "c5eddfc1", instr := ⟨.vex (.vexbin256 .andn .x0 .x2 .x1), 4⟩ }
  , { id := "vpor_yyy", mnemonic := "vpor", asm := "vpor %ymm1, %ymm2, %ymm0"
    , bytes := "c5edebc1", instr := ⟨.vex (.vexbin256 .or .x0 .x2 .x1), 4⟩ }
  , { id := "vpxor_yyy", mnemonic := "vpxor", asm := "vpxor %ymm1, %ymm2, %ymm0"
    , bytes := "c5edefc1", instr := ⟨.vex (.vexbin256 .xor .x0 .x2 .x1), 4⟩ }
  , { id := "vandps_yyy", mnemonic := "vandps", asm := "vandps %ymm1, %ymm2, %ymm0"
    , bytes := "c5ec54c1", instr := ⟨.vex (.vexbin256 .andps .x0 .x2 .x1), 4⟩ }
  , { id := "vandpd_yyy", mnemonic := "vandpd", asm := "vandpd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed54c1", instr := ⟨.vex (.vexbin256 .andpd .x0 .x2 .x1), 4⟩ }
  , { id := "vandnps_yyy", mnemonic := "vandnps", asm := "vandnps %ymm1, %ymm2, %ymm0"
    , bytes := "c5ec55c1", instr := ⟨.vex (.vexbin256 .andnps .x0 .x2 .x1), 4⟩ }
  , { id := "vandnpd_yyy", mnemonic := "vandnpd", asm := "vandnpd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed55c1", instr := ⟨.vex (.vexbin256 .andnpd .x0 .x2 .x1), 4⟩ }
  , { id := "vorps_yyy", mnemonic := "vorps", asm := "vorps %ymm1, %ymm2, %ymm0"
    , bytes := "c5ec56c1", instr := ⟨.vex (.vexbin256 .orps .x0 .x2 .x1), 4⟩ }
  , { id := "vorpd_yyy", mnemonic := "vorpd", asm := "vorpd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed56c1", instr := ⟨.vex (.vexbin256 .orpd .x0 .x2 .x1), 4⟩ }
  , { id := "vxorps_yyy", mnemonic := "vxorps", asm := "vxorps %ymm1, %ymm2, %ymm0"
    , bytes := "c5ec57c1", instr := ⟨.vex (.vexbin256 .xorps .x0 .x2 .x1), 4⟩ }
  , { id := "vxorpd_yyy", mnemonic := "vxorpd", asm := "vxorpd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed57c1", instr := ⟨.vex (.vexbin256 .xorpd .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqb_yyy", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed74c1", instr := ⟨.vex (.vexbin256 .cmpeqb .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqw_yyy", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed75c1", instr := ⟨.vex (.vexbin256 .cmpeqw .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpeqd_yyy", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed76c1", instr := ⟨.vex (.vexbin256 .cmpeqd .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtb_yyy", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed64c1", instr := ⟨.vex (.vexbin256 .cmpgtb .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtw_yyy", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed65c1", instr := ⟨.vex (.vexbin256 .cmpgtw .x0 .x2 .x1), 4⟩ }
  , { id := "vpcmpgtd_yyy", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %ymm1, %ymm2, %ymm0"
    , bytes := "c5ed66c1", instr := ⟨.vex (.vexbin256 .cmpgtd .x0 .x2 .x1), 4⟩ }
  , { id := "vmovdqa_y4y9", mnemonic := "vmovdqa", asm := "vmovdqa %ymm9, %ymm4"
    , bytes := "c57d7fcc", instr := ⟨.vex (.vexmov256 .dqa .x4 .x9), 4⟩ }
  , { id := "vmovdqu_y12y5", mnemonic := "vmovdqu", asm := "vmovdqu %ymm5, %ymm12"
    , bytes := "c57e6fe5", instr := ⟨.vex (.vexmov256 .dqu .x12 .x5), 4⟩ }
  , { id := "vmovddup_y3y11", mnemonic := "vmovddup", asm := "vmovddup %ymm11, %ymm3"
    , bytes := "c4c17f12db", instr := ⟨.vex (.vexddup256 .x3 .x11), 5⟩ }
  -- ⭐ D359: the memory source; the high lane is the quadword at +16.
  , { id := "vmovddup_y3m", mnemonic := "vmovddup", asm := "vmovddup (%rbx), %ymm3"
    , bytes := "c5ff121b", instr := ⟨.vex (.vexddupm256 .x3 { base := some .rbx }), 4⟩ }
  , { id := "vmovddup_y11m", mnemonic := "vmovddup", asm := "vmovddup (%rbx), %ymm11"
    , bytes := "c57f121b", instr := ⟨.vex (.vexddupm256 .x11 { base := some .rbx }), 4⟩ }
  , { id := "vpsubd_y7y10y13", mnemonic := "vpsubd", asm := "vpsubd %ymm13, %ymm10, %ymm7"
    , bytes := "c4c12dfafd", instr := ⟨.vex (.vexbin256 .subd .x7 .x10 .x13), 5⟩ }
  , { id := "vpandn_y9y14y3", mnemonic := "vpandn", asm := "vpandn %ymm3, %ymm14, %ymm9"
    , bytes := "c50ddfcb", instr := ⟨.vex (.vexbin256 .andn .x9 .x14 .x3), 4⟩ }
  , { id := "vpcmpgtb_y15y5y8", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm8, %ymm5, %ymm15"
    , bytes := "c4415564f8", instr := ⟨.vex (.vexbin256 .cmpgtb .x15 .x5 .x8), 5⟩ }
  -- ⭐ D441 §13: VPCMPEQQ at VEX.256, the corpus's one demanded form's operation. `vpcmpeqq_yyy` is the V6 twin of
  -- `vpcmpeqq_xxx`; no pre-state has two equal quadwords in distinct registers, so `vpcmpeqq_y1y1y0` (src1 = src, every
  -- quadword equal) is the ONLY vector that reaches the all-ones branch, in both lanes.
  , { id := "vpcmpeqq_yyy", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm1, %ymm2, %ymm0"
    , bytes := "c4e26d29c1", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x2 .x1), 5⟩ }
  , { id := "vpcmpeqq_y1y1y0", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm1, %ymm1, %ymm0"
    , bytes := "c4e27529c1", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x1 .x1), 5⟩ }
  ]


/-- ⭐⭐ V9a (D353) — the VEX MEMORY twins of the 26 differentially tested packed binary kinds
(`VBinKind.vexMemTaken`), a FOURTH list beside `vexVectors` and `vex256Vectors`, so that their checks
(`Tests/CoverageVexMem.lean`) are a NEW kernel unit and the two existing VEX coverage units do not move.
Appending these 104 rows to the two lists cost `Tests.CoverageVex256` 791 → 3,050 ms on katmai (K1), past
a per-unit budget that is a fraction of the unit's own size; D341 put the VEX table in its own module for
the same reason.  The oracle EXECUTES all 52 encodings (88 of 88).  `vpxor`'s two VEX.128 memory rows
(D342) stay in `vexVectors`.

  * VEX.128 (`vexbinm`), the other 25 kinds in `vpxor`'s two shapes: `(%rbx)`, and a misaligned m128 at 0x2001
    with xmm9/xmm13.
  * VEX.256 (`vexbinm256`), all 26: `(%rbx)`, and `-0x11(%rbx)`, misaligned with all 32 bytes inside the
    watched data window (32 bytes at 0x2001 would end one byte past it, where both models read 0 and agree
    by construction), with the operands moved to ymm9/ymm13.
  * `vpcmpeqw_yym_hi` and `vpcmpeqd_yym_hi`, found by V9a's own red-backwards mutant: in the two rows above an
    equality compare's HIGH lane is all-zero whether it reads bytes 31:16 or 15:0. At -0x14(%rbx) bytes 31:16
    carry a zero dword where ymm2's high lane has one, and bytes 15:0 do not. -/
def vexMemVectors : List Vec :=
  [ { id := "vpaddb_xxm", mnemonic := "vpaddb", asm := "vpaddb (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9fc03", instr := ⟨.vex (.vexbinm .addb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddb_x9x13m_u", mnemonic := "vpaddb", asm := "vpaddb 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511fc4b01", instr := ⟨.vex (.vexbinm .addb .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpaddw_xxm", mnemonic := "vpaddw", asm := "vpaddw (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9fd03", instr := ⟨.vex (.vexbinm .addw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddw_x9x13m_u", mnemonic := "vpaddw", asm := "vpaddw 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511fd4b01", instr := ⟨.vex (.vexbinm .addw .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpaddd_xxm", mnemonic := "vpaddd", asm := "vpaddd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9fe03", instr := ⟨.vex (.vexbinm .addd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddd_x9x13m_u", mnemonic := "vpaddd", asm := "vpaddd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511fe4b01", instr := ⟨.vex (.vexbinm .addd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpaddq_xxm", mnemonic := "vpaddq", asm := "vpaddq (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9d403", instr := ⟨.vex (.vexbinm .addq .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddq_x9x13m_u", mnemonic := "vpaddq", asm := "vpaddq 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511d44b01", instr := ⟨.vex (.vexbinm .addq .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpsubb_xxm", mnemonic := "vpsubb", asm := "vpsubb (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9f803", instr := ⟨.vex (.vexbinm .subb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubb_x9x13m_u", mnemonic := "vpsubb", asm := "vpsubb 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511f84b01", instr := ⟨.vex (.vexbinm .subb .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpsubw_xxm", mnemonic := "vpsubw", asm := "vpsubw (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9f903", instr := ⟨.vex (.vexbinm .subw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubw_x9x13m_u", mnemonic := "vpsubw", asm := "vpsubw 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511f94b01", instr := ⟨.vex (.vexbinm .subw .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpsubd_xxm", mnemonic := "vpsubd", asm := "vpsubd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9fa03", instr := ⟨.vex (.vexbinm .subd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubd_x9x13m_u", mnemonic := "vpsubd", asm := "vpsubd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511fa4b01", instr := ⟨.vex (.vexbinm .subd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpsubq_xxm", mnemonic := "vpsubq", asm := "vpsubq (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9fb03", instr := ⟨.vex (.vexbinm .subq .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubq_x9x13m_u", mnemonic := "vpsubq", asm := "vpsubq 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511fb4b01", instr := ⟨.vex (.vexbinm .subq .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpand_xxm", mnemonic := "vpand", asm := "vpand (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9db03", instr := ⟨.vex (.vexbinm .and .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpand_x9x13m_u", mnemonic := "vpand", asm := "vpand 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511db4b01", instr := ⟨.vex (.vexbinm .and .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpor_xxm", mnemonic := "vpor", asm := "vpor (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9eb03", instr := ⟨.vex (.vexbinm .or .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpor_x9x13m_u", mnemonic := "vpor", asm := "vpor 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511eb4b01", instr := ⟨.vex (.vexbinm .or .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpandn_xxm", mnemonic := "vpandn", asm := "vpandn (%rbx), %xmm2, %xmm0"
    , bytes := "c5e9df03", instr := ⟨.vex (.vexbinm .andn .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpandn_x9x13m_u", mnemonic := "vpandn", asm := "vpandn 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511df4b01", instr := ⟨.vex (.vexbinm .andn .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vandnps_xxm", mnemonic := "vandnps", asm := "vandnps (%rbx), %xmm2, %xmm0"
    , bytes := "c5e85503", instr := ⟨.vex (.vexbinm .andnps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandnps_x9x13m_u", mnemonic := "vandnps", asm := "vandnps 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c510554b01", instr := ⟨.vex (.vexbinm .andnps .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vandnpd_xxm", mnemonic := "vandnpd", asm := "vandnpd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e95503", instr := ⟨.vex (.vexbinm .andnpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandnpd_x9x13m_u", mnemonic := "vandnpd", asm := "vandnpd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511554b01", instr := ⟨.vex (.vexbinm .andnpd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vandps_xxm", mnemonic := "vandps", asm := "vandps (%rbx), %xmm2, %xmm0"
    , bytes := "c5e85403", instr := ⟨.vex (.vexbinm .andps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandps_x9x13m_u", mnemonic := "vandps", asm := "vandps 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c510544b01", instr := ⟨.vex (.vexbinm .andps .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vandpd_xxm", mnemonic := "vandpd", asm := "vandpd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e95403", instr := ⟨.vex (.vexbinm .andpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandpd_x9x13m_u", mnemonic := "vandpd", asm := "vandpd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511544b01", instr := ⟨.vex (.vexbinm .andpd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vorps_xxm", mnemonic := "vorps", asm := "vorps (%rbx), %xmm2, %xmm0"
    , bytes := "c5e85603", instr := ⟨.vex (.vexbinm .orps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vorps_x9x13m_u", mnemonic := "vorps", asm := "vorps 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c510564b01", instr := ⟨.vex (.vexbinm .orps .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vorpd_xxm", mnemonic := "vorpd", asm := "vorpd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e95603", instr := ⟨.vex (.vexbinm .orpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vorpd_x9x13m_u", mnemonic := "vorpd", asm := "vorpd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511564b01", instr := ⟨.vex (.vexbinm .orpd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vxorps_xxm", mnemonic := "vxorps", asm := "vxorps (%rbx), %xmm2, %xmm0"
    , bytes := "c5e85703", instr := ⟨.vex (.vexbinm .xorps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vxorps_x9x13m_u", mnemonic := "vxorps", asm := "vxorps 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c510574b01", instr := ⟨.vex (.vexbinm .xorps .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vxorpd_xxm", mnemonic := "vxorpd", asm := "vxorpd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e95703", instr := ⟨.vex (.vexbinm .xorpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vxorpd_x9x13m_u", mnemonic := "vxorpd", asm := "vxorpd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511574b01", instr := ⟨.vex (.vexbinm .xorpd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpeqb_xxm", mnemonic := "vpcmpeqb", asm := "vpcmpeqb (%rbx), %xmm2, %xmm0"
    , bytes := "c5e97403", instr := ⟨.vex (.vexbinm .cmpeqb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqb_x9x13m_u", mnemonic := "vpcmpeqb", asm := "vpcmpeqb 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511744b01", instr := ⟨.vex (.vexbinm .cmpeqb .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpeqw_xxm", mnemonic := "vpcmpeqw", asm := "vpcmpeqw (%rbx), %xmm2, %xmm0"
    , bytes := "c5e97503", instr := ⟨.vex (.vexbinm .cmpeqw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqw_x9x13m_u", mnemonic := "vpcmpeqw", asm := "vpcmpeqw 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511754b01", instr := ⟨.vex (.vexbinm .cmpeqw .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpeqd_xxm", mnemonic := "vpcmpeqd", asm := "vpcmpeqd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e97603", instr := ⟨.vex (.vexbinm .cmpeqd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqd_x9x13m_u", mnemonic := "vpcmpeqd", asm := "vpcmpeqd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511764b01", instr := ⟨.vex (.vexbinm .cmpeqd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpgtb_xxm", mnemonic := "vpcmpgtb", asm := "vpcmpgtb (%rbx), %xmm2, %xmm0"
    , bytes := "c5e96403", instr := ⟨.vex (.vexbinm .cmpgtb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtb_x9x13m_u", mnemonic := "vpcmpgtb", asm := "vpcmpgtb 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511644b01", instr := ⟨.vex (.vexbinm .cmpgtb .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpgtw_xxm", mnemonic := "vpcmpgtw", asm := "vpcmpgtw (%rbx), %xmm2, %xmm0"
    , bytes := "c5e96503", instr := ⟨.vex (.vexbinm .cmpgtw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtw_x9x13m_u", mnemonic := "vpcmpgtw", asm := "vpcmpgtw 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511654b01", instr := ⟨.vex (.vexbinm .cmpgtw .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpcmpgtd_xxm", mnemonic := "vpcmpgtd", asm := "vpcmpgtd (%rbx), %xmm2, %xmm0"
    , bytes := "c5e96603", instr := ⟨.vex (.vexbinm .cmpgtd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtd_x9x13m_u", mnemonic := "vpcmpgtd", asm := "vpcmpgtd 0x1(%rbx), %xmm13, %xmm9"
    , bytes := "c511664b01", instr := ⟨.vex (.vexbinm .cmpgtd .x9 .x13 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vpaddb_yym", mnemonic := "vpaddb", asm := "vpaddb (%rbx), %ymm2, %ymm0"
    , bytes := "c5edfc03", instr := ⟨.vex (.vexbinm256 .addb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddb_y9y13m_u", mnemonic := "vpaddb", asm := "vpaddb -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515fc4bef", instr := ⟨.vex (.vexbinm256 .addb .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpaddw_yym", mnemonic := "vpaddw", asm := "vpaddw (%rbx), %ymm2, %ymm0"
    , bytes := "c5edfd03", instr := ⟨.vex (.vexbinm256 .addw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddw_y9y13m_u", mnemonic := "vpaddw", asm := "vpaddw -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515fd4bef", instr := ⟨.vex (.vexbinm256 .addw .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpaddd_yym", mnemonic := "vpaddd", asm := "vpaddd (%rbx), %ymm2, %ymm0"
    , bytes := "c5edfe03", instr := ⟨.vex (.vexbinm256 .addd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddd_y9y13m_u", mnemonic := "vpaddd", asm := "vpaddd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515fe4bef", instr := ⟨.vex (.vexbinm256 .addd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpaddq_yym", mnemonic := "vpaddq", asm := "vpaddq (%rbx), %ymm2, %ymm0"
    , bytes := "c5edd403", instr := ⟨.vex (.vexbinm256 .addq .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpaddq_y9y13m_u", mnemonic := "vpaddq", asm := "vpaddq -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515d44bef", instr := ⟨.vex (.vexbinm256 .addq .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpsubb_yym", mnemonic := "vpsubb", asm := "vpsubb (%rbx), %ymm2, %ymm0"
    , bytes := "c5edf803", instr := ⟨.vex (.vexbinm256 .subb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubb_y9y13m_u", mnemonic := "vpsubb", asm := "vpsubb -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515f84bef", instr := ⟨.vex (.vexbinm256 .subb .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpsubw_yym", mnemonic := "vpsubw", asm := "vpsubw (%rbx), %ymm2, %ymm0"
    , bytes := "c5edf903", instr := ⟨.vex (.vexbinm256 .subw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubw_y9y13m_u", mnemonic := "vpsubw", asm := "vpsubw -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515f94bef", instr := ⟨.vex (.vexbinm256 .subw .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpsubd_yym", mnemonic := "vpsubd", asm := "vpsubd (%rbx), %ymm2, %ymm0"
    , bytes := "c5edfa03", instr := ⟨.vex (.vexbinm256 .subd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubd_y9y13m_u", mnemonic := "vpsubd", asm := "vpsubd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515fa4bef", instr := ⟨.vex (.vexbinm256 .subd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpsubq_yym", mnemonic := "vpsubq", asm := "vpsubq (%rbx), %ymm2, %ymm0"
    , bytes := "c5edfb03", instr := ⟨.vex (.vexbinm256 .subq .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpsubq_y9y13m_u", mnemonic := "vpsubq", asm := "vpsubq -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515fb4bef", instr := ⟨.vex (.vexbinm256 .subq .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpxor_yym", mnemonic := "vpxor", asm := "vpxor (%rbx), %ymm2, %ymm0"
    , bytes := "c5edef03", instr := ⟨.vex (.vexbinm256 .xor .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpxor_y9y13m_u", mnemonic := "vpxor", asm := "vpxor -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515ef4bef", instr := ⟨.vex (.vexbinm256 .xor .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpand_yym", mnemonic := "vpand", asm := "vpand (%rbx), %ymm2, %ymm0"
    , bytes := "c5eddb03", instr := ⟨.vex (.vexbinm256 .and .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpand_y9y13m_u", mnemonic := "vpand", asm := "vpand -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515db4bef", instr := ⟨.vex (.vexbinm256 .and .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpor_yym", mnemonic := "vpor", asm := "vpor (%rbx), %ymm2, %ymm0"
    , bytes := "c5edeb03", instr := ⟨.vex (.vexbinm256 .or .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpor_y9y13m_u", mnemonic := "vpor", asm := "vpor -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515eb4bef", instr := ⟨.vex (.vexbinm256 .or .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpandn_yym", mnemonic := "vpandn", asm := "vpandn (%rbx), %ymm2, %ymm0"
    , bytes := "c5eddf03", instr := ⟨.vex (.vexbinm256 .andn .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpandn_y9y13m_u", mnemonic := "vpandn", asm := "vpandn -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515df4bef", instr := ⟨.vex (.vexbinm256 .andn .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vandnps_yym", mnemonic := "vandnps", asm := "vandnps (%rbx), %ymm2, %ymm0"
    , bytes := "c5ec5503", instr := ⟨.vex (.vexbinm256 .andnps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandnps_y9y13m_u", mnemonic := "vandnps", asm := "vandnps -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c514554bef", instr := ⟨.vex (.vexbinm256 .andnps .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vandnpd_yym", mnemonic := "vandnpd", asm := "vandnpd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed5503", instr := ⟨.vex (.vexbinm256 .andnpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandnpd_y9y13m_u", mnemonic := "vandnpd", asm := "vandnpd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515554bef", instr := ⟨.vex (.vexbinm256 .andnpd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vandps_yym", mnemonic := "vandps", asm := "vandps (%rbx), %ymm2, %ymm0"
    , bytes := "c5ec5403", instr := ⟨.vex (.vexbinm256 .andps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandps_y9y13m_u", mnemonic := "vandps", asm := "vandps -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c514544bef", instr := ⟨.vex (.vexbinm256 .andps .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vandpd_yym", mnemonic := "vandpd", asm := "vandpd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed5403", instr := ⟨.vex (.vexbinm256 .andpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vandpd_y9y13m_u", mnemonic := "vandpd", asm := "vandpd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515544bef", instr := ⟨.vex (.vexbinm256 .andpd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vorps_yym", mnemonic := "vorps", asm := "vorps (%rbx), %ymm2, %ymm0"
    , bytes := "c5ec5603", instr := ⟨.vex (.vexbinm256 .orps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vorps_y9y13m_u", mnemonic := "vorps", asm := "vorps -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c514564bef", instr := ⟨.vex (.vexbinm256 .orps .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vorpd_yym", mnemonic := "vorpd", asm := "vorpd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed5603", instr := ⟨.vex (.vexbinm256 .orpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vorpd_y9y13m_u", mnemonic := "vorpd", asm := "vorpd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515564bef", instr := ⟨.vex (.vexbinm256 .orpd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vxorps_yym", mnemonic := "vxorps", asm := "vxorps (%rbx), %ymm2, %ymm0"
    , bytes := "c5ec5703", instr := ⟨.vex (.vexbinm256 .xorps .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vxorps_y9y13m_u", mnemonic := "vxorps", asm := "vxorps -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c514574bef", instr := ⟨.vex (.vexbinm256 .xorps .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vxorpd_yym", mnemonic := "vxorpd", asm := "vxorpd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed5703", instr := ⟨.vex (.vexbinm256 .xorpd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vxorpd_y9y13m_u", mnemonic := "vxorpd", asm := "vxorpd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515574bef", instr := ⟨.vex (.vexbinm256 .xorpd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpeqb_yym", mnemonic := "vpcmpeqb", asm := "vpcmpeqb (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed7403", instr := ⟨.vex (.vexbinm256 .cmpeqb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqb_y9y13m_u", mnemonic := "vpcmpeqb", asm := "vpcmpeqb -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515744bef", instr := ⟨.vex (.vexbinm256 .cmpeqb .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpeqw_yym", mnemonic := "vpcmpeqw", asm := "vpcmpeqw (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed7503", instr := ⟨.vex (.vexbinm256 .cmpeqw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqw_y9y13m_u", mnemonic := "vpcmpeqw", asm := "vpcmpeqw -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515754bef", instr := ⟨.vex (.vexbinm256 .cmpeqw .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpeqd_yym", mnemonic := "vpcmpeqd", asm := "vpcmpeqd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed7603", instr := ⟨.vex (.vexbinm256 .cmpeqd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpeqd_y9y13m_u", mnemonic := "vpcmpeqd", asm := "vpcmpeqd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515764bef", instr := ⟨.vex (.vexbinm256 .cmpeqd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpgtb_yym", mnemonic := "vpcmpgtb", asm := "vpcmpgtb (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed6403", instr := ⟨.vex (.vexbinm256 .cmpgtb .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtb_y9y13m_u", mnemonic := "vpcmpgtb", asm := "vpcmpgtb -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515644bef", instr := ⟨.vex (.vexbinm256 .cmpgtb .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpgtw_yym", mnemonic := "vpcmpgtw", asm := "vpcmpgtw (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed6503", instr := ⟨.vex (.vexbinm256 .cmpgtw .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtw_y9y13m_u", mnemonic := "vpcmpgtw", asm := "vpcmpgtw -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515654bef", instr := ⟨.vex (.vexbinm256 .cmpgtw .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpgtd_yym", mnemonic := "vpcmpgtd", asm := "vpcmpgtd (%rbx), %ymm2, %ymm0"
    , bytes := "c5ed6603", instr := ⟨.vex (.vexbinm256 .cmpgtd .x0 .x2 { base := some .rbx }), 4⟩ }
  , { id := "vpcmpgtd_y9y13m_u", mnemonic := "vpcmpgtd", asm := "vpcmpgtd -0x11(%rbx), %ymm13, %ymm9"
    , bytes := "c515664bef", instr := ⟨.vex (.vexbinm256 .cmpgtd .x9 .x13 { base := some .rbx, disp := -0x11 }), 5⟩ }
  , { id := "vpcmpeqw_yym_hi", mnemonic := "vpcmpeqw", asm := "vpcmpeqw -0x14(%rbx), %ymm2, %ymm0"
    , bytes := "c5ed7543ec", instr := ⟨.vex (.vexbinm256 .cmpeqw .x0 .x2 { base := some .rbx, disp := -0x14 }), 5⟩ }
  , { id := "vpcmpeqd_yym_hi", mnemonic := "vpcmpeqd", asm := "vpcmpeqd -0x14(%rbx), %ymm2, %ymm0"
    , bytes := "c5ed7643ec", instr := ⟨.vex (.vexbinm256 .cmpeqd .x0 .x2 { base := some .rbx, disp := -0x14 }), 5⟩ }
  ]

/-- ⭐⭐ V9b (D354) — the VEX MEMORY forms of the six packed moves (`vexload` `vexstore` `vexload256` `vexstore256`),
a FIFTH list, declared a NEW kernel unit up front (`Tests/CoverageVexMov.lean`) rather than found by a refusal as
V9a's was.  The oracle executes all 24 encodings aligned (P1, 88 of 88).

  * Every (kind, width, direction) at `(%rbx)` = 0x2000, which is 32-byte aligned in every pre-state, with xmm0/ymm0
    as the load's destination or xmm2/ymm2 as the store's source; and again with xmm9 / xmm13 (VEX.R̄).
  * The three UNALIGNED kinds (`dqu` `ups` `upd`) also at misaligned addresses inside the watched data window:
    VEX.128 at 0x1(%rbx) and -0x7(%rbx); VEX.256 at -0xf(%rbx) (0x1ff1..0x2010) and -0x10(%rbx) (16- but not
    32-aligned).  32 bytes at 0x2001 would end one byte past the window, where a byte nobody watches reports agreement.
  * ⛔ NO misaligned row for an ALIGNED kind: the model faults (#GP) and x86isa executes it (D91, re-read at P1), a
    one-sided refusal that would read as a wrong model.  That rule is carried by theorem (`Tests/CoverageVexMov.lean`). -/
def vexMovVectors : List Vec :=
  [ { id := "vmovdqa_xm", mnemonic := "vmovdqa", asm := "vmovdqa (%rbx), %xmm0"
    , bytes := "c5f96f03", instr := ⟨.vex (.vexload .dqa .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqa_mx", mnemonic := "vmovdqa", asm := "vmovdqa %xmm2, (%rbx)"
    , bytes := "c5f97f13", instr := ⟨.vex (.vexstore .dqa { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovdqa_xm_9", mnemonic := "vmovdqa", asm := "vmovdqa (%rbx), %xmm9"
    , bytes := "c5796f0b", instr := ⟨.vex (.vexload .dqa .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqa_mx_9", mnemonic := "vmovdqa", asm := "vmovdqa %xmm13, (%rbx)"
    , bytes := "c5797f2b", instr := ⟨.vex (.vexstore .dqa { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovdqa_ym", mnemonic := "vmovdqa", asm := "vmovdqa (%rbx), %ymm0"
    , bytes := "c5fd6f03", instr := ⟨.vex (.vexload256 .dqa .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqa_my", mnemonic := "vmovdqa", asm := "vmovdqa %ymm2, (%rbx)"
    , bytes := "c5fd7f13", instr := ⟨.vex (.vexstore256 .dqa { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovdqa_ym_9", mnemonic := "vmovdqa", asm := "vmovdqa (%rbx), %ymm9"
    , bytes := "c57d6f0b", instr := ⟨.vex (.vexload256 .dqa .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqa_my_9", mnemonic := "vmovdqa", asm := "vmovdqa %ymm13, (%rbx)"
    , bytes := "c57d7f2b", instr := ⟨.vex (.vexstore256 .dqa { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovdqu_xm", mnemonic := "vmovdqu", asm := "vmovdqu (%rbx), %xmm0"
    , bytes := "c5fa6f03", instr := ⟨.vex (.vexload .dqu .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqu_mx", mnemonic := "vmovdqu", asm := "vmovdqu %xmm2, (%rbx)"
    , bytes := "c5fa7f13", instr := ⟨.vex (.vexstore .dqu { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovdqu_xm_9", mnemonic := "vmovdqu", asm := "vmovdqu (%rbx), %xmm9"
    , bytes := "c57a6f0b", instr := ⟨.vex (.vexload .dqu .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqu_mx_9", mnemonic := "vmovdqu", asm := "vmovdqu %xmm13, (%rbx)"
    , bytes := "c57a7f2b", instr := ⟨.vex (.vexstore .dqu { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovdqu_xm_u1", mnemonic := "vmovdqu", asm := "vmovdqu 0x1(%rbx), %xmm0"
    , bytes := "c5fa6f4301", instr := ⟨.vex (.vexload .dqu .x0 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vmovdqu_mx_u1", mnemonic := "vmovdqu", asm := "vmovdqu %xmm2, 0x1(%rbx)"
    , bytes := "c5fa7f5301", instr := ⟨.vex (.vexstore .dqu { base := some .rbx, disp := 0x1 } .x2), 5⟩ }
  , { id := "vmovdqu_xm_u2", mnemonic := "vmovdqu", asm := "vmovdqu -0x7(%rbx), %xmm9"
    , bytes := "c57a6f4bf9", instr := ⟨.vex (.vexload .dqu .x9 { base := some .rbx, disp := -0x7 }), 5⟩ }
  , { id := "vmovdqu_mx_u2", mnemonic := "vmovdqu", asm := "vmovdqu %xmm13, -0x7(%rbx)"
    , bytes := "c57a7f6bf9", instr := ⟨.vex (.vexstore .dqu { base := some .rbx, disp := -0x7 } .x13), 5⟩ }
  , { id := "vmovdqu_ym", mnemonic := "vmovdqu", asm := "vmovdqu (%rbx), %ymm0"
    , bytes := "c5fe6f03", instr := ⟨.vex (.vexload256 .dqu .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqu_my", mnemonic := "vmovdqu", asm := "vmovdqu %ymm2, (%rbx)"
    , bytes := "c5fe7f13", instr := ⟨.vex (.vexstore256 .dqu { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovdqu_ym_9", mnemonic := "vmovdqu", asm := "vmovdqu (%rbx), %ymm9"
    , bytes := "c57e6f0b", instr := ⟨.vex (.vexload256 .dqu .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovdqu_my_9", mnemonic := "vmovdqu", asm := "vmovdqu %ymm13, (%rbx)"
    , bytes := "c57e7f2b", instr := ⟨.vex (.vexstore256 .dqu { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovdqu_ym_u1", mnemonic := "vmovdqu", asm := "vmovdqu -0xf(%rbx), %ymm0"
    , bytes := "c5fe6f43f1", instr := ⟨.vex (.vexload256 .dqu .x0 { base := some .rbx, disp := -0xf }), 5⟩ }
  , { id := "vmovdqu_my_u1", mnemonic := "vmovdqu", asm := "vmovdqu %ymm2, -0xf(%rbx)"
    , bytes := "c5fe7f53f1", instr := ⟨.vex (.vexstore256 .dqu { base := some .rbx, disp := -0xf } .x2), 5⟩ }
  , { id := "vmovdqu_ym_u2", mnemonic := "vmovdqu", asm := "vmovdqu -0x10(%rbx), %ymm9"
    , bytes := "c57e6f4bf0", instr := ⟨.vex (.vexload256 .dqu .x9 { base := some .rbx, disp := -0x10 }), 5⟩ }
  , { id := "vmovdqu_my_u2", mnemonic := "vmovdqu", asm := "vmovdqu %ymm13, -0x10(%rbx)"
    , bytes := "c57e7f6bf0", instr := ⟨.vex (.vexstore256 .dqu { base := some .rbx, disp := -0x10 } .x13), 5⟩ }
  , { id := "vmovaps_xm", mnemonic := "vmovaps", asm := "vmovaps (%rbx), %xmm0"
    , bytes := "c5f82803", instr := ⟨.vex (.vexload .aps .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovaps_mx", mnemonic := "vmovaps", asm := "vmovaps %xmm2, (%rbx)"
    , bytes := "c5f82913", instr := ⟨.vex (.vexstore .aps { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovaps_xm_9", mnemonic := "vmovaps", asm := "vmovaps (%rbx), %xmm9"
    , bytes := "c578280b", instr := ⟨.vex (.vexload .aps .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovaps_mx_9", mnemonic := "vmovaps", asm := "vmovaps %xmm13, (%rbx)"
    , bytes := "c578292b", instr := ⟨.vex (.vexstore .aps { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovaps_ym", mnemonic := "vmovaps", asm := "vmovaps (%rbx), %ymm0"
    , bytes := "c5fc2803", instr := ⟨.vex (.vexload256 .aps .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovaps_my", mnemonic := "vmovaps", asm := "vmovaps %ymm2, (%rbx)"
    , bytes := "c5fc2913", instr := ⟨.vex (.vexstore256 .aps { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovaps_ym_9", mnemonic := "vmovaps", asm := "vmovaps (%rbx), %ymm9"
    , bytes := "c57c280b", instr := ⟨.vex (.vexload256 .aps .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovaps_my_9", mnemonic := "vmovaps", asm := "vmovaps %ymm13, (%rbx)"
    , bytes := "c57c292b", instr := ⟨.vex (.vexstore256 .aps { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovups_xm", mnemonic := "vmovups", asm := "vmovups (%rbx), %xmm0"
    , bytes := "c5f81003", instr := ⟨.vex (.vexload .ups .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovups_mx", mnemonic := "vmovups", asm := "vmovups %xmm2, (%rbx)"
    , bytes := "c5f81113", instr := ⟨.vex (.vexstore .ups { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovups_xm_9", mnemonic := "vmovups", asm := "vmovups (%rbx), %xmm9"
    , bytes := "c578100b", instr := ⟨.vex (.vexload .ups .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovups_mx_9", mnemonic := "vmovups", asm := "vmovups %xmm13, (%rbx)"
    , bytes := "c578112b", instr := ⟨.vex (.vexstore .ups { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovups_xm_u1", mnemonic := "vmovups", asm := "vmovups 0x1(%rbx), %xmm0"
    , bytes := "c5f8104301", instr := ⟨.vex (.vexload .ups .x0 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vmovups_mx_u1", mnemonic := "vmovups", asm := "vmovups %xmm2, 0x1(%rbx)"
    , bytes := "c5f8115301", instr := ⟨.vex (.vexstore .ups { base := some .rbx, disp := 0x1 } .x2), 5⟩ }
  , { id := "vmovups_xm_u2", mnemonic := "vmovups", asm := "vmovups -0x7(%rbx), %xmm9"
    , bytes := "c578104bf9", instr := ⟨.vex (.vexload .ups .x9 { base := some .rbx, disp := -0x7 }), 5⟩ }
  , { id := "vmovups_mx_u2", mnemonic := "vmovups", asm := "vmovups %xmm13, -0x7(%rbx)"
    , bytes := "c578116bf9", instr := ⟨.vex (.vexstore .ups { base := some .rbx, disp := -0x7 } .x13), 5⟩ }
  , { id := "vmovups_ym", mnemonic := "vmovups", asm := "vmovups (%rbx), %ymm0"
    , bytes := "c5fc1003", instr := ⟨.vex (.vexload256 .ups .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovups_my", mnemonic := "vmovups", asm := "vmovups %ymm2, (%rbx)"
    , bytes := "c5fc1113", instr := ⟨.vex (.vexstore256 .ups { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovups_ym_9", mnemonic := "vmovups", asm := "vmovups (%rbx), %ymm9"
    , bytes := "c57c100b", instr := ⟨.vex (.vexload256 .ups .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovups_my_9", mnemonic := "vmovups", asm := "vmovups %ymm13, (%rbx)"
    , bytes := "c57c112b", instr := ⟨.vex (.vexstore256 .ups { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovups_ym_u1", mnemonic := "vmovups", asm := "vmovups -0xf(%rbx), %ymm0"
    , bytes := "c5fc1043f1", instr := ⟨.vex (.vexload256 .ups .x0 { base := some .rbx, disp := -0xf }), 5⟩ }
  , { id := "vmovups_my_u1", mnemonic := "vmovups", asm := "vmovups %ymm2, -0xf(%rbx)"
    , bytes := "c5fc1153f1", instr := ⟨.vex (.vexstore256 .ups { base := some .rbx, disp := -0xf } .x2), 5⟩ }
  , { id := "vmovups_ym_u2", mnemonic := "vmovups", asm := "vmovups -0x10(%rbx), %ymm9"
    , bytes := "c57c104bf0", instr := ⟨.vex (.vexload256 .ups .x9 { base := some .rbx, disp := -0x10 }), 5⟩ }
  , { id := "vmovups_my_u2", mnemonic := "vmovups", asm := "vmovups %ymm13, -0x10(%rbx)"
    , bytes := "c57c116bf0", instr := ⟨.vex (.vexstore256 .ups { base := some .rbx, disp := -0x10 } .x13), 5⟩ }
  , { id := "vmovapd_xm", mnemonic := "vmovapd", asm := "vmovapd (%rbx), %xmm0"
    , bytes := "c5f92803", instr := ⟨.vex (.vexload .apd .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovapd_mx", mnemonic := "vmovapd", asm := "vmovapd %xmm2, (%rbx)"
    , bytes := "c5f92913", instr := ⟨.vex (.vexstore .apd { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovapd_xm_9", mnemonic := "vmovapd", asm := "vmovapd (%rbx), %xmm9"
    , bytes := "c579280b", instr := ⟨.vex (.vexload .apd .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovapd_mx_9", mnemonic := "vmovapd", asm := "vmovapd %xmm13, (%rbx)"
    , bytes := "c579292b", instr := ⟨.vex (.vexstore .apd { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovapd_ym", mnemonic := "vmovapd", asm := "vmovapd (%rbx), %ymm0"
    , bytes := "c5fd2803", instr := ⟨.vex (.vexload256 .apd .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovapd_my", mnemonic := "vmovapd", asm := "vmovapd %ymm2, (%rbx)"
    , bytes := "c5fd2913", instr := ⟨.vex (.vexstore256 .apd { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovapd_ym_9", mnemonic := "vmovapd", asm := "vmovapd (%rbx), %ymm9"
    , bytes := "c57d280b", instr := ⟨.vex (.vexload256 .apd .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovapd_my_9", mnemonic := "vmovapd", asm := "vmovapd %ymm13, (%rbx)"
    , bytes := "c57d292b", instr := ⟨.vex (.vexstore256 .apd { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovupd_xm", mnemonic := "vmovupd", asm := "vmovupd (%rbx), %xmm0"
    , bytes := "c5f91003", instr := ⟨.vex (.vexload .upd .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovupd_mx", mnemonic := "vmovupd", asm := "vmovupd %xmm2, (%rbx)"
    , bytes := "c5f91113", instr := ⟨.vex (.vexstore .upd { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovupd_xm_9", mnemonic := "vmovupd", asm := "vmovupd (%rbx), %xmm9"
    , bytes := "c579100b", instr := ⟨.vex (.vexload .upd .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovupd_mx_9", mnemonic := "vmovupd", asm := "vmovupd %xmm13, (%rbx)"
    , bytes := "c579112b", instr := ⟨.vex (.vexstore .upd { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovupd_xm_u1", mnemonic := "vmovupd", asm := "vmovupd 0x1(%rbx), %xmm0"
    , bytes := "c5f9104301", instr := ⟨.vex (.vexload .upd .x0 { base := some .rbx, disp := 0x1 }), 5⟩ }
  , { id := "vmovupd_mx_u1", mnemonic := "vmovupd", asm := "vmovupd %xmm2, 0x1(%rbx)"
    , bytes := "c5f9115301", instr := ⟨.vex (.vexstore .upd { base := some .rbx, disp := 0x1 } .x2), 5⟩ }
  , { id := "vmovupd_xm_u2", mnemonic := "vmovupd", asm := "vmovupd -0x7(%rbx), %xmm9"
    , bytes := "c579104bf9", instr := ⟨.vex (.vexload .upd .x9 { base := some .rbx, disp := -0x7 }), 5⟩ }
  , { id := "vmovupd_mx_u2", mnemonic := "vmovupd", asm := "vmovupd %xmm13, -0x7(%rbx)"
    , bytes := "c579116bf9", instr := ⟨.vex (.vexstore .upd { base := some .rbx, disp := -0x7 } .x13), 5⟩ }
  , { id := "vmovupd_ym", mnemonic := "vmovupd", asm := "vmovupd (%rbx), %ymm0"
    , bytes := "c5fd1003", instr := ⟨.vex (.vexload256 .upd .x0 { base := some .rbx }), 4⟩ }
  , { id := "vmovupd_my", mnemonic := "vmovupd", asm := "vmovupd %ymm2, (%rbx)"
    , bytes := "c5fd1113", instr := ⟨.vex (.vexstore256 .upd { base := some .rbx } .x2), 4⟩ }
  , { id := "vmovupd_ym_9", mnemonic := "vmovupd", asm := "vmovupd (%rbx), %ymm9"
    , bytes := "c57d100b", instr := ⟨.vex (.vexload256 .upd .x9 { base := some .rbx }), 4⟩ }
  , { id := "vmovupd_my_9", mnemonic := "vmovupd", asm := "vmovupd %ymm13, (%rbx)"
    , bytes := "c57d112b", instr := ⟨.vex (.vexstore256 .upd { base := some .rbx } .x13), 4⟩ }
  , { id := "vmovupd_ym_u1", mnemonic := "vmovupd", asm := "vmovupd -0xf(%rbx), %ymm0"
    , bytes := "c5fd1043f1", instr := ⟨.vex (.vexload256 .upd .x0 { base := some .rbx, disp := -0xf }), 5⟩ }
  , { id := "vmovupd_my_u1", mnemonic := "vmovupd", asm := "vmovupd %ymm2, -0xf(%rbx)"
    , bytes := "c5fd1153f1", instr := ⟨.vex (.vexstore256 .upd { base := some .rbx, disp := -0xf } .x2), 5⟩ }
  , { id := "vmovupd_ym_u2", mnemonic := "vmovupd", asm := "vmovupd -0x10(%rbx), %ymm9"
    , bytes := "c57d104bf0", instr := ⟨.vex (.vexload256 .upd .x9 { base := some .rbx, disp := -0x10 }), 5⟩ }
  , { id := "vmovupd_my_u2", mnemonic := "vmovupd", asm := "vmovupd %ymm13, -0x10(%rbx)"
    , bytes := "c57d116bf0", instr := ⟨.vex (.vexstore256 .upd { base := some .rbx, disp := -0x10 } .x13), 5⟩ }
  ]

/-- ⭐⭐ D405 — the vectors of `X86.mmxTwinTable`, kept apart from `vectors` exactly as that table is kept apart from
`tableP0` (the VEX precedent): the main table's figures do not move. -/
def mmxTwinVectors : List Vec :=
  [ { id := "mmx_pmullw_rr", mnemonic := "pmullw", asm := "pmullw %mm1, %mm0"
    , bytes := "0fd5c1", instr := ⟨.mmbin .mullw .m0 .m1, 3⟩ }
  , { id := "mmx_pmullw_rm", mnemonic := "pmullw", asm := "pmullw (%rbx), %mm2"
    , bytes := "0fd513", instr := ⟨.mmbinm .mullw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pmulhw_rr", mnemonic := "pmulhw", asm := "pmulhw %mm1, %mm0"
    , bytes := "0fe5c1", instr := ⟨.mmbin .mulhw .m0 .m1, 3⟩ }
  , { id := "mmx_pmulhw_rm", mnemonic := "pmulhw", asm := "pmulhw (%rbx), %mm2"
    , bytes := "0fe513", instr := ⟨.mmbinm .mulhw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddsw_rr", mnemonic := "paddsw", asm := "paddsw %mm1, %mm0"
    , bytes := "0fedc1", instr := ⟨.mmbin .addsw .m0 .m1, 3⟩ }
  , { id := "mmx_paddsw_rm", mnemonic := "paddsw", asm := "paddsw (%rbx), %mm2"
    , bytes := "0fed13", instr := ⟨.mmbinm .addsw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubsw_rr", mnemonic := "psubsw", asm := "psubsw %mm1, %mm0"
    , bytes := "0fe9c1", instr := ⟨.mmbin .subsw .m0 .m1, 3⟩ }
  , { id := "mmx_psubsw_rm", mnemonic := "psubsw", asm := "psubsw (%rbx), %mm2"
    , bytes := "0fe913", instr := ⟨.mmbinm .subsw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubusb_rr", mnemonic := "psubusb", asm := "psubusb %mm1, %mm0"
    , bytes := "0fd8c1", instr := ⟨.mmbin .subusb .m0 .m1, 3⟩ }
  , { id := "mmx_psubusb_rm", mnemonic := "psubusb", asm := "psubusb (%rbx), %mm2"
    , bytes := "0fd813", instr := ⟨.mmbinm .subusb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubusw_rr", mnemonic := "psubusw", asm := "psubusw %mm1, %mm0"
    , bytes := "0fd9c1", instr := ⟨.mmbin .subusw .m0 .m1, 3⟩ }
  , { id := "mmx_psubusw_rm", mnemonic := "psubusw", asm := "psubusw (%rbx), %mm2"
    , bytes := "0fd913", instr := ⟨.mmbinm .subusw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_pmaddwd_rr", mnemonic := "pmaddwd", asm := "pmaddwd %mm1, %mm0"
    , bytes := "0ff5c1", instr := ⟨.mmbin .maddwd .m0 .m1, 3⟩ }
  , { id := "mmx_pmaddwd_rm", mnemonic := "pmaddwd", asm := "pmaddwd (%rbx), %mm2"
    , bytes := "0ff513", instr := ⟨.mmbinm .maddwd .m2 { base := some .rbx }, 3⟩ }
  -- ⭐ D409: the six MMX forms x86isa executes (NP 0F 6B/63/DC/DD/EC/E8 /r), register and memory source.
  , { id := "mmx_packssdw_rr", mnemonic := "packssdw", asm := "packssdw %mm1, %mm0"
    , bytes := "0f6bc1", instr := ⟨.mmbin .packssdw .m0 .m1, 3⟩ }
  , { id := "mmx_packssdw_rm", mnemonic := "packssdw", asm := "packssdw (%rbx), %mm2"
    , bytes := "0f6b13", instr := ⟨.mmbinm .packssdw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_packsswb_rr", mnemonic := "packsswb", asm := "packsswb %mm1, %mm0"
    , bytes := "0f63c1", instr := ⟨.mmbin .packsswb .m0 .m1, 3⟩ }
  , { id := "mmx_packsswb_rm", mnemonic := "packsswb", asm := "packsswb (%rbx), %mm2"
    , bytes := "0f6313", instr := ⟨.mmbinm .packsswb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddusb_rr", mnemonic := "paddusb", asm := "paddusb %mm1, %mm0"
    , bytes := "0fdcc1", instr := ⟨.mmbin .addusb .m0 .m1, 3⟩ }
  , { id := "mmx_paddusb_rm", mnemonic := "paddusb", asm := "paddusb (%rbx), %mm2"
    , bytes := "0fdc13", instr := ⟨.mmbinm .addusb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddusw_rr", mnemonic := "paddusw", asm := "paddusw %mm1, %mm0"
    , bytes := "0fddc1", instr := ⟨.mmbin .addusw .m0 .m1, 3⟩ }
  , { id := "mmx_paddusw_rm", mnemonic := "paddusw", asm := "paddusw (%rbx), %mm2"
    , bytes := "0fdd13", instr := ⟨.mmbinm .addusw .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_paddsb_rr", mnemonic := "paddsb", asm := "paddsb %mm1, %mm0"
    , bytes := "0fecc1", instr := ⟨.mmbin .addsb .m0 .m1, 3⟩ }
  , { id := "mmx_paddsb_rm", mnemonic := "paddsb", asm := "paddsb (%rbx), %mm2"
    , bytes := "0fec13", instr := ⟨.mmbinm .addsb .m2 { base := some .rbx }, 3⟩ }
  , { id := "mmx_psubsb_rr", mnemonic := "psubsb", asm := "psubsb %mm1, %mm0"
    , bytes := "0fe8c1", instr := ⟨.mmbin .subsb .m0 .m1, 3⟩ }
  , { id := "mmx_psubsb_rm", mnemonic := "psubsb", asm := "psubsb (%rbx), %mm2"
    , bytes := "0fe813", instr := ⟨.mmbinm .subsb .m2 { base := some .rbx }, 3⟩ } ]

/-! ⭐ D409's `xmmGateVectors` (`paddusb %xmm1, %xmm0` and `packsswb (%rbx), %xmm2`, both refused by x86isa and by the
model) were RETIRED at D419 §8: D419 gave both kinds an XMM meaning on a processor's word, so the model now computes them
while x86isa still refuses, and "a refusal both sides agree on" was no longer true of either case. Later batches added five
kinds refused at `%xmm` (`.shufb` D423, `.permilps` D431, `.cmpgtq`/`.maxsb`/`.cmpeqq` D441), carried by `step_vbin_not_xmm_taken`. -/

/-- Every differential vector: the main table's, then the VEX twins', then their VEX.256 twins', then the VEX memory twins' (V9a), then the VEX move memory forms' (V9b). What `emit`, `emit-acl2`
and the encoding checks walk. -/
def labVectors0 : List Vec := [
  { id := "w0_mov_d", mnemonic := "movl", asm := "movl %eax, %eax", bytes := "89c0", instr := ⟨.mov .d (R .rax) (R .rax), 2⟩ },
  { id := "w1_mov_q", mnemonic := "movq", asm := "movq %rax, %rax", bytes := "4889c0", instr := ⟨.mov .q (R .rax) (R .rax), 3⟩ },
  { id := "w2_mov_b", mnemonic := "movb", asm := "movb %al, %al", bytes := "88c0", instr := ⟨.mov .b (R .rax) (R .rax), 2⟩ },
  { id := "w3_mov_w", mnemonic := "movw", asm := "movw %ax, %ax", bytes := "6689c0", instr := ⟨.mov .w (R .rax) (R .rax), 3⟩ },
  { id := "w4_mov_rm", mnemonic := "movq", asm := "movq (%rbx), %rbx", bytes := "488b1b", instr := ⟨.mov .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w5_mov_mr", mnemonic := "movq", asm := "movq %rbx, (%rbx)", bytes := "48891b", instr := ⟨.mov .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w6_add_q", mnemonic := "addq", asm := "addq %rax, %rax", bytes := "4801c0", instr := ⟨.bin .add .q (R .rax) (R .rax), 3⟩ },
  { id := "w7_add_b", mnemonic := "addb", asm := "addb %al, %al", bytes := "00c0", instr := ⟨.bin .add .b (R .rax) (R .rax), 2⟩ },
  { id := "w8_sub_q", mnemonic := "subq", asm := "subq %rax, %rax", bytes := "4829c0", instr := ⟨.bin .sub .q (R .rax) (R .rax), 3⟩ },
  { id := "w9_sub_b", mnemonic := "subb", asm := "subb %al, %al", bytes := "28c0", instr := ⟨.bin .sub .b (R .rax) (R .rax), 2⟩ },
  { id := "w10_and_rr_b", mnemonic := "andb", asm := "andb %al, %al", bytes := "20c0", instr := ⟨.bin .and .b (R .rax) (R .rax), 2⟩ },
  { id := "w11_and_rm_b", mnemonic := "andb", asm := "andb (%rbx), %bl", bytes := "221b", instr := ⟨.bin .and .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w12_and_rr_w", mnemonic := "andw", asm := "andw %ax, %ax", bytes := "6621c0", instr := ⟨.bin .and .w (R .rax) (R .rax), 3⟩ },
  { id := "w13_and_rm_w", mnemonic := "andw", asm := "andw (%rbx), %bx", bytes := "66231b", instr := ⟨.bin .and .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w14_and_rr_l", mnemonic := "andl", asm := "andl %eax, %eax", bytes := "21c0", instr := ⟨.bin .and .d (R .rax) (R .rax), 2⟩ },
  { id := "w15_and_rm_l", mnemonic := "andl", asm := "andl (%rbx), %ebx", bytes := "231b", instr := ⟨.bin .and .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w16_and_rr_q", mnemonic := "andq", asm := "andq %rax, %rax", bytes := "4821c0", instr := ⟨.bin .and .q (R .rax) (R .rax), 3⟩ },
  { id := "w17_and_rm_q", mnemonic := "andq", asm := "andq (%rbx), %rbx", bytes := "48231b", instr := ⟨.bin .and .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w18_or_rr_b", mnemonic := "orb", asm := "orb %al, %al", bytes := "08c0", instr := ⟨.bin .or .b (R .rax) (R .rax), 2⟩ },
  { id := "w19_or_rm_b", mnemonic := "orb", asm := "orb (%rbx), %bl", bytes := "0a1b", instr := ⟨.bin .or .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w20_or_rr_w", mnemonic := "orw", asm := "orw %ax, %ax", bytes := "6609c0", instr := ⟨.bin .or .w (R .rax) (R .rax), 3⟩ },
  { id := "w21_or_rm_w", mnemonic := "orw", asm := "orw (%rbx), %bx", bytes := "660b1b", instr := ⟨.bin .or .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w22_or_rr_l", mnemonic := "orl", asm := "orl %eax, %eax", bytes := "09c0", instr := ⟨.bin .or .d (R .rax) (R .rax), 2⟩ },
  { id := "w23_or_rm_l", mnemonic := "orl", asm := "orl (%rbx), %ebx", bytes := "0b1b", instr := ⟨.bin .or .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w24_or_rr_q", mnemonic := "orq", asm := "orq %rax, %rax", bytes := "4809c0", instr := ⟨.bin .or .q (R .rax) (R .rax), 3⟩ },
  { id := "w25_or_rm_q", mnemonic := "orq", asm := "orq (%rbx), %rbx", bytes := "480b1b", instr := ⟨.bin .or .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w26_xor_rr_b", mnemonic := "xorb", asm := "xorb %al, %al", bytes := "30c0", instr := ⟨.bin .xor .b (R .rax) (R .rax), 2⟩ },
  { id := "w27_xor_rm_b", mnemonic := "xorb", asm := "xorb (%rbx), %bl", bytes := "321b", instr := ⟨.bin .xor .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w28_xor_rr_w", mnemonic := "xorw", asm := "xorw %ax, %ax", bytes := "6631c0", instr := ⟨.bin .xor .w (R .rax) (R .rax), 3⟩ },
  { id := "w29_xor_rm_w", mnemonic := "xorw", asm := "xorw (%rbx), %bx", bytes := "66331b", instr := ⟨.bin .xor .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w30_xor_rr_l", mnemonic := "xorl", asm := "xorl %eax, %eax", bytes := "31c0", instr := ⟨.bin .xor .d (R .rax) (R .rax), 2⟩ },
  { id := "w31_xor_rm_l", mnemonic := "xorl", asm := "xorl (%rbx), %ebx", bytes := "331b", instr := ⟨.bin .xor .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w32_xor_rr_q", mnemonic := "xorq", asm := "xorq %rax, %rax", bytes := "4831c0", instr := ⟨.bin .xor .q (R .rax) (R .rax), 3⟩ },
  { id := "w33_xor_rm_q", mnemonic := "xorq", asm := "xorq (%rbx), %rbx", bytes := "48331b", instr := ⟨.bin .xor .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w34_adc_rr_b", mnemonic := "adcb", asm := "adcb %al, %al", bytes := "10c0", instr := ⟨.bin .adc .b (R .rax) (R .rax), 2⟩ },
  { id := "w35_adc_rm_b", mnemonic := "adcb", asm := "adcb (%rbx), %bl", bytes := "121b", instr := ⟨.bin .adc .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w36_adc_rr_w", mnemonic := "adcw", asm := "adcw %ax, %ax", bytes := "6611c0", instr := ⟨.bin .adc .w (R .rax) (R .rax), 3⟩ },
  { id := "w37_adc_rm_w", mnemonic := "adcw", asm := "adcw (%rbx), %bx", bytes := "66131b", instr := ⟨.bin .adc .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w38_adc_rr_l", mnemonic := "adcl", asm := "adcl %eax, %eax", bytes := "11c0", instr := ⟨.bin .adc .d (R .rax) (R .rax), 2⟩ },
  { id := "w39_adc_rm_l", mnemonic := "adcl", asm := "adcl (%rbx), %ebx", bytes := "131b", instr := ⟨.bin .adc .d (R .rbx) (M .rbx), 2⟩ } ]
def labVectors1 : List Vec := [
  { id := "w40_adc_rr_q", mnemonic := "adcq", asm := "adcq %rax, %rax", bytes := "4811c0", instr := ⟨.bin .adc .q (R .rax) (R .rax), 3⟩ },
  { id := "w41_adc_rm_q", mnemonic := "adcq", asm := "adcq (%rbx), %rbx", bytes := "48131b", instr := ⟨.bin .adc .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w42_sbb_rr_b", mnemonic := "sbbb", asm := "sbbb %al, %al", bytes := "18c0", instr := ⟨.bin .sbb .b (R .rax) (R .rax), 2⟩ },
  { id := "w43_sbb_rm_b", mnemonic := "sbbb", asm := "sbbb (%rbx), %bl", bytes := "1a1b", instr := ⟨.bin .sbb .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w44_sbb_rr_w", mnemonic := "sbbw", asm := "sbbw %ax, %ax", bytes := "6619c0", instr := ⟨.bin .sbb .w (R .rax) (R .rax), 3⟩ },
  { id := "w45_sbb_rm_w", mnemonic := "sbbw", asm := "sbbw (%rbx), %bx", bytes := "661b1b", instr := ⟨.bin .sbb .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w46_sbb_rr_l", mnemonic := "sbbl", asm := "sbbl %eax, %eax", bytes := "19c0", instr := ⟨.bin .sbb .d (R .rax) (R .rax), 2⟩ },
  { id := "w47_sbb_rm_l", mnemonic := "sbbl", asm := "sbbl (%rbx), %ebx", bytes := "1b1b", instr := ⟨.bin .sbb .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w48_sbb_rr_q", mnemonic := "sbbq", asm := "sbbq %rax, %rax", bytes := "4819c0", instr := ⟨.bin .sbb .q (R .rax) (R .rax), 3⟩ },
  { id := "w49_sbb_rm_q", mnemonic := "sbbq", asm := "sbbq (%rbx), %rbx", bytes := "481b1b", instr := ⟨.bin .sbb .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w50_cmp_rr_b", mnemonic := "cmpb", asm := "cmpb %al, %al", bytes := "38c0", instr := ⟨.bin .cmp .b (R .rax) (R .rax), 2⟩ },
  { id := "w51_cmp_rr_w", mnemonic := "cmpw", asm := "cmpw %ax, %ax", bytes := "6639c0", instr := ⟨.bin .cmp .w (R .rax) (R .rax), 3⟩ },
  { id := "w52_cmp_rr_l", mnemonic := "cmpl", asm := "cmpl %eax, %eax", bytes := "39c0", instr := ⟨.bin .cmp .d (R .rax) (R .rax), 2⟩ },
  { id := "w53_cmp_rr_q", mnemonic := "cmpq", asm := "cmpq %rax, %rax", bytes := "4839c0", instr := ⟨.bin .cmp .q (R .rax) (R .rax), 3⟩ },
  { id := "w54_cmp_rm_b", mnemonic := "cmpb", asm := "cmpb (%rbx), %bl", bytes := "3a1b", instr := ⟨.bin .cmp .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w55_cmp_rm_w", mnemonic := "cmpw", asm := "cmpw (%rbx), %bx", bytes := "663b1b", instr := ⟨.bin .cmp .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w56_cmp_rm_l", mnemonic := "cmpl", asm := "cmpl (%rbx), %ebx", bytes := "3b1b", instr := ⟨.bin .cmp .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w57_cmp_rm_q", mnemonic := "cmpq", asm := "cmpq (%rbx), %rbx", bytes := "483b1b", instr := ⟨.bin .cmp .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w58_cmp_mr_b", mnemonic := "cmpb", asm := "cmpb %bl, (%rbx)", bytes := "381b", instr := ⟨.bin .cmp .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w59_cmp_mr_w", mnemonic := "cmpw", asm := "cmpw %bx, (%rbx)", bytes := "66391b", instr := ⟨.bin .cmp .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w60_cmp_mr_l", mnemonic := "cmpl", asm := "cmpl %ebx, (%rbx)", bytes := "391b", instr := ⟨.bin .cmp .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w61_cmp_mr_q", mnemonic := "cmpq", asm := "cmpq %rbx, (%rbx)", bytes := "48391b", instr := ⟨.bin .cmp .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w62_test_rr_b", mnemonic := "testb", asm := "testb %al, %al", bytes := "84c0", instr := ⟨.bin .test .b (R .rax) (R .rax), 2⟩ },
  { id := "w63_test_rr_w", mnemonic := "testw", asm := "testw %ax, %ax", bytes := "6685c0", instr := ⟨.bin .test .w (R .rax) (R .rax), 3⟩ },
  { id := "w64_test_rr_l", mnemonic := "testl", asm := "testl %eax, %eax", bytes := "85c0", instr := ⟨.bin .test .d (R .rax) (R .rax), 2⟩ },
  { id := "w65_test_rr_q", mnemonic := "testq", asm := "testq %rax, %rax", bytes := "4885c0", instr := ⟨.bin .test .q (R .rax) (R .rax), 3⟩ },
  { id := "w66_test_mr_b", mnemonic := "testb", asm := "testb %bl, (%rbx)", bytes := "841b", instr := ⟨.bin .test .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w67_test_mr_w", mnemonic := "testw", asm := "testw %bx, (%rbx)", bytes := "66851b", instr := ⟨.bin .test .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w68_test_mr_l", mnemonic := "testl", asm := "testl %ebx, (%rbx)", bytes := "851b", instr := ⟨.bin .test .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w69_test_mr_q", mnemonic := "testq", asm := "testq %rbx, (%rbx)", bytes := "48851b", instr := ⟨.bin .test .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w70_and_mr_b", mnemonic := "andb", asm := "andb %bl, (%rbx)", bytes := "201b", instr := ⟨.bin .and .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w71_and_mr_w", mnemonic := "andw", asm := "andw %bx, (%rbx)", bytes := "66211b", instr := ⟨.bin .and .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w72_and_mr_l", mnemonic := "andl", asm := "andl %ebx, (%rbx)", bytes := "211b", instr := ⟨.bin .and .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w73_and_mr_q", mnemonic := "andq", asm := "andq %rbx, (%rbx)", bytes := "48211b", instr := ⟨.bin .and .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w74_or_mr_b", mnemonic := "orb", asm := "orb %bl, (%rbx)", bytes := "081b", instr := ⟨.bin .or .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w75_or_mr_w", mnemonic := "orw", asm := "orw %bx, (%rbx)", bytes := "66091b", instr := ⟨.bin .or .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w76_or_mr_l", mnemonic := "orl", asm := "orl %ebx, (%rbx)", bytes := "091b", instr := ⟨.bin .or .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w77_or_mr_q", mnemonic := "orq", asm := "orq %rbx, (%rbx)", bytes := "48091b", instr := ⟨.bin .or .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w78_xor_mr_b", mnemonic := "xorb", asm := "xorb %bl, (%rbx)", bytes := "301b", instr := ⟨.bin .xor .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w79_xor_mr_w", mnemonic := "xorw", asm := "xorw %bx, (%rbx)", bytes := "66311b", instr := ⟨.bin .xor .w (M .rbx) (R .rbx), 3⟩ } ]
def labVectors2 : List Vec := [
  { id := "w80_xor_mr_l", mnemonic := "xorl", asm := "xorl %ebx, (%rbx)", bytes := "311b", instr := ⟨.bin .xor .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w81_xor_mr_q", mnemonic := "xorq", asm := "xorq %rbx, (%rbx)", bytes := "48311b", instr := ⟨.bin .xor .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w82_cmovo_rr_l", mnemonic := "cmovo", asm := "cmovo %eax, %eax", bytes := "0f40c0", instr := ⟨.cmov .o .d .rax (R .rax), 3⟩ },
  { id := "w83_cmovno_rr_l", mnemonic := "cmovno", asm := "cmovno %eax, %eax", bytes := "0f41c0", instr := ⟨.cmov .no .d .rax (R .rax), 3⟩ },
  { id := "w84_cmovb_rr_l", mnemonic := "cmovb", asm := "cmovb %eax, %eax", bytes := "0f42c0", instr := ⟨.cmov .b .d .rax (R .rax), 3⟩ },
  { id := "w85_cmovae_rr_l", mnemonic := "cmovae", asm := "cmovae %eax, %eax", bytes := "0f43c0", instr := ⟨.cmov .ae .d .rax (R .rax), 3⟩ },
  { id := "w86_cmove_rr_l", mnemonic := "cmove", asm := "cmove %eax, %eax", bytes := "0f44c0", instr := ⟨.cmov .e .d .rax (R .rax), 3⟩ },
  { id := "w87_cmovne_rr_l", mnemonic := "cmovne", asm := "cmovne %eax, %eax", bytes := "0f45c0", instr := ⟨.cmov .ne .d .rax (R .rax), 3⟩ },
  { id := "w88_cmovbe_rr_l", mnemonic := "cmovbe", asm := "cmovbe %eax, %eax", bytes := "0f46c0", instr := ⟨.cmov .be .d .rax (R .rax), 3⟩ },
  { id := "w89_cmova_rr_l", mnemonic := "cmova", asm := "cmova %eax, %eax", bytes := "0f47c0", instr := ⟨.cmov .a .d .rax (R .rax), 3⟩ },
  { id := "w90_cmovs_rr_l", mnemonic := "cmovs", asm := "cmovs %eax, %eax", bytes := "0f48c0", instr := ⟨.cmov .s .d .rax (R .rax), 3⟩ },
  { id := "w91_cmovns_rr_l", mnemonic := "cmovns", asm := "cmovns %eax, %eax", bytes := "0f49c0", instr := ⟨.cmov .ns .d .rax (R .rax), 3⟩ },
  { id := "w92_cmovp_rr_l", mnemonic := "cmovp", asm := "cmovp %eax, %eax", bytes := "0f4ac0", instr := ⟨.cmov .p .d .rax (R .rax), 3⟩ },
  { id := "w93_cmovnp_rr_l", mnemonic := "cmovnp", asm := "cmovnp %eax, %eax", bytes := "0f4bc0", instr := ⟨.cmov .np .d .rax (R .rax), 3⟩ },
  { id := "w94_cmovl_rr_l", mnemonic := "cmovl", asm := "cmovl %eax, %eax", bytes := "0f4cc0", instr := ⟨.cmov .l .d .rax (R .rax), 3⟩ },
  { id := "w95_cmovge_rr_l", mnemonic := "cmovge", asm := "cmovge %eax, %eax", bytes := "0f4dc0", instr := ⟨.cmov .ge .d .rax (R .rax), 3⟩ },
  { id := "w96_cmovle_rr_l", mnemonic := "cmovle", asm := "cmovle %eax, %eax", bytes := "0f4ec0", instr := ⟨.cmov .le .d .rax (R .rax), 3⟩ },
  { id := "w97_cmovg_rr_l", mnemonic := "cmovg", asm := "cmovg %eax, %eax", bytes := "0f4fc0", instr := ⟨.cmov .g .d .rax (R .rax), 3⟩ },
  { id := "w98_cmovo_rm_l", mnemonic := "cmovo", asm := "cmovo (%rbx), %ebx", bytes := "0f401b", instr := ⟨.cmov .o .d .rbx (M .rbx), 3⟩ },
  { id := "w99_cmovno_rm_l", mnemonic := "cmovno", asm := "cmovno (%rbx), %ebx", bytes := "0f411b", instr := ⟨.cmov .no .d .rbx (M .rbx), 3⟩ },
  { id := "w100_cmovb_rm_l", mnemonic := "cmovb", asm := "cmovb (%rbx), %ebx", bytes := "0f421b", instr := ⟨.cmov .b .d .rbx (M .rbx), 3⟩ },
  { id := "w101_cmovae_rm_l", mnemonic := "cmovae", asm := "cmovae (%rbx), %ebx", bytes := "0f431b", instr := ⟨.cmov .ae .d .rbx (M .rbx), 3⟩ },
  { id := "w102_cmove_rm_l", mnemonic := "cmove", asm := "cmove (%rbx), %ebx", bytes := "0f441b", instr := ⟨.cmov .e .d .rbx (M .rbx), 3⟩ },
  { id := "w103_cmovne_rm_l", mnemonic := "cmovne", asm := "cmovne (%rbx), %ebx", bytes := "0f451b", instr := ⟨.cmov .ne .d .rbx (M .rbx), 3⟩ },
  { id := "w104_cmovbe_rm_l", mnemonic := "cmovbe", asm := "cmovbe (%rbx), %ebx", bytes := "0f461b", instr := ⟨.cmov .be .d .rbx (M .rbx), 3⟩ },
  { id := "w105_cmova_rm_l", mnemonic := "cmova", asm := "cmova (%rbx), %ebx", bytes := "0f471b", instr := ⟨.cmov .a .d .rbx (M .rbx), 3⟩ },
  { id := "w106_cmovs_rm_l", mnemonic := "cmovs", asm := "cmovs (%rbx), %ebx", bytes := "0f481b", instr := ⟨.cmov .s .d .rbx (M .rbx), 3⟩ },
  { id := "w107_cmovns_rm_l", mnemonic := "cmovns", asm := "cmovns (%rbx), %ebx", bytes := "0f491b", instr := ⟨.cmov .ns .d .rbx (M .rbx), 3⟩ },
  { id := "w108_cmovp_rm_l", mnemonic := "cmovp", asm := "cmovp (%rbx), %ebx", bytes := "0f4a1b", instr := ⟨.cmov .p .d .rbx (M .rbx), 3⟩ },
  { id := "w109_cmovnp_rm_l", mnemonic := "cmovnp", asm := "cmovnp (%rbx), %ebx", bytes := "0f4b1b", instr := ⟨.cmov .np .d .rbx (M .rbx), 3⟩ },
  { id := "w110_cmovl_rm_l", mnemonic := "cmovl", asm := "cmovl (%rbx), %ebx", bytes := "0f4c1b", instr := ⟨.cmov .l .d .rbx (M .rbx), 3⟩ },
  { id := "w111_cmovge_rm_l", mnemonic := "cmovge", asm := "cmovge (%rbx), %ebx", bytes := "0f4d1b", instr := ⟨.cmov .ge .d .rbx (M .rbx), 3⟩ },
  { id := "w112_cmovle_rm_l", mnemonic := "cmovle", asm := "cmovle (%rbx), %ebx", bytes := "0f4e1b", instr := ⟨.cmov .le .d .rbx (M .rbx), 3⟩ },
  { id := "w113_cmovg_rm_l", mnemonic := "cmovg", asm := "cmovg (%rbx), %ebx", bytes := "0f4f1b", instr := ⟨.cmov .g .d .rbx (M .rbx), 3⟩ },
  { id := "w114_cmove_rr_w", mnemonic := "cmove", asm := "cmove %ax, %ax", bytes := "660f44c0", instr := ⟨.cmov .e .w .rax (R .rax), 4⟩ },
  { id := "w115_cmove_rr_q", mnemonic := "cmove", asm := "cmove %rax, %rax", bytes := "480f44c0", instr := ⟨.cmov .e .q .rax (R .rax), 4⟩ },
  { id := "w116_cmovne_rr_w", mnemonic := "cmovne", asm := "cmovne %ax, %ax", bytes := "660f45c0", instr := ⟨.cmov .ne .w .rax (R .rax), 4⟩ },
  { id := "w117_cmovne_rr_q", mnemonic := "cmovne", asm := "cmovne %rax, %rax", bytes := "480f45c0", instr := ⟨.cmov .ne .q .rax (R .rax), 4⟩ },
  { id := "w118_bt_rr_w", mnemonic := "bt", asm := "bt %ax, %ax", bytes := "660fa3c0", instr := ⟨.bit .bt .w (R .rax) (R .rax), 4⟩ },
  { id := "w119_bt_rr_l", mnemonic := "bt", asm := "bt %eax, %eax", bytes := "0fa3c0", instr := ⟨.bit .bt .d (R .rax) (R .rax), 3⟩ } ]
def labVectors3 : List Vec := [
  { id := "w120_bt_rr_q", mnemonic := "bt", asm := "bt %rax, %rax", bytes := "480fa3c0", instr := ⟨.bit .bt .q (R .rax) (R .rax), 4⟩ },
  { id := "w121_bts_rr_w", mnemonic := "bts", asm := "bts %ax, %ax", bytes := "660fabc0", instr := ⟨.bit .bts .w (R .rax) (R .rax), 4⟩ },
  { id := "w122_bts_rr_l", mnemonic := "bts", asm := "bts %eax, %eax", bytes := "0fabc0", instr := ⟨.bit .bts .d (R .rax) (R .rax), 3⟩ },
  { id := "w123_bts_rr_q", mnemonic := "bts", asm := "bts %rax, %rax", bytes := "480fabc0", instr := ⟨.bit .bts .q (R .rax) (R .rax), 4⟩ },
  { id := "w124_btr_rr_w", mnemonic := "btr", asm := "btr %ax, %ax", bytes := "660fb3c0", instr := ⟨.bit .btr .w (R .rax) (R .rax), 4⟩ },
  { id := "w125_btr_rr_l", mnemonic := "btr", asm := "btr %eax, %eax", bytes := "0fb3c0", instr := ⟨.bit .btr .d (R .rax) (R .rax), 3⟩ },
  { id := "w126_btr_rr_q", mnemonic := "btr", asm := "btr %rax, %rax", bytes := "480fb3c0", instr := ⟨.bit .btr .q (R .rax) (R .rax), 4⟩ },
  { id := "w127_btc_rr_w", mnemonic := "btc", asm := "btc %ax, %ax", bytes := "660fbbc0", instr := ⟨.bit .btc .w (R .rax) (R .rax), 4⟩ },
  { id := "w128_btc_rr_l", mnemonic := "btc", asm := "btc %eax, %eax", bytes := "0fbbc0", instr := ⟨.bit .btc .d (R .rax) (R .rax), 3⟩ },
  { id := "w129_btc_rr_q", mnemonic := "btc", asm := "btc %rax, %rax", bytes := "480fbbc0", instr := ⟨.bit .btc .q (R .rax) (R .rax), 4⟩ },
  { id := "w130_movzx_rr_bw", mnemonic := "movzbw", asm := "movzbw %al, %ax", bytes := "660fb6c0", instr := ⟨.movx .zero .w .b .rax (R .rax), 4⟩ },
  { id := "w131_movzx_rr_bl", mnemonic := "movzbl", asm := "movzbl %al, %eax", bytes := "0fb6c0", instr := ⟨.movx .zero .d .b .rax (R .rax), 3⟩ },
  { id := "w132_movzx_rr_bq", mnemonic := "movzbq", asm := "movzbq %al, %rax", bytes := "480fb6c0", instr := ⟨.movx .zero .q .b .rax (R .rax), 4⟩ },
  { id := "w133_movzx_rm_bl", mnemonic := "movzbl", asm := "movzbl (%rbx), %ebx", bytes := "0fb61b", instr := ⟨.movx .zero .d .b .rbx (M .rbx), 3⟩ },
  { id := "w134_movzx_rm_bq", mnemonic := "movzbq", asm := "movzbq (%rbx), %rbx", bytes := "480fb61b", instr := ⟨.movx .zero .q .b .rbx (M .rbx), 4⟩ },
  { id := "w135_movzx_rr_wl", mnemonic := "movzwl", asm := "movzwl %ax, %eax", bytes := "0fb7c0", instr := ⟨.movx .zero .d .w .rax (R .rax), 3⟩ },
  { id := "w136_movzx_rr_wq", mnemonic := "movzwq", asm := "movzwq %ax, %rax", bytes := "480fb7c0", instr := ⟨.movx .zero .q .w .rax (R .rax), 4⟩ },
  { id := "w137_movzx_rm_wl", mnemonic := "movzwl", asm := "movzwl (%rbx), %ebx", bytes := "0fb71b", instr := ⟨.movx .zero .d .w .rbx (M .rbx), 3⟩ },
  { id := "w138_movsx_rr_bw", mnemonic := "movsbw", asm := "movsbw %al, %ax", bytes := "660fbec0", instr := ⟨.movx .sign .w .b .rax (R .rax), 4⟩ },
  { id := "w139_movsx_rr_bl", mnemonic := "movsbl", asm := "movsbl %al, %eax", bytes := "0fbec0", instr := ⟨.movx .sign .d .b .rax (R .rax), 3⟩ },
  { id := "w140_movsx_rr_bq", mnemonic := "movsbq", asm := "movsbq %al, %rax", bytes := "480fbec0", instr := ⟨.movx .sign .q .b .rax (R .rax), 4⟩ },
  { id := "w141_movsx_rm_bl", mnemonic := "movsbl", asm := "movsbl (%rbx), %ebx", bytes := "0fbe1b", instr := ⟨.movx .sign .d .b .rbx (M .rbx), 3⟩ },
  { id := "w142_movsx_rr_wl", mnemonic := "movswl", asm := "movswl %ax, %eax", bytes := "0fbfc0", instr := ⟨.movx .sign .d .w .rax (R .rax), 3⟩ },
  { id := "w143_movsx_rr_wq", mnemonic := "movswq", asm := "movswq %ax, %rax", bytes := "480fbfc0", instr := ⟨.movx .sign .q .w .rax (R .rax), 4⟩ },
  { id := "w144_movsx_rm_wq", mnemonic := "movswq", asm := "movswq (%rbx), %rbx", bytes := "480fbf1b", instr := ⟨.movx .sign .q .w .rbx (M .rbx), 4⟩ },
  { id := "w145_movsx_rr_lq", mnemonic := "movslq", asm := "movslq %eax, %rax", bytes := "4863c0", instr := ⟨.movx .sign .q .d .rax (R .rax), 3⟩ },
  { id := "w146_movsx_rm_lq", mnemonic := "movslq", asm := "movslq (%rbx), %rbx", bytes := "48631b", instr := ⟨.movx .sign .q .d .rbx (M .rbx), 3⟩ },
  { id := "w147_shlx_rrr_q", mnemonic := "shlxq", asm := "shlxq %rcx, %rcx, %rax", bytes := "c4e2f1f7c1", instr := ⟨.shiftx .shl .q .rax (R .rcx) .rcx, 5⟩ },
  { id := "w148_shlx_rrr_q", mnemonic := "shlxq", asm := "shlxq %rax, %rcx, %rax", bytes := "c4e2f9f7c1", instr := ⟨.shiftx .shl .q .rax (R .rcx) .rax, 5⟩ },
  { id := "w149_shlx_rrr_q", mnemonic := "shlxq", asm := "shlxq %rdx, %rax, %rax", bytes := "c4e2e9f7c0", instr := ⟨.shiftx .shl .q .rax (R .rax) .rdx, 5⟩ },
  { id := "w150_shlx_rrr_q", mnemonic := "shlxq", asm := "shlxq %rax, %rax, %rax", bytes := "c4e2f9f7c0", instr := ⟨.shiftx .shl .q .rax (R .rax) .rax, 5⟩ },
  { id := "w151_shlx_rrr_d", mnemonic := "shlxl", asm := "shlxl %ecx, %ecx, %eax", bytes := "c4e271f7c1", instr := ⟨.shiftx .shl .d .rax (R .rcx) .rcx, 5⟩ },
  { id := "w152_shlx_rrr_d", mnemonic := "shlxl", asm := "shlxl %eax, %ecx, %eax", bytes := "c4e279f7c1", instr := ⟨.shiftx .shl .d .rax (R .rcx) .rax, 5⟩ },
  { id := "w153_shlx_rrr_d", mnemonic := "shlxl", asm := "shlxl %edx, %eax, %eax", bytes := "c4e269f7c0", instr := ⟨.shiftx .shl .d .rax (R .rax) .rdx, 5⟩ },
  { id := "w154_shlx_rrr_d", mnemonic := "shlxl", asm := "shlxl %eax, %eax, %eax", bytes := "c4e279f7c0", instr := ⟨.shiftx .shl .d .rax (R .rax) .rax, 5⟩ },
  { id := "w155_shrx_rrr_q", mnemonic := "shrxq", asm := "shrxq %rcx, %rcx, %rax", bytes := "c4e2f3f7c1", instr := ⟨.shiftx .shr .q .rax (R .rcx) .rcx, 5⟩ },
  { id := "w156_shrx_rrr_q", mnemonic := "shrxq", asm := "shrxq %rax, %rcx, %rax", bytes := "c4e2fbf7c1", instr := ⟨.shiftx .shr .q .rax (R .rcx) .rax, 5⟩ },
  { id := "w157_shrx_rrr_q", mnemonic := "shrxq", asm := "shrxq %rdx, %rax, %rax", bytes := "c4e2ebf7c0", instr := ⟨.shiftx .shr .q .rax (R .rax) .rdx, 5⟩ },
  { id := "w158_shrx_rrr_q", mnemonic := "shrxq", asm := "shrxq %rax, %rax, %rax", bytes := "c4e2fbf7c0", instr := ⟨.shiftx .shr .q .rax (R .rax) .rax, 5⟩ },
  { id := "w159_shrx_rrr_d", mnemonic := "shrxl", asm := "shrxl %ecx, %ecx, %eax", bytes := "c4e273f7c1", instr := ⟨.shiftx .shr .d .rax (R .rcx) .rcx, 5⟩ } ]
def labVectors4 : List Vec := [
  { id := "w160_shrx_rrr_d", mnemonic := "shrxl", asm := "shrxl %eax, %ecx, %eax", bytes := "c4e27bf7c1", instr := ⟨.shiftx .shr .d .rax (R .rcx) .rax, 5⟩ },
  { id := "w161_shrx_rrr_d", mnemonic := "shrxl", asm := "shrxl %edx, %eax, %eax", bytes := "c4e26bf7c0", instr := ⟨.shiftx .shr .d .rax (R .rax) .rdx, 5⟩ },
  { id := "w162_shrx_rrr_d", mnemonic := "shrxl", asm := "shrxl %eax, %eax, %eax", bytes := "c4e27bf7c0", instr := ⟨.shiftx .shr .d .rax (R .rax) .rax, 5⟩ },
  { id := "w163_sarx_rrr_q", mnemonic := "sarxq", asm := "sarxq %rcx, %rcx, %rax", bytes := "c4e2f2f7c1", instr := ⟨.shiftx .sar .q .rax (R .rcx) .rcx, 5⟩ },
  { id := "w164_sarx_rrr_q", mnemonic := "sarxq", asm := "sarxq %rax, %rcx, %rax", bytes := "c4e2faf7c1", instr := ⟨.shiftx .sar .q .rax (R .rcx) .rax, 5⟩ },
  { id := "w165_sarx_rrr_q", mnemonic := "sarxq", asm := "sarxq %rdx, %rax, %rax", bytes := "c4e2eaf7c0", instr := ⟨.shiftx .sar .q .rax (R .rax) .rdx, 5⟩ },
  { id := "w166_sarx_rrr_q", mnemonic := "sarxq", asm := "sarxq %rax, %rax, %rax", bytes := "c4e2faf7c0", instr := ⟨.shiftx .sar .q .rax (R .rax) .rax, 5⟩ },
  { id := "w167_sarx_rrr_d", mnemonic := "sarxl", asm := "sarxl %ecx, %ecx, %eax", bytes := "c4e272f7c1", instr := ⟨.shiftx .sar .d .rax (R .rcx) .rcx, 5⟩ },
  { id := "w168_sarx_rrr_d", mnemonic := "sarxl", asm := "sarxl %eax, %ecx, %eax", bytes := "c4e27af7c1", instr := ⟨.shiftx .sar .d .rax (R .rcx) .rax, 5⟩ },
  { id := "w169_sarx_rrr_d", mnemonic := "sarxl", asm := "sarxl %edx, %eax, %eax", bytes := "c4e26af7c0", instr := ⟨.shiftx .sar .d .rax (R .rax) .rdx, 5⟩ },
  { id := "w170_sarx_rrr_d", mnemonic := "sarxl", asm := "sarxl %eax, %eax, %eax", bytes := "c4e27af7c0", instr := ⟨.shiftx .sar .d .rax (R .rax) .rax, 5⟩ },
  { id := "w171_shlx_rmr_q", mnemonic := "shlxq", asm := "shlxq %rbx, (%rbx), %rax", bytes := "c4e2e1f703", instr := ⟨.shiftx .shl .q .rax (M .rbx) .rbx, 5⟩ },
  { id := "w172_shlx_rmr_q", mnemonic := "shlxq", asm := "shlxq %rdx, (%rbx), %rbx", bytes := "c4e2e9f71b", instr := ⟨.shiftx .shl .q .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w173_shlx_rmr_d", mnemonic := "shlxl", asm := "shlxl %ebx, (%rbx), %eax", bytes := "c4e261f703", instr := ⟨.shiftx .shl .d .rax (M .rbx) .rbx, 5⟩ },
  { id := "w174_shlx_rmr_d", mnemonic := "shlxl", asm := "shlxl %edx, (%rbx), %ebx", bytes := "c4e269f71b", instr := ⟨.shiftx .shl .d .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w175_shrx_rmr_q", mnemonic := "shrxq", asm := "shrxq %rbx, (%rbx), %rax", bytes := "c4e2e3f703", instr := ⟨.shiftx .shr .q .rax (M .rbx) .rbx, 5⟩ },
  { id := "w176_shrx_rmr_q", mnemonic := "shrxq", asm := "shrxq %rdx, (%rbx), %rbx", bytes := "c4e2ebf71b", instr := ⟨.shiftx .shr .q .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w177_shrx_rmr_d", mnemonic := "shrxl", asm := "shrxl %ebx, (%rbx), %eax", bytes := "c4e263f703", instr := ⟨.shiftx .shr .d .rax (M .rbx) .rbx, 5⟩ },
  { id := "w178_shrx_rmr_d", mnemonic := "shrxl", asm := "shrxl %edx, (%rbx), %ebx", bytes := "c4e26bf71b", instr := ⟨.shiftx .shr .d .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w179_sarx_rmr_q", mnemonic := "sarxq", asm := "sarxq %rbx, (%rbx), %rax", bytes := "c4e2e2f703", instr := ⟨.shiftx .sar .q .rax (M .rbx) .rbx, 5⟩ },
  { id := "w180_sarx_rmr_q", mnemonic := "sarxq", asm := "sarxq %rdx, (%rbx), %rbx", bytes := "c4e2eaf71b", instr := ⟨.shiftx .sar .q .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w181_sarx_rmr_d", mnemonic := "sarxl", asm := "sarxl %ebx, (%rbx), %eax", bytes := "c4e262f703", instr := ⟨.shiftx .sar .d .rax (M .rbx) .rbx, 5⟩ },
  { id := "w182_sarx_rmr_d", mnemonic := "sarxl", asm := "sarxl %edx, (%rbx), %ebx", bytes := "c4e26af71b", instr := ⟨.shiftx .sar .d .rbx (M .rbx) .rdx, 5⟩ },
  { id := "w183_movbe_rm_q", mnemonic := "movbeq", asm := "movbeq (%rbx), %rbx", bytes := "480f38f01b", instr := ⟨.movbe .q (R .rbx) (M .rbx), 5⟩ },
  { id := "w184_movbe_rm_d", mnemonic := "movbel", asm := "movbel (%rbx), %ebx", bytes := "0f38f01b", instr := ⟨.movbe .d (R .rbx) (M .rbx), 4⟩ },
  { id := "w185_movbe_rm_w", mnemonic := "movbew", asm := "movbew (%rbx), %bx", bytes := "660f38f01b", instr := ⟨.movbe .w (R .rbx) (M .rbx), 5⟩ },
  { id := "w186_movbe_mr_q", mnemonic := "movbeq", asm := "movbeq %rbx, (%rbx)", bytes := "480f38f11b", instr := ⟨.movbe .q (M .rbx) (R .rbx), 5⟩ },
  { id := "w187_movbe_mr_d", mnemonic := "movbel", asm := "movbel %ebx, (%rbx)", bytes := "0f38f11b", instr := ⟨.movbe .d (M .rbx) (R .rbx), 4⟩ },
  { id := "w188_movbe_mr_w", mnemonic := "movbew", asm := "movbew %bx, (%rbx)", bytes := "660f38f11b", instr := ⟨.movbe .w (M .rbx) (R .rbx), 5⟩ },
  { id := "w189_popcnt_rr_w", mnemonic := "popcntw", asm := "popcntw %ax, %ax", bytes := "66f30fb8c0", instr := ⟨.bitcnt .popcnt .w .rax (R .rax), 5⟩ },
  { id := "w190_popcnt_rm_w", mnemonic := "popcntw", asm := "popcntw (%rbx), %bx", bytes := "66f30fb81b", instr := ⟨.bitcnt .popcnt .w .rbx (M .rbx), 5⟩ },
  { id := "w191_popcnt_rr_d", mnemonic := "popcntl", asm := "popcntl %eax, %eax", bytes := "f30fb8c0", instr := ⟨.bitcnt .popcnt .d .rax (R .rax), 4⟩ },
  { id := "w192_popcnt_rm_d", mnemonic := "popcntl", asm := "popcntl (%rbx), %ebx", bytes := "f30fb81b", instr := ⟨.bitcnt .popcnt .d .rbx (M .rbx), 4⟩ },
  { id := "w193_popcnt_rr_q", mnemonic := "popcntq", asm := "popcntq %rax, %rax", bytes := "f3480fb8c0", instr := ⟨.bitcnt .popcnt .q .rax (R .rax), 5⟩ },
  { id := "w194_popcnt_rm_q", mnemonic := "popcntq", asm := "popcntq (%rbx), %rbx", bytes := "f3480fb81b", instr := ⟨.bitcnt .popcnt .q .rbx (M .rbx), 5⟩ },
  { id := "w195_lzcnt_rr_w", mnemonic := "lzcntw", asm := "lzcntw %ax, %ax", bytes := "66f30fbdc0", instr := ⟨.bitcnt .lzcnt .w .rax (R .rax), 5⟩ },
  { id := "w196_lzcnt_rm_w", mnemonic := "lzcntw", asm := "lzcntw (%rbx), %bx", bytes := "66f30fbd1b", instr := ⟨.bitcnt .lzcnt .w .rbx (M .rbx), 5⟩ },
  { id := "w197_lzcnt_rr_d", mnemonic := "lzcntl", asm := "lzcntl %eax, %eax", bytes := "f30fbdc0", instr := ⟨.bitcnt .lzcnt .d .rax (R .rax), 4⟩ },
  { id := "w198_lzcnt_rm_d", mnemonic := "lzcntl", asm := "lzcntl (%rbx), %ebx", bytes := "f30fbd1b", instr := ⟨.bitcnt .lzcnt .d .rbx (M .rbx), 4⟩ },
  { id := "w199_lzcnt_rr_q", mnemonic := "lzcntq", asm := "lzcntq %rax, %rax", bytes := "f3480fbdc0", instr := ⟨.bitcnt .lzcnt .q .rax (R .rax), 5⟩ } ]
def labVectors5 : List Vec := [
  { id := "w200_lzcnt_rm_q", mnemonic := "lzcntq", asm := "lzcntq (%rbx), %rbx", bytes := "f3480fbd1b", instr := ⟨.bitcnt .lzcnt .q .rbx (M .rbx), 5⟩ },
  { id := "w201_tzcnt_rr_w", mnemonic := "tzcntw", asm := "tzcntw %ax, %ax", bytes := "66f30fbcc0", instr := ⟨.bitcnt .tzcnt .w .rax (R .rax), 5⟩ },
  { id := "w202_tzcnt_rm_w", mnemonic := "tzcntw", asm := "tzcntw (%rbx), %bx", bytes := "66f30fbc1b", instr := ⟨.bitcnt .tzcnt .w .rbx (M .rbx), 5⟩ },
  { id := "w203_tzcnt_rr_d", mnemonic := "tzcntl", asm := "tzcntl %eax, %eax", bytes := "f30fbcc0", instr := ⟨.bitcnt .tzcnt .d .rax (R .rax), 4⟩ },
  { id := "w204_tzcnt_rm_d", mnemonic := "tzcntl", asm := "tzcntl (%rbx), %ebx", bytes := "f30fbc1b", instr := ⟨.bitcnt .tzcnt .d .rbx (M .rbx), 4⟩ },
  { id := "w205_tzcnt_rr_q", mnemonic := "tzcntq", asm := "tzcntq %rax, %rax", bytes := "f3480fbcc0", instr := ⟨.bitcnt .tzcnt .q .rax (R .rax), 5⟩ },
  { id := "w206_tzcnt_rm_q", mnemonic := "tzcntq", asm := "tzcntq (%rbx), %rbx", bytes := "f3480fbc1b", instr := ⟨.bitcnt .tzcnt .q .rbx (M .rbx), 5⟩ },
  { id := "w207_bsf_rr_w", mnemonic := "bsfw", asm := "bsfw %ax, %ax", bytes := "660fbcc0", instr := ⟨.bitcnt .bsf .w .rax (R .rax), 4⟩ },
  { id := "w208_bsf_rm_w", mnemonic := "bsfw", asm := "bsfw (%rbx), %bx", bytes := "660fbc1b", instr := ⟨.bitcnt .bsf .w .rbx (M .rbx), 4⟩ },
  { id := "w209_bsf_rr_d", mnemonic := "bsfl", asm := "bsfl %eax, %eax", bytes := "0fbcc0", instr := ⟨.bitcnt .bsf .d .rax (R .rax), 3⟩ },
  { id := "w210_bsf_rm_d", mnemonic := "bsfl", asm := "bsfl (%rbx), %ebx", bytes := "0fbc1b", instr := ⟨.bitcnt .bsf .d .rbx (M .rbx), 3⟩ },
  { id := "w211_bsf_rr_q", mnemonic := "bsfq", asm := "bsfq %rax, %rax", bytes := "480fbcc0", instr := ⟨.bitcnt .bsf .q .rax (R .rax), 4⟩ },
  { id := "w212_bsf_rm_q", mnemonic := "bsfq", asm := "bsfq (%rbx), %rbx", bytes := "480fbc1b", instr := ⟨.bitcnt .bsf .q .rbx (M .rbx), 4⟩ },
  { id := "w213_bsr_rr_w", mnemonic := "bsrw", asm := "bsrw %ax, %ax", bytes := "660fbdc0", instr := ⟨.bitcnt .bsr .w .rax (R .rax), 4⟩ },
  { id := "w214_bsr_rm_w", mnemonic := "bsrw", asm := "bsrw (%rbx), %bx", bytes := "660fbd1b", instr := ⟨.bitcnt .bsr .w .rbx (M .rbx), 4⟩ },
  { id := "w215_bsr_rr_d", mnemonic := "bsrl", asm := "bsrl %eax, %eax", bytes := "0fbdc0", instr := ⟨.bitcnt .bsr .d .rax (R .rax), 3⟩ },
  { id := "w216_bsr_rm_d", mnemonic := "bsrl", asm := "bsrl (%rbx), %ebx", bytes := "0fbd1b", instr := ⟨.bitcnt .bsr .d .rbx (M .rbx), 3⟩ },
  { id := "w217_bsr_rr_q", mnemonic := "bsrq", asm := "bsrq %rax, %rax", bytes := "480fbdc0", instr := ⟨.bitcnt .bsr .q .rax (R .rax), 4⟩ },
  { id := "w218_bsr_rm_q", mnemonic := "bsrq", asm := "bsrq (%rbx), %rbx", bytes := "480fbd1b", instr := ⟨.bitcnt .bsr .q .rbx (M .rbx), 4⟩ },
  { id := "w219_blsi_rr_d", mnemonic := "blsil", asm := "blsil %eax, %eax", bytes := "c4e278f3d8", instr := ⟨.bitcnt .blsi .d .rax (R .rax), 5⟩ },
  { id := "w220_blsi_rm_d", mnemonic := "blsil", asm := "blsil (%rbx), %ebx", bytes := "c4e260f31b", instr := ⟨.bitcnt .blsi .d .rbx (M .rbx), 5⟩ },
  { id := "w221_blsi_rr_q", mnemonic := "blsiq", asm := "blsiq %rax, %rax", bytes := "c4e2f8f3d8", instr := ⟨.bitcnt .blsi .q .rax (R .rax), 5⟩ },
  { id := "w222_blsi_rm_q", mnemonic := "blsiq", asm := "blsiq (%rbx), %rbx", bytes := "c4e2e0f31b", instr := ⟨.bitcnt .blsi .q .rbx (M .rbx), 5⟩ },
  { id := "w223_imul2_w", mnemonic := "imulw", asm := "imulw %ax, %ax", bytes := "660fafc0", instr := ⟨.imulr .w .rax (R .rax) none, 4⟩ },
  { id := "w224_imul2_l", mnemonic := "imull", asm := "imull %eax, %eax", bytes := "0fafc0", instr := ⟨.imulr .d .rax (R .rax) none, 3⟩ },
  { id := "w225_imul2_q", mnemonic := "imulq", asm := "imulq %rax, %rax", bytes := "480fafc0", instr := ⟨.imulr .q .rax (R .rax) none, 4⟩ },
  { id := "w226_imul2_mq", mnemonic := "imulq", asm := "imulq (%rbx), %rbx", bytes := "480faf1b", instr := ⟨.imulr .q .rbx (M .rbx) none, 4⟩ },
  { id := "w227_add_mr_b", mnemonic := "addb", asm := "addb %bl, (%rbx)", bytes := "001b", instr := ⟨.bin .add .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w228_add_mr_w", mnemonic := "addw", asm := "addw %bx, (%rbx)", bytes := "66011b", instr := ⟨.bin .add .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w229_add_mr_l", mnemonic := "addl", asm := "addl %ebx, (%rbx)", bytes := "011b", instr := ⟨.bin .add .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w230_add_mr_q", mnemonic := "addq", asm := "addq %rbx, (%rbx)", bytes := "48011b", instr := ⟨.bin .add .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w231_sub_mr_b", mnemonic := "subb", asm := "subb %bl, (%rbx)", bytes := "281b", instr := ⟨.bin .sub .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w232_sub_mr_w", mnemonic := "subw", asm := "subw %bx, (%rbx)", bytes := "66291b", instr := ⟨.bin .sub .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w233_sub_mr_l", mnemonic := "subl", asm := "subl %ebx, (%rbx)", bytes := "291b", instr := ⟨.bin .sub .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w234_sub_mr_q", mnemonic := "subq", asm := "subq %rbx, (%rbx)", bytes := "48291b", instr := ⟨.bin .sub .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w235_adc_mr_b", mnemonic := "adcb", asm := "adcb %bl, (%rbx)", bytes := "101b", instr := ⟨.bin .adc .b (M .rbx) (R .rbx), 2⟩ },
  { id := "w236_adc_mr_w", mnemonic := "adcw", asm := "adcw %bx, (%rbx)", bytes := "66111b", instr := ⟨.bin .adc .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w237_adc_mr_l", mnemonic := "adcl", asm := "adcl %ebx, (%rbx)", bytes := "111b", instr := ⟨.bin .adc .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w238_adc_mr_q", mnemonic := "adcq", asm := "adcq %rbx, (%rbx)", bytes := "48111b", instr := ⟨.bin .adc .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w239_sbb_mr_b", mnemonic := "sbbb", asm := "sbbb %bl, (%rbx)", bytes := "181b", instr := ⟨.bin .sbb .b (M .rbx) (R .rbx), 2⟩ } ]
def labVectors6 : List Vec := [
  { id := "w240_sbb_mr_w", mnemonic := "sbbw", asm := "sbbw %bx, (%rbx)", bytes := "66191b", instr := ⟨.bin .sbb .w (M .rbx) (R .rbx), 3⟩ },
  { id := "w241_sbb_mr_l", mnemonic := "sbbl", asm := "sbbl %ebx, (%rbx)", bytes := "191b", instr := ⟨.bin .sbb .d (M .rbx) (R .rbx), 2⟩ },
  { id := "w242_sbb_mr_q", mnemonic := "sbbq", asm := "sbbq %rbx, (%rbx)", bytes := "48191b", instr := ⟨.bin .sbb .q (M .rbx) (R .rbx), 3⟩ },
  { id := "w243_add_rm_b", mnemonic := "addb", asm := "addb (%rbx), %bl", bytes := "021b", instr := ⟨.bin .add .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w244_add_rm_w", mnemonic := "addw", asm := "addw (%rbx), %bx", bytes := "66031b", instr := ⟨.bin .add .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w245_add_rm_l", mnemonic := "addl", asm := "addl (%rbx), %ebx", bytes := "031b", instr := ⟨.bin .add .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w246_add_rm_q", mnemonic := "addq", asm := "addq (%rbx), %rbx", bytes := "48031b", instr := ⟨.bin .add .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w247_sub_rm_b", mnemonic := "subb", asm := "subb (%rbx), %bl", bytes := "2a1b", instr := ⟨.bin .sub .b (R .rbx) (M .rbx), 2⟩ },
  { id := "w248_sub_rm_w", mnemonic := "subw", asm := "subw (%rbx), %bx", bytes := "662b1b", instr := ⟨.bin .sub .w (R .rbx) (M .rbx), 3⟩ },
  { id := "w249_sub_rm_l", mnemonic := "subl", asm := "subl (%rbx), %ebx", bytes := "2b1b", instr := ⟨.bin .sub .d (R .rbx) (M .rbx), 2⟩ },
  { id := "w250_sub_rm_q", mnemonic := "subq", asm := "subq (%rbx), %rbx", bytes := "482b1b", instr := ⟨.bin .sub .q (R .rbx) (M .rbx), 3⟩ },
  { id := "w251_movdqa_xx", mnemonic := "movdqa", asm := "movdqa %xmm0, %xmm0", bytes := "660f6fc0", instr := ⟨.vmov .dqa .x0 .x0, 4⟩ },
  { id := "w252_movdqu_xx", mnemonic := "movdqu", asm := "movdqu %xmm0, %xmm0", bytes := "f30f6fc0", instr := ⟨.vmov .dqu .x0 .x0, 4⟩ },
  { id := "w253_paddb_xx", mnemonic := "paddb", asm := "paddb %xmm0, %xmm0", bytes := "660ffcc0", instr := ⟨.vbin .addb .x0 .x0, 4⟩ },
  { id := "w254_paddw_xx", mnemonic := "paddw", asm := "paddw %xmm0, %xmm0", bytes := "660ffdc0", instr := ⟨.vbin .addw .x0 .x0, 4⟩ },
  { id := "w255_paddd_xx", mnemonic := "paddd", asm := "paddd %xmm0, %xmm0", bytes := "660ffec0", instr := ⟨.vbin .addd .x0 .x0, 4⟩ },
  { id := "w256_paddq_xx", mnemonic := "paddq", asm := "paddq %xmm0, %xmm0", bytes := "660fd4c0", instr := ⟨.vbin .addq .x0 .x0, 4⟩ },
  { id := "w257_psubb_xx", mnemonic := "psubb", asm := "psubb %xmm0, %xmm0", bytes := "660ff8c0", instr := ⟨.vbin .subb .x0 .x0, 4⟩ },
  { id := "w258_psubw_xx", mnemonic := "psubw", asm := "psubw %xmm0, %xmm0", bytes := "660ff9c0", instr := ⟨.vbin .subw .x0 .x0, 4⟩ },
  { id := "w259_psubd_xx", mnemonic := "psubd", asm := "psubd %xmm0, %xmm0", bytes := "660ffac0", instr := ⟨.vbin .subd .x0 .x0, 4⟩ },
  { id := "w260_psubq_xx", mnemonic := "psubq", asm := "psubq %xmm0, %xmm0", bytes := "660ffbc0", instr := ⟨.vbin .subq .x0 .x0, 4⟩ },
  { id := "w261_pxor_xx", mnemonic := "pxor", asm := "pxor %xmm0, %xmm0", bytes := "660fefc0", instr := ⟨.vbin .xor .x0 .x0, 4⟩ },
  { id := "w262_pand_xx", mnemonic := "pand", asm := "pand %xmm0, %xmm0", bytes := "660fdbc0", instr := ⟨.vbin .and .x0 .x0, 4⟩ },
  { id := "w263_por_xx", mnemonic := "por", asm := "por %xmm0, %xmm0", bytes := "660febc0", instr := ⟨.vbin .or .x0 .x0, 4⟩ },
  { id := "w264_movhlps_x1", mnemonic := "movhlps", asm := "movhlps %xmm0, %xmm0", bytes := "0f12c0", instr := ⟨.vmovhl .lo .x0 .x0, 3⟩ },
  { id := "w265_movlhps_x1", mnemonic := "movlhps", asm := "movlhps %xmm0, %xmm0", bytes := "0f16c0", instr := ⟨.vmovhl .hi .x0 .x0, 3⟩ },
  { id := "w266_movddup_r", mnemonic := "movddup", asm := "movddup %xmm0, %xmm0", bytes := "f20f12c0", instr := ⟨.vddupR .x0 .x0, 4⟩ },
  { id := "w267_comisd_x1_x0", mnemonic := "comisd", asm := "comisd %xmm0, %xmm0", bytes := "660f2fc0", instr := ⟨.vcomis true .q .x0 .x0, 4⟩ },
  { id := "w268_comiss_x1_x0", mnemonic := "comiss", asm := "comiss %xmm0, %xmm0", bytes := "0f2fc0", instr := ⟨.vcomis true .d .x0 .x0, 3⟩ },
  { id := "w269_ucomisd_x1_x0", mnemonic := "ucomisd", asm := "ucomisd %xmm0, %xmm0", bytes := "660f2ec0", instr := ⟨.vcomis false .q .x0 .x0, 4⟩ },
  { id := "w270_ucomiss_x1_x0", mnemonic := "ucomiss", asm := "ucomiss %xmm0, %xmm0", bytes := "0f2ec0", instr := ⟨.vcomis false .d .x0 .x0, 3⟩ },
  { id := "w271_minsd_x1_x0", mnemonic := "minsd", asm := "minsd %xmm0, %xmm0", bytes := "f20f5dc0", instr := ⟨.vminmax false .q .x0 .x0, 4⟩ },
  { id := "w272_minss_x1_x0", mnemonic := "minss", asm := "minss %xmm0, %xmm0", bytes := "f30f5dc0", instr := ⟨.vminmax false .d .x0 .x0, 4⟩ },
  { id := "w273_maxsd_x1_x0", mnemonic := "maxsd", asm := "maxsd %xmm0, %xmm0", bytes := "f20f5fc0", instr := ⟨.vminmax true .q .x0 .x0, 4⟩ },
  { id := "w274_maxss_x1_x0", mnemonic := "maxss", asm := "maxss %xmm0, %xmm0", bytes := "f30f5fc0", instr := ⟨.vminmax true .d .x0 .x0, 4⟩ },
  { id := "w275_minps_x1_x0", mnemonic := "minps", asm := "minps %xmm0, %xmm0", bytes := "0f5dc0", instr := ⟨.vbin .minps .x0 .x0, 3⟩ },
  { id := "w276_maxps_x1_x0", mnemonic := "maxps", asm := "maxps %xmm0, %xmm0", bytes := "0f5fc0", instr := ⟨.vbin .maxps .x0 .x0, 3⟩ },
  { id := "w277_cvtss2sd_x1_x0", mnemonic := "cvtss2sd", asm := "cvtss2sd %xmm0, %xmm0", bytes := "f30f5ac0", instr := ⟨.vcvtss2sd .x0 .x0, 4⟩ },
  { id := "w278_cvttss2si_m10_rax", mnemonic := "cvttss2si", asm := "cvttss2si 0x10(%rbx), %rbx", bytes := "f3480f2c5b10", instr := ⟨.vcvtt2sim false true .rbx { base := some .rbx, disp := 0x10 }, 6⟩ },
  { id := "w279_cvttss2si_mN1a_eax", mnemonic := "cvttss2si", asm := "cvttss2si -0x1a(%rbx), %ebx", bytes := "f30f2c5be6", instr := ⟨.vcvtt2sim false false .rbx { base := some .rbx, disp := -0x1a }, 5⟩ } ]
def labVectors7 : List Vec := [
  { id := "w280_cvttsd2si_mN1e_rax", mnemonic := "cvttsd2si", asm := "cvttsd2si -0x1e(%rbx), %rbx", bytes := "f2480f2c5be2", instr := ⟨.vcvtt2sim true true .rbx { base := some .rbx, disp := -0x1e }, 6⟩ },
  { id := "w281_cvttsd2si_mN1d_eax", mnemonic := "cvttsd2si", asm := "cvttsd2si -0x1d(%rbx), %ebx", bytes := "f20f2c5be3", instr := ⟨.vcvtt2sim true false .rbx { base := some .rbx, disp := -0x1d }, 5⟩ },
  { id := "w282_mulsd_x1_x0", mnemonic := "mulsd", asm := "mulsd %xmm0, %xmm0", bytes := "f20f59c0", instr := ⟨.varith .mul .q .x0 .x0, 4⟩ },
  { id := "w283_mulss_x1_x0", mnemonic := "mulss", asm := "mulss %xmm0, %xmm0", bytes := "f30f59c0", instr := ⟨.varith .mul .d .x0 .x0, 4⟩ },
  { id := "w284_addsd_x1_x0", mnemonic := "addsd", asm := "addsd %xmm0, %xmm0", bytes := "f20f58c0", instr := ⟨.varith .add .q .x0 .x0, 4⟩ },
  { id := "w285_subsd_x1_x0", mnemonic := "subsd", asm := "subsd %xmm0, %xmm0", bytes := "f20f5cc0", instr := ⟨.varith .sub .q .x0 .x0, 4⟩ },
  { id := "w286_divsd_x1_x0", mnemonic := "divsd", asm := "divsd %xmm0, %xmm0", bytes := "f20f5ec0", instr := ⟨.varith .div .q .x0 .x0, 4⟩ },
  { id := "w287_addss_x1_x0", mnemonic := "addss", asm := "addss %xmm0, %xmm0", bytes := "f30f58c0", instr := ⟨.varith .add .d .x0 .x0, 4⟩ },
  { id := "w288_subss_x1_x0", mnemonic := "subss", asm := "subss %xmm0, %xmm0", bytes := "f30f5cc0", instr := ⟨.varith .sub .d .x0 .x0, 4⟩ },
  { id := "w289_divss_x1_x0", mnemonic := "divss", asm := "divss %xmm0, %xmm0", bytes := "f30f5ec0", instr := ⟨.varith .div .d .x0 .x0, 4⟩ },
  { id := "w290_cvtsd2ss_x1_x0", mnemonic := "cvtsd2ss", asm := "cvtsd2ss %xmm0, %xmm0", bytes := "f20f5ac0", instr := ⟨.vcvtsd2ss .x0 .x0, 4⟩ },
  { id := "w291_mulps_x15_x0", mnemonic := "mulps", asm := "mulps %xmm0, %xmm0", bytes := "0f59c0", instr := ⟨.vparith .mul false .x0 .x0, 3⟩ },
  { id := "w292_mulpd_x15_x0", mnemonic := "mulpd", asm := "mulpd %xmm0, %xmm0", bytes := "660f59c0", instr := ⟨.vparith .mul true .x0 .x0, 4⟩ },
  { id := "w293_addps_x15_x0", mnemonic := "addps", asm := "addps %xmm0, %xmm0", bytes := "0f58c0", instr := ⟨.vparith .add false .x0 .x0, 3⟩ },
  { id := "w294_addpd_x15_x0", mnemonic := "addpd", asm := "addpd %xmm0, %xmm0", bytes := "660f58c0", instr := ⟨.vparith .add true .x0 .x0, 4⟩ },
  { id := "w295_subps_x15_x0", mnemonic := "subps", asm := "subps %xmm0, %xmm0", bytes := "0f5cc0", instr := ⟨.vparith .sub false .x0 .x0, 3⟩ },
  { id := "w296_subpd_x15_x0", mnemonic := "subpd", asm := "subpd %xmm0, %xmm0", bytes := "660f5cc0", instr := ⟨.vparith .sub true .x0 .x0, 4⟩ },
  { id := "w297_divpd_x15_x0", mnemonic := "divpd", asm := "divpd %xmm0, %xmm0", bytes := "660f5ec0", instr := ⟨.vparith .div true .x0 .x0, 4⟩ },
  { id := "w298_cvtsd2si_mN10_ecx", mnemonic := "cvtsd2si", asm := "cvtsd2si -0x10(%rbx), %ebx", bytes := "f20f2d5bf0", instr := ⟨.vcvt2sim true false .rbx { base := some .rbx, disp := -0x10 }, 5⟩ },
  { id := "w299_cvtsd2si_mN10_rdx", mnemonic := "cvtsd2si", asm := "cvtsd2si -0x10(%rbx), %rbx", bytes := "f2480f2d5bf0", instr := ⟨.vcvt2sim true true .rbx { base := some .rbx, disp := -0x10 }, 6⟩ },
  { id := "w300_cvtss2si_mN10_ecx", mnemonic := "cvtss2si", asm := "cvtss2si -0x10(%rbx), %ebx", bytes := "f30f2d5bf0", instr := ⟨.vcvt2sim false false .rbx { base := some .rbx, disp := -0x10 }, 5⟩ },
  { id := "w301_cvtss2si_mN10_rdx", mnemonic := "cvtss2si", asm := "cvtss2si -0x10(%rbx), %rbx", bytes := "f3480f2d5bf0", instr := ⟨.vcvt2sim false true .rbx { base := some .rbx, disp := -0x10 }, 6⟩ },
  { id := "w302_sqrtsd_x0_x1", mnemonic := "sqrtsd", asm := "sqrtsd %xmm1, %xmm1", bytes := "f20f51c9", instr := ⟨.vsqrt .q .x1 .x1, 4⟩ },
  { id := "w303_sqrtss_x0_x1", mnemonic := "sqrtss", asm := "sqrtss %xmm1, %xmm1", bytes := "f30f51c9", instr := ⟨.vsqrt .d .x1 .x1, 4⟩ },
  { id := "w304_cvtpd2ps_x2_x1", mnemonic := "cvtpd2ps", asm := "cvtpd2ps %xmm1, %xmm1", bytes := "660f5ac9", instr := ⟨.vcvtpd2ps .x1 .x1, 4⟩ },
  { id := "w305_sqrtps_x0_x1", mnemonic := "sqrtps", asm := "sqrtps %xmm1, %xmm1", bytes := "0f51c9", instr := ⟨.vsqrtps .x1 .x1, 3⟩ },
  { id := "w306_sqrtpd_x0_x1", mnemonic := "sqrtpd", asm := "sqrtpd %xmm1, %xmm1", bytes := "660f51c9", instr := ⟨.vsqrtpd .x1 .x1, 4⟩ },
  { id := "w307_movq_xx", mnemonic := "movq", asm := "movq %xmm0, %xmm0", bytes := "f30f7ec0", instr := ⟨.vmovq .x0 .x0, 4⟩ },
  { id := "w308_mmx_movq_mm", mnemonic := "movq", asm := "movq %mm0, %mm0", bytes := "0f6fc0", instr := ⟨.mmovq .m0 .m0, 3⟩ },
  { id := "w309_mmx_paddb_rr", mnemonic := "paddb", asm := "paddb %mm0, %mm0", bytes := "0ffcc0", instr := ⟨.mmbin .addb .m0 .m0, 3⟩ },
  { id := "w310_mmx_paddw_rr", mnemonic := "paddw", asm := "paddw %mm0, %mm0", bytes := "0ffdc0", instr := ⟨.mmbin .addw .m0 .m0, 3⟩ },
  { id := "w311_mmx_paddd_rr", mnemonic := "paddd", asm := "paddd %mm0, %mm0", bytes := "0ffec0", instr := ⟨.mmbin .addd .m0 .m0, 3⟩ },
  { id := "w312_mmx_psubb_rr", mnemonic := "psubb", asm := "psubb %mm0, %mm0", bytes := "0ff8c0", instr := ⟨.mmbin .subb .m0 .m0, 3⟩ },
  { id := "w313_mmx_psubw_rr", mnemonic := "psubw", asm := "psubw %mm0, %mm0", bytes := "0ff9c0", instr := ⟨.mmbin .subw .m0 .m0, 3⟩ },
  { id := "w314_mmx_psubd_rr", mnemonic := "psubd", asm := "psubd %mm0, %mm0", bytes := "0ffac0", instr := ⟨.mmbin .subd .m0 .m0, 3⟩ },
  { id := "w315_mmx_pxor_rr", mnemonic := "pxor", asm := "pxor %mm0, %mm0", bytes := "0fefc0", instr := ⟨.mmbin .xor .m0 .m0, 3⟩ },
  { id := "w316_mmx_pand_rr", mnemonic := "pand", asm := "pand %mm0, %mm0", bytes := "0fdbc0", instr := ⟨.mmbin .and .m0 .m0, 3⟩ },
  { id := "w317_mmx_por_rr", mnemonic := "por", asm := "por %mm0, %mm0", bytes := "0febc0", instr := ⟨.mmbin .or .m0 .m0, 3⟩ },
  { id := "w318_mmx_pandn_rr", mnemonic := "pandn", asm := "pandn %mm0, %mm0", bytes := "0fdfc0", instr := ⟨.mmbin .andn .m0 .m0, 3⟩ },
  { id := "w319_mmx_pcmpeqb_rr", mnemonic := "pcmpeqb", asm := "pcmpeqb %mm0, %mm0", bytes := "0f74c0", instr := ⟨.mmbin .cmpeqb .m0 .m0, 3⟩ } ]
def labVectors8 : List Vec := [
  { id := "w320_mmx_pcmpeqw_rr", mnemonic := "pcmpeqw", asm := "pcmpeqw %mm0, %mm0", bytes := "0f75c0", instr := ⟨.mmbin .cmpeqw .m0 .m0, 3⟩ },
  { id := "w321_mmx_pcmpeqd_rr", mnemonic := "pcmpeqd", asm := "pcmpeqd %mm0, %mm0", bytes := "0f76c0", instr := ⟨.mmbin .cmpeqd .m0 .m0, 3⟩ },
  { id := "w322_mmx_pcmpgtb_rr", mnemonic := "pcmpgtb", asm := "pcmpgtb %mm0, %mm0", bytes := "0f64c0", instr := ⟨.mmbin .cmpgtb .m0 .m0, 3⟩ },
  { id := "w323_mmx_pcmpgtw_rr", mnemonic := "pcmpgtw", asm := "pcmpgtw %mm0, %mm0", bytes := "0f65c0", instr := ⟨.mmbin .cmpgtw .m0 .m0, 3⟩ },
  { id := "w324_mmx_pcmpgtd_rr", mnemonic := "pcmpgtd", asm := "pcmpgtd %mm0, %mm0", bytes := "0f66c0", instr := ⟨.mmbin .cmpgtd .m0 .m0, 3⟩ },
  { id := "w325_mmx_punpcklbw_rr", mnemonic := "punpcklbw", asm := "punpcklbw %mm0, %mm0", bytes := "0f60c0", instr := ⟨.mmbin .unpcklb .m0 .m0, 3⟩ },
  { id := "w326_mmx_punpcklwd_rr", mnemonic := "punpcklwd", asm := "punpcklwd %mm0, %mm0", bytes := "0f61c0", instr := ⟨.mmbin .unpcklw .m0 .m0, 3⟩ },
  { id := "w327_mmx_punpckldq_rr", mnemonic := "punpckldq", asm := "punpckldq %mm0, %mm0", bytes := "0f62c0", instr := ⟨.mmbin .unpckld .m0 .m0, 3⟩ },
  { id := "w328_mmx_punpckhbw_rr", mnemonic := "punpckhbw", asm := "punpckhbw %mm0, %mm0", bytes := "0f68c0", instr := ⟨.mmbin .unpckhb .m0 .m0, 3⟩ },
  { id := "w329_mmx_punpckhwd_rr", mnemonic := "punpckhwd", asm := "punpckhwd %mm0, %mm0", bytes := "0f69c0", instr := ⟨.mmbin .unpckhw .m0 .m0, 3⟩ },
  { id := "w330_mmx_punpckhdq_rr", mnemonic := "punpckhdq", asm := "punpckhdq %mm0, %mm0", bytes := "0f6ac0", instr := ⟨.mmbin .unpckhd .m0 .m0, 3⟩ },
  { id := "w331_mmx_packuswb_rr", mnemonic := "packuswb", asm := "packuswb %mm0, %mm0", bytes := "0f67c0", instr := ⟨.mmbin .packuswb .m0 .m0, 3⟩ },
  { id := "w332_mmx_psllw_rr", mnemonic := "psllw", asm := "psllw %mm0, %mm0", bytes := "0ff1c0", instr := ⟨.mmshiftx .sll .w16 .m0 .m0, 3⟩ },
  { id := "w333_mmx_pslld_rr", mnemonic := "pslld", asm := "pslld %mm0, %mm0", bytes := "0ff2c0", instr := ⟨.mmshiftx .sll .w32 .m0 .m0, 3⟩ },
  { id := "w334_mmx_psllq_rr", mnemonic := "psllq", asm := "psllq %mm0, %mm0", bytes := "0ff3c0", instr := ⟨.mmshiftx .sll .w64 .m0 .m0, 3⟩ },
  { id := "w335_mmx_psrlw_rr", mnemonic := "psrlw", asm := "psrlw %mm0, %mm0", bytes := "0fd1c0", instr := ⟨.mmshiftx .srl .w16 .m0 .m0, 3⟩ },
  { id := "w336_mmx_psrld_rr", mnemonic := "psrld", asm := "psrld %mm0, %mm0", bytes := "0fd2c0", instr := ⟨.mmshiftx .srl .w32 .m0 .m0, 3⟩ },
  { id := "w337_mmx_psrlq_rr", mnemonic := "psrlq", asm := "psrlq %mm0, %mm0", bytes := "0fd3c0", instr := ⟨.mmshiftx .srl .w64 .m0 .m0, 3⟩ },
  { id := "w338_mmx_psraw_rr", mnemonic := "psraw", asm := "psraw %mm0, %mm0", bytes := "0fe1c0", instr := ⟨.mmshiftx .sra .w16 .m0 .m0, 3⟩ },
  { id := "w339_mmx_psrad_rr", mnemonic := "psrad", asm := "psrad %mm0, %mm0", bytes := "0fe2c0", instr := ⟨.mmshiftx .sra .w32 .m0 .m0, 3⟩ },
  { id := "w340_movaps_xx", mnemonic := "movaps", asm := "movaps %xmm0, %xmm0", bytes := "0f28c0", instr := ⟨.vmov .aps .x0 .x0, 3⟩ },
  { id := "w341_movups_xx", mnemonic := "movups", asm := "movups %xmm0, %xmm0", bytes := "0f10c0", instr := ⟨.vmov .ups .x0 .x0, 3⟩ },
  { id := "w342_movapd_xx", mnemonic := "movapd", asm := "movapd %xmm0, %xmm0", bytes := "660f28c0", instr := ⟨.vmov .apd .x0 .x0, 4⟩ },
  { id := "w343_movupd_xx", mnemonic := "movupd", asm := "movupd %xmm0, %xmm0", bytes := "660f10c0", instr := ⟨.vmov .upd .x0 .x0, 4⟩ },
  { id := "w344_movss_xx", mnemonic := "movss", asm := "movss %xmm0, %xmm0", bytes := "f30f10c0", instr := ⟨.vmovs .d .x0 .x0, 4⟩ },
  { id := "w345_movsd_xx", mnemonic := "movsd", asm := "movsd %xmm0, %xmm0", bytes := "f20f10c0", instr := ⟨.vmovs .q .x0 .x0, 4⟩ },
  { id := "w346_punpcklbw_xx", mnemonic := "punpcklbw", asm := "punpcklbw %xmm0, %xmm0", bytes := "660f60c0", instr := ⟨.vbin .unpcklb .x0 .x0, 4⟩ },
  { id := "w347_punpcklwd_xx", mnemonic := "punpcklwd", asm := "punpcklwd %xmm0, %xmm0", bytes := "660f61c0", instr := ⟨.vbin .unpcklw .x0 .x0, 4⟩ },
  { id := "w348_punpckldq_xx", mnemonic := "punpckldq", asm := "punpckldq %xmm0, %xmm0", bytes := "660f62c0", instr := ⟨.vbin .unpckld .x0 .x0, 4⟩ },
  { id := "w349_punpcklqdq_xx", mnemonic := "punpcklqdq", asm := "punpcklqdq %xmm0, %xmm0", bytes := "660f6cc0", instr := ⟨.vbin .unpcklq .x0 .x0, 4⟩ },
  { id := "w350_unpcklps_xx", mnemonic := "unpcklps", asm := "unpcklps %xmm0, %xmm0", bytes := "0f14c0", instr := ⟨.vbin .unpcklps .x0 .x0, 3⟩ },
  { id := "w351_unpckhps_xx", mnemonic := "unpckhps", asm := "unpckhps %xmm0, %xmm0", bytes := "0f15c0", instr := ⟨.vbin .unpckhps .x0 .x0, 3⟩ },
  { id := "w352_unpcklpd_xx", mnemonic := "unpcklpd", asm := "unpcklpd %xmm0, %xmm0", bytes := "660f14c0", instr := ⟨.vbin .unpcklpd .x0 .x0, 4⟩ },
  { id := "w353_unpckhpd_xx", mnemonic := "unpckhpd", asm := "unpckhpd %xmm0, %xmm0", bytes := "660f15c0", instr := ⟨.vbin .unpckhpd .x0 .x0, 4⟩ },
  { id := "w354_punpckhbw_xx", mnemonic := "punpckhbw", asm := "punpckhbw %xmm0, %xmm0", bytes := "660f68c0", instr := ⟨.vbin .unpckhb .x0 .x0, 4⟩ },
  { id := "w355_punpckhwd_xx", mnemonic := "punpckhwd", asm := "punpckhwd %xmm0, %xmm0", bytes := "660f69c0", instr := ⟨.vbin .unpckhw .x0 .x0, 4⟩ },
  { id := "w356_punpckhdq_xx", mnemonic := "punpckhdq", asm := "punpckhdq %xmm0, %xmm0", bytes := "660f6ac0", instr := ⟨.vbin .unpckhd .x0 .x0, 4⟩ },
  { id := "w357_punpckhqdq_xx", mnemonic := "punpckhqdq", asm := "punpckhqdq %xmm0, %xmm0", bytes := "660f6dc0", instr := ⟨.vbin .unpckhq .x0 .x0, 4⟩ },
  { id := "w358_psllw_x", mnemonic := "psllw", asm := "psllw %xmm0, %xmm0", bytes := "660ff1c0", instr := ⟨.vshiftx .sll .w16 .x0 .x0, 4⟩ },
  { id := "w359_pslld_x", mnemonic := "pslld", asm := "pslld %xmm0, %xmm0", bytes := "660ff2c0", instr := ⟨.vshiftx .sll .w32 .x0 .x0, 4⟩ } ]
def labVectors9 : List Vec := [
  { id := "w360_psllq_x", mnemonic := "psllq", asm := "psllq %xmm0, %xmm0", bytes := "660ff3c0", instr := ⟨.vshiftx .sll .w64 .x0 .x0, 4⟩ },
  { id := "w361_psrlw_x", mnemonic := "psrlw", asm := "psrlw %xmm0, %xmm0", bytes := "660fd1c0", instr := ⟨.vshiftx .srl .w16 .x0 .x0, 4⟩ },
  { id := "w362_psrld_x", mnemonic := "psrld", asm := "psrld %xmm0, %xmm0", bytes := "660fd2c0", instr := ⟨.vshiftx .srl .w32 .x0 .x0, 4⟩ },
  { id := "w363_psrlq_x", mnemonic := "psrlq", asm := "psrlq %xmm0, %xmm0", bytes := "660fd3c0", instr := ⟨.vshiftx .srl .w64 .x0 .x0, 4⟩ },
  { id := "w364_psraw_x", mnemonic := "psraw", asm := "psraw %xmm0, %xmm0", bytes := "660fe1c0", instr := ⟨.vshiftx .sra .w16 .x0 .x0, 4⟩ },
  { id := "w365_psrad_x", mnemonic := "psrad", asm := "psrad %xmm0, %xmm0", bytes := "660fe2c0", instr := ⟨.vshiftx .sra .w32 .x0 .x0, 4⟩ },
  { id := "w366_pshufd_x_rev", mnemonic := "pshufd", asm := "pshufd $0x1b, %xmm0, %xmm0", bytes := "660f70c01b", instr := ⟨.vshuf .d .x0 .x0 0x1b, 5⟩ },
  { id := "w367_pshuflw_x_rev", mnemonic := "pshuflw", asm := "pshuflw $0x1b, %xmm0, %xmm0", bytes := "f20f70c01b", instr := ⟨.vshuf .lw .x0 .x0 0x1b, 5⟩ },
  { id := "w368_pshufhw_x_rev", mnemonic := "pshufhw", asm := "pshufhw $0x1b, %xmm0, %xmm0", bytes := "f30f70c01b", instr := ⟨.vshuf .hw .x0 .x0 0x1b, 5⟩ },
  { id := "w369_shufps_xx", mnemonic := "shufps", asm := "shufps $0x1b, %xmm0, %xmm0", bytes := "0fc6c01b", instr := ⟨.vshufp .ps .x0 .x0 0x1b, 4⟩ },
  { id := "w370_shufpd_xx", mnemonic := "shufpd", asm := "shufpd $0x1, %xmm0, %xmm0", bytes := "660fc6c001", instr := ⟨.vshufp .pd .x0 .x0 0x1, 5⟩ },
  { id := "w371_pcmpeqb_x", mnemonic := "pcmpeqb", asm := "pcmpeqb %xmm0, %xmm0", bytes := "660f74c0", instr := ⟨.vbin .cmpeqb .x0 .x0, 4⟩ },
  { id := "w372_pcmpeqw_x", mnemonic := "pcmpeqw", asm := "pcmpeqw %xmm0, %xmm0", bytes := "660f75c0", instr := ⟨.vbin .cmpeqw .x0 .x0, 4⟩ },
  { id := "w373_pcmpeqd_x", mnemonic := "pcmpeqd", asm := "pcmpeqd %xmm0, %xmm0", bytes := "660f76c0", instr := ⟨.vbin .cmpeqd .x0 .x0, 4⟩ },
  { id := "w374_pcmpgtb_x", mnemonic := "pcmpgtb", asm := "pcmpgtb %xmm0, %xmm0", bytes := "660f64c0", instr := ⟨.vbin .cmpgtb .x0 .x0, 4⟩ },
  { id := "w375_pcmpgtw_x", mnemonic := "pcmpgtw", asm := "pcmpgtw %xmm0, %xmm0", bytes := "660f65c0", instr := ⟨.vbin .cmpgtw .x0 .x0, 4⟩ },
  { id := "w376_pcmpgtd_x", mnemonic := "pcmpgtd", asm := "pcmpgtd %xmm0, %xmm0", bytes := "660f66c0", instr := ⟨.vbin .cmpgtd .x0 .x0, 4⟩ },
  { id := "w377_packuswb_x", mnemonic := "packuswb", asm := "packuswb %xmm0, %xmm0", bytes := "660f67c0", instr := ⟨.vbin .packuswb .x0 .x0, 4⟩ },
  { id := "w378_pandn_xx", mnemonic := "pandn", asm := "pandn %xmm0, %xmm0", bytes := "660fdfc0", instr := ⟨.vbin .andn .x0 .x0, 4⟩ },
  { id := "w379_andnps_xx", mnemonic := "andnps", asm := "andnps %xmm0, %xmm0", bytes := "0f55c0", instr := ⟨.vbin .andnps .x0 .x0, 3⟩ },
  { id := "w380_andnpd_xx", mnemonic := "andnpd", asm := "andnpd %xmm0, %xmm0", bytes := "660f55c0", instr := ⟨.vbin .andnpd .x0 .x0, 4⟩ },
  { id := "w381_andps_xx", mnemonic := "andps", asm := "andps %xmm0, %xmm0", bytes := "0f54c0", instr := ⟨.vbin .andps .x0 .x0, 3⟩ },
  { id := "w382_andpd_xx", mnemonic := "andpd", asm := "andpd %xmm0, %xmm0", bytes := "660f54c0", instr := ⟨.vbin .andpd .x0 .x0, 4⟩ },
  { id := "w383_orps_xx", mnemonic := "orps", asm := "orps %xmm0, %xmm0", bytes := "0f56c0", instr := ⟨.vbin .orps .x0 .x0, 3⟩ },
  { id := "w384_orpd_xx", mnemonic := "orpd", asm := "orpd %xmm0, %xmm0", bytes := "660f56c0", instr := ⟨.vbin .orpd .x0 .x0, 4⟩ },
  { id := "w385_xorps_xx", mnemonic := "xorps", asm := "xorps %xmm0, %xmm0", bytes := "0f57c0", instr := ⟨.vbin .xorps .x0 .x0, 3⟩ },
  { id := "w386_xorpd_xx", mnemonic := "xorpd", asm := "xorpd %xmm0, %xmm0", bytes := "660f57c0", instr := ⟨.vbin .xorpd .x0 .x0, 4⟩ },
  { id := "w387_cmovb_rr_q", mnemonic := "cmovbq", asm := "cmovbq %rax, %rax", bytes := "480f42c0", instr := ⟨.cmov .b .q .rax (R .rax), 4⟩ },
  { id := "w388_cmovae_rr_q", mnemonic := "cmovaeq", asm := "cmovaeq %rax, %rax", bytes := "480f43c0", instr := ⟨.cmov .ae .q .rax (R .rax), 4⟩ },
  { id := "w389_add_d", mnemonic := "addl", asm := "addl %eax, %eax", bytes := "01c0", instr := ⟨.bin .add .d (R .rax) (R .rax), 2⟩ },
  { id := "w390_sub_d", mnemonic := "subl", asm := "subl %eax, %eax", bytes := "29c0", instr := ⟨.bin .sub .d (R .rax) (R .rax), 2⟩ },
  { id := "w391_imul3_ml", mnemonic := "imull", asm := "imull $0x9e3779b1, (%rbx), %ebx", bytes := "691bb179379e", instr := ⟨.imulr .d .rbx (M .rbx) (some 0x9e3779b1), 6⟩ },
  { id := "w392_cmovns_rr_q", mnemonic := "cmovnsq", asm := "cmovnsq %rax, %rax", bytes := "480f49c0", instr := ⟨.cmov .ns .q .rax (R .rax), 4⟩ },
  { id := "w393_adcx_rr_q", mnemonic := "adcxq", asm := "adcxq %rax, %rax", bytes := "66480f38f6c0", instr := ⟨.adx false .q .rax (R .rax), 6⟩ },
  { id := "w394_adcx_rm_q", mnemonic := "adcxq", asm := "adcxq (%rbx), %rbx", bytes := "66480f38f61b", instr := ⟨.adx false .q .rbx (M .rbx), 6⟩ },
  { id := "w395_adcx_rr_d", mnemonic := "adcxl", asm := "adcxl %eax, %eax", bytes := "660f38f6c0", instr := ⟨.adx false .d .rax (R .rax), 5⟩ },
  { id := "w396_adcx_rm_d", mnemonic := "adcxl", asm := "adcxl (%rbx), %ebx", bytes := "660f38f61b", instr := ⟨.adx false .d .rbx (M .rbx), 5⟩ },
  { id := "w397_adox_rr_q", mnemonic := "adoxq", asm := "adoxq %rax, %rax", bytes := "f3480f38f6c0", instr := ⟨.adx true .q .rax (R .rax), 6⟩ },
  { id := "w398_adox_rm_q", mnemonic := "adoxq", asm := "adoxq (%rbx), %rbx", bytes := "f3480f38f61b", instr := ⟨.adx true .q .rbx (M .rbx), 6⟩ },
  { id := "w399_adox_rr_d", mnemonic := "adoxl", asm := "adoxl %eax, %eax", bytes := "f30f38f6c0", instr := ⟨.adx true .d .rax (R .rax), 5⟩ } ]
def labVectors10 : List Vec := [
  { id := "w400_adox_rm_d", mnemonic := "adoxl", asm := "adoxl (%rbx), %ebx", bytes := "f30f38f61b", instr := ⟨.adx true .d .rbx (M .rbx), 5⟩ },
  { id := "w401_bt_mr_w", mnemonic := "btw", asm := "btw %bx, -0x400(%rbx)", bytes := "660fa39b00fcffff", instr := ⟨.bit .bt .w (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w402_bt_mr_l", mnemonic := "btl", asm := "btl %ebx, -0x400(%rbx)", bytes := "0fa39b00fcffff", instr := ⟨.bit .bt .d (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 7⟩ },
  { id := "w403_bt_mr_q", mnemonic := "btq", asm := "btq %rbx, -0x400(%rbx)", bytes := "480fa39b00fcffff", instr := ⟨.bit .bt .q (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w404_bts_mr_w", mnemonic := "btsw", asm := "btsw %bx, -0x400(%rbx)", bytes := "660fab9b00fcffff", instr := ⟨.bit .bts .w (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w405_bts_mr_l", mnemonic := "btsl", asm := "btsl %ebx, -0x400(%rbx)", bytes := "0fab9b00fcffff", instr := ⟨.bit .bts .d (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 7⟩ },
  { id := "w406_bts_mr_q", mnemonic := "btsq", asm := "btsq %rbx, -0x400(%rbx)", bytes := "480fab9b00fcffff", instr := ⟨.bit .bts .q (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w407_btr_mr_w", mnemonic := "btrw", asm := "btrw %bx, -0x400(%rbx)", bytes := "660fb39b00fcffff", instr := ⟨.bit .btr .w (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w408_btr_mr_l", mnemonic := "btrl", asm := "btrl %ebx, -0x400(%rbx)", bytes := "0fb39b00fcffff", instr := ⟨.bit .btr .d (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 7⟩ },
  { id := "w409_btr_mr_q", mnemonic := "btrq", asm := "btrq %rbx, -0x400(%rbx)", bytes := "480fb39b00fcffff", instr := ⟨.bit .btr .q (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w410_btc_mr_w", mnemonic := "btcw", asm := "btcw %bx, -0x400(%rbx)", bytes := "660fbb9b00fcffff", instr := ⟨.bit .btc .w (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w411_btc_mr_l", mnemonic := "btcl", asm := "btcl %ebx, -0x400(%rbx)", bytes := "0fbb9b00fcffff", instr := ⟨.bit .btc .d (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 7⟩ },
  { id := "w412_btc_mr_q", mnemonic := "btcq", asm := "btcq %rbx, -0x400(%rbx)", bytes := "480fbb9b00fcffff", instr := ⟨.bit .btc .q (.mem { base := some .rbx, disp := -0x400 }) (R .rbx), 8⟩ },
  { id := "w413_cmpeqps_x1_x0", mnemonic := "cmpeqps", asm := "cmpeqps %xmm0, %xmm0", bytes := "0fc2c000", instr := ⟨.vcmp false false 0 .x0 .x0, 4⟩ },
  { id := "w414_cmpeqpd_x1_x0", mnemonic := "cmpeqpd", asm := "cmpeqpd %xmm0, %xmm0", bytes := "660fc2c000", instr := ⟨.vcmp false true 0 .x0 .x0, 5⟩ },
  { id := "w415_cmpeqss_x1_x0", mnemonic := "cmpeqss", asm := "cmpeqss %xmm0, %xmm0", bytes := "f30fc2c000", instr := ⟨.vcmp true false 0 .x0 .x0, 5⟩ },
  { id := "w416_cmpeqsd_x1_x0", mnemonic := "cmpeqsd", asm := "cmpeqsd %xmm0, %xmm0", bytes := "f20fc2c000", instr := ⟨.vcmp true true 0 .x0 .x0, 5⟩ },
  { id := "w417_cmpltps_x1_x0", mnemonic := "cmpltps", asm := "cmpltps %xmm0, %xmm0", bytes := "0fc2c001", instr := ⟨.vcmp false false 1 .x0 .x0, 4⟩ },
  { id := "w418_cmpltpd_x1_x0", mnemonic := "cmpltpd", asm := "cmpltpd %xmm0, %xmm0", bytes := "660fc2c001", instr := ⟨.vcmp false true 1 .x0 .x0, 5⟩ },
  { id := "w419_cmpltss_x1_x0", mnemonic := "cmpltss", asm := "cmpltss %xmm0, %xmm0", bytes := "f30fc2c001", instr := ⟨.vcmp true false 1 .x0 .x0, 5⟩ },
  { id := "w420_cmpltsd_x1_x0", mnemonic := "cmpltsd", asm := "cmpltsd %xmm0, %xmm0", bytes := "f20fc2c001", instr := ⟨.vcmp true true 1 .x0 .x0, 5⟩ },
  { id := "w421_cmpleps_x1_x0", mnemonic := "cmpleps", asm := "cmpleps %xmm0, %xmm0", bytes := "0fc2c002", instr := ⟨.vcmp false false 2 .x0 .x0, 4⟩ },
  { id := "w422_cmplepd_x1_x0", mnemonic := "cmplepd", asm := "cmplepd %xmm0, %xmm0", bytes := "660fc2c002", instr := ⟨.vcmp false true 2 .x0 .x0, 5⟩ },
  { id := "w423_cmpless_x1_x0", mnemonic := "cmpless", asm := "cmpless %xmm0, %xmm0", bytes := "f30fc2c002", instr := ⟨.vcmp true false 2 .x0 .x0, 5⟩ },
  { id := "w424_cmplesd_x1_x0", mnemonic := "cmplesd", asm := "cmplesd %xmm0, %xmm0", bytes := "f20fc2c002", instr := ⟨.vcmp true true 2 .x0 .x0, 5⟩ },
  { id := "w425_cmpunordps_x1_x0", mnemonic := "cmpunordps", asm := "cmpunordps %xmm0, %xmm0", bytes := "0fc2c003", instr := ⟨.vcmp false false 3 .x0 .x0, 4⟩ },
  { id := "w426_cmpunordpd_x1_x0", mnemonic := "cmpunordpd", asm := "cmpunordpd %xmm0, %xmm0", bytes := "660fc2c003", instr := ⟨.vcmp false true 3 .x0 .x0, 5⟩ },
  { id := "w427_cmpunordss_x1_x0", mnemonic := "cmpunordss", asm := "cmpunordss %xmm0, %xmm0", bytes := "f30fc2c003", instr := ⟨.vcmp true false 3 .x0 .x0, 5⟩ },
  { id := "w428_cmpunordsd_x1_x0", mnemonic := "cmpunordsd", asm := "cmpunordsd %xmm0, %xmm0", bytes := "f20fc2c003", instr := ⟨.vcmp true true 3 .x0 .x0, 5⟩ },
  { id := "w429_cmpneqps_x1_x0", mnemonic := "cmpneqps", asm := "cmpneqps %xmm0, %xmm0", bytes := "0fc2c004", instr := ⟨.vcmp false false 4 .x0 .x0, 4⟩ },
  { id := "w430_cmpneqpd_x1_x0", mnemonic := "cmpneqpd", asm := "cmpneqpd %xmm0, %xmm0", bytes := "660fc2c004", instr := ⟨.vcmp false true 4 .x0 .x0, 5⟩ },
  { id := "w431_cmpneqss_x1_x0", mnemonic := "cmpneqss", asm := "cmpneqss %xmm0, %xmm0", bytes := "f30fc2c004", instr := ⟨.vcmp true false 4 .x0 .x0, 5⟩ },
  { id := "w432_cmpneqsd_x1_x0", mnemonic := "cmpneqsd", asm := "cmpneqsd %xmm0, %xmm0", bytes := "f20fc2c004", instr := ⟨.vcmp true true 4 .x0 .x0, 5⟩ },
  { id := "w433_cmpnltps_x1_x0", mnemonic := "cmpnltps", asm := "cmpnltps %xmm0, %xmm0", bytes := "0fc2c005", instr := ⟨.vcmp false false 5 .x0 .x0, 4⟩ },
  { id := "w434_cmpnltpd_x1_x0", mnemonic := "cmpnltpd", asm := "cmpnltpd %xmm0, %xmm0", bytes := "660fc2c005", instr := ⟨.vcmp false true 5 .x0 .x0, 5⟩ },
  { id := "w435_cmpnltss_x1_x0", mnemonic := "cmpnltss", asm := "cmpnltss %xmm0, %xmm0", bytes := "f30fc2c005", instr := ⟨.vcmp true false 5 .x0 .x0, 5⟩ },
  { id := "w436_cmpnltsd_x1_x0", mnemonic := "cmpnltsd", asm := "cmpnltsd %xmm0, %xmm0", bytes := "f20fc2c005", instr := ⟨.vcmp true true 5 .x0 .x0, 5⟩ },
  { id := "w437_cmpnleps_x1_x0", mnemonic := "cmpnleps", asm := "cmpnleps %xmm0, %xmm0", bytes := "0fc2c006", instr := ⟨.vcmp false false 6 .x0 .x0, 4⟩ },
  { id := "w438_cmpnlepd_x1_x0", mnemonic := "cmpnlepd", asm := "cmpnlepd %xmm0, %xmm0", bytes := "660fc2c006", instr := ⟨.vcmp false true 6 .x0 .x0, 5⟩ },
  { id := "w439_cmpnless_x1_x0", mnemonic := "cmpnless", asm := "cmpnless %xmm0, %xmm0", bytes := "f30fc2c006", instr := ⟨.vcmp true false 6 .x0 .x0, 5⟩ } ]
def labVectors11 : List Vec := [
  { id := "w440_cmpnlesd_x1_x0", mnemonic := "cmpnlesd", asm := "cmpnlesd %xmm0, %xmm0", bytes := "f20fc2c006", instr := ⟨.vcmp true true 6 .x0 .x0, 5⟩ },
  { id := "w441_cmpordps_x1_x0", mnemonic := "cmpordps", asm := "cmpordps %xmm0, %xmm0", bytes := "0fc2c007", instr := ⟨.vcmp false false 7 .x0 .x0, 4⟩ },
  { id := "w442_cmpordpd_x1_x0", mnemonic := "cmpordpd", asm := "cmpordpd %xmm0, %xmm0", bytes := "660fc2c007", instr := ⟨.vcmp false true 7 .x0 .x0, 5⟩ },
  { id := "w443_cmpordss_x1_x0", mnemonic := "cmpordss", asm := "cmpordss %xmm0, %xmm0", bytes := "f30fc2c007", instr := ⟨.vcmp true false 7 .x0 .x0, 5⟩ },
  { id := "w444_cmpordsd_x1_x0", mnemonic := "cmpordsd", asm := "cmpordsd %xmm0, %xmm0", bytes := "f20fc2c007", instr := ⟨.vcmp true true 7 .x0 .x0, 5⟩ },
  { id := "w445_cvtps2pd_x2_x1", mnemonic := "cvtps2pd", asm := "cvtps2pd %xmm1, %xmm1", bytes := "0f5ac9", instr := ⟨.vcvtpk .ps2pd .x1 .x1, 3⟩ },
  { id := "w446_minpd_x1_x0", mnemonic := "minpd", asm := "minpd %xmm0, %xmm0", bytes := "660f5dc0", instr := ⟨.vbin .minpd .x0 .x0, 4⟩ },
  { id := "w447_maxpd_x1_x0", mnemonic := "maxpd", asm := "maxpd %xmm0, %xmm0", bytes := "660f5fc0", instr := ⟨.vbin .maxpd .x0 .x0, 4⟩ },
  { id := "w448_fm_add_ww", mnemonic := "addw", asm := "addw %ax, %ax", bytes := "6601c0", instr := ⟨.bin .add .w (R .rax) (R .rax), 3⟩ },
  { id := "w449_fm_sub_ww", mnemonic := "subw", asm := "subw %ax, %ax", bytes := "6629c0", instr := ⟨.bin .sub .w (R .rax) (R .rax), 3⟩ },
  { id := "w450_fm_cmovg_rr_q", mnemonic := "cmovgq", asm := "cmovgq %rax, %rax", bytes := "480f4fc0", instr := ⟨.cmov .g .q .rax (R .rax), 4⟩ },
  { id := "w451_fm_cmovle_rr_q", mnemonic := "cmovleq", asm := "cmovleq %rax, %rax", bytes := "480f4ec0", instr := ⟨.cmov .le .q .rax (R .rax), 4⟩ },
  { id := "w452_fm_cmovs_rr_q", mnemonic := "cmovsq", asm := "cmovsq %rax, %rax", bytes := "480f48c0", instr := ⟨.cmov .s .q .rax (R .rax), 4⟩ },
  { id := "w453_fm_cmova_rr_q", mnemonic := "cmovaq", asm := "cmovaq %rax, %rax", bytes := "480f47c0", instr := ⟨.cmov .a .q .rax (R .rax), 4⟩ },
  { id := "w454_fm_cmovbe_rr_q", mnemonic := "cmovbeq", asm := "cmovbeq %rax, %rax", bytes := "480f46c0", instr := ⟨.cmov .be .q .rax (R .rax), 4⟩ },
  { id := "w455_fm_cmovl_rr_q", mnemonic := "cmovlq", asm := "cmovlq %rax, %rax", bytes := "480f4cc0", instr := ⟨.cmov .l .q .rax (R .rax), 4⟩ },
  { id := "w456_fm_cmovge_rr_q", mnemonic := "cmovgeq", asm := "cmovgeq %rax, %rax", bytes := "480f4dc0", instr := ⟨.cmov .ge .q .rax (R .rax), 4⟩ },
  { id := "w457_fm_cmovp_rr_q", mnemonic := "cmovpq", asm := "cmovpq %rax, %rax", bytes := "480f4ac0", instr := ⟨.cmov .p .q .rax (R .rax), 4⟩ },
  { id := "w458_fm_divps_rr", mnemonic := "divps", asm := "divps %xmm0, %xmm0", bytes := "0f5ec0", instr := ⟨.vparith .div false .x0 .x0, 3⟩ },
  { id := "w459_vmovdqa_xx", mnemonic := "vmovdqa", asm := "vmovdqa %xmm0, %xmm0", bytes := "c5f96fc0", instr := ⟨.vex (.vexmov .dqa .x0 .x0), 4⟩ },
  { id := "w460_vmovdqu_xx", mnemonic := "vmovdqu", asm := "vmovdqu %xmm0, %xmm0", bytes := "c5fa6fc0", instr := ⟨.vex (.vexmov .dqu .x0 .x0), 4⟩ },
  { id := "w461_vmovaps_xx", mnemonic := "vmovaps", asm := "vmovaps %xmm0, %xmm0", bytes := "c5f828c0", instr := ⟨.vex (.vexmov .aps .x0 .x0), 4⟩ },
  { id := "w462_vmovups_xx", mnemonic := "vmovups", asm := "vmovups %xmm0, %xmm0", bytes := "c5f810c0", instr := ⟨.vex (.vexmov .ups .x0 .x0), 4⟩ },
  { id := "w463_vmovapd_xx", mnemonic := "vmovapd", asm := "vmovapd %xmm0, %xmm0", bytes := "c5f928c0", instr := ⟨.vex (.vexmov .apd .x0 .x0), 4⟩ },
  { id := "w464_vmovupd_xx", mnemonic := "vmovupd", asm := "vmovupd %xmm0, %xmm0", bytes := "c5f910c0", instr := ⟨.vex (.vexmov .upd .x0 .x0), 4⟩ },
  { id := "w465_vmovddup_xx", mnemonic := "vmovddup", asm := "vmovddup %xmm0, %xmm0", bytes := "c5fb12c0", instr := ⟨.vex (.vexddup .x0 .x0), 4⟩ },
  { id := "w466_vpaddb_xxx", mnemonic := "vpaddb", asm := "vpaddb %xmm2, %xmm2, %xmm0", bytes := "c5e9fcc2", instr := ⟨.vex (.vexbin .addb .x0 .x2 .x2), 4⟩ },
  { id := "w467_vpaddb_xxx", mnemonic := "vpaddb", asm := "vpaddb %xmm0, %xmm2, %xmm0", bytes := "c5e9fcc0", instr := ⟨.vex (.vexbin .addb .x0 .x2 .x0), 4⟩ },
  { id := "w468_vpaddb_xxx", mnemonic := "vpaddb", asm := "vpaddb %xmm1, %xmm0, %xmm0", bytes := "c5f9fcc1", instr := ⟨.vex (.vexbin .addb .x0 .x0 .x1), 4⟩ },
  { id := "w469_vpaddb_xxx", mnemonic := "vpaddb", asm := "vpaddb %xmm0, %xmm0, %xmm0", bytes := "c5f9fcc0", instr := ⟨.vex (.vexbin .addb .x0 .x0 .x0), 4⟩ },
  { id := "w470_vpaddw_xxx", mnemonic := "vpaddw", asm := "vpaddw %xmm2, %xmm2, %xmm0", bytes := "c5e9fdc2", instr := ⟨.vex (.vexbin .addw .x0 .x2 .x2), 4⟩ },
  { id := "w471_vpaddw_xxx", mnemonic := "vpaddw", asm := "vpaddw %xmm0, %xmm2, %xmm0", bytes := "c5e9fdc0", instr := ⟨.vex (.vexbin .addw .x0 .x2 .x0), 4⟩ },
  { id := "w472_vpaddw_xxx", mnemonic := "vpaddw", asm := "vpaddw %xmm1, %xmm0, %xmm0", bytes := "c5f9fdc1", instr := ⟨.vex (.vexbin .addw .x0 .x0 .x1), 4⟩ },
  { id := "w473_vpaddw_xxx", mnemonic := "vpaddw", asm := "vpaddw %xmm0, %xmm0, %xmm0", bytes := "c5f9fdc0", instr := ⟨.vex (.vexbin .addw .x0 .x0 .x0), 4⟩ },
  { id := "w474_vpaddd_xxx", mnemonic := "vpaddd", asm := "vpaddd %xmm2, %xmm2, %xmm0", bytes := "c5e9fec2", instr := ⟨.vex (.vexbin .addd .x0 .x2 .x2), 4⟩ },
  { id := "w475_vpaddd_xxx", mnemonic := "vpaddd", asm := "vpaddd %xmm0, %xmm2, %xmm0", bytes := "c5e9fec0", instr := ⟨.vex (.vexbin .addd .x0 .x2 .x0), 4⟩ },
  { id := "w476_vpaddd_xxx", mnemonic := "vpaddd", asm := "vpaddd %xmm1, %xmm0, %xmm0", bytes := "c5f9fec1", instr := ⟨.vex (.vexbin .addd .x0 .x0 .x1), 4⟩ },
  { id := "w477_vpaddd_xxx", mnemonic := "vpaddd", asm := "vpaddd %xmm0, %xmm0, %xmm0", bytes := "c5f9fec0", instr := ⟨.vex (.vexbin .addd .x0 .x0 .x0), 4⟩ },
  { id := "w478_vpaddq_xxx", mnemonic := "vpaddq", asm := "vpaddq %xmm2, %xmm2, %xmm0", bytes := "c5e9d4c2", instr := ⟨.vex (.vexbin .addq .x0 .x2 .x2), 4⟩ },
  { id := "w479_vpaddq_xxx", mnemonic := "vpaddq", asm := "vpaddq %xmm0, %xmm2, %xmm0", bytes := "c5e9d4c0", instr := ⟨.vex (.vexbin .addq .x0 .x2 .x0), 4⟩ } ]
def labVectors12 : List Vec := [
  { id := "w480_vpaddq_xxx", mnemonic := "vpaddq", asm := "vpaddq %xmm1, %xmm0, %xmm0", bytes := "c5f9d4c1", instr := ⟨.vex (.vexbin .addq .x0 .x0 .x1), 4⟩ },
  { id := "w481_vpaddq_xxx", mnemonic := "vpaddq", asm := "vpaddq %xmm0, %xmm0, %xmm0", bytes := "c5f9d4c0", instr := ⟨.vex (.vexbin .addq .x0 .x0 .x0), 4⟩ },
  { id := "w482_vpsubb_xxx", mnemonic := "vpsubb", asm := "vpsubb %xmm2, %xmm2, %xmm0", bytes := "c5e9f8c2", instr := ⟨.vex (.vexbin .subb .x0 .x2 .x2), 4⟩ },
  { id := "w483_vpsubb_xxx", mnemonic := "vpsubb", asm := "vpsubb %xmm0, %xmm2, %xmm0", bytes := "c5e9f8c0", instr := ⟨.vex (.vexbin .subb .x0 .x2 .x0), 4⟩ },
  { id := "w484_vpsubb_xxx", mnemonic := "vpsubb", asm := "vpsubb %xmm1, %xmm0, %xmm0", bytes := "c5f9f8c1", instr := ⟨.vex (.vexbin .subb .x0 .x0 .x1), 4⟩ },
  { id := "w485_vpsubb_xxx", mnemonic := "vpsubb", asm := "vpsubb %xmm0, %xmm0, %xmm0", bytes := "c5f9f8c0", instr := ⟨.vex (.vexbin .subb .x0 .x0 .x0), 4⟩ },
  { id := "w486_vpsubw_xxx", mnemonic := "vpsubw", asm := "vpsubw %xmm2, %xmm2, %xmm0", bytes := "c5e9f9c2", instr := ⟨.vex (.vexbin .subw .x0 .x2 .x2), 4⟩ },
  { id := "w487_vpsubw_xxx", mnemonic := "vpsubw", asm := "vpsubw %xmm0, %xmm2, %xmm0", bytes := "c5e9f9c0", instr := ⟨.vex (.vexbin .subw .x0 .x2 .x0), 4⟩ },
  { id := "w488_vpsubw_xxx", mnemonic := "vpsubw", asm := "vpsubw %xmm1, %xmm0, %xmm0", bytes := "c5f9f9c1", instr := ⟨.vex (.vexbin .subw .x0 .x0 .x1), 4⟩ },
  { id := "w489_vpsubw_xxx", mnemonic := "vpsubw", asm := "vpsubw %xmm0, %xmm0, %xmm0", bytes := "c5f9f9c0", instr := ⟨.vex (.vexbin .subw .x0 .x0 .x0), 4⟩ },
  { id := "w490_vpsubd_xxx", mnemonic := "vpsubd", asm := "vpsubd %xmm2, %xmm2, %xmm0", bytes := "c5e9fac2", instr := ⟨.vex (.vexbin .subd .x0 .x2 .x2), 4⟩ },
  { id := "w491_vpsubd_xxx", mnemonic := "vpsubd", asm := "vpsubd %xmm0, %xmm2, %xmm0", bytes := "c5e9fac0", instr := ⟨.vex (.vexbin .subd .x0 .x2 .x0), 4⟩ },
  { id := "w492_vpsubd_xxx", mnemonic := "vpsubd", asm := "vpsubd %xmm1, %xmm0, %xmm0", bytes := "c5f9fac1", instr := ⟨.vex (.vexbin .subd .x0 .x0 .x1), 4⟩ },
  { id := "w493_vpsubd_xxx", mnemonic := "vpsubd", asm := "vpsubd %xmm0, %xmm0, %xmm0", bytes := "c5f9fac0", instr := ⟨.vex (.vexbin .subd .x0 .x0 .x0), 4⟩ },
  { id := "w494_vpsubq_xxx", mnemonic := "vpsubq", asm := "vpsubq %xmm2, %xmm2, %xmm0", bytes := "c5e9fbc2", instr := ⟨.vex (.vexbin .subq .x0 .x2 .x2), 4⟩ },
  { id := "w495_vpsubq_xxx", mnemonic := "vpsubq", asm := "vpsubq %xmm0, %xmm2, %xmm0", bytes := "c5e9fbc0", instr := ⟨.vex (.vexbin .subq .x0 .x2 .x0), 4⟩ },
  { id := "w496_vpsubq_xxx", mnemonic := "vpsubq", asm := "vpsubq %xmm1, %xmm0, %xmm0", bytes := "c5f9fbc1", instr := ⟨.vex (.vexbin .subq .x0 .x0 .x1), 4⟩ },
  { id := "w497_vpsubq_xxx", mnemonic := "vpsubq", asm := "vpsubq %xmm0, %xmm0, %xmm0", bytes := "c5f9fbc0", instr := ⟨.vex (.vexbin .subq .x0 .x0 .x0), 4⟩ },
  { id := "w498_vpand_xxx", mnemonic := "vpand", asm := "vpand %xmm2, %xmm2, %xmm0", bytes := "c5e9dbc2", instr := ⟨.vex (.vexbin .and .x0 .x2 .x2), 4⟩ },
  { id := "w499_vpand_xxx", mnemonic := "vpand", asm := "vpand %xmm0, %xmm2, %xmm0", bytes := "c5e9dbc0", instr := ⟨.vex (.vexbin .and .x0 .x2 .x0), 4⟩ },
  { id := "w500_vpand_xxx", mnemonic := "vpand", asm := "vpand %xmm1, %xmm0, %xmm0", bytes := "c5f9dbc1", instr := ⟨.vex (.vexbin .and .x0 .x0 .x1), 4⟩ },
  { id := "w501_vpand_xxx", mnemonic := "vpand", asm := "vpand %xmm0, %xmm0, %xmm0", bytes := "c5f9dbc0", instr := ⟨.vex (.vexbin .and .x0 .x0 .x0), 4⟩ },
  { id := "w502_vpandn_xxx", mnemonic := "vpandn", asm := "vpandn %xmm2, %xmm2, %xmm0", bytes := "c5e9dfc2", instr := ⟨.vex (.vexbin .andn .x0 .x2 .x2), 4⟩ },
  { id := "w503_vpandn_xxx", mnemonic := "vpandn", asm := "vpandn %xmm0, %xmm2, %xmm0", bytes := "c5e9dfc0", instr := ⟨.vex (.vexbin .andn .x0 .x2 .x0), 4⟩ },
  { id := "w504_vpandn_xxx", mnemonic := "vpandn", asm := "vpandn %xmm1, %xmm0, %xmm0", bytes := "c5f9dfc1", instr := ⟨.vex (.vexbin .andn .x0 .x0 .x1), 4⟩ },
  { id := "w505_vpandn_xxx", mnemonic := "vpandn", asm := "vpandn %xmm0, %xmm0, %xmm0", bytes := "c5f9dfc0", instr := ⟨.vex (.vexbin .andn .x0 .x0 .x0), 4⟩ },
  { id := "w506_vpor_xxx", mnemonic := "vpor", asm := "vpor %xmm2, %xmm2, %xmm0", bytes := "c5e9ebc2", instr := ⟨.vex (.vexbin .or .x0 .x2 .x2), 4⟩ },
  { id := "w507_vpor_xxx", mnemonic := "vpor", asm := "vpor %xmm0, %xmm2, %xmm0", bytes := "c5e9ebc0", instr := ⟨.vex (.vexbin .or .x0 .x2 .x0), 4⟩ },
  { id := "w508_vpor_xxx", mnemonic := "vpor", asm := "vpor %xmm1, %xmm0, %xmm0", bytes := "c5f9ebc1", instr := ⟨.vex (.vexbin .or .x0 .x0 .x1), 4⟩ },
  { id := "w509_vpor_xxx", mnemonic := "vpor", asm := "vpor %xmm0, %xmm0, %xmm0", bytes := "c5f9ebc0", instr := ⟨.vex (.vexbin .or .x0 .x0 .x0), 4⟩ },
  { id := "w510_vpxor_xxx", mnemonic := "vpxor", asm := "vpxor %xmm2, %xmm2, %xmm0", bytes := "c5e9efc2", instr := ⟨.vex (.vexbin .xor .x0 .x2 .x2), 4⟩ },
  { id := "w511_vpxor_xxx", mnemonic := "vpxor", asm := "vpxor %xmm0, %xmm2, %xmm0", bytes := "c5e9efc0", instr := ⟨.vex (.vexbin .xor .x0 .x2 .x0), 4⟩ },
  { id := "w512_vpxor_xxx", mnemonic := "vpxor", asm := "vpxor %xmm1, %xmm0, %xmm0", bytes := "c5f9efc1", instr := ⟨.vex (.vexbin .xor .x0 .x0 .x1), 4⟩ },
  { id := "w513_vpxor_xxx", mnemonic := "vpxor", asm := "vpxor %xmm0, %xmm0, %xmm0", bytes := "c5f9efc0", instr := ⟨.vex (.vexbin .xor .x0 .x0 .x0), 4⟩ },
  { id := "w514_vandps_xxx", mnemonic := "vandps", asm := "vandps %xmm2, %xmm2, %xmm0", bytes := "c5e854c2", instr := ⟨.vex (.vexbin .andps .x0 .x2 .x2), 4⟩ },
  { id := "w515_vandps_xxx", mnemonic := "vandps", asm := "vandps %xmm0, %xmm2, %xmm0", bytes := "c5e854c0", instr := ⟨.vex (.vexbin .andps .x0 .x2 .x0), 4⟩ },
  { id := "w516_vandps_xxx", mnemonic := "vandps", asm := "vandps %xmm1, %xmm0, %xmm0", bytes := "c5f854c1", instr := ⟨.vex (.vexbin .andps .x0 .x0 .x1), 4⟩ },
  { id := "w517_vandps_xxx", mnemonic := "vandps", asm := "vandps %xmm0, %xmm0, %xmm0", bytes := "c5f854c0", instr := ⟨.vex (.vexbin .andps .x0 .x0 .x0), 4⟩ },
  { id := "w518_vandpd_xxx", mnemonic := "vandpd", asm := "vandpd %xmm2, %xmm2, %xmm0", bytes := "c5e954c2", instr := ⟨.vex (.vexbin .andpd .x0 .x2 .x2), 4⟩ },
  { id := "w519_vandpd_xxx", mnemonic := "vandpd", asm := "vandpd %xmm0, %xmm2, %xmm0", bytes := "c5e954c0", instr := ⟨.vex (.vexbin .andpd .x0 .x2 .x0), 4⟩ } ]
def labVectors13 : List Vec := [
  { id := "w520_vandpd_xxx", mnemonic := "vandpd", asm := "vandpd %xmm1, %xmm0, %xmm0", bytes := "c5f954c1", instr := ⟨.vex (.vexbin .andpd .x0 .x0 .x1), 4⟩ },
  { id := "w521_vandpd_xxx", mnemonic := "vandpd", asm := "vandpd %xmm0, %xmm0, %xmm0", bytes := "c5f954c0", instr := ⟨.vex (.vexbin .andpd .x0 .x0 .x0), 4⟩ },
  { id := "w522_vandnps_xxx", mnemonic := "vandnps", asm := "vandnps %xmm2, %xmm2, %xmm0", bytes := "c5e855c2", instr := ⟨.vex (.vexbin .andnps .x0 .x2 .x2), 4⟩ },
  { id := "w523_vandnps_xxx", mnemonic := "vandnps", asm := "vandnps %xmm0, %xmm2, %xmm0", bytes := "c5e855c0", instr := ⟨.vex (.vexbin .andnps .x0 .x2 .x0), 4⟩ },
  { id := "w524_vandnps_xxx", mnemonic := "vandnps", asm := "vandnps %xmm1, %xmm0, %xmm0", bytes := "c5f855c1", instr := ⟨.vex (.vexbin .andnps .x0 .x0 .x1), 4⟩ },
  { id := "w525_vandnps_xxx", mnemonic := "vandnps", asm := "vandnps %xmm0, %xmm0, %xmm0", bytes := "c5f855c0", instr := ⟨.vex (.vexbin .andnps .x0 .x0 .x0), 4⟩ },
  { id := "w526_vandnpd_xxx", mnemonic := "vandnpd", asm := "vandnpd %xmm2, %xmm2, %xmm0", bytes := "c5e955c2", instr := ⟨.vex (.vexbin .andnpd .x0 .x2 .x2), 4⟩ },
  { id := "w527_vandnpd_xxx", mnemonic := "vandnpd", asm := "vandnpd %xmm0, %xmm2, %xmm0", bytes := "c5e955c0", instr := ⟨.vex (.vexbin .andnpd .x0 .x2 .x0), 4⟩ },
  { id := "w528_vandnpd_xxx", mnemonic := "vandnpd", asm := "vandnpd %xmm1, %xmm0, %xmm0", bytes := "c5f955c1", instr := ⟨.vex (.vexbin .andnpd .x0 .x0 .x1), 4⟩ },
  { id := "w529_vandnpd_xxx", mnemonic := "vandnpd", asm := "vandnpd %xmm0, %xmm0, %xmm0", bytes := "c5f955c0", instr := ⟨.vex (.vexbin .andnpd .x0 .x0 .x0), 4⟩ },
  { id := "w530_vorps_xxx", mnemonic := "vorps", asm := "vorps %xmm2, %xmm2, %xmm0", bytes := "c5e856c2", instr := ⟨.vex (.vexbin .orps .x0 .x2 .x2), 4⟩ },
  { id := "w531_vorps_xxx", mnemonic := "vorps", asm := "vorps %xmm0, %xmm2, %xmm0", bytes := "c5e856c0", instr := ⟨.vex (.vexbin .orps .x0 .x2 .x0), 4⟩ },
  { id := "w532_vorps_xxx", mnemonic := "vorps", asm := "vorps %xmm1, %xmm0, %xmm0", bytes := "c5f856c1", instr := ⟨.vex (.vexbin .orps .x0 .x0 .x1), 4⟩ },
  { id := "w533_vorps_xxx", mnemonic := "vorps", asm := "vorps %xmm0, %xmm0, %xmm0", bytes := "c5f856c0", instr := ⟨.vex (.vexbin .orps .x0 .x0 .x0), 4⟩ },
  { id := "w534_vorpd_xxx", mnemonic := "vorpd", asm := "vorpd %xmm2, %xmm2, %xmm0", bytes := "c5e956c2", instr := ⟨.vex (.vexbin .orpd .x0 .x2 .x2), 4⟩ },
  { id := "w535_vorpd_xxx", mnemonic := "vorpd", asm := "vorpd %xmm0, %xmm2, %xmm0", bytes := "c5e956c0", instr := ⟨.vex (.vexbin .orpd .x0 .x2 .x0), 4⟩ },
  { id := "w536_vorpd_xxx", mnemonic := "vorpd", asm := "vorpd %xmm1, %xmm0, %xmm0", bytes := "c5f956c1", instr := ⟨.vex (.vexbin .orpd .x0 .x0 .x1), 4⟩ },
  { id := "w537_vorpd_xxx", mnemonic := "vorpd", asm := "vorpd %xmm0, %xmm0, %xmm0", bytes := "c5f956c0", instr := ⟨.vex (.vexbin .orpd .x0 .x0 .x0), 4⟩ },
  { id := "w538_vxorps_xxx", mnemonic := "vxorps", asm := "vxorps %xmm2, %xmm2, %xmm0", bytes := "c5e857c2", instr := ⟨.vex (.vexbin .xorps .x0 .x2 .x2), 4⟩ },
  { id := "w539_vxorps_xxx", mnemonic := "vxorps", asm := "vxorps %xmm0, %xmm2, %xmm0", bytes := "c5e857c0", instr := ⟨.vex (.vexbin .xorps .x0 .x2 .x0), 4⟩ },
  { id := "w540_vxorps_xxx", mnemonic := "vxorps", asm := "vxorps %xmm1, %xmm0, %xmm0", bytes := "c5f857c1", instr := ⟨.vex (.vexbin .xorps .x0 .x0 .x1), 4⟩ },
  { id := "w541_vxorps_xxx", mnemonic := "vxorps", asm := "vxorps %xmm0, %xmm0, %xmm0", bytes := "c5f857c0", instr := ⟨.vex (.vexbin .xorps .x0 .x0 .x0), 4⟩ },
  { id := "w542_vxorpd_xxx", mnemonic := "vxorpd", asm := "vxorpd %xmm2, %xmm2, %xmm0", bytes := "c5e957c2", instr := ⟨.vex (.vexbin .xorpd .x0 .x2 .x2), 4⟩ },
  { id := "w543_vxorpd_xxx", mnemonic := "vxorpd", asm := "vxorpd %xmm0, %xmm2, %xmm0", bytes := "c5e957c0", instr := ⟨.vex (.vexbin .xorpd .x0 .x2 .x0), 4⟩ },
  { id := "w544_vxorpd_xxx", mnemonic := "vxorpd", asm := "vxorpd %xmm1, %xmm0, %xmm0", bytes := "c5f957c1", instr := ⟨.vex (.vexbin .xorpd .x0 .x0 .x1), 4⟩ },
  { id := "w545_vxorpd_xxx", mnemonic := "vxorpd", asm := "vxorpd %xmm0, %xmm0, %xmm0", bytes := "c5f957c0", instr := ⟨.vex (.vexbin .xorpd .x0 .x0 .x0), 4⟩ },
  { id := "w546_vpcmpeqb_xxx", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %xmm2, %xmm2, %xmm0", bytes := "c5e974c2", instr := ⟨.vex (.vexbin .cmpeqb .x0 .x2 .x2), 4⟩ },
  { id := "w547_vpcmpeqb_xxx", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %xmm0, %xmm2, %xmm0", bytes := "c5e974c0", instr := ⟨.vex (.vexbin .cmpeqb .x0 .x2 .x0), 4⟩ },
  { id := "w548_vpcmpeqb_xxx", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %xmm1, %xmm0, %xmm0", bytes := "c5f974c1", instr := ⟨.vex (.vexbin .cmpeqb .x0 .x0 .x1), 4⟩ },
  { id := "w549_vpcmpeqb_xxx", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %xmm0, %xmm0, %xmm0", bytes := "c5f974c0", instr := ⟨.vex (.vexbin .cmpeqb .x0 .x0 .x0), 4⟩ },
  { id := "w550_vpcmpeqw_xxx", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %xmm2, %xmm2, %xmm0", bytes := "c5e975c2", instr := ⟨.vex (.vexbin .cmpeqw .x0 .x2 .x2), 4⟩ },
  { id := "w551_vpcmpeqw_xxx", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %xmm0, %xmm2, %xmm0", bytes := "c5e975c0", instr := ⟨.vex (.vexbin .cmpeqw .x0 .x2 .x0), 4⟩ },
  { id := "w552_vpcmpeqw_xxx", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %xmm1, %xmm0, %xmm0", bytes := "c5f975c1", instr := ⟨.vex (.vexbin .cmpeqw .x0 .x0 .x1), 4⟩ },
  { id := "w553_vpcmpeqw_xxx", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %xmm0, %xmm0, %xmm0", bytes := "c5f975c0", instr := ⟨.vex (.vexbin .cmpeqw .x0 .x0 .x0), 4⟩ },
  { id := "w554_vpcmpeqd_xxx", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %xmm2, %xmm2, %xmm0", bytes := "c5e976c2", instr := ⟨.vex (.vexbin .cmpeqd .x0 .x2 .x2), 4⟩ },
  { id := "w555_vpcmpeqd_xxx", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %xmm0, %xmm2, %xmm0", bytes := "c5e976c0", instr := ⟨.vex (.vexbin .cmpeqd .x0 .x2 .x0), 4⟩ },
  { id := "w556_vpcmpeqd_xxx", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %xmm1, %xmm0, %xmm0", bytes := "c5f976c1", instr := ⟨.vex (.vexbin .cmpeqd .x0 .x0 .x1), 4⟩ },
  { id := "w557_vpcmpeqd_xxx", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %xmm0, %xmm0, %xmm0", bytes := "c5f976c0", instr := ⟨.vex (.vexbin .cmpeqd .x0 .x0 .x0), 4⟩ },
  { id := "w558_vpcmpgtb_xxx", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm2, %xmm2, %xmm0", bytes := "c5e964c2", instr := ⟨.vex (.vexbin .cmpgtb .x0 .x2 .x2), 4⟩ },
  { id := "w559_vpcmpgtb_xxx", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm0, %xmm2, %xmm0", bytes := "c5e964c0", instr := ⟨.vex (.vexbin .cmpgtb .x0 .x2 .x0), 4⟩ } ]
def labVectors14 : List Vec := [
  { id := "w560_vpcmpgtb_xxx", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm1, %xmm0, %xmm0", bytes := "c5f964c1", instr := ⟨.vex (.vexbin .cmpgtb .x0 .x0 .x1), 4⟩ },
  { id := "w561_vpcmpgtb_xxx", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %xmm0, %xmm0, %xmm0", bytes := "c5f964c0", instr := ⟨.vex (.vexbin .cmpgtb .x0 .x0 .x0), 4⟩ },
  { id := "w562_vpcmpgtw_xxx", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %xmm2, %xmm2, %xmm0", bytes := "c5e965c2", instr := ⟨.vex (.vexbin .cmpgtw .x0 .x2 .x2), 4⟩ },
  { id := "w563_vpcmpgtw_xxx", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %xmm0, %xmm2, %xmm0", bytes := "c5e965c0", instr := ⟨.vex (.vexbin .cmpgtw .x0 .x2 .x0), 4⟩ },
  { id := "w564_vpcmpgtw_xxx", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %xmm1, %xmm0, %xmm0", bytes := "c5f965c1", instr := ⟨.vex (.vexbin .cmpgtw .x0 .x0 .x1), 4⟩ },
  { id := "w565_vpcmpgtw_xxx", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %xmm0, %xmm0, %xmm0", bytes := "c5f965c0", instr := ⟨.vex (.vexbin .cmpgtw .x0 .x0 .x0), 4⟩ },
  { id := "w566_vpcmpgtd_xxx", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %xmm2, %xmm2, %xmm0", bytes := "c5e966c2", instr := ⟨.vex (.vexbin .cmpgtd .x0 .x2 .x2), 4⟩ },
  { id := "w567_vpcmpgtd_xxx", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %xmm0, %xmm2, %xmm0", bytes := "c5e966c0", instr := ⟨.vex (.vexbin .cmpgtd .x0 .x2 .x0), 4⟩ },
  { id := "w568_vpcmpgtd_xxx", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %xmm1, %xmm0, %xmm0", bytes := "c5f966c1", instr := ⟨.vex (.vexbin .cmpgtd .x0 .x0 .x1), 4⟩ },
  { id := "w569_vpcmpgtd_xxx", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %xmm0, %xmm0, %xmm0", bytes := "c5f966c0", instr := ⟨.vex (.vexbin .cmpgtd .x0 .x0 .x0), 4⟩ },
  { id := "w570_vpcmpeqq_xxx", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %xmm2, %xmm2, %xmm0", bytes := "c4e26929c2", instr := ⟨.vex (.vexbin .cmpeqq .x0 .x2 .x2), 5⟩ },
  { id := "w571_vpcmpeqq_xxx", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %xmm0, %xmm2, %xmm0", bytes := "c4e26929c0", instr := ⟨.vex (.vexbin .cmpeqq .x0 .x2 .x0), 5⟩ },
  { id := "w572_vpcmpeqq_xxx", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %xmm1, %xmm0, %xmm0", bytes := "c4e27929c1", instr := ⟨.vex (.vexbin .cmpeqq .x0 .x0 .x1), 5⟩ },
  { id := "w573_vpcmpeqq_xxx", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %xmm0, %xmm0, %xmm0", bytes := "c4e27929c0", instr := ⟨.vex (.vexbin .cmpeqq .x0 .x0 .x0), 5⟩ },
  { id := "w574_vmovdqa_yy", mnemonic := "vmovdqa", asm := "vmovdqa %ymm0, %ymm0", bytes := "c5fd6fc0", instr := ⟨.vex (.vexmov256 .dqa .x0 .x0), 4⟩ },
  { id := "w575_vmovdqu_yy", mnemonic := "vmovdqu", asm := "vmovdqu %ymm0, %ymm0", bytes := "c5fe6fc0", instr := ⟨.vex (.vexmov256 .dqu .x0 .x0), 4⟩ },
  { id := "w576_vmovaps_yy", mnemonic := "vmovaps", asm := "vmovaps %ymm0, %ymm0", bytes := "c5fc28c0", instr := ⟨.vex (.vexmov256 .aps .x0 .x0), 4⟩ },
  { id := "w577_vmovups_yy", mnemonic := "vmovups", asm := "vmovups %ymm0, %ymm0", bytes := "c5fc10c0", instr := ⟨.vex (.vexmov256 .ups .x0 .x0), 4⟩ },
  { id := "w578_vmovapd_yy", mnemonic := "vmovapd", asm := "vmovapd %ymm0, %ymm0", bytes := "c5fd28c0", instr := ⟨.vex (.vexmov256 .apd .x0 .x0), 4⟩ },
  { id := "w579_vmovupd_yy", mnemonic := "vmovupd", asm := "vmovupd %ymm0, %ymm0", bytes := "c5fd10c0", instr := ⟨.vex (.vexmov256 .upd .x0 .x0), 4⟩ },
  { id := "w580_vmovddup_yy", mnemonic := "vmovddup", asm := "vmovddup %ymm0, %ymm0", bytes := "c5ff12c0", instr := ⟨.vex (.vexddup256 .x0 .x0), 4⟩ },
  { id := "w581_vpaddb_yyy", mnemonic := "vpaddb", asm := "vpaddb %ymm2, %ymm2, %ymm0", bytes := "c5edfcc2", instr := ⟨.vex (.vexbin256 .addb .x0 .x2 .x2), 4⟩ },
  { id := "w582_vpaddb_yyy", mnemonic := "vpaddb", asm := "vpaddb %ymm0, %ymm2, %ymm0", bytes := "c5edfcc0", instr := ⟨.vex (.vexbin256 .addb .x0 .x2 .x0), 4⟩ },
  { id := "w583_vpaddb_yyy", mnemonic := "vpaddb", asm := "vpaddb %ymm1, %ymm0, %ymm0", bytes := "c5fdfcc1", instr := ⟨.vex (.vexbin256 .addb .x0 .x0 .x1), 4⟩ },
  { id := "w584_vpaddb_yyy", mnemonic := "vpaddb", asm := "vpaddb %ymm0, %ymm0, %ymm0", bytes := "c5fdfcc0", instr := ⟨.vex (.vexbin256 .addb .x0 .x0 .x0), 4⟩ },
  { id := "w585_vpaddw_yyy", mnemonic := "vpaddw", asm := "vpaddw %ymm2, %ymm2, %ymm0", bytes := "c5edfdc2", instr := ⟨.vex (.vexbin256 .addw .x0 .x2 .x2), 4⟩ },
  { id := "w586_vpaddw_yyy", mnemonic := "vpaddw", asm := "vpaddw %ymm0, %ymm2, %ymm0", bytes := "c5edfdc0", instr := ⟨.vex (.vexbin256 .addw .x0 .x2 .x0), 4⟩ },
  { id := "w587_vpaddw_yyy", mnemonic := "vpaddw", asm := "vpaddw %ymm1, %ymm0, %ymm0", bytes := "c5fdfdc1", instr := ⟨.vex (.vexbin256 .addw .x0 .x0 .x1), 4⟩ },
  { id := "w588_vpaddw_yyy", mnemonic := "vpaddw", asm := "vpaddw %ymm0, %ymm0, %ymm0", bytes := "c5fdfdc0", instr := ⟨.vex (.vexbin256 .addw .x0 .x0 .x0), 4⟩ },
  { id := "w589_vpaddd_yyy", mnemonic := "vpaddd", asm := "vpaddd %ymm2, %ymm2, %ymm0", bytes := "c5edfec2", instr := ⟨.vex (.vexbin256 .addd .x0 .x2 .x2), 4⟩ },
  { id := "w590_vpaddd_yyy", mnemonic := "vpaddd", asm := "vpaddd %ymm0, %ymm2, %ymm0", bytes := "c5edfec0", instr := ⟨.vex (.vexbin256 .addd .x0 .x2 .x0), 4⟩ },
  { id := "w591_vpaddd_yyy", mnemonic := "vpaddd", asm := "vpaddd %ymm1, %ymm0, %ymm0", bytes := "c5fdfec1", instr := ⟨.vex (.vexbin256 .addd .x0 .x0 .x1), 4⟩ },
  { id := "w592_vpaddd_yyy", mnemonic := "vpaddd", asm := "vpaddd %ymm0, %ymm0, %ymm0", bytes := "c5fdfec0", instr := ⟨.vex (.vexbin256 .addd .x0 .x0 .x0), 4⟩ },
  { id := "w593_vpaddq_yyy", mnemonic := "vpaddq", asm := "vpaddq %ymm2, %ymm2, %ymm0", bytes := "c5edd4c2", instr := ⟨.vex (.vexbin256 .addq .x0 .x2 .x2), 4⟩ },
  { id := "w594_vpaddq_yyy", mnemonic := "vpaddq", asm := "vpaddq %ymm0, %ymm2, %ymm0", bytes := "c5edd4c0", instr := ⟨.vex (.vexbin256 .addq .x0 .x2 .x0), 4⟩ },
  { id := "w595_vpaddq_yyy", mnemonic := "vpaddq", asm := "vpaddq %ymm1, %ymm0, %ymm0", bytes := "c5fdd4c1", instr := ⟨.vex (.vexbin256 .addq .x0 .x0 .x1), 4⟩ },
  { id := "w596_vpaddq_yyy", mnemonic := "vpaddq", asm := "vpaddq %ymm0, %ymm0, %ymm0", bytes := "c5fdd4c0", instr := ⟨.vex (.vexbin256 .addq .x0 .x0 .x0), 4⟩ },
  { id := "w597_vpsubb_yyy", mnemonic := "vpsubb", asm := "vpsubb %ymm2, %ymm2, %ymm0", bytes := "c5edf8c2", instr := ⟨.vex (.vexbin256 .subb .x0 .x2 .x2), 4⟩ },
  { id := "w598_vpsubb_yyy", mnemonic := "vpsubb", asm := "vpsubb %ymm0, %ymm2, %ymm0", bytes := "c5edf8c0", instr := ⟨.vex (.vexbin256 .subb .x0 .x2 .x0), 4⟩ },
  { id := "w599_vpsubb_yyy", mnemonic := "vpsubb", asm := "vpsubb %ymm1, %ymm0, %ymm0", bytes := "c5fdf8c1", instr := ⟨.vex (.vexbin256 .subb .x0 .x0 .x1), 4⟩ } ]
def labVectors15 : List Vec := [
  { id := "w600_vpsubb_yyy", mnemonic := "vpsubb", asm := "vpsubb %ymm0, %ymm0, %ymm0", bytes := "c5fdf8c0", instr := ⟨.vex (.vexbin256 .subb .x0 .x0 .x0), 4⟩ },
  { id := "w601_vpsubw_yyy", mnemonic := "vpsubw", asm := "vpsubw %ymm2, %ymm2, %ymm0", bytes := "c5edf9c2", instr := ⟨.vex (.vexbin256 .subw .x0 .x2 .x2), 4⟩ },
  { id := "w602_vpsubw_yyy", mnemonic := "vpsubw", asm := "vpsubw %ymm0, %ymm2, %ymm0", bytes := "c5edf9c0", instr := ⟨.vex (.vexbin256 .subw .x0 .x2 .x0), 4⟩ },
  { id := "w603_vpsubw_yyy", mnemonic := "vpsubw", asm := "vpsubw %ymm1, %ymm0, %ymm0", bytes := "c5fdf9c1", instr := ⟨.vex (.vexbin256 .subw .x0 .x0 .x1), 4⟩ },
  { id := "w604_vpsubw_yyy", mnemonic := "vpsubw", asm := "vpsubw %ymm0, %ymm0, %ymm0", bytes := "c5fdf9c0", instr := ⟨.vex (.vexbin256 .subw .x0 .x0 .x0), 4⟩ },
  { id := "w605_vpsubd_yyy", mnemonic := "vpsubd", asm := "vpsubd %ymm2, %ymm2, %ymm0", bytes := "c5edfac2", instr := ⟨.vex (.vexbin256 .subd .x0 .x2 .x2), 4⟩ },
  { id := "w606_vpsubd_yyy", mnemonic := "vpsubd", asm := "vpsubd %ymm0, %ymm2, %ymm0", bytes := "c5edfac0", instr := ⟨.vex (.vexbin256 .subd .x0 .x2 .x0), 4⟩ },
  { id := "w607_vpsubd_yyy", mnemonic := "vpsubd", asm := "vpsubd %ymm1, %ymm0, %ymm0", bytes := "c5fdfac1", instr := ⟨.vex (.vexbin256 .subd .x0 .x0 .x1), 4⟩ },
  { id := "w608_vpsubd_yyy", mnemonic := "vpsubd", asm := "vpsubd %ymm0, %ymm0, %ymm0", bytes := "c5fdfac0", instr := ⟨.vex (.vexbin256 .subd .x0 .x0 .x0), 4⟩ },
  { id := "w609_vpsubq_yyy", mnemonic := "vpsubq", asm := "vpsubq %ymm2, %ymm2, %ymm0", bytes := "c5edfbc2", instr := ⟨.vex (.vexbin256 .subq .x0 .x2 .x2), 4⟩ },
  { id := "w610_vpsubq_yyy", mnemonic := "vpsubq", asm := "vpsubq %ymm0, %ymm2, %ymm0", bytes := "c5edfbc0", instr := ⟨.vex (.vexbin256 .subq .x0 .x2 .x0), 4⟩ },
  { id := "w611_vpsubq_yyy", mnemonic := "vpsubq", asm := "vpsubq %ymm1, %ymm0, %ymm0", bytes := "c5fdfbc1", instr := ⟨.vex (.vexbin256 .subq .x0 .x0 .x1), 4⟩ },
  { id := "w612_vpsubq_yyy", mnemonic := "vpsubq", asm := "vpsubq %ymm0, %ymm0, %ymm0", bytes := "c5fdfbc0", instr := ⟨.vex (.vexbin256 .subq .x0 .x0 .x0), 4⟩ },
  { id := "w613_vpand_yyy", mnemonic := "vpand", asm := "vpand %ymm2, %ymm2, %ymm0", bytes := "c5eddbc2", instr := ⟨.vex (.vexbin256 .and .x0 .x2 .x2), 4⟩ },
  { id := "w614_vpand_yyy", mnemonic := "vpand", asm := "vpand %ymm0, %ymm2, %ymm0", bytes := "c5eddbc0", instr := ⟨.vex (.vexbin256 .and .x0 .x2 .x0), 4⟩ },
  { id := "w615_vpand_yyy", mnemonic := "vpand", asm := "vpand %ymm1, %ymm0, %ymm0", bytes := "c5fddbc1", instr := ⟨.vex (.vexbin256 .and .x0 .x0 .x1), 4⟩ },
  { id := "w616_vpand_yyy", mnemonic := "vpand", asm := "vpand %ymm0, %ymm0, %ymm0", bytes := "c5fddbc0", instr := ⟨.vex (.vexbin256 .and .x0 .x0 .x0), 4⟩ },
  { id := "w617_vpandn_yyy", mnemonic := "vpandn", asm := "vpandn %ymm2, %ymm2, %ymm0", bytes := "c5eddfc2", instr := ⟨.vex (.vexbin256 .andn .x0 .x2 .x2), 4⟩ },
  { id := "w618_vpandn_yyy", mnemonic := "vpandn", asm := "vpandn %ymm0, %ymm2, %ymm0", bytes := "c5eddfc0", instr := ⟨.vex (.vexbin256 .andn .x0 .x2 .x0), 4⟩ },
  { id := "w619_vpandn_yyy", mnemonic := "vpandn", asm := "vpandn %ymm1, %ymm0, %ymm0", bytes := "c5fddfc1", instr := ⟨.vex (.vexbin256 .andn .x0 .x0 .x1), 4⟩ },
  { id := "w620_vpandn_yyy", mnemonic := "vpandn", asm := "vpandn %ymm0, %ymm0, %ymm0", bytes := "c5fddfc0", instr := ⟨.vex (.vexbin256 .andn .x0 .x0 .x0), 4⟩ },
  { id := "w621_vpor_yyy", mnemonic := "vpor", asm := "vpor %ymm2, %ymm2, %ymm0", bytes := "c5edebc2", instr := ⟨.vex (.vexbin256 .or .x0 .x2 .x2), 4⟩ },
  { id := "w622_vpor_yyy", mnemonic := "vpor", asm := "vpor %ymm0, %ymm2, %ymm0", bytes := "c5edebc0", instr := ⟨.vex (.vexbin256 .or .x0 .x2 .x0), 4⟩ },
  { id := "w623_vpor_yyy", mnemonic := "vpor", asm := "vpor %ymm1, %ymm0, %ymm0", bytes := "c5fdebc1", instr := ⟨.vex (.vexbin256 .or .x0 .x0 .x1), 4⟩ },
  { id := "w624_vpor_yyy", mnemonic := "vpor", asm := "vpor %ymm0, %ymm0, %ymm0", bytes := "c5fdebc0", instr := ⟨.vex (.vexbin256 .or .x0 .x0 .x0), 4⟩ },
  { id := "w625_vpxor_yyy", mnemonic := "vpxor", asm := "vpxor %ymm2, %ymm2, %ymm0", bytes := "c5edefc2", instr := ⟨.vex (.vexbin256 .xor .x0 .x2 .x2), 4⟩ },
  { id := "w626_vpxor_yyy", mnemonic := "vpxor", asm := "vpxor %ymm0, %ymm2, %ymm0", bytes := "c5edefc0", instr := ⟨.vex (.vexbin256 .xor .x0 .x2 .x0), 4⟩ },
  { id := "w627_vpxor_yyy", mnemonic := "vpxor", asm := "vpxor %ymm1, %ymm0, %ymm0", bytes := "c5fdefc1", instr := ⟨.vex (.vexbin256 .xor .x0 .x0 .x1), 4⟩ },
  { id := "w628_vpxor_yyy", mnemonic := "vpxor", asm := "vpxor %ymm0, %ymm0, %ymm0", bytes := "c5fdefc0", instr := ⟨.vex (.vexbin256 .xor .x0 .x0 .x0), 4⟩ },
  { id := "w629_vandps_yyy", mnemonic := "vandps", asm := "vandps %ymm2, %ymm2, %ymm0", bytes := "c5ec54c2", instr := ⟨.vex (.vexbin256 .andps .x0 .x2 .x2), 4⟩ },
  { id := "w630_vandps_yyy", mnemonic := "vandps", asm := "vandps %ymm0, %ymm2, %ymm0", bytes := "c5ec54c0", instr := ⟨.vex (.vexbin256 .andps .x0 .x2 .x0), 4⟩ },
  { id := "w631_vandps_yyy", mnemonic := "vandps", asm := "vandps %ymm1, %ymm0, %ymm0", bytes := "c5fc54c1", instr := ⟨.vex (.vexbin256 .andps .x0 .x0 .x1), 4⟩ },
  { id := "w632_vandps_yyy", mnemonic := "vandps", asm := "vandps %ymm0, %ymm0, %ymm0", bytes := "c5fc54c0", instr := ⟨.vex (.vexbin256 .andps .x0 .x0 .x0), 4⟩ },
  { id := "w633_vandpd_yyy", mnemonic := "vandpd", asm := "vandpd %ymm2, %ymm2, %ymm0", bytes := "c5ed54c2", instr := ⟨.vex (.vexbin256 .andpd .x0 .x2 .x2), 4⟩ },
  { id := "w634_vandpd_yyy", mnemonic := "vandpd", asm := "vandpd %ymm0, %ymm2, %ymm0", bytes := "c5ed54c0", instr := ⟨.vex (.vexbin256 .andpd .x0 .x2 .x0), 4⟩ },
  { id := "w635_vandpd_yyy", mnemonic := "vandpd", asm := "vandpd %ymm1, %ymm0, %ymm0", bytes := "c5fd54c1", instr := ⟨.vex (.vexbin256 .andpd .x0 .x0 .x1), 4⟩ },
  { id := "w636_vandpd_yyy", mnemonic := "vandpd", asm := "vandpd %ymm0, %ymm0, %ymm0", bytes := "c5fd54c0", instr := ⟨.vex (.vexbin256 .andpd .x0 .x0 .x0), 4⟩ },
  { id := "w637_vandnps_yyy", mnemonic := "vandnps", asm := "vandnps %ymm2, %ymm2, %ymm0", bytes := "c5ec55c2", instr := ⟨.vex (.vexbin256 .andnps .x0 .x2 .x2), 4⟩ },
  { id := "w638_vandnps_yyy", mnemonic := "vandnps", asm := "vandnps %ymm0, %ymm2, %ymm0", bytes := "c5ec55c0", instr := ⟨.vex (.vexbin256 .andnps .x0 .x2 .x0), 4⟩ },
  { id := "w639_vandnps_yyy", mnemonic := "vandnps", asm := "vandnps %ymm1, %ymm0, %ymm0", bytes := "c5fc55c1", instr := ⟨.vex (.vexbin256 .andnps .x0 .x0 .x1), 4⟩ } ]
def labVectors16 : List Vec := [
  { id := "w640_vandnps_yyy", mnemonic := "vandnps", asm := "vandnps %ymm0, %ymm0, %ymm0", bytes := "c5fc55c0", instr := ⟨.vex (.vexbin256 .andnps .x0 .x0 .x0), 4⟩ },
  { id := "w641_vandnpd_yyy", mnemonic := "vandnpd", asm := "vandnpd %ymm2, %ymm2, %ymm0", bytes := "c5ed55c2", instr := ⟨.vex (.vexbin256 .andnpd .x0 .x2 .x2), 4⟩ },
  { id := "w642_vandnpd_yyy", mnemonic := "vandnpd", asm := "vandnpd %ymm0, %ymm2, %ymm0", bytes := "c5ed55c0", instr := ⟨.vex (.vexbin256 .andnpd .x0 .x2 .x0), 4⟩ },
  { id := "w643_vandnpd_yyy", mnemonic := "vandnpd", asm := "vandnpd %ymm1, %ymm0, %ymm0", bytes := "c5fd55c1", instr := ⟨.vex (.vexbin256 .andnpd .x0 .x0 .x1), 4⟩ },
  { id := "w644_vandnpd_yyy", mnemonic := "vandnpd", asm := "vandnpd %ymm0, %ymm0, %ymm0", bytes := "c5fd55c0", instr := ⟨.vex (.vexbin256 .andnpd .x0 .x0 .x0), 4⟩ },
  { id := "w645_vorps_yyy", mnemonic := "vorps", asm := "vorps %ymm2, %ymm2, %ymm0", bytes := "c5ec56c2", instr := ⟨.vex (.vexbin256 .orps .x0 .x2 .x2), 4⟩ },
  { id := "w646_vorps_yyy", mnemonic := "vorps", asm := "vorps %ymm0, %ymm2, %ymm0", bytes := "c5ec56c0", instr := ⟨.vex (.vexbin256 .orps .x0 .x2 .x0), 4⟩ },
  { id := "w647_vorps_yyy", mnemonic := "vorps", asm := "vorps %ymm1, %ymm0, %ymm0", bytes := "c5fc56c1", instr := ⟨.vex (.vexbin256 .orps .x0 .x0 .x1), 4⟩ },
  { id := "w648_vorps_yyy", mnemonic := "vorps", asm := "vorps %ymm0, %ymm0, %ymm0", bytes := "c5fc56c0", instr := ⟨.vex (.vexbin256 .orps .x0 .x0 .x0), 4⟩ },
  { id := "w649_vorpd_yyy", mnemonic := "vorpd", asm := "vorpd %ymm2, %ymm2, %ymm0", bytes := "c5ed56c2", instr := ⟨.vex (.vexbin256 .orpd .x0 .x2 .x2), 4⟩ },
  { id := "w650_vorpd_yyy", mnemonic := "vorpd", asm := "vorpd %ymm0, %ymm2, %ymm0", bytes := "c5ed56c0", instr := ⟨.vex (.vexbin256 .orpd .x0 .x2 .x0), 4⟩ },
  { id := "w651_vorpd_yyy", mnemonic := "vorpd", asm := "vorpd %ymm1, %ymm0, %ymm0", bytes := "c5fd56c1", instr := ⟨.vex (.vexbin256 .orpd .x0 .x0 .x1), 4⟩ },
  { id := "w652_vorpd_yyy", mnemonic := "vorpd", asm := "vorpd %ymm0, %ymm0, %ymm0", bytes := "c5fd56c0", instr := ⟨.vex (.vexbin256 .orpd .x0 .x0 .x0), 4⟩ },
  { id := "w653_vxorps_yyy", mnemonic := "vxorps", asm := "vxorps %ymm2, %ymm2, %ymm0", bytes := "c5ec57c2", instr := ⟨.vex (.vexbin256 .xorps .x0 .x2 .x2), 4⟩ },
  { id := "w654_vxorps_yyy", mnemonic := "vxorps", asm := "vxorps %ymm0, %ymm2, %ymm0", bytes := "c5ec57c0", instr := ⟨.vex (.vexbin256 .xorps .x0 .x2 .x0), 4⟩ },
  { id := "w655_vxorps_yyy", mnemonic := "vxorps", asm := "vxorps %ymm1, %ymm0, %ymm0", bytes := "c5fc57c1", instr := ⟨.vex (.vexbin256 .xorps .x0 .x0 .x1), 4⟩ },
  { id := "w656_vxorps_yyy", mnemonic := "vxorps", asm := "vxorps %ymm0, %ymm0, %ymm0", bytes := "c5fc57c0", instr := ⟨.vex (.vexbin256 .xorps .x0 .x0 .x0), 4⟩ },
  { id := "w657_vxorpd_yyy", mnemonic := "vxorpd", asm := "vxorpd %ymm2, %ymm2, %ymm0", bytes := "c5ed57c2", instr := ⟨.vex (.vexbin256 .xorpd .x0 .x2 .x2), 4⟩ },
  { id := "w658_vxorpd_yyy", mnemonic := "vxorpd", asm := "vxorpd %ymm0, %ymm2, %ymm0", bytes := "c5ed57c0", instr := ⟨.vex (.vexbin256 .xorpd .x0 .x2 .x0), 4⟩ },
  { id := "w659_vxorpd_yyy", mnemonic := "vxorpd", asm := "vxorpd %ymm1, %ymm0, %ymm0", bytes := "c5fd57c1", instr := ⟨.vex (.vexbin256 .xorpd .x0 .x0 .x1), 4⟩ },
  { id := "w660_vxorpd_yyy", mnemonic := "vxorpd", asm := "vxorpd %ymm0, %ymm0, %ymm0", bytes := "c5fd57c0", instr := ⟨.vex (.vexbin256 .xorpd .x0 .x0 .x0), 4⟩ },
  { id := "w661_vpcmpeqb_yyy", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %ymm2, %ymm2, %ymm0", bytes := "c5ed74c2", instr := ⟨.vex (.vexbin256 .cmpeqb .x0 .x2 .x2), 4⟩ },
  { id := "w662_vpcmpeqb_yyy", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %ymm0, %ymm2, %ymm0", bytes := "c5ed74c0", instr := ⟨.vex (.vexbin256 .cmpeqb .x0 .x2 .x0), 4⟩ },
  { id := "w663_vpcmpeqb_yyy", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %ymm1, %ymm0, %ymm0", bytes := "c5fd74c1", instr := ⟨.vex (.vexbin256 .cmpeqb .x0 .x0 .x1), 4⟩ },
  { id := "w664_vpcmpeqb_yyy", mnemonic := "vpcmpeqb", asm := "vpcmpeqb %ymm0, %ymm0, %ymm0", bytes := "c5fd74c0", instr := ⟨.vex (.vexbin256 .cmpeqb .x0 .x0 .x0), 4⟩ },
  { id := "w665_vpcmpeqw_yyy", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %ymm2, %ymm2, %ymm0", bytes := "c5ed75c2", instr := ⟨.vex (.vexbin256 .cmpeqw .x0 .x2 .x2), 4⟩ },
  { id := "w666_vpcmpeqw_yyy", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %ymm0, %ymm2, %ymm0", bytes := "c5ed75c0", instr := ⟨.vex (.vexbin256 .cmpeqw .x0 .x2 .x0), 4⟩ },
  { id := "w667_vpcmpeqw_yyy", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %ymm1, %ymm0, %ymm0", bytes := "c5fd75c1", instr := ⟨.vex (.vexbin256 .cmpeqw .x0 .x0 .x1), 4⟩ },
  { id := "w668_vpcmpeqw_yyy", mnemonic := "vpcmpeqw", asm := "vpcmpeqw %ymm0, %ymm0, %ymm0", bytes := "c5fd75c0", instr := ⟨.vex (.vexbin256 .cmpeqw .x0 .x0 .x0), 4⟩ },
  { id := "w669_vpcmpeqd_yyy", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %ymm2, %ymm2, %ymm0", bytes := "c5ed76c2", instr := ⟨.vex (.vexbin256 .cmpeqd .x0 .x2 .x2), 4⟩ },
  { id := "w670_vpcmpeqd_yyy", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %ymm0, %ymm2, %ymm0", bytes := "c5ed76c0", instr := ⟨.vex (.vexbin256 .cmpeqd .x0 .x2 .x0), 4⟩ },
  { id := "w671_vpcmpeqd_yyy", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %ymm1, %ymm0, %ymm0", bytes := "c5fd76c1", instr := ⟨.vex (.vexbin256 .cmpeqd .x0 .x0 .x1), 4⟩ },
  { id := "w672_vpcmpeqd_yyy", mnemonic := "vpcmpeqd", asm := "vpcmpeqd %ymm0, %ymm0, %ymm0", bytes := "c5fd76c0", instr := ⟨.vex (.vexbin256 .cmpeqd .x0 .x0 .x0), 4⟩ },
  { id := "w673_vpcmpgtb_yyy", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm2, %ymm2, %ymm0", bytes := "c5ed64c2", instr := ⟨.vex (.vexbin256 .cmpgtb .x0 .x2 .x2), 4⟩ },
  { id := "w674_vpcmpgtb_yyy", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm0, %ymm2, %ymm0", bytes := "c5ed64c0", instr := ⟨.vex (.vexbin256 .cmpgtb .x0 .x2 .x0), 4⟩ },
  { id := "w675_vpcmpgtb_yyy", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm1, %ymm0, %ymm0", bytes := "c5fd64c1", instr := ⟨.vex (.vexbin256 .cmpgtb .x0 .x0 .x1), 4⟩ },
  { id := "w676_vpcmpgtb_yyy", mnemonic := "vpcmpgtb", asm := "vpcmpgtb %ymm0, %ymm0, %ymm0", bytes := "c5fd64c0", instr := ⟨.vex (.vexbin256 .cmpgtb .x0 .x0 .x0), 4⟩ },
  { id := "w677_vpcmpgtw_yyy", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %ymm2, %ymm2, %ymm0", bytes := "c5ed65c2", instr := ⟨.vex (.vexbin256 .cmpgtw .x0 .x2 .x2), 4⟩ },
  { id := "w678_vpcmpgtw_yyy", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %ymm0, %ymm2, %ymm0", bytes := "c5ed65c0", instr := ⟨.vex (.vexbin256 .cmpgtw .x0 .x2 .x0), 4⟩ },
  { id := "w679_vpcmpgtw_yyy", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %ymm1, %ymm0, %ymm0", bytes := "c5fd65c1", instr := ⟨.vex (.vexbin256 .cmpgtw .x0 .x0 .x1), 4⟩ } ]
def labVectors17 : List Vec := [
  { id := "w680_vpcmpgtw_yyy", mnemonic := "vpcmpgtw", asm := "vpcmpgtw %ymm0, %ymm0, %ymm0", bytes := "c5fd65c0", instr := ⟨.vex (.vexbin256 .cmpgtw .x0 .x0 .x0), 4⟩ },
  { id := "w681_vpcmpgtd_yyy", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %ymm2, %ymm2, %ymm0", bytes := "c5ed66c2", instr := ⟨.vex (.vexbin256 .cmpgtd .x0 .x2 .x2), 4⟩ },
  { id := "w682_vpcmpgtd_yyy", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %ymm0, %ymm2, %ymm0", bytes := "c5ed66c0", instr := ⟨.vex (.vexbin256 .cmpgtd .x0 .x2 .x0), 4⟩ },
  { id := "w683_vpcmpgtd_yyy", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %ymm1, %ymm0, %ymm0", bytes := "c5fd66c1", instr := ⟨.vex (.vexbin256 .cmpgtd .x0 .x0 .x1), 4⟩ },
  { id := "w684_vpcmpgtd_yyy", mnemonic := "vpcmpgtd", asm := "vpcmpgtd %ymm0, %ymm0, %ymm0", bytes := "c5fd66c0", instr := ⟨.vex (.vexbin256 .cmpgtd .x0 .x0 .x0), 4⟩ },
  { id := "w685_vpcmpeqq_yyy", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm2, %ymm2, %ymm0", bytes := "c4e26d29c2", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x2 .x2), 5⟩ },
  { id := "w686_vpcmpeqq_yyy", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm0, %ymm2, %ymm0", bytes := "c4e26d29c0", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x2 .x0), 5⟩ },
  { id := "w687_vpcmpeqq_yyy", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm1, %ymm0, %ymm0", bytes := "c4e27d29c1", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x0 .x1), 5⟩ },
  { id := "w688_vpcmpeqq_yyy", mnemonic := "vpcmpeqq", asm := "vpcmpeqq %ymm0, %ymm0, %ymm0", bytes := "c4e27d29c0", instr := ⟨.vex (.vexbin256 .cmpeqq .x0 .x0 .x0), 5⟩ },
  { id := "w689_mmx_pmullw_rr", mnemonic := "pmullw", asm := "pmullw %mm0, %mm0", bytes := "0fd5c0", instr := ⟨.mmbin .mullw .m0 .m0, 3⟩ },
  { id := "w690_mmx_pmulhw_rr", mnemonic := "pmulhw", asm := "pmulhw %mm0, %mm0", bytes := "0fe5c0", instr := ⟨.mmbin .mulhw .m0 .m0, 3⟩ },
  { id := "w691_mmx_paddsw_rr", mnemonic := "paddsw", asm := "paddsw %mm0, %mm0", bytes := "0fedc0", instr := ⟨.mmbin .addsw .m0 .m0, 3⟩ },
  { id := "w692_mmx_psubsw_rr", mnemonic := "psubsw", asm := "psubsw %mm0, %mm0", bytes := "0fe9c0", instr := ⟨.mmbin .subsw .m0 .m0, 3⟩ },
  { id := "w693_mmx_psubusb_rr", mnemonic := "psubusb", asm := "psubusb %mm0, %mm0", bytes := "0fd8c0", instr := ⟨.mmbin .subusb .m0 .m0, 3⟩ },
  { id := "w694_mmx_psubusw_rr", mnemonic := "psubusw", asm := "psubusw %mm0, %mm0", bytes := "0fd9c0", instr := ⟨.mmbin .subusw .m0 .m0, 3⟩ },
  { id := "w695_mmx_pmaddwd_rr", mnemonic := "pmaddwd", asm := "pmaddwd %mm0, %mm0", bytes := "0ff5c0", instr := ⟨.mmbin .maddwd .m0 .m0, 3⟩ },
  { id := "w696_mmx_packssdw_rr", mnemonic := "packssdw", asm := "packssdw %mm0, %mm0", bytes := "0f6bc0", instr := ⟨.mmbin .packssdw .m0 .m0, 3⟩ },
  { id := "w697_mmx_packsswb_rr", mnemonic := "packsswb", asm := "packsswb %mm0, %mm0", bytes := "0f63c0", instr := ⟨.mmbin .packsswb .m0 .m0, 3⟩ },
  { id := "w698_mmx_paddusb_rr", mnemonic := "paddusb", asm := "paddusb %mm0, %mm0", bytes := "0fdcc0", instr := ⟨.mmbin .addusb .m0 .m0, 3⟩ },
  { id := "w699_mmx_paddusw_rr", mnemonic := "paddusw", asm := "paddusw %mm0, %mm0", bytes := "0fddc0", instr := ⟨.mmbin .addusw .m0 .m0, 3⟩ },
  { id := "w700_mmx_paddsb_rr", mnemonic := "paddsb", asm := "paddsb %mm0, %mm0", bytes := "0fecc0", instr := ⟨.mmbin .addsb .m0 .m0, 3⟩ },
  { id := "w701_mmx_psubsb_rr", mnemonic := "psubsb", asm := "psubsb %mm0, %mm0", bytes := "0fe8c0", instr := ⟨.mmbin .subsb .m0 .m0, 3⟩ } ]
def allVectors : List Vec := labVectors0 ++ labVectors1 ++ labVectors2 ++ labVectors3 ++ labVectors4 ++ labVectors5 ++ labVectors6 ++ labVectors7 ++ labVectors8 ++ labVectors9 ++ labVectors10 ++ labVectors11 ++ labVectors12 ++ labVectors13 ++ labVectors14 ++ labVectors15 ++ labVectors16 ++ labVectors17

/-! ## Pre-states: adversarial first, then pseudo-random

The adversarial list is not "interesting numbers" — every entry is a boundary
some flag rule turns on: the signed/unsigned boundary at each width, all-ones,
the alternating patterns that make PF and AF discriminate, and zero. -/

def adversarial : List (BitVec 64) :=
  [ 0, 1, 2, 0x0F, 0x10, 0x7F, 0x80, 0xFF
  , 0x7FFF, 0x8000, 0xFFFF
  , 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000
  , 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF
  , 0xAAAAAAAAAAAAAAAA, 0x5555555555555555 ]

/-- xorshift64: a deterministic stream, so a run is reproducible from its seed
alone and a disagreement can be replayed without shipping the vector file. -/
def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def randStream (seed : UInt64) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 =>
    let s := xorshift seed
    BitVec.ofNat 64 s.toNat :: randStream s n

/-- The stack and data windows every vector observes.  Each is wider than any
operand span the vectors use, so a store that ran off the end of its span shows
as a difference in the MARGIN rather than not at all. -/
def windows : List Window :=
  -- ⭐ P1 BATCH 15 WIDENED THE DATA WINDOW FROM 32 BYTES TO 64, and every one of
  -- the original 32 kept its address, its contents and its meaning.  The string
  -- group is the first in this model whose operands MOVE, so RSI and RDI need a
  -- full operation plus a margin in BOTH directions inside watched memory.
  --
  -- ⛔ THE ALTERNATIVE WAS NOT "A SMALLER WINDOW", IT WAS AN UNTESTED DF CASE.
  -- Off the end of a window, our `Mem` reads 0 for an unwritten byte and the
  -- ACL2 driver renders an unmapped read as `00` — so a pointer that decremented
  -- when it should have incremented would have the two models AGREEING ON
  -- ZEROES.  A backward step landing outside the watched bytes is not a weak
  -- test, it is a test that passes by construction.
  --
  -- ⚠️ Widening rather than adding a THIRD window is what keeps the cost at
  -- +32 bytes a case instead of +48 or more, and keeps one window constant on
  -- each side of the oracle boundary instead of two.
  [ { base := 0x1fe0, len := 64 }   -- data: rsi = 0x1fe8, rbx = 0x2000, rdi = 0x2010
  , { base := 0x7fe0, len := 48 } ] -- stack: rsp = 0x8000, margin below and above

/-- ⭐ THE WATCHED WINDOWS' BACKGROUND PATTERN, BUILT ONCE.

A known, non-uniform pattern in the data window so a wrong load is visible, and
a known pattern under the stack pointer so `pop` has something to find.  It is
the SAME eighty bytes in every pre-state, and it used to be built inside
`mkPre` — eighty map insertions per state, 5 920 per evaluation of
`preStates`, re-done by every `decide` in `Tests/Coverage.lean` that mentions
the pre-state set.

Hoisting it to a closed constant is not a style preference: it is the half of
batch 9's scaling finding that the measurement in `Tests/Coverage.lean`'s
header leaves over.  Nothing about the pre-states changes — the bytes are
identical and every existing assertion about the window and its margin still
holds, which is what says the change is a factoring and not a weakening. -/
def baseMem : Mem :=
  let m := (List.range 32).foldl
    (fun m i => m.write (0x1ff0 + BitVec.ofNat 64 i) (BitVec.ofNat 8 (0xA0 + i))) Mem.empty
  -- ⭐ P1 BATCH 15: THE TWO NEW FLANKS GET THEIR OWN PATTERNS RATHER THAN A
  -- RE-BASED `0xA0 + i`.  Re-basing the existing run at 0x1fe0 would have been
  -- the obvious edit and would have moved every byte of the old window: 0x1ff0
  -- would then read 0xB0, and `memory_window_margin_is_fixed` — which asserts
  -- 0xA0 there — would have failed, along with every anchor and differential
  -- result that depends on the data window's contents.
  --
  -- ⇒ Three disjoint runs (0x60.., 0xA0.., 0xE0..) instead of one, so the
  -- widening is PURELY ADDITIVE: all 64 bytes are still distinct, so a load
  -- from the wrong address is still visible, and not one previously-existing
  -- byte changed.  Batch 11 did the same thing when it made DF bit 6 of the
  -- flag seed rather than renumbering the six below it.
  let m := (List.range 16).foldl
    (fun m i => m.write (0x1fe0 + BitVec.ofNat 64 i) (BitVec.ofNat 8 (0x60 + i))) m
  let m := (List.range 16).foldl
    (fun m i => m.write (0x2010 + BitVec.ofNat 64 i) (BitVec.ofNat 8 (0xE0 + i))) m
  (List.range 48).foldl
    (fun m i => m.write (0x7fe0 + BitVec.ofNat 64 i) (BitVec.ofNat 8 (0x10 + i))) m

/-- ⭐ THE XMM PATTERN, BUILT FROM THE SWEPT VALUES.  See the note at its use
site in `mkPre` for why all-zero would have been the worst choice available. -/
def xmmPattern (a c : BitVec 64) : Xmms :=
  XmmReg.all.foldl (fun xs r =>
    let i : BitVec 64 := BitVec.ofNat 64 r.index.val
    let hi : BitVec 64 := a + i
    let lo : BitVec 64 := c ^^^ (i * 0x1111111111111111)
    xs.set r ((hi.setWidth 128) <<< 64 ||| lo.setWidth 128)) {}

/-- ⭐⭐ THE MMX PATTERN (row 77 step b, D401), built from the swept values like `xmmPattern`
and for its reason: eight zero registers on both sides would agree with a model that read the
wrong register, a constant, or nothing. `mmI = ~~~c + I * 0x0101010101010101`, so no two
registers are equal, each moves with the pre-state, and none equals an XMM half (those are
`a + i` and `c XOR (i * 0x1111…)`), so a model that read an XMM register for an MM one differs.
The tag word is 0xFFFF (all empty, the state a process starts in) and TOP sweeps with the flag
seed, because every MMX form writes TOP := 0 and a TOP that was already 0 would hide a model
that forgot to. -/
def mmxPattern (c : BitVec 64) (fseed : Nat) : Mmxs :=
  let r (i : Nat) : BitVec 64 := ~~~c + BitVec.ofNat 64 i * 0x0101010101010101
  { mm0 := r 0, mm1 := r 1, mm2 := r 2, mm3 := r 3, mm4 := r 4, mm5 := r 5, mm6 := r 6, mm7 := r 7
    fpTag := 0xFFFF, fpTop := BitVec.ofNat 3 (fseed % 8) }

/-- A pre-state built from two operand values and a flag seed.  RBX and RSP are
fixed so the memory windows mean the same thing in every vector; RAX/RCX carry
the values under test. -/
def mkPre (a c : BitVec 64) (fseed : Nat) : Cpu :=
  let f : Flags :=
    { cf := fseed % 2 == 1, pf := fseed / 2 % 2 == 1, af := fseed / 4 % 2 == 1
    , zf := fseed / 8 % 2 == 1, sf := fseed / 16 % 2 == 1, of := fseed / 32 % 2 == 1
    -- ⭐ DF JOINED THE SWEEP IN P1 BATCH 10, AS BIT 6, AND THE BIT POSITION IS
    -- WHY NOTHING ELSE MOVED.  Every pre-existing call site passes a seed below
    -- 64 (0, 1, 5, 63, and the random tail's index i < 8), so all seventy-four
    -- original pre-states keep `df := false` and every existing case is
    -- byte-identical.  The states that actually SET it are `dfStates` below.
    , df := fseed / 64 % 2 == 1 }
  let mem := baseMem
  -- ⭐ AND THE MEMORY OPERAND ITSELF SWEEPS, added by P1 BATCH 3.  The eight
  -- bytes at RBX — the span every memory-operand vector addresses — carry `c`,
  -- the same value RCX carries, so `cmpq %rax, (%rbx)` sweeps exactly as
  -- `cmpq %rcx, %rax` does and a memory operand is a full peer of a register
  -- one in the adversarial sweep.
  --
  -- ⛔ WITHOUT THIS THE WINDOW WAS A CONSTANT IN ALL 74 PRE-STATES, and that is
  -- a finding about batches 1 and 2, not only about this one: every `_rm_`
  -- form they shipped read the SAME source value 74 times over.  Those runs
  -- were green and their green was real, but a form whose source operand never
  -- moves is one test reported as seventy-four.  See docs/DECISIONS.md D14.
  --
  -- The MARGIN keeps its 0xA0+i pattern on both sides, so a store or load that
  -- ran off the end of its span still shows up as a difference outside it.
  let mem := mem.writeSize .q 0x2000 c
  -- ⭐ P1 BATCH 15: THE STRING OPERANDS SWEEP TOO, and they must be a THIRD and
  -- FOURTH value rather than reusing `a` and `c`, because of what each of the
  -- five forms would otherwise become.
  --
  -- ⛔ WITH `[RSI] = a` THE WHOLE OF `lods` IS A NO-OP: it loads RAX from RSI,
  -- RAX already holds `a`, and a model that did not write the accumulator at
  -- all would agree with this one in every state.  With `[RDI] = a` the same
  -- is true of `stos`.  The trap is D14's ("a form whose source operand never
  -- moves is one test reported as seventy-four") in its sharper form: here the
  -- operand DOES sweep, and the form is still untested, because it sweeps in
  -- lockstep with the register it is compared against.
  --
  -- So: `[RSI] = c` and `[RDI] = a XOR c`.  Then `lods` moves RAX except on the
  -- diagonal, `stos` moves memory except where `c = 0`, `movs` moves it except
  -- where `a = 0` — and, deliberately, the two comparisons still reach ZF:
  -- `cmps` is `c − (a XOR c)`, zero exactly when `a = 0`, and `scas` is
  -- `a − (a XOR c)`, zero exactly when `c = 0`.  Both values are in
  -- `adversarial`, so both zero cases are reached rather than hoped for.
  let mem := mem.writeSize .q 0x1fe8 c
  let mem := mem.writeSize .q 0x2010 (a ^^^ c)
  -- ⭐ AND RDX CARRIES A VALUE, added by P1 BATCH 10, for the same reason the
  -- memory window stopped being a constant in batch 3.  `cwtd`/`cltd`/`cqto`
  -- are the first instructions in this model to write a register their operands
  -- do not name, and `cltd`'s write is THIRTY-TWO BITS WIDE — so it clears
  -- RDX's upper half, and a model that merged instead of zero-extending would
  -- be indistinguishable from the correct one in EVERY pre-state where RDX is
  -- zero.  It was zero in all 74.  The complement of `a` is used so the value
  -- sweeps with the rest of the state and is all-ones exactly where `a` is
  -- zero.  See docs/DECISIONS.md D26.
  -- ⭐ P1 BATCH 15: RSI AND RDI POINT SOMEWHERE.  They were 0 in all eighty
  -- pre-states — measured in the emitted cases, not only read off this record —
  -- and address 0 is outside both watched windows, so the string group would
  -- have been the `leaveq` trap of batch 12 all over again: both models
  -- unobserved, and agreement that tested nothing.
  --
  -- ⚠️ THE ADDRESSES ARE FIXED, LIKE RBX AND RSP, AND ONLY THE DATA SWEEPS.
  -- 0x1fe8 has eight bytes of operand with the 0x60.. margin below it and the
  -- 0xA0.. margin above; 0x2010 has eight with the 0xB8.. margin below and the
  -- 0xE8.. margin above.  Forty bytes apart, so no width overlaps the other,
  -- and one step in EITHER direction stays inside the watched window.
  -- ⭐⭐ P2 ITEM 1: THE TWO SEGMENT BASES, AND THE TWO VALUES ARE CHOSEN, NOT
  -- ARBITRARY.  `fsBase + 0x28 = 0x2000` and `gsBase + 0x28 = 0x2010` — the two
  -- swept operands in the data window, holding `c` and `a XOR c` respectively.
  --
  -- ⛔ THEY ARE FIXED IN EVERY PRE-STATE, LIKE RBX AND RSP, AND THEY ARE NOT IN
  -- THE COMPARED RECORD.  No instruction in this roster writes either (D27: a
  -- component nothing writes is a constant, and a comparator watching a
  -- constant reports agreement it did not test), so what is compared is the
  -- ADDRESS they produce and never the bases themselves.
  --
  -- ⚠️ AND THE TWO VALUES DIFFER BY 0x10 RATHER THAN BEING EQUAL, which is what
  -- makes `fs` and `gs` DISTINGUISHABLE: with one base for both, a model that
  -- read GS's base for an FS access would agree in every case, and this batch
  -- would ship an untested half. `X86.Seg` has exactly two constructors and a
  -- pre-state that cannot tell them apart tests one.
  { regs := { rax := a, rcx := c, rdx := ~~~a, rbx := 0x2000, rsp := 0x8000
            , rsi := 0x1fe8, rdi := 0x2010 }
    flags := f
    mem := mem
    rip := 0x400000
    fsBase := 0x1fd8
    gsBase := 0x1fe8
    -- ⭐⭐⭐ THE VECTOR REGISTERS (P2 vector wave, batch 0 — THE HARNESS).
    --
    -- ⛔ ALL-ZERO WOULD HAVE BEEN THE WORST POSSIBLE CHOICE, and it is the one
    -- that costs nothing to write.  With sixteen zero registers on both sides,
    -- a model that reported the wrong REGISTER, or reported a constant, or
    -- reported nothing at all, agrees with the oracle in every case — the
    -- unobserved-region trap in its purest form, dressed as a green run.
    --
    -- ⇒ Each register gets a DISTINCT value that MOVES with the pre-state:
    -- the high half is `a + i` and the low half is `c XOR (i * 0x1111…)`, so
    --   * no two registers are equal (a swap or a wrong index is visible),
    --   * none is a constant across cases (the channel is not a constant),
    --   * and none is zero except at the one swept value where it must be.
    --
    -- ⚠️ NOTHING IN THIS ROSTER WRITES THEM, so by D27 they are still inputs and
    -- the comparator is still watching a constant PER CASE.  What the pattern
    -- buys is that the constant is a DIFFERENT constant in every register and
    -- every case, which is what a wrong reading has to survive.
    xmm := xmmPattern a c
    -- ⭐⭐ THE MMX FILE AND ITS x87 ALIAS (D401): see `mmxPattern`.
    mmx := mmxPattern c fseed
    oracle := zeroOracle }

/-- ⭐ THE CARRY BOUNDARY, added by P1 BATCH 2 — and it is the same finding P0's
harness selftest made about the shift counts, arriving a second time in a
different rule.

`adc` and `sbb` differ from `add` and `sub` in exactly one place: an operand
pair that does not carry can carry once CF is added, and one that does not
borrow can borrow once CF is subtracted.  `0xFF + 0x00 + 1` and `0x00 - 0x00 - 1`
are the states where the carry ALONE decides the answer.

⛔ THIS BLOCK WAS FIRST WRITTEN CLAIMING THE THREE SWEEPS ABOVE COULD NOT REACH
THOSE STATES.  The claim was tested by deleting this list and re-running the
harness selftest's boundary arm, and it was WRONG: the bug was still caught.
Two accidents reach the boundary.  `0xAAAA…AA` and `0x5555…55` are adjacent in
`adversarial` and are exact complements, so the `pairs` sweep hands `adc` a sum
of `2^64 - 1` with CF set; and truncating `0x100000000` to a byte gives zero, so
several pairs become `0xFF + 0x00` at width b.  Neither was put there for this.

⇒ **COVERAGE THAT ARISES INCIDENTALLY FROM A LIST WRITTEN FOR ANOTHER PURPOSE IS
COVERAGE NOBODY IS MAINTAINING.**  Reordering `adversarial` or dropping one of
those two constants would remove the only states exercising the carry rule, and
every gate would stay green.  So this list stays — not because it is the only
way to reach the boundary, but because it is the only DELIBERATE one — and
`Tests/Coverage.lean` asserts the boundary is crossed, so the accident can no
longer be the thing holding the rule up.

Six states, three operand pairs against both values of CF.  `0xFFFF…FF` is
all-ones at EVERY width and `0` is zero at every width, so one pair covers the
boundary at b, w, l and q at once. -/
def carryBoundary : List Cpu :=
  let ones : BitVec 64 := 0xFFFFFFFFFFFFFFFF
  [ mkPre ones 0 0, mkPre ones 0 1      -- adc: overflows only because of CF
  , mkPre 0 0 0,    mkPre 0 0 1         -- sbb: borrows only because of CF
  , mkPre 0 ones 0, mkPre 0 ones 1 ]    -- and the borrow that happens either way

/-- ⭐ P1 BATCH 10: THE STATES IN WHICH DF IS SET, AND THE FIRST STATES IN THIS
REPOSITORY THAT SET IT AT ALL.

⛔ `df` HAS BEEN IN `Flags` SINCE P0, PRINTED BY `Serialize.lean` SINCE P0, AND
DIFFED BY THE COMPARATOR SINCE P0 — and it was `false` in all seventy-four
pre-states and no instruction could write it, so for ten batches the comparator
faithfully compared a bit that could not differ.  `cld` clears DF; against a
pre-state set where DF is already clear, **`cld` and a no-op are the same
function**, and an unimplemented `cld` would have passed every case.

⇒ This is docs/DECISIONS.md D26 arriving a THIRD time — after D14's constant
memory window and D26's own constant RDX — and the third instance is the one
that says the rule is not about registers: *a state component that no
instruction writes is a constant, and a comparator that watches a constant
reports agreement it did not test.*  See D27.

Two states rather than one so the sweep still has both values of the other six
flags: seed 64 sets DF alone, seed 127 sets DF and all six arithmetic flags. -/
def dfStates : List Cpu :=
  let ones : BitVec 64 := 0xFFFFFFFFFFFFFFFF
  [ mkPre ones 0 64, mkPre 0 ones 127 ]

/-- ⭐ P1 BATCH 10: THE STATE THAT SEPARATES THE `addr32` LOOP'S COUNTER WIDTHS.

`addr32 loop` tests `ECX - 1`; a model that tested `RCX - 1` instead differs
from it on exactly the states where one is zero and the other is not — that is,
where **the low 32 bits of RCX are 1 while its upper half is not**.  Not one of
the seventy-four pre-states was such a state: `adversarial` contains 1 (upper
half zero) and `0x100000000` (low half zero), and no value with a non-zero upper
half and a low half of 1.  So the bug was invisible and the vector could not
have caught it.

⚠️ AND IT IS THE SAME DEFECT AS `dfStates` ABOVE IN A DIFFERENT DRESS: there the
gap was a component nothing wrote, here it is a COMBINATION no value reached.
An adversarial list is adversarial with respect to the questions already being
asked of it, and `addr32` asks a question about the two halves of RCX
SEPARATELY that nothing before this batch asked. -/
def loopCounterStates : List Cpu :=
  [ mkPre 0x5555555555555555 0xDEADBEEF00000001 0     -- ecx = 1, rcx ≠ 1
  , mkPre 0xAAAAAAAAAAAAAAAA 0xDEADBEEF00000001 8 ]   -- ... and with ZF set

/-- ⭐⭐ P1 BATCH 12: THE STATES THAT GIVE `retq` AND `leaveq` A FRAME TO FIND,
AND THE REASON THE BATCH IS NOT AS CHEAP AS ITS SEMANTICS.

⛔ AGAINST THE SEVENTY-EIGHT EXISTING PRE-STATES, `retq` CAN ONLY REFUSE.  The
stack window's background is `0x10 + i` from 0x7fe0, so the eight bytes at
RSP = 0x8000 read little-endian as `0x3736353433323130` — whose bits 63:47 are
not all equal, i.e. NOT CANONICAL.  Every existing state therefore drives `retq`
down the #GP path, and **a model whose `retq` did nothing at all but refuse would
pass every one of them**.  `leaveq` is worse: RBP is 0 in all seventy-eight, so
it would set RSP to 0 and pop from an address outside BOTH watched windows,
where neither model is observed.

This is D27's rule applied BEFORE the fact instead of after it.  DF was found to
be a constant after ten batches of being diffed; here the constant — a stack that
never holds a returnable address, and an RBP that never points anywhere — was
looked for while writing the vectors, because the question "what in the state
does this form actually read?" is now part of adding a form.  ⇒ **The cheapness
of a form is a fact about its SEMANTICS; its cost is a fact about the STATE it
needs.**  These four instructions are one line of `step` each and needed a new
pre-state constructor.

The two states differ in the SIGN of the canonical target: `0x401000` sits in
the low half and `0xFFFFFFFFFFFF8000` in the high half, so a `canonical` written
as an unsigned range check rather than a bits-63:47-agree check fails on the
second and passes the first. -/
def mkFrame (a c : BitVec 64) (fseed : Nat) (ret rbp frameVal : BitVec 64) : Cpu :=
  let s := mkPre a c fseed
  let s := s.setReg .q .rbp rbp
  -- the return address where `retq` looks, and a distinct value where `leaveq`
  -- looks after it has moved RSP to RBP.  Both land inside the stack window, so
  -- both models are handed the same bytes and both are observed.
  let s := s.writeMem .q (s.regs.get .rsp) ret
  s.writeMem .q rbp frameVal

def frameStates : List Cpu :=
  [ mkFrame 0x5555555555555555 0x0F0F0F0F0F0F0F0F 0
      0x0000000000401000 0x7ff0 0x00000000DEADBEEF
  , mkFrame 0xAAAAAAAAAAAAAAAA 0xF0F0F0F0F0F0F0F0 63
      0xFFFFFFFFFFFF8000 0x7ff8 0x123456789ABCDEF0 ]

/-- ⭐⭐ P1 BATCH 15: THE STATES IN WHICH A STRING POINTER CROSSES A WIDTH
BOUNDARY — and the third time this repository has had to add a pre-state for a
COMBINATION rather than for a value.

⛔ THE DEFECT THAT FOUND THEM.  A planted arm updated RSI and RDI through the
ordinary operand-width rule (`setReg sz`) instead of writing the whole 64 bits,
which is the natural mistake because every other register write in this model
DOES go through that rule.  The comparator reported **zero disagreements against
that known-wrong model** — the harness selftest's own failure message, not a
guess.

⚠️ AND THE ARM WAS RIGHT; THE PRE-STATES WERE THE PROBLEM.  A merged write and a
full write differ only when the new pointer differs from the old ABOVE the
operand width — that is, only when the update CARRIES or BORROWS across a byte
or word boundary.  With RSI at 0x1fe8 and RDI at 0x2010, `±1` and `±2` never
touch bit 8, so the two writes are bit-identical at every width and in both
directions, and the wrong model IS the right model on all eighty states.

⇒ D27's rule again, in its `loopCounterStates` form: **an adversarial set is
adversarial only with respect to the questions already asked of it.** The
pointers were chosen to keep every access inside the watched windows, which is a
question about ADDRESSES; nothing had yet asked a question about the ARITHMETIC
that produces the next address.

The two states are the two directions.  Forward, both pointers sit at `…FF` so
the increment carries; backward, both sit at `…00` so the decrement borrows.
⚠️ Every access still lands inside a watched window at every width — 0x1fff and
0x2000 are in the data window (which reaches 0x201f), and 0x7fff and 0x8000 are
in the stack window (which reaches 0x800f) — so the states test the pointer
arithmetic WITHOUT giving up the observation that made the group testable. -/
def mkStringPtr (a c : BitVec 64) (fseed : Nat) (si di : BitVec 64) : Cpu :=
  let s := mkPre a c fseed
  { s with regs := { s.regs with rsi := si, rdi := di } }

/-- ⭐⭐ P1 BATCH 21: THE STATES IN WHICH `cmpxchg8b` CAN TAKE EITHER BRANCH,
and the states that tell a 64-bit comparison from a 32-bit one.

⛔ THE MEASUREMENT THAT MADE THEM NECESSARY, taken on the oracle BEFORE the
constructor existed: `cmpxchg8b (%rbx)` executes at all 82 pre-states and
reaches its EQUAL branch in exactly ONE. `mkPre` puts `~a` in RDX and `c` in the
eight bytes at RBX, so `EDX:EAX` is `(~a)[31:0] : a[31:0]` and the comparison
succeeds only where `c = a` AND `a`'s high half is the complement of its low
half — which is `a = 0x00000000ffffffff`, one entry of `adversarial`, and true
by accident.
⇒ **A BRANCH REACHED BY ONE ACCIDENTAL STATE IS A BRANCH NOBODY IS MAINTAINING**
(the `carryBoundary` finding, batch 2, in a control-flow shape): reordering
`adversarial` or dropping one constant would take the equal branch out of the
run and every gate would stay green.

⚠️ THE TWO UNEQUAL STATES DISCRIMINATE A HALF-WIDTH COMPARISON, AND THEY ARE
NOT WHAT MAKES IT CATCHABLE. The comparison is 64 bits wide and is assembled
from two 32-bit register views, so the defect this form invites is comparing ONE
half. `delta` is XORed into the accumulator pair: `1` differs in the LOW half
alone, `1 <<< 32` in the HIGH half alone, so a model comparing only EAX calls
the second EQUAL, one comparing only EDX calls the first EQUAL, and this model
calls both UNEQUAL.

⛔ AND THE SENTENCE THAT USED TO STAND HERE — *"no inherited pre-state is such a
state"* — WAS FALSE, caught by counting the states instead of believing it.
Measured over the emitted cases: **21 of the 82 inherited pre-states** already
agree in the low half and differ in the high half, and **11** do the reverse.
The reason is `mkPre` itself: it sets `[0x2000] = RCX` and RDX to `~RAX`, so on
the whole diagonal (where `RCX = RAX`) the low halves match by construction.
Both half-width arms are caught with or without these two states.
⇒ 🔑 **A STATE ADDED FOR A DEFECT IS NOT EVIDENCE THAT THE DEFECT NEEDED IT** —
the plausible sentence about a new pre-state is the one saying it was necessary,
and it costs one count to check.

⭐ THEY ARE KEPT ANYWAY, AND THE REASON IS `carryBoundary`'s (batch 2): the
inherited coverage is INCIDENTAL — it arises from a diagonal written for the
adversarial sweep and would vanish if that list were reordered — while these two
are the only DELIBERATE ones. The same holds, and matters more, for the two
EQUAL states: the equal branch is reached in ONE of the 82 inherited states and
that one is an accident, so without them a branch of this instruction is
exercised by a coincidence nobody is maintaining.

⭐⭐ MEASURED BY DELETION, not asserted — this whole list removed from
`preStates` and the five arms re-run:

    arm                                with these states   without
    cmpxchg8b never stores                     3                1
    cmpxchg8b stores EBX:ECX                   3                1
    cmpxchg8b compares EAX alone              22               21
    cmpxchg8b merges EDX:EAX                  71               71
    cmpxchg8b always stores                   79               77

The two EQUAL-branch arms fall to a SINGLE disagreement, which is the accidental
state and nothing else. And `22 → 21` is the second route to the count above: the
half-width arm loses exactly the one state added for it, out of the 21 that were
already there.

⚠️ THE ADDRESS AND THE WIDTH KEEP THE OBSERVATION. The eight bytes at 0x2000 are
inside the watched data window (0x1fe0..0x201f), so both models are read on
every one of these states — an operand written outside the window would make any
wrong model agree by construction.

⛔ AND A NAMED GAP, because it is not covered and saying so is cheaper than
discovering it: **EBX is 0x2000 in every pre-state this harness has**, since RBX
is the fixed data-window pointer, so the low half of the value stored on the
equal branch is a CONSTANT. Swapping the stored halves is still caught (ECX
sweeps), and so is storing any other register (they sweep too); what no state
here can catch is a model that stores the literal 0x2000 in that half by some
other route. Making EBX sweep means moving RBX, which moves every memory
vector's address at once — a second instrument change in the same batch, which
is how two defects cancel. -/
def mkCmpxchg8b (a c : BitVec 64) (fseed : Nat) (delta : BitVec 64) : Cpu :=
  let s := mkPre a c fseed
  -- ⭐ THE ACCUMULATOR PAIR MOVES, NOT THE MEMORY, AND A GATE IS WHY.  The first
  -- version of this constructor wrote the wanted value into the eight bytes at
  -- RBX — and `memory_operand_mirrors_rcx` refused it: batch 3 made
  -- `[0x2000] = RCX` an invariant of EVERY pre-state, and that invariant is the
  -- only reason a memory operand sweeps like a register one instead of being a
  -- constant wearing its shape (D14).  Setting EDX:EAX instead reaches exactly
  -- the same four comparisons and **weakens nothing** — no exemption, no
  -- widened window, no gate to re-probe.
  -- ⇒ 🔑 A GATE THAT REFUSES A NEW PRE-STATE IS USUALLY NAMING A CHEAPER WAY TO
  -- BUILD IT.
  let want := c ^^^ delta
  let s := s.setReg .d .rax want
  s.setReg .d .rdx (want >>> 32)

def cmpxchg8bStates : List Cpu :=
  [ -- EQUAL, deliberately, at two different value pairs so the branch is not
    -- reached by one state.
    mkCmpxchg8b 0x5555555555555555 0x0F0F0F0F0F0F0F0F 0  0
  , mkCmpxchg8b 0xAAAAAAAAAAAAAAAA 0xF0F0F0F0F0F0F0F0 63 0
    -- UNEQUAL in the LOW half alone, and in the HIGH half alone.
  , mkCmpxchg8b 0x5555555555555555 0x0F0F0F0F0F0F0F0F 0  1
  , mkCmpxchg8b 0x5555555555555555 0x0F0F0F0F0F0F0F0F 0  (1 <<< 32) ]

/-- ⭐⭐⭐ P2 BATCH 13 — THE TWO PRE-STATES IN WHICH A PACKED SHIFT'S COUNT IS
**IN RANGE**, and without which twelve of this batch's vectors test one branch
twelve times.

The `_x` and `_m` shapes read their count from the pre-state: `xmm1`'s low
quadword is `c ^^^ 0x1111111111111111` and `[0x2000]` is `c`.  Every value `c`
takes in the adversarial sweep is a full 64-bit pattern, so every one of those
counts is FAR above any lane width — the saturating branch, every time.  A model
that returned all-zeros for every register-counted shift would have agreed with
the oracle on all of them ([[feedback-unobserved-regions-report-agreement]]: a
region nothing observes does not report "unknown", it reports agreement).

⚠️ **THE TWO STATES ARE NOT INTERCHANGEABLE AND NEITHER ALONE IS ENOUGH**, which
is the point of there being two: the same `c` cannot make both counts small,
because the two differ by a fixed XOR.  `c = 3` puts the MEMORY count in range
and leaves `xmm1`'s at `0x1111111111111112`; `c = 0x1111111111111112` puts
`xmm1`'s at 3 and leaves the memory one huge.  A single state would have covered
one shape and silently left the other in the blind spot it was added to fix
([[feedback-a-control-can-share-the-blind-spot]]).

⭐ BUILT THROUGH `mkPre`, so every invariant the other pre-state families rest on
still holds here — in particular `[0x2000] = RCX` (`memory_operand_mirrors_rcx`),
which is the invariant that makes a memory operand sweep like a register one and
which a hand-built state would have broken. -/
def shiftCountStates : List Cpu :=
  [ -- the MEMORY count in range (3), xmm1's count saturating
    mkPre 0x5555555555555555 0x0000000000000003 0
    -- and xmm1's count in range (3), the memory one saturating
  , mkPre 0xAAAAAAAAAAAAAAAA 0x1111111111111112 0 ]

def stringBoundaryStates : List Cpu :=
  [ -- DF clear: `…FF + 1` carries out of the byte, and out of the word at 0x7fff.
    mkStringPtr 0x5555555555555555 0x0F0F0F0F0F0F0F0F 0  0x1fff 0x7fff
    -- DF set: `…00 − 1` borrows.  Seed 64 sets DF and leaves the six arithmetic
    -- flags clear, exactly as `dfStates` does.
  , mkStringPtr 0xAAAAAAAAAAAAAAAA 0xF0F0F0F0F0F0F0F0 64 0x2000 0x8000 ]

/-- ⭐⭐ SUB-GROUP B0 (D266) — MXCSR, BY POSITION.  RC is `i mod 4`, so every rounding
mode is reached by every vector; the sticky flags are PRESET on half the states (from
`i / 4`), so a model that REPLACES the flags instead of ORing them differs; every
exception stays masked and DAZ/FZ stay clear, which is a declared limit.
⛔ BY POSITION, NOT FROM THE OPERAND VALUES: a derivation from `a` and `c` would pin
RC to 0 on the whole diagonal (`a ^^^ c = 0`), which is a constant RC over exactly the
states that carry the ties (D27).
⛔ OE (bit 3) IS NEVER PRESET. x86isa's binary32→binary64 conversion reads the
ACCUMULATED OE as its own overflow (`cvt-spec.lisp`, `sse-cvt-fp1-to-fp2`), so a preset
OE turns every `cvtss2sd` into ±max or ±∞ there (D266 §4). A replacing model is still
caught by the other five bits. -/
def mxcsrFor (i : Nat) : BitVec 32 :=
  0x1F80 ||| (BitVec.ofNat 32 (i % 4) <<< 13)
    ||| (if i / 4 % 2 == 1 then BitVec.ofNat 32 (i * 37 % 64) &&& 0x37 else 0)

/-- ⭐⭐⭐ V3 (D341): THE YMM UPPER HALVES, SEEDED NON-ZERO, DISTINCT PER REGISTER AND
PER PRE-STATE, derived from the low halves (which `xmmPattern` derives from the
swept values `a`, `c`) and from the pre-state's index `n`.

⛔ ZERO WOULD BE THE D27 TRAP IN ITS PUREST FORM: a VEX.128 write zeroes bits
255:128, so with zero upper halves a model that FORGOT to zero agrees with the
oracle in every case, and so does a legacy write that wrongly zeroes.  Here:
  * the top byte of every upper half is `0xA5`, so none is ever zero;
  * bits 119:112 carry the register's index and 111:96 the pre-state's, so no two
    registers and no two pre-states (below 65536) carry the same value;
  * the rest is taken from the register's own low half (complemented in the low
    quadword), so the upper half also sweeps with the case's values. -/
def ymmHiPattern (xs : Xmms) (n : Nat) : Xmms :=
  { xs with hi := XmmReg.all.foldl (fun ys r =>
      let lo := xs.get r
      let k : BitVec 64 := BitVec.ofNat 64 r.index.val
      let m : BitVec 64 := BitVec.ofNat 64 (n % 65536)
      let w1 : BitVec 64 := 0xA500000000000000 ||| (k <<< 48) ||| (m <<< 32)
        ||| ((lo >>> 96).setWidth 64)
      let w0 : BitVec 64 := ~~~(lo.setWidth 64)
      ys.set r ((w1.setWidth 128 <<< 64) ||| w0.setWidth 128)) xs.hi }

/-- ⭐⭐ Z1-0 (D481): bits 511:256 of ZMM0-15 seeded NON-ZERO on every pre-state, on top of `ymmHiPattern`:
  * the top byte of every value is `0x5A` (the ymm half's is `0xA5`), so none is ever zero;
  * bits 247:240 carry the register's index and 239:224 the pre-state's, so no two registers and no two pre-states
    (below 65536) carry the same value;
  * the rest is the register's ymm upper half complemented (191:64) and its low quadword XOR `0x5A5A…` (63:0), so it
    sweeps with the case's values.
A VEX write must zero the destination's value (MAXVL = 512) and a legacy SSE write must keep it: with a zero seed, both
rules would read as agreement whatever either side did (D27). -/
def zmmHiPattern (xs : Xmms) (n : Nat) : Xmms :=
  { xs with zhi := XmmReg.all.foldl (fun zs r =>
      let lo := xs.get r
      let yh := xs.hi.get r
      let k : BitVec 64 := BitVec.ofNat 64 r.index.val
      let m : BitVec 64 := BitVec.ofNat 64 (n % 65536)
      let q3 : BitVec 64 := 0x5A00000000000000 ||| (k <<< 48) ||| (m <<< 32) ||| ((yh >>> 96).setWidth 64)
      let q0 : BitVec 64 := (lo.setWidth 64) ^^^ 0x5A5A5A5A5A5A5A5A
      zs.set r ((q3.setWidth 256 <<< 192) ||| ((~~~yh).setWidth 256 <<< 64) ||| q0.setWidth 256)) xs.zhi }

/-- ⭐⭐ D413: THE STATES THAT GIVE rbp AND r8–r15 SOMETHING TO HOLD.

`mkPre` seeds rax, rcx, rdx, rbx, rsp, rsi and rdi, so r8–r15 are 0 in every other
pre-state, rbp in all but the two frame states, and rsi/rdi hold the fixed string pointers. A vector naming them would compute on zeros there, and a model that
swapped r8 and r9, or read r12 as rax, would agree with x86isa on every one.

Each state gives the nine registers values distinct from each other and from the seeded
seven. In E1, byte j of register k is `(k <<< 4) ||| j`, so an index mix-up shows in
every byte. E2 holds their complements (r8–r15 with the sign bit clear), with every flag
in the seed set. ⛔ EXCEPT rbp's top two bytes, which are 0x0000 in E1 and 0xFFFF in
E2, so rbp is CANONICAL in every state: `leave` pops from rbp, and this model checks
canonicity on branch targets and the bit-string byte only (`Ea.addr`'s note). The first
run with the pattern values made that gap reachable for the first time: x86isa refused
`leaveq` at E1 and E2 and the model executed it (D413 §5). E3 holds small values (r8..r14 = 8..14) with r15 = all ones and
rbp = 0x7ff0: rdx = ~~~rax there and in E2 is below r15, so `divq %r15` has a
non-faulting path, and in E1 it faults.

⛔ APPENDED AFTER THE RANDOM TAIL, never before it: `preStates` gives each state an
MXCSR and an upper-YMM pattern by INDEX, so a state inserted earlier would move every
random state's and change existing (vector, state) pairs. Appended, every existing pair
keeps its index and is byte-identical. -/
def extRegStates : List Cpu :=
  let set (s : Cpu) (vs : List (GPR × Val)) : Cpu :=
    vs.foldl (fun s (r, v) => s.setReg .q r v) s
  [ set (mkPre 0x0123456789ABCDEF 0x0F1E2D3C4B5A6978 0)
      [ (.rbp, 0x0000555453525150), (.r8, 0x8786858483828180), (.r9, 0x9796959493929190)
      , (.r10, 0xA7A6A5A4A3A2A1A0), (.r11, 0xB7B6B5B4B3B2B1B0), (.r12, 0xC7C6C5C4C3C2C1C0)
      , (.r13, 0xD7D6D5D4D3D2D1D0), (.r14, 0xE7E6E5E4E3E2E1E0), (.r15, 0xF7F6F5F4F3F2F1F0) ]
  , set (mkPre 0xFEDCBA9876543210 0x00000000000000C3 63)
      [ (.rbp, 0xFFFFAAABACADAEAF), (.r8, 0x78797A7B7C7D7E7F), (.r9, 0x68696A6B6C6D6E6F)
      , (.r10, 0x58595A5B5C5D5E5F), (.r11, 0x48494A4B4C4D4E4F), (.r12, 0x38393A3B3C3D3E3F)
      , (.r13, 0x28292A2B2C2D2E2F), (.r14, 0x18191A1B1C1D1E1F), (.r15, 0x08090A0B0C0D0E0F) ]
  , set (mkPre 0x0000000000001234 0x0000000000000003 5)
      [ (.rbp, 0x7ff0), (.r8, 8), (.r9, 9), (.r10, 10), (.r11, 11), (.r12, 12)
      , (.r13, 13), (.r14, 14), (.r15, 0xFFFFFFFFFFFFFFFF) ] ]

/-- The pre-states for one vector: every adversarial pair on the diagonal and
its neighbours, the carry boundary, the two DF states, the two `addr32`
counter states, the two stack frames, the two string-pointer boundaries, the
four `cmpxchg8b` branch states, the two in-range shift counts, then a
pseudo-random tail, then the three `extRegStates` (D413), after the tail so no
existing state's index moves. -/
def preStates (seed : UInt64) (nRandom : Nat) : List Cpu :=
  let adv := adversarial
  let diag := adv.map (fun a => mkPre a a 0)
  let pairs := adv.zip (adv.rotateLeft 1) |>.map (fun (a, c) => mkPre a c 5)
  let pairs2 := adv.zip (adv.rotateLeft 7) |>.map (fun (a, c) => mkPre a c 63)
  let rs := randStream seed (2 * nRandom)
  let rnd := (rs.take nRandom).zip (rs.drop nRandom) |>.zipIdx.map
    (fun ((a, c), i) => mkPre a c i)
  (diag ++ pairs ++ pairs2 ++ carryBoundary ++ dfStates ++ loopCounterStates
    ++ frameStates ++ stringBoundaryStates ++ cmpxchg8bStates ++ shiftCountStates
    ++ rnd ++ extRegStates).zipIdx.map (fun (s, i) =>
      { s with mxcsr := mxcsrFor i, xmm := zmmHiPattern (ymmHiPattern s.xmm i) i })

/-- ⭐⭐ D432 F4 (C) — THE VALUES THE MXCSR LOADS NEED AND THE 88 NEVER SUPPLY. Over `preStates`, the m32 at RBX and at
RBX+4 has RC = 0 at EVERY legal state, so a load that forced the loaded RC to 0 agrees at all 88: a predicted green with
nothing in it. One value each: RC 1, 2 and 3 with every mask set; RC 2 with three masks clear and three flags set (each
set flag's mask SET, so no SIMD exception is pending); DAZ alone; FTZ alone; bit 16 alone; bit 31 alone. -/
def mxcsrLoadValues : List (BitVec 32) :=
  [0x3F80, 0x5F80, 0x7F80, 0x4A95, 0x1FC0, 0x9F80, 0x00011F80, 0x80001F80]

/-- The designed states, indexed from `base` (the length of the list they follow): `c = v‖v`, so a load at RBX and one
at RBX+4 read the same `v`; MXCSR and the YMM upper halves are `preStates`' own functions of the index, so a store
vector stores a pre-state value of the same family. -/
def mxcsrLoadStates (base : Nat) : List Cpu :=
  mxcsrLoadValues.zipIdx.map fun (v, j) =>
    let c : BitVec 64 := (v.setWidth 64 <<< 32) ||| v.setWidth 64
    let s := mkPre c c j
    { s with mxcsr := mxcsrFor (base + j), xmm := zmmHiPattern (ymmHiPattern s.xmm (base + j)) (base + j) }

/-- ⭐ D432 F4 (C): the four MXCSR moves, the only vectors that run `mxcsrLoadStates`. -/
def isMxcsrVec (v : Vec) : Bool :=
  match v.instr.op with
  | .mxcsr .. => true
  | _ => false

/-- ⭐⭐⭐ D436 F7 (A) — THE COMPARE LANES THE 88 NEVER SUPPLY. §17's reach census over the 88: no pre-state carries an
SNaN in any compare lane (x0, x1, the m128 at RBX), and none a denormal beside a NaN, so the differential could not tell
IE-on-an-SNaN from no IE at all, nor whether DE is suppressed beside a NaN; and the two-register pd/ss/sd forms never
reach `eq`. Each case is (X, Y), lane 0 of the two operands in one format: an SNaN in each operand alone (1, 2) and
beside a QNaN (3, 4); a denormal beside a QNaN (5, 6) and beside an SNaN (7); ±0 against ∓0 (8, 9); two negatives,
whose magnitudes order the other way (10, 11); +∞ against −∞ (12). The signs and payloads vary. Binary32 first. -/
def cmpCases32 : List (BitVec 32 × BitVec 32) :=
  [ (0x7F800001, 0x3F800000), (0x3F800000, 0xFFA00000), (0x7F800001, 0x7FC00000), (0xFFC12345, 0xFFA00000)
  , (0x00000001, 0x7FC00000), (0xFFC12345, 0x80400000), (0x7F800001, 0x00000001), (0x00000000, 0x80000000)
  , (0x80000000, 0x00000000), (0xC0000000, 0xBF800000), (0xBF800000, 0xC0000000), (0x7F800000, 0xFF800000) ]

/-- The same twelve cases in binary64. -/
def cmpCases64 : List (BitVec 64 × BitVec 64) :=
  [ (0x7FF0000000000001, 0x3FF0000000000000), (0x3FF0000000000000, 0xFFF4000000000000)
  , (0x7FF0000000000001, 0x7FF8000000000000), (0xFFF8000000012345, 0xFFF4000000000000)
  , (0x0000000000000001, 0x7FF8000000000000), (0xFFF8000000012345, 0x8008000000000000)
  , (0x7FF0000000000001, 0x0000000000000001), (0x0000000000000000, 0x8000000000000000)
  , (0x8000000000000000, 0x0000000000000000), (0xC000000000000000, 0xBFF0000000000000)
  , (0xBFF0000000000000, 0xC000000000000000), (0x7FF0000000000000, 0xFFF0000000000000) ]

/-- The two 128-bit operands of a designed case: lane 0 is the case; the other lanes are ordinary normals, so a packed
form also reaches gt, lt and eq beside it and raises no flag of their own. Binary32 lanes 1-3: (2, 1) · (1, 2) · (3, 3).
Binary64 lane 1, by the case's index `k`: (2, 1), (1, 2) or (3, 3). -/
def cmpOperands : List (BitVec 128 × BitVec 128) :=
  let w32 (l0 l1 l2 l3 : BitVec 32) : BitVec 128 :=
    (l3.setWidth 128 <<< 96) ||| (l2.setWidth 128 <<< 64) ||| (l1.setWidth 128 <<< 32) ||| l0.setWidth 128
  let w64 (l0 l1 : BitVec 64) : BitVec 128 := (l1.setWidth 128 <<< 64) ||| l0.setWidth 128
  let side (k : Nat) : BitVec 64 × BitVec 64 :=
    if k % 3 == 0 then (0x4000000000000000, 0x3FF0000000000000)
    else if k % 3 == 1 then (0x3FF0000000000000, 0x4000000000000000)
    else (0x4008000000000000, 0x4008000000000000)
  (cmpCases32.map fun (x, y) => (w32 x 0x40000000 0x3F800000 0x40400000, w32 y 0x3F800000 0x40000000 0x40400000))
  ++ (cmpCases64.zipIdx.map fun ((x, y), k) => (w64 x (side k).1, w64 y (side k).2))

/-- ⭐⭐⭐ D436 F7 (A) — THE DESIGNED STATES, indexed from `base`, one per operand pair: X in x0 and x9, Y in x1 and in
the sixteen bytes at RBX. So `cmp… %xmm1, %xmm0` and `cmp… (%rbx), %xmm0` compare X with Y, `cmp… %xmm9, %xmm1`
compares Y with X (each case in the other order), and `cmp… %xmm0, %xmm0` X with itself. The rest of the state is
`mkPre`'s, with the YMM upper halves `preStates`' function of the index. ⛔ MXCSR is RC by index with every exception
MASKED and NO STICKY FLAG PRESET (`mxcsrFor` presets them on half its states, and a preset IE or DE would hide the very
flag these states exist to raise). -/
def cmpStates (base : Nat) : List Cpu :=
  cmpOperands.zipIdx.map fun ((x, y), j) =>
    let s := mkPre (x.setWidth 64) (y.setWidth 64) j
    let xs := ((s.xmm.set .x0 x).set .x1 y).set .x9 x
    let mem := (s.mem.writeSize .q 0x2000 (y.setWidth 64)).writeSize .q 0x2008 ((y >>> 64).setWidth 64)
    { s with mem := mem, mxcsr := 0x1F80 ||| (BitVec.ofNat 32 ((base + j) % 4) <<< 13)
           , xmm := zmmHiPattern (ymmHiPattern xs (base + j)) (base + j) }

/-- ⭐⭐ D436 part A — CVTPS2PD's DESIGNED SOURCES, lanes (0, 1) in binary32, every one NON-ZERO (x86isa aborts the run
at a ±0 source lane, D258): an SNaN beside a denormal (IE and DE), a QNaN beside an SNaN, a negative denormal beside 1.0,
+∞ beside −∞, the largest denormal beside the smallest normal, an SNaN with the widest payload beside −1.5. -/
def cvtps2pdCases : List (BitVec 32 × BitVec 32) :=
  [ (0x7F800001, 0x00000001), (0xFFC12345, 0xFFA00000), (0x80400000, 0x3F800000), (0x7F800000, 0xFF800000)
  , (0x007FFFFF, 0x00800000), (0x7FBFFFFF, 0xBFC00000) ]

/-- The designed states, indexed from `base`: x2's low quadword holds the case's lanes (0, 1) and x9's holds them in the
other order, so each value is read in both lanes; the rest is `mkPre`'s, and MXCSR is `cmpStates`' (RC by index, every
exception masked, NO sticky flag preset, so IE and DE are the conversion's own). -/
def cvtps2pdStates (base : Nat) : List Cpu :=
  cvtps2pdCases.zipIdx.map fun ((l0, l1), j) =>
    let q (a b : BitVec 32) : BitVec 64 := (b.setWidth 64 <<< 32) ||| a.setWidth 64
    let s := mkPre (q l0 l1) (q l1 l0) j
    let put (r : XmmReg) (v : BitVec 64) (xs : Xmms) : Xmms :=
      xs.set r (((xs.get r >>> 64) <<< 64) ||| v.setWidth 128)
    let xs := put .x9 (q l1 l0) (put .x2 (q l0 l1) s.xmm)
    { s with mxcsr := 0x1F80 ||| (BitVec.ofNat 32 ((base + j) % 4) <<< 13), xmm := zmmHiPattern (ymmHiPattern xs (base + j)) (base + j) }

/-- ⭐ D436 part A: CVTPS2PD's register vectors, the only ones that run `cvtps2pdStates`. -/
def isCvtps2pdVec (v : Vec) : Bool :=
  match v.instr.op with
  | .vcvtpk .ps2pd .. => true
  | _ => false

/-- ⭐⭐ D437 §12 — MINPD/MAXPD's DESIGNED LANES (binary64), the cases the 88 never present at a binary64 min/max lane: an
SNaN in X alone, in each lane; a QNaN in Y alone, in each lane; two NaNs of different payloads (the SOURCE's returned), in
each lane; zeros of OPPOSITE sign (the only zero case that tells the operands apart), in each lane and each order; a
denormal in lane 1 ONLY and an SNaN in Y's lane 1 ONLY (MXCSR's flags are the OR over the lanes). Each pair is (X, Y),
lane 1 above lane 0; the other lane is an ordinary normal pair. -/
def minmaxOperands : List (BitVec 128 × BitVec 128) :=
  let p (a1 a0 : BitVec 64) : BitVec 128 := (a1.setWidth 128 <<< 64) ||| a0.setWidth 128
  let one : BitVec 64 := 0x3FF0000000000000
  let two : BitVec 64 := 0x4000000000000000
  let qn  : BitVec 64 := 0x7FF8000000000123
  let qn2 : BitVec 64 := 0xFFF8000000000456
  let sn  : BitVec 64 := 0x7FF0000000000789
  let pz  : BitVec 64 := 0
  let nz  : BitVec 64 := 0x8000000000000000
  let dn  : BitVec 64 := 0x0000000000000001
  [ (p one sn,  p two one)    -- an SNaN in X, lane 0
  , (p sn one,  p one two)    -- an SNaN in X, lane 1
  , (p two one, p one qn)     -- a QNaN in Y, lane 0
  , (p two one, p qn one)     -- a QNaN in Y, lane 1
  , (p one qn,  p two qn2)    -- two NaNs, different payloads, lane 0
  , (p qn one,  p qn2 two)    -- two NaNs, lane 1
  , (p one pz,  p two nz)     -- +0 against -0, lane 0
  , (p nz one,  p pz two)     -- -0 against +0, lane 1
  , (p dn one,  p two one)    -- a denormal in lane 1 ONLY (DE from lane 1 alone)
  , (p one two, p sn one) ]   -- an SNaN in Y's lane 1 ONLY, lane 0 normal (IE from lane 1 alone)

/-- The designed states, indexed from `base`: `cmpStates`' construction over `minmaxOperands`, X in x0 and x9, Y in x1 and
in the sixteen bytes at RBX + 0x10 (0x2010, minpd_m's operand; the window at 0x2000 stays `mkPre`'s). So `%xmm1, %xmm0` and
`0x10(%rbx), %xmm0` read (DEST X, SRC Y) and `%xmm9, %xmm1` reads (DEST Y, SRC X): every case in both roles. MXCSR is RC by
index with every exception masked and NO sticky flag preset, as `cmpStates`. -/
def minmaxStates (base : Nat) : List Cpu :=
  minmaxOperands.zipIdx.map fun ((x, y), j) =>
    let s := mkPre (x.setWidth 64) (y.setWidth 64) j
    let xs := ((s.xmm.set .x0 x).set .x1 y).set .x9 x
    let mem := (s.mem.writeSize .q 0x2010 (y.setWidth 64)).writeSize .q 0x2018 ((y >>> 64).setWidth 64)
    { s with mem := mem, mxcsr := 0x1F80 ||| (BitVec.ofNat 32 ((base + j) % 4) <<< 13)
           , xmm := zmmHiPattern (ymmHiPattern xs (base + j)) (base + j) }

/-- ⭐ D437 part A: MINPD/MAXPD's vectors, the only ones that run `minmaxStates`. -/
def isMinMaxPdVec (v : Vec) : Bool :=
  match v.instr.op with
  | .vbin .minpd .. | .vbin .maxpd .. | .vbinm .minpd .. | .vbinm .maxpd .. => true
  | _ => false

/-- ⭐ D436 F7 (A): the legacy compares, the only vectors that run `cmpStates`. -/
def isCmpVec (v : Vec) : Bool :=
  match v.instr.op with
  | .vcmp .. | .vcmpm .. => true
  | _ => false

/-- ⭐ D600 §5 (row 314): FS's base in the states of a load through FS with no displacement and no index, and `none` for
every other vector. The shared base, 0x1fd8, puts `%fs:(%rbx)` at 0x3fd8 and `%fs:0x0` at 0x1fd8, both outside the watched
windows, where both models read zeros. 0x10 and 0x2010 put both at 0x2010, the second swept operand; 0x2000 would not do, for
GS's base is 0x1fe8 and the states keep a copy of 0x2000's value there. -/
def fsBareBase (v : Vec) : Option (BitVec 64) :=
  match v.instr.op with
  | .mov _ _ (.mem e) =>
      if e.seg == some .fs && e.disp == 0 && e.index.isNone then some (if e.base.isSome then 0x10 else 0x2010) else none
  | _ => none

/-- ⭐⭐⭐ D651 — THE FLAG POINTS THE 91 NEVER HOLD. `mkPre` takes SF from bit 4 of the seed and OF from bit 5, and every seed
in `preStates` has the two equal, so there `jl` is never taken, `jge` always is, and `jle` is `je`. One state for each of
the 32 points of (CF, PF, ZF, SF, OF), the point's bits in that order; AF is the parity of the five and DF of CF, ZF and OF. RAX and RCX (and
the quadword at RBX, which is RCX's) differ at every width, so a move that is made leaves another register than one that is
not. `flagStates_cover` holds the 32 points against an edit of `mkPre`. -/
def flagStates (base : Nat) : List Cpu :=
  (List.range 32).map fun p =>
    let b (k : Nat) : Nat := p / 2 ^ k % 2
    let s := mkPre 0x0123456789ABCDEF 0x0F1E2D3C4B5A6978
      (b 0 + 2 * b 1 + 4 * ((b 0 + b 1 + b 2 + b 3 + b 4) % 2) + 8 * b 2 + 16 * b 3 + 32 * b 4
        + 64 * ((b 0 + b 2 + b 4) % 2))
    { s with mxcsr := mxcsrFor (base + p), xmm := zmmHiPattern (ymmHiPattern s.xmm (base + p)) (base + p) }

/-- D651: state `p` holds the point whose bits are `p`'s, so the 32 states hold the 32 points, each once. -/
theorem flagStates_cover :
    (flagStates 91).map (fun s => (s.flags.cf, s.flags.pf, s.flags.zf, s.flags.sf, s.flags.of)) =
      (List.range 32).map (fun p => (p.testBit 0, p.testBit 1, p.testBit 2, p.testBit 3, p.testBit 4)) := by decide

/-- ⭐ D651: the forms that read a flag before they write one, the only vectors that run `flagStates`: the conditions; the
carry forms (ADC, SBB, RCL, RCR, CMC, ADCX, and ADOX's OF); LOOPE and LOOPNE; and the string forms, which read DF. -/
def isFlagVec (v : Vec) : Bool :=
  match v.instr.op with
  | .jcc .. | .setcc .. | .cmov .. | .adx .. | .strop .. | .repstrop .. => true
  | .bin .adc .. | .bin .sbb .. | .rot .rcl .. | .rot .rcr .. | .flagop .cmc => true
  | .loop .loope .. | .loop .loopne .. => true
  | _ => false

/-- ⭐ T1 (D636): IF, IOPL, NT and ID of state `i`, from the bits of `(i + 9) mod 32`, at CPL 0, the only ring that x86isa
answers for. The offset is chosen so that, with the states' own flags, every two of `pushfq`'s twelve bits meet in all four
combinations: the guard below. -/
def sysPattern (i : Nat) : Sys :=
  let k := (i + 9) % 32
  { cpl := 0, if_ := k.testBit 0, iopl := BitVec.ofNat 2 (k / 2), nt := k.testBit 3, id := k.testBit 4 }

/-- ⭐ T1 (D636): the quadword `popfq` finds at RSP in state `i`: a multiple of an odd constant, with TF (bit 8) and AC (bit 18)
cleared, because the model refuses a value that sets either and x86isa goes on. Every other bit moves over the states, the
reserved ones and bits 63:32 included. -/
def popfValue (i : Nat) : BitVec 64 := (0x9E3779B97F4A7C15 * BitVec.ofNat 64 (i + 1)) &&& ~~~0x40100#64

/-- ⭐ T1 (D636): the states of the four forms, IN PLACE of the shared ones and not after them: the shared states with
`sysPattern`; for `popfq` the designed quadword at RSP besides; for `pushfq`, which reads the seven flags, `flagStates` too,
because SF = OF in every shared state (D651). -/
def sysStates (k : SysFlagOp) (ps : List Cpu) : List Cpu :=
  let qs := match k with
    | .pushfq => ps ++ flagStates ps.length
    | _ => ps
  qs.zipIdx.map fun (s, i) =>
    let s := { s with sys := sysPattern i }
    match k with
    | .popfq => { s with mem := s.mem.writeSize .q (s.regs.get .rsp) (popfValue i) }
    | _ => s

/-- ⭐ T2 (D637): the states of the forms that draw, IN PLACE of the shared ones: RBX and RSI complemented. In every shared state
both are low addresses, so their upper halves are 0 already, and a `cpuid` that left RBX alone or an `rdrandl %esi` that kept
bits 63:32 would agree everywhere. No form here reads memory. -/
def envStates (ps : List Cpu) : List Cpu :=
  ps.map fun s => { s with regs := (s.regs.set .rbx (~~~(s.regs.get .rbx))).set .rsi (~~~(s.regs.get .rsi)) }

-- the registers these vectors write each hold a bit above 32 in some state; RBX and RSI of the shared states never do
#guard [GPR.rax, .rbx, .rcx, .rdx, .rsi].all fun r => (envStates (preStates 1 8)).any fun s => s.regs.get r >>> 32 != 0
#guard [GPR.rbx, .rsi].all fun r => (preStates 1 8).all fun s => s.regs.get r >>> 32 == 0

/-- Do the values hold every two of the named bits in all four combinations? -/
def pairsCovered (bits : List Nat) (vs : List (BitVec 64)) : Bool :=
  bits.all fun a => bits.all fun b => b ≤ a ||
    [(false, false), (false, true), (true, false), (true, true)].all fun (p, q) =>
      vs.any fun v => v.getLsbD a == p && v.getLsbD b == q

/-- The bits of the image that a form can move: the seven flags, IF, IOPL's two, NT and ID. -/
def imageBits : List Nat := [0, 2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 21]

-- what `pushfq` pushes and what `popfq` loads each hold every pair of those bits in all four combinations, so a form that
-- reads one bit for another is seen; and the shared states alone do not (SF = OF, D651)
#guard pairsCovered imageBits ((sysStates .pushfq (preStates 1 8)).map fun s => rflagsImage s.flags s.sys)
#guard pairsCovered imageBits ((sysStates .popfq (preStates 1 8)).map fun s => s.mem.readSize .q (s.regs.get .rsp))
#guard !pairsCovered imageBits ((preStates 1 8).map fun s => rflagsImage s.flags s.sys)
-- and each loaded bit meets a pre-state that differs from it both ways, so a bit that `popfq` keeps is seen
#guard imageBits.all fun b => [(false, true), (true, false)].all fun (p, q) => (sysStates .popfq (preStates 1 8)).any fun s =>
  (rflagsImage s.flags s.sys).getLsbD b == p && (s.mem.readSize .q (s.regs.get .rsp)).getLsbD b == q

/-- ⭐ D653 (row 383): the 64-bit lane `k` of the uncoupled states' XMM registers: a positive finite number read as one binary64 or as two
binary32, so that no square root, compare or conversion meets a sign or a NaN there. -/
def uncoupledLane (k : Nat) : BitVec 64 := 0x3FF100003F810000 + BitVec.ofNat 64 k * 0x0001020300030405

/-- D653: one uncoupled state: the registers and the three swept quadwords given one by one, XMM0-15 from lane `32 * j + 1` on, MM0-7 from
`mm`. RBX, RSP and the segment bases stay, because the compared windows hang on them; TOP is 0 and the tag word is `mkPre`'s. -/
def mkUncoupled (j fseed : Nat) (rax rcx rdx rsi rdi rbp r8 r9 m2000 m1fe8 m2010 mm rip : BitVec 64) : Cpu :=
  let s := mkPre rax rcx fseed
  let step : BitVec 64 := 0x1010101010101010
  let mms (i : Nat) : BitVec 64 := mm + BitVec.ofNat 64 i * 0x1101110111011101
  { s with
    regs := { s.regs with rdx := rdx, rsi := rsi, rdi := rdi, rbp := rbp, r8 := r8, r9 := r9, r10 := r9 + step, r11 := r9 + 2 * step,
                            r12 := r9 + 3 * step, r13 := r9 + 4 * step, r14 := r9 + 5 * step, r15 := r9 + 6 * step }
    mem := ((s.mem.writeSize .q 0x2000 m2000).writeSize .q 0x1fe8 m1fe8).writeSize .q 0x2010 m2010
    rip := rip
    xmm := XmmReg.all.foldl (fun xs r =>
      let k := 32 * j + 2 * r.index.val
      xs.set r (((uncoupledLane (k + 2)).setWidth 128 <<< 64) ||| (uncoupledLane (k + 1)).setWidth 128)) s.xmm
    mmx := { s.mmx with mm0 := mms 0, mm1 := mms 1, mm2 := mms 2, mm3 := mms 3, mm4 := mms 4, mm5 := mms 5, mm6 := mms 6, mm7 := mms 7 } }

/-- ⭐⭐⭐ D653 (row 383) — THE TWO STATES IN WHICH THE INPUTS THAT MOVE TOGETHER DO NOT. In all 91 shared states RCX, the quadword at
RBX and XMM0's low half are one value and MM0 is its complement, so a `movq %rcx, %xmm0` that wrote nothing below bit 64 agreed
everywhere; and RIP is 0x400000 in every one, so a step that kept 32 bits of it did too. R8 is the same in both states while R9 to R15
move; RSI and RDI each repeat a shared value beside a new one of the other. The first has SF without OF, the second OF without SF.
RCX, RDX and the dwords in memory are non-negative at every width: a bit offset stays near the window, and an MXCSR load is legal.
⛔ They come LAST in a vector's own list, after every designed state, and not into `preStates`: `memory_operand_mirrors_rcx` says there that
`[0x2000]` is RCX, and every designed state would move by two. -/
def decoupleStates (base : Nat) : List Cpu :=
  [ mkUncoupled 0 16 0x0000123456789A21 0x0000234500000025 0x17 0x1ff0 0x2010 0x7ff0 0x0102030405060708 0x1112131415161718
      0x00003F8000005F80 0x00004B1200002A34 0x00006C5600004D78 0x8102830485068708 0x400000
  , mkUncoupled 1 32 0x000000003456789B 0x31 0x29 0x1fe8 0x2008 0x7ff8 0x0102030405060708 0x1A1B1C1D1E1F1011
      0x00007F8000001F80 0x00005E1100003F22 0x00002B3300001C44 0xB405B607B809BA0B 0x00007FFF12345678 ].zipIdx.map fun (s, j) =>
    { s with mxcsr := mxcsrFor (base + j), xmm := zmmHiPattern (ymmHiPattern s.xmm (base + j)) (base + j) }

/-- D653: does the instruction read or write memory at an address relative to RIP? LEA does neither. -/
def ripOperand (v : Vec) : Bool := (opOperands v.instr.op).any fun
  | .mem e => e.ripRel
  | _ => false

/-- D653: the values an instruction can take its operand from, in one state. -/
def namedInputs (s : Cpu) : List (BitVec 64) :=
  [ s.regs.rax, s.regs.rcx, s.regs.rdx, s.regs.r8, s.regs.r9, s.regs.r10, s.regs.r11, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15
  , s.mem.readSize .q 0x2000, s.mem.readSize .q 0x1fe8, s.mem.readSize .q 0x2010, (s.getXmm .x0).setWidth 64, (s.getXmm .x0 >>> 64).setWidth 64
  , (s.getXmm .x1).setWidth 64, (s.getXmm .x1 >>> 64).setWidth 64, s.mmx.mm0 ]

/-- D653: no two of the values are equal and none is another's complement, in the low 32 bits and at 64. -/
def allApart (vs : List (BitVec 64)) : Bool :=
  let ps := vs.zipIdx
  ps.all fun (x, i) => ps.all fun (y, j) => i == j ||
    (x != y && x != ~~~y && x.setWidth 32 != y.setWidth 32 && x.setWidth 32 != ~~~(y.setWidth 32))

-- each of the two holds the nineteen named inputs apart, and no shared state does
#guard (decoupleStates 91).all fun s => allApart (namedInputs s)
#guard (preStates 1 8).all fun s => !allApart (namedInputs s)

/-- D653: a state made of RAX, RDX and RCX (and the quadword at RBX, which is RCX's), like `mkPre`'s, with RDX given and not RAX's complement. -/
def mkArith (a d c : BitVec 64) (fseed : Nat) : Cpu :=
  let s := mkPre a c fseed
  { s with regs := { s.regs with rdx := d } }

/-- D653: MXCSR and the upper vector halves by index, as `preStates` gives them. -/
def withIndex (base : Nat) (ss : List Cpu) : List Cpu :=
  ss.zipIdx.map fun (s, j) => { s with mxcsr := mxcsrFor (base + j), xmm := zmmHiPattern (ymmHiPattern s.xmm (base + j)) (base + j) }

/-- ⭐⭐ D653 (row 387) — THE EDGES OF MULTIPLY AND DIVIDE, which no shared state reaches. The seed is 33 (CF and OF set) where the product fits,
so a form that leaves them is seen, and 0 where it does not. In order: the lowest quotient of IDIV at each width, which is IMUL's product
of -2^(w-1) too; the highest at .b and .q; the first quotient below the range at each width, with 2^31 - 1 as IMUL's product at .d; the first above it
(-2^(w-1) divided by -1); DIV's quotient of FFH; MUL's product of 2^32; and IMUL's product of -2^(w-1) - 1 at each width. -/
def mulDivEdgeStates (base : Nat) : List Cpu :=
  let n : BitVec 64 := 0xFFFFFFFFFFFFFFFF
  let m3 : BitVec 64 := 0xFFFFFFFFFFFFFFFD
  withIndex base
    [ mkArith 0x80 0 1 33, mkArith 0x8000 n 1 33, mkArith 0x80000000 n 1 33, mkArith 0x8000000000000000 n 1 33
    , mkArith 0x7F 0 1 33, mkArith 0x7FFFFFFFFFFFFFFF 0 1 33
    , mkArith 0xFF7F 0 1 33, mkArith 0x7FFF n 1 33, mkArith 0x7FFFFFFF n 1 33, mkArith 0x7FFFFFFFFFFFFFFF n 1 33
    , mkArith 0xFF80 0 n 0, mkArith 0x8000 n n 0, mkArith 0x80000000 n n 0, mkArith 0x8000000000000000 n n 0
    , mkArith 0xFEFF 0 0xFF 0, mkArith 0x10000 0 0x10000 0
    , mkArith m3 0 0x2B 0, mkArith m3 0 0x2AAB 0, mkArith m3 0 0x2AAAAAAB 0, mkArith m3 0 0x2AAAAAAAAAAAAAAB 0 ]

/-- D653: the forms that run `mulDivEdgeStates`. -/
def isMulDivEdgeVec (v : Vec) : Bool :=
  match v.instr.op with
  | .muldiv .. | .imulr .. => true
  | _ => false

/-- ⭐⭐ D653 (row 387) — THE COUNTS FROM CL that decide a rule and that no shared state holds: 8 with CF clear (SAR and ROR at .b), 9 with CF set (a
whole turn of RCR at .b, which leaves CF), 32 with CF clear (the count is five bits: nothing moves), 16 with CF clear and 17 with CF set
(the same two at .w). -/
def shiftClEdgeStates (base : Nat) : List Cpu :=
  withIndex base
    [ mkPre 0x8181818181818181 8 0, mkPre 0x0101010101010101 9 1, mkPre 0x8000000180000081 0x20 0
    , mkPre 0x8181818181818181 16 0, mkPre 0x0101010101010101 17 1 ]

/-- D653: the forms that run `shiftClEdgeStates`, those that count by CL. RCL and RCR run `flagStates` before them. -/
def isShiftClEdgeVec (v : Vec) : Bool :=
  match v.instr.op with
  | .shift _ _ _ .cl | .rot _ _ _ .cl | .dshift _ _ _ _ .cl => true
  | _ => false

/-- ⭐⭐⭐ D678 (row 430) — THE EDGES OF A CANONICAL ADDRESS: the last one below the gap, the first and the last inside it, and the first above it. No branch
target of the 93 lies near them, so there a rule of any width from 48 to 57 bits gives the verdicts of the right one. -/
def canonicalEdges : List (BitVec 64) :=
  [ 0x00007FFFFFFFFFFF, 0x0000800000000000, 0xFFFF7FFFFFFFFFFF, 0xFFFF800000000000 ]

/-- D678: the targets of an indirect jump, call or return: the four edges, and two canonical patterns that hold every bit below 47 both ways. RAX, the
quadword at RBX and the one at RSP each hold another of the six in every state. -/
def branchEdgeStates (base : Nat) : List Cpu :=
  let ts := canonicalEdges ++ [0x00002AAAAAAAAAAA, 0xFFFFD55555555555]
  withIndex base ((ts.zip ((ts.rotateLeft 1).zip (ts.rotateLeft 2))).zipIdx.map fun ((a, c, r), j) =>
    mkFrame a c (13 * j) r 0x7ff0 0x00000000DEADBEEF)

#guard (branchEdgeStates 93).all fun s =>
  let a := s.regs.rax; let c := s.mem.readSize .q s.regs.rbx; let r := s.mem.readSize .q s.regs.rsp
  a != c && a != r && c != r

/-- D678: the forms that run `branchEdgeStates`. -/
def isBranchEdgeVec (v : Vec) : Bool :=
  match v.instr.op with
  | .jmp (.indirect _) | .call (.indirect _) | .ret => true
  | _ => false

/-- D678: a bit offset in RCX that puts the byte of `btq %rcx, (%rbx)` at each of the four edges, bit 0 and bit 7 in turn, with CF set before. -/
def bitEdgeStates (base : Nat) : List Cpu :=
  withIndex base (canonicalEdges.zipIdx.map fun (t, j) =>
    mkPre 0x5555555555555555 (((t - 0x2000) <<< 3) ||| (if j % 2 == 0 then 0 else 7)) 1)

/-- D678: the one vector that runs `bitEdgeStates`. BT stores nothing; a store out there is outside the watched windows and lasts into later cases. -/
def isBitEdgeVec (v : Vec) : Bool :=
  match v.instr.op with
  | .bit .bt .q (.mem e) (.reg .rcx _) => e.seg.isNone && e.disp == 0 && e.index.isNone && e.base == some .rbx
  | _ => false

/-- ⭐⭐ D678 (row 430) — THIRTY-TWO DIVIDES WHOSE QUOTIENT IS IN RANGE AT EVERY WIDTH, for the vectors that the shared states make stop almost everywhere
(`idivl %edx` ran once in 113). The divisor stands in RCX, RSI, RBP, R14, R15 and at RBX. IDIV: each byte of the upper half is one sign and
below 16 in magnitude, each byte of the divisor one sign and 64 or more, so the four pairs of signs come eight times each. DIV: the upper half is a subset of the
divisor's bits without bit 0, so it is smaller at each width. IDIV by RDX has a quotient only for EDX = -1 and EAX above 80000000H. -/
def divideStates (signed byRdx : Bool) (base : Nat) : List Cpu :=
  let low : BitVec 64 := 0x0F0F0F0F0F0F0F0F
  withIndex base ((List.range 32).map fun k =>
    let r : BitVec 64 := 0x9E3779B97F4A7C15 * BitVec.ofNat 64 (k + 1)
    let y : BitVec 64 := 0xA0761D6478BD642F * BitVec.ofNat 64 (k + 1)
    let (hi, d) : BitVec 64 × BitVec 64 :=
      if byRdx then (y ||| 0xFFFFFFFF, y)
      else if signed then
        ( (r >>> 4 &&& low) ||| (if k % 2 == 1 then 0xF0F0F0F0F0F0F0F0 else 0)
        , (y &&& 0x3F3F3F3F3F3F3F3F) ||| (if k / 2 % 2 == 1 then 0x8080808080808080 else 0x4040404040404040) )
      else ((y ||| 1) &&& r &&& 0xFFFFFFFFFFFFFFFE, y ||| 1)
    let lo : BitVec 64 := if byRdx then r ||| 0x80000001 else (r &&& 0xFFFFFFFFFFFF00FF) ||| ((hi &&& 0xFF) <<< 8)
    let s := mkArith lo hi d k
    { s with regs := { s.regs with rsi := d, rbp := d, r14 := d, r15 := d } })

/-- D678: the states that come after the uncoupled ones, for the forms that have any. -/
def edgeStates (v : Vec) (base : Nat) : List Cpu :=
  if isBranchEdgeVec v then branchEdgeStates base
  else if isBitEdgeVec v then bitEdgeStates base
  else match v.instr.op with
    | .muldiv .div .. => divideStates false false base
    | .muldiv .idiv _ (.reg .rdx _) => divideStates true true base
    | .muldiv .idiv .. => divideStates true false base
    | _ => []

/-- ⭐⭐ D432 F4 (C) — THE STATES ONE VECTOR RUNS: `preStates` for every vector, and for the MXCSR moves alone
`mxcsrLoadStates` after them, at indices 88-95 of the differential's emission. ⭐ D436 F7 (A): the legacy compares alone
run `cmpStates` after them, at indices 88-111, and CVTPS2PD's two `cvtps2pdStates`, at 88-93. ⭐ D437 part A: MINPD and
MAXPD's five run `minmaxStates`, at 88-97. ⭐ D600 §5: the two loads through FS with no displacement run `preStates` with FS's
base moved (`fsBareBase`), and not the shared ones. ⭐ D651: the forms that read a flag run `flagStates` after them, at
91-122. ⭐ D636: the four forms of the flags image run `sysStates`, and not the shared ones, and D637's draws `envStates`. ⭐ D653: every vector but those nine runs the two `decoupleStates` last;
multiply and divide run `mulDivEdgeStates` before them, and the counts from CL `shiftClEdgeStates`. ⭐ D678: after the uncoupled two, the indirect branches and RET run
`branchEdgeStates`, one bit string `bitEdgeStates`, and DIV and IDIV `divideStates`. No earlier case moves: each list is the old one with states after it. -/
def statesFor (v : Vec) (seed : UInt64) (nRandom : Nat) : List Cpu :=
  let ps := preStates seed nRandom
  -- D653: the two uncoupled states, after whatever the vector runs. A form whose memory operand is relative to RIP keeps the shared RIP in them: at
  -- 0x7FFF12345678 the operand would leave the watched windows, where a store is not compared and lasts into the next case (D653 §7)
  let atRip (s : Cpu) : Cpu := if ripOperand v then { s with rip := 0x400000 } else s
  -- D678: and after those two, the states of `edgeStates`, so that the uncoupled ones keep their numbers
  let last (ss : List Cpu) : List Cpu :=
    let ss := ss ++ (decoupleStates ss.length).map atRip
    ss ++ edgeStates v ss.length
  if isMxcsrVec v then last (ps ++ mxcsrLoadStates ps.length)
  else if isCmpVec v then last (ps ++ cmpStates ps.length)
  else if isCvtps2pdVec v then last (ps ++ cvtps2pdStates ps.length)
  else if isMinMaxPdVec v then last (ps ++ minmaxStates ps.length)
  else if isMulDivEdgeVec v then last (ps ++ mulDivEdgeStates ps.length)
  else if isFlagVec v || isShiftClEdgeVec v then
    let ss := if isFlagVec v then ps ++ flagStates ps.length else ps
    last (if isShiftClEdgeVec v then ss ++ shiftClEdgeStates ss.length else ss)
  else match v.instr.op with
    | .sysflag k => sysStates k ps
    | .env _ => envStates ps
    | _ => match fsBareBase v with
      | some b => (last ps).map fun s => { s with fsBase := b }
      | none => last ps

end X86.Tests
