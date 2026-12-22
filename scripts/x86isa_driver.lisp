; x86lean differential driver — the ORACLE side.
;
; Reads the cases emitted by `x86lean-diff emit-acl2` (ordinary Lisp data — this
; file parses nothing; see Main.lean on why) and, for each, initialises an
; x86isa state, runs ONE step, and prints the post-state in the same record
; format the Lean side emits, so `x86lean-diff compare` can read both.
;
; PUBLIC SOURCE.  ACL2 x86isa is BSD-3-Clause, (c) 2015 Regents of the University
; of Texas.  Nothing from it is copied into x86lean; it is CONSULTED BY
; EXECUTION and its answers are recorded as evidence, never as theorems
; (TRUSTBASE.md, "What is validated, not proven").

; ⚠️ The include-books are NOT here.  This file opens with `in-package "X86ISA"`,
; and that package does not exist until a book carrying x86isa's portcullis has
; been included — so the includes must happen in the ACL2 package, BEFORE this
; file is `ld`-ed.  `scripts/run_differential.sh` does that.  (A first draft put
; them here and ACL2 answered "the argument to IN-PACKAGE must be a known
; package" on line 1, which is the correct error and an easy one to misread as a
; missing book.)

(in-package "X86ISA")

; ⭐ x86isa's OWN UNDEFINED-VALUE ORACLE, and why it has to be attached here.
;
; `create-undef` is a CONSTRAINED function in x86isa (machine/
; register-readers-and-writers.lisp): the model knows only that it returns a
; natural, never what natural.  That is the same refusal this project makes with
; `X86.Oracle` — Intel declines to define these bits, so the model declines too —
; and it means x86isa cannot EXECUTE an instruction with an undefined flag until
; somebody attaches a concrete generator.  The first differential run died at
; case 817, the first `and`, with "cannot ev the call of non-executable function
; CREATE-UNDEF".  That error is the two models agreeing about what they do not
; know.
;
; ⚠️ THE ATTACHMENT IS `nfix`, NOT A CONSTANT, AND THE CHOICE MATTERS.  A
; constant 0 would make x86isa's undefined bits agree with the all-zero oracle
; the Lean side runs under, the `undefined-region` class would never fire, and
; the run would look cleaner while testing strictly less.  `nfix` returns the
; seed counter, which varies per draw, so the undefined bits DISAGREE — and the
; run then has to demonstrate that it classifies them as explained rather than
; never meeting one.  Agreement obtained by making both sides guess the same way
; is not agreement about anything.
(defun x86l-undef (x) (declare (xargs :guard t)) (nfix x))
(defattach create-undef x86l-undef)

(set-state-ok t)
(program)

(defun x86l-hexdig (n) (char "0123456789abcdef" n))

(defun x86l-hexn (v k acc)
  (if (zp k) acc
    (x86l-hexn (ash v -4) (1- k) (cons (x86l-hexdig (logand v 15)) acc))))

(defun x86l-hex (v k) (coerce (x86l-hexn v k nil) 'string))

(defconst *x86l-gpr-names*
  '("rax" "rcx" "rdx" "rbx" "rsp" "rbp" "rsi" "rdi"
    "r8" "r9" "r10" "r11" "r12" "r13" "r14" "r15"))

(defun x86l-regs (i acc x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      acc
    (x86l-regs (1+ i)
               (concatenate 'string acc
                            (if (equal acc "") "" " ")
                            (nth i *x86l-gpr-names*) "="
                            (x86l-hex (n64 (rgfi i x86)) 16))
               x86)))

(defun x86l-bit (b) (if (equal b 1) "1" "0"))

(defun x86l-flags (x86)
  (declare (xargs :stobjs x86))
  (concatenate 'string
    "cf=" (x86l-bit (flgi :cf x86))
    " pf=" (x86l-bit (flgi :pf x86))
    " af=" (x86l-bit (flgi :af x86))
    " zf=" (x86l-bit (flgi :zf x86))
    " sf=" (x86l-bit (flgi :sf x86))
    " of=" (x86l-bit (flgi :of x86))
    " df=" (x86l-bit (flgi :df x86))
    ;; T1 of system mode (D636): the fields of RFLAGS outside the status flags, on EVERY case. The Lean side prints the same
    ;; four after its flags (`Sys.render`); a key missing on one side is the class `harness`, a red. The privilege level is
    ;; not here: no form writes it on either side, so a printed one would agree for ever.
    " if=" (x86l-bit (flgi :if x86))
    " iopl=" (x86l-hex (flgi :iopl x86) 1)
    " nt=" (x86l-bit (flgi :nt x86))
    " id=" (x86l-bit (flgi :id x86))))

; ⭐⭐⭐ THE VECTOR REGISTERS (P2 vector wave, batch 0 — THE HARNESS).
;
; ⛔ THIS IS WHY THE BATCH EXISTS.  This driver reported 16 GPRs, RIP, the flags
; and two memory windows.  The oracle EXECUTES the vector forms — measured, not
; assumed — so a P2 vector run would have executed every form on BOTH sides and
; compared NONE of their results, and an unobserved region does not report
; "unknown": it reports AGREEMENT.  Sixteen registers had to appear in this
; string before one line of vector semantics was written anywhere.
;
; `rx128` reads the low 128 bits of a ZMM register (x86isa's `xmm-access`
; regtype); `wx128` writes them.  Both are `:enabled` and `:inline` in
; machine/register-readers-and-writers.lisp, so no book beyond `x86` is needed.
;
; ⚠️ THE FORMAT IS A DUPLICATE ACROSS THE LANGUAGE BOUNDARY, exactly as the watch
; windows are, and it fails the same way: any drift makes every record differ and
; the whole run comes back as disagreement.  `scripts/check_xmm_format.py`
; compares the two sides directly, for the reason batch 15 wrote
; `check_windows.py`: discovering it through a four-minute oracle run is a
; twenty-millisecond question asked expensively.
(defun x86l-xmms (i acc x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      acc
    (x86l-xmms (1+ i)
               (concatenate 'string acc " xmm"
                            (coerce (explode-atom i 10) 'string) "="
                            (x86l-hex (rx128 i x86) 32))
               x86)))

(defun x86l-set-xmms (alist x86)
  (declare (xargs :stobjs x86))
  (if (or (atom alist) (not (consp (car alist))))
      x86
    (let* ((idx (caar alist))
           (val (cdar alist))
           (x86 (if (and (natp idx) (< idx 16) (natp val))
                    (wx128 idx val x86)
                  x86)))
      (x86l-set-xmms (cdr alist) x86))))

;; ⭐⭐⭐ V3 (D341): BITS 255:128 OF EACH ZMM REGISTER — THE YMM UPPER HALF.
;;
;; ⛔ WITHOUT THIS THE VEX.128 RULE IS UNOBSERVED. A VEX.128 write ZEROES bits
;; MAXVL-1:128 of its destination and a legacy SSE write PRESERVES them (SDM Vol. 1
;; §14.1.2), and `x86l-xmms` reads only bits 127:0 (`rx128`). A model and an oracle
;; that disagreed about the upper half would agree on every record (D27).
;;
;; `rz256` reads the low 256 bits of a ZMM register (machine/register-readers-and-
;; writers.lisp); bits 255:128 are that value shifted right by 128. The Lean side
;; prints the same sixteen fields from `Xmms.hi` (`Cpu.renderYmmHis`), and
;; `scripts/check_xmm_format.py` holds the two formats together.
(defun x86l-ymmhis (i acc x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      acc
    (x86l-ymmhis (1+ i)
                 (concatenate 'string acc " ymmhi"
                              (coerce (explode-atom i 10) 'string) "="
                              (x86l-hex (ash (rz256 i x86) -128) 32))
                 x86)))

;; ⭐ THE SEED, APPLIED AFTER `:xmms` AND THROUGH `wz256`, SO THE LOW HALF IS KEPT:
;; the value written is (hi << 128) | rz128, and `wz256`'s default regtype
;; (`*zmm-access*`) leaves bits 511:256 alone. ⛔ EVERY ONE OF THE SIXTEEN IS
;; WRITTEN ON EVERY CASE — a register the alist omits gets ZERO — because the
;; oracle's state PERSISTS between cases (D331): an upper half a VEX.128 case
;; zeroed, or one a previous case seeded, must not leak into the next pre-state.
(defun x86l-set-ymmhis (i alist x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      x86
    (let* ((hit (assoc i alist))
           (hi (if (and (consp hit) (natp (cdr hit))) (cdr hit) 0))
           (x86 (wz256 i (logior (ash (n128 hi) 128) (rz128 i x86)) x86)))
      (x86l-set-ymmhis (1+ i) alist x86))))

;; ⭐⭐ Z1-0 (D481): BITS 511:256 OF ZMM0-15, as `zmmhiN=<64 hex>`, after the `ymmhiN` fields. At MAXVL = 512 a VEX
;; write zeroes them (x86isa: `!zmmi-size` under `*vex-xmm-access*` / `*ymm-access*`) and a legacy SSE write keeps
;; them (`!xmmi-size`). `rz512` reads all 512 bits; bits 511:256 are that value shifted right by 256. The Lean side
;; prints the same sixteen fields from `Xmms.zhi` (`Cpu.renderZmmHis`); `scripts/check_xmm_format.py` holds the two.
(defun x86l-zmmhis (i acc x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      acc
    (x86l-zmmhis (1+ i)
                 (concatenate 'string acc " zmmhi"
                              (coerce (explode-atom i 10) 'string) "="
                              (x86l-hex (ash (rz512 i x86) -256) 64))
                 x86)))

;; ⭐ Z1-0's SEED, APPLIED AFTER `:xmms` AND `:ymmhis` AND THROUGH `wz512`, so bits 255:0 just written are kept: the
;; value is (zhi << 256) | rz256. ⛔ ALL SIXTEEN ON EVERY CASE (a register the alist omits gets ZERO), because the
;; oracle's state persists between cases (D331): bits a previous case seeded must not leak into the next pre-state.
(defun x86l-set-zmmhis (i alist x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 16))
      x86
    (let* ((hit (assoc i alist))
           (hi (if (and (consp hit) (natp (cdr hit))) (cdr hit) 0))
           (x86 (wz512 i (logior (ash (loghead 256 hi) 256) (rz256 i x86)) x86)))
      (x86l-set-zmmhis (1+ i) alist x86))))

;; ⭐⭐ MXCSR (sub-group B0, D266): one key per sticky flag and the control half as hex,
;; the same string `Cpu.renderMxcsr` builds. Per-flag keys, because a declared oracle
;; divergence is keyed on a FIELD and must be able to name one bit.
(defconst *x86l-mxcsr-flags* '("ie" "de" "ze" "oe" "ue" "pe"))

(defun x86l-mxcsr-keys (i v acc)
  (if (or (not (natp i)) (>= i 6))
      acc
    (x86l-mxcsr-keys (1+ i) v
                     (concatenate 'string acc " mxcsr." (nth i *x86l-mxcsr-flags*) "="
                                  (if (logbitp i v) "1" "0")))))

(defun x86l-mxcsr (x86)
  (declare (xargs :stobjs x86))
  (let ((v (mxcsr x86)))
    (concatenate 'string (x86l-mxcsr-keys 0 v "")
                 " mxcsr.ctl=" (x86l-hex (logand v #xffc0) 4))))

(defun x86l-window-bytes (addr n acc x86)
  (declare (xargs :stobjs x86))
  (if (zp n) (mv acc x86)
    (b* (((mv flg byte x86) (rml08 addr :r x86))
         (byte (if flg 0 byte)))
      (x86l-window-bytes (1+ addr) (1- n)
                         (concatenate 'string acc (x86l-hex byte 2)) x86))))

(defun x86l-windows (ws acc x86)
  (declare (xargs :stobjs x86))
  (if (endp ws) (mv acc x86)
    (b* ((w (car ws))
         ((mv s x86) (x86l-window-bytes (car w) (cdr w) "" x86)))
      (x86l-windows (cdr ws) (concatenate 'string acc " mem@"
                                          (x86l-hex (car w) 16) "=" s) x86))))

; The watch windows.  THIS IS A DUPLICATE of Tests/Vectors.lean `windows`,
; across a language boundary, and until P1 batch 15 a comment was the only thing
; holding the two together.  It fails LOUD rather than silent -- any drift makes
; every rendered record differ and the whole run comes back as disagreement --
; but discovering it costs a full ACL2 run, so `scripts/check_windows.py` now
; compares the two literals directly and is run by CI and by the selftest.
; Widened from (#x1ff0 . 32) in batch 15 to give RSI and RDI a margin in both
; directions; see the note on `windows` for why a backward step off the end of a
; window is a test that passes by construction.
(defconst *x86l-windows* '((#x1fe0 . 64) (#x7fe0 . 48)))

;; ⭐⭐ THE MMX CHANNEL (row 77 step b, D401): mm0..mm7 from x86isa's `mmx` (bits 63:0 of fp-data),
;; then the full 16-bit tag word and TOP (bits 13:11 of the status word). `Cpu.renderMmx` builds
;; the identical string, and `scripts/check_mmx_format.py` holds the two together.
(defun x86l-mmxs (i acc x86)
  (declare (xargs :stobjs x86))
  (if (or (not (natp i)) (>= i 8))
      (concatenate 'string acc
                   " fptag=" (x86l-hex (fp-tag x86) 4)
                   " fptop=" (x86l-hex (fp-statusBits->top (fp-status x86)) 1))
    (x86l-mmxs (1+ i)
               (concatenate 'string acc " mm"
                            (coerce (explode-atom i 10) 'string) "="
                            (x86l-hex (mmx i x86) 16))
               x86)))

;; Loads the case's MMX registers through `!mmx` (which also sets bits 79:64 to #xFFFF).
(defun x86l-set-mmxs (alist x86)
  (declare (xargs :stobjs x86))
  (if (or (atom alist) (not (consp (car alist))))
      x86
    (let* ((idx (caar alist))
           (val (cdar alist))
           (x86 (if (and (natp idx) (< idx 8) (unsigned-byte-p 64 val))
                    (!mmx idx val x86)
                  x86)))
      (x86l-set-mmxs (cdr alist) x86))))

(defun x86l-post (x86)
  (declare (xargs :stobjs x86))
  (b* (((mv wins x86) (x86l-windows *x86l-windows* "" x86)))
    (mv (concatenate 'string
          "POST " (x86l-regs 0 "" x86)
          (x86l-xmms 0 "" x86)
          (x86l-ymmhis 0 "" x86)
          (x86l-zmmhis 0 "" x86)
          " rip=" (x86l-hex (n64 (rip x86)) 16)
          " " (x86l-flags x86)
          (x86l-mxcsr x86)
          (x86l-mmxs 0 "" x86)
          ; ⚠️ BOTH FIELDS.  x86isa records a #GP(0) in `fault`, NOT in `ms` —
          ; and the first differential run read only `ms`, so eighty
          ; non-canonical branches came back as "x86isa did nothing, and its rip
          ; disagrees", with the oracle's own explanation invisible to the
          ; harness that was asking for it.
          " refused=" (if (or (ms x86) (fault x86)) "1" "0")
          wins)
        x86)))

; ⭐⭐ P2 ITEM 1 — THE FS AND GS SEGMENT BASES, AND WHY THEY ARE MSRs HERE.
;
; In 64-bit mode x86isa reads FS's and GS's bases out of the IA32_FS_BASE and
; IA32_GS_BASE model-specific registers (`segment-base-and-bounds`,
; machine/segmentation.lisp: the 64-bit arm is `(msri *ia32_fs_base-idx* x86)`
; and nothing else), NOT out of the hidden segment-descriptor registers that
; serve the 32-bit modes.  So the fifth argument of `init-x86-state-64` — the
; MSR alist, `nil` in every case this driver emitted before this batch — is
; where a segment base has to arrive.  The Lean side sends the VALUES
; (`:fsbase`/`:gsbase`); these two index constants are x86isa's own and stay on
; this side of the boundary.
;
; ⚠️ A CASE THAT OMITS THEM STILL WORKS AND MEANS BASE ZERO, which is what every
; pre-P2 case intends — so the emitter and this reader can be updated in either
; order without a run that silently compares the wrong thing.
(defun x86l-msrs (c)
  (let ((fs (cadr (assoc-keyword :fsbase c)))
        (gs (cadr (assoc-keyword :gsbase c))))
    (list (cons #.*ia32_fs_base-idx* (if fs fs 0))
          (cons #.*ia32_gs_base-idx* (if gs gs 0)))))

; ⭐⭐⭐ CR4.OSFXSR — THE CONTROL REGISTER THE DIFFERENTIAL PATH NEVER SET.
;
; ⛔ THIS IS THE WHOLE BATCH, and the gap it closes was invisible because the
; probe that already knew about it DOES NOT COME THROUGH HERE.
; `scripts/oracle_availability.py --p2` has carried a two-arm CR4 gate since the
; P2 roster run — it proved that x86isa executes `movdqa` at CR4=0x600 and
; refuses it at CR4=0 — but it proved that through an `init-x86-state-64` call
; IT BUILDS ITSELF (`measure_cr4`), not through `x86l-run-case`.  So the reading
; "the oracle can do SSE" was true of a call site that no differential run uses,
; while THIS one — the only one that feeds the comparator — went on passing
; `nil` for `ctrs` and would have raised #UD on every vector form.
;
; ⇒ 🔑 A CAPABILITY MEASURED ON A BYPASS PATH SAYS NOTHING ABOUT THE PATH THAT
; SHIPS.  Two call sites into the same oracle, and only the one nobody runs a
; differential through had been configured.
;
; Bit 9 is OSFXSR and bit 10 is OSXMMEXCPT: #x600 is what an OS sets when it has
; FXSAVE storage and an SSE-exception handler, and x86isa reads OSFXSR directly
; (`dispatch-macros.lisp`: `(equal (cr4Bits->osfxsr (cr4)) 0)` => `:ud`).
;
; ⚠️ WHY THIS IS A CONSTANT HERE AND NOT A FIELD IN THE EMITTED CASE.  The
; `:fsbase`/`:gsbase` precedent sends VALUES across the boundary because the Lean
; model HAS those values and they vary per pre-state.  It has no CR4 at all —
; `X86/State.lean` models no control register — so an emitted `:ctrs` would be a
; constant serialised 69,144 times with nothing on the Lean side to disagree
; with, i.e. a cross-language duplicate that no gate could hold together
; ([[feedback-duplicate-born-in-agreement]]).  Worse, it would GROW the emitted
; record, and `oracle_availability.py`'s `rewrite()` still reads `:bytes` off
; `c[1]` BY POSITION — the bet this repository has already lost twice (D-note on
; the `:mem` line).  One literal, on the side that owns it, reaching all three
; `ld` sites of this driver at once.
;
; ⚠️ WHAT THIS MODELS, STATED SO IT CAN BE HELD AGAINST US: x86lean assumes SSE
; is ENABLED and does not model the #UD that a real CR4.OSFXSR=0 would raise.
; That is a modelling choice, recorded in TRUSTBASE.md, not a value under test.
(defconst *x86l-ctrs* (list (cons #.*cr4* #x600)))

(defun x86l-run-case (c x86 state)
  (declare (xargs :stobjs (x86 state)))
  (b* ((id     (cadr (assoc-keyword :id c)))
       (rip0   (cadr (assoc-keyword :rip c)))
       (len    (cadr (assoc-keyword :len c)))
       (gprs   (cadr (assoc-keyword :gprs c)))
       (msrs   (x86l-msrs c))
       (rflags (cadr (assoc-keyword :rflags c)))
       (mem    (cadr (assoc-keyword :mem c)))
       (xmms   (cadr (assoc-keyword :xmms c)))
       (ymmhis (cadr (assoc-keyword :ymmhis c)))
       (zmmhis (cadr (assoc-keyword :zmmhis c)))
       (mx     (cadr (assoc-keyword :mxcsr c)))
       (mmxs   (cadr (assoc-keyword :mmxs c)))
       (ftag   (cadr (assoc-keyword :fptag c)))
       (ftop   (cadr (assoc-keyword :fptop c)))
       (x86 (!app-view t x86))
       ((mv flg x86)
        (init-x86-state-64 nil rip0 gprs *x86l-ctrs* msrs nil nil nil nil rflags mem x86))
       ((when flg)
        (prog2$ (cw "CASE id=~s0 len=~x1~%POST init-error~%" id len)
                (mv x86 state)))
       ;; ⚠️ AFTER `init-x86-state-64`, WHICH TAKES NO XMM ARGUMENT.  A case
       ;; that omits `:xmms` leaves them zero, which is what every pre-vector
       ;; case intends — so emitter and reader can be updated in either order
       ;; without a run that silently compares the wrong thing.
       (x86 (x86l-set-xmms xmms x86))
       ;; ⭐ V3 (D341): AFTER `:xmms`, so `wz256` keeps the low half just written.
       (x86 (x86l-set-ymmhis 0 ymmhis x86))
       ;; ⭐ Z1-0 (D481): AFTER `:ymmhis`, so `wz512` keeps bits 255:0 just written.
       (x86 (x86l-set-zmmhis 0 zmmhis x86))
       ;; ⛔ EVERY CASE, and the power-up value when a case omits it: `init-x86-state-64`
       ;; does NOT reset MXCSR (D265 §4), so without this a sticky flag raised by one case
       ;; is read as the next case's pre-state.
       (x86 (!mxcsr (if (natp mx) mx #x1f80) x86))
       ;; ⭐⭐ D401: THE MMX FILE, THE TAG WORD AND TOP, ON EVERY CASE. `init-x86-state-64` resets
       ;; none of them and the stobj's `fp-tag` starts at 0, so without these one case's values are
       ;; the next case's pre-state. A case that omits them gets zero registers, tag #xFFFF (all
       ;; empty) and a status word of 0 — the Lean defaults. The WHOLE status word is written (TOP
       ;; at bits 13:11, everything else 0), so no x87 bit a previous case left can survive.
       (x86 (x86l-set-mmxs (if (consp mmxs) mmxs (list (cons 0 0) (cons 1 0) (cons 2 0) (cons 3 0)
                                                       (cons 4 0) (cons 5 0) (cons 6 0) (cons 7 0)))
                           x86))
       (x86 (!fp-tag (if (natp ftag) ftag #xffff) x86))
       (x86 (!fp-status (if (and (natp ftop) (< ftop 8)) (ash ftop 11) 0) x86))
       (x86 (x86-fetch-decode-execute x86))
       ((mv post x86) (x86l-post x86)))
    (prog2$ (cw "CASE id=~s0 len=~x1~%~s2~%" id len post)
            (mv x86 state))))

(defun x86l-run-all (cs x86 state)
  (declare (xargs :stobjs (x86 state)))
  (if (endp cs) (mv x86 state)
    (b* (((mv x86 state) (x86l-run-case (car cs) x86 state)))
      (x86l-run-all (cdr cs) x86 state))))
