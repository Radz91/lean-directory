import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- A writable range is in particular a readable (data) range.
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, h⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  -- Same-address little-endian round trip for every width (U16 included).
  have roundTrip : ∀ (m : Mem) (a v : Nat), v < 2 ^ (w.bytes * 8) →
      readByWidth (writeByWidth m a v w) a w = v := by
    intro m a v hv
    cases w with
    | byte => exact readU8_writeU8_same m a v hv
    | half =>
      show readU16 (writeU16 m a v) a = v
      unfold readU16
      show (writeU16 m a v).read a % 256 + (writeU16 m a v).read (a + 1) % 256 * 0x100 = v
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have hv' : v < 65536 := hv
      omega
    | word => exact readU32_writeU32_same m a v hv
    | dword => exact readU64_writeU64_same m a v hv
  -- The store takes its first (in-range, writable) branch.
  have hstx : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step, writable, if_true]
  rw [hstx]
  -- The load reads the same address, which is readable since the store did
  -- not change the region table or the registers.
  simp only [step, sameAddr, hrange, if_true]
  rw [RegFile.get_set_self _ _ _ notFp]
  exact roundTrip _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
