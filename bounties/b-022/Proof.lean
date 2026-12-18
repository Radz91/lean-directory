import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have bPK : ∀ {β : Type} (p1 p2 : Ptr) (f : Bool → SolanaM β),
    SolanaM.bind (pubkeyEq p1 p2) f s = f (decide (LeanSVM.Verify.readPubkey s p1 = LeanSVM.Verify.readPubkey s p2)) s := by
    intro _ p1 p2 f; unfold SolanaM.bind
    rw [(LeanSVM.Verify.pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩]
  have bLoad8 : ∀ {β : Type} (q : UInt64) (f : UInt8 → SolanaM β) (t : SvmState),
    SolanaM.bind (rawLoadU8 q) f t = f (t.readU8 q) t := fun _ _ _ => rfl
  have bLoad64 : ∀ {β : Type} (q : UInt64) (f : UInt64 → SolanaM β) (t : SvmState),
    SolanaM.bind (rawLoadU64 q) f t = f (t.readU64 q) t := fun _ _ _ => rfl
  have bStore64 : ∀ {β : Type} (q v : UInt64) (f : Unit → SolanaM β) (t : SvmState),
    SolanaM.bind (rawStoreU64 q v) f t = f () (t.writeU64 q v) := fun _ _ _ _ => rfl
  have aStore64 : ∀ (q v : UInt64) (t : SvmState), rawStoreU64 q v t = .ok () (t.writeU64 q v) :=
    fun _ _ _ => rfl
  have bPure : ∀ {α β : Type} (x : α) (f : α → SolanaM β) (t : SvmState),
    SolanaM.bind (SolanaM.pure x) f t = f x t := fun _ _ _ => rfl
  have bFail : ∀ {α β : Type} (e : UInt64) (f : α → SolanaM β) (t : SvmState),
    SolanaM.bind (SolanaM.fail e) f t = .err e t := fun _ _ _ => rfl
  have bIte : ∀ {α β : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (f : α → SolanaM β)
    (t : SvmState), SolanaM.bind (if c then A else B) f t =
    if c then SolanaM.bind A f t else SolanaM.bind B f t := by
    intros; split <;> rfl
  have bAssoc : ∀ {α β γ : Type} (m : SolanaM α) (g : α → SolanaM β) (f : β → SolanaM γ)
    (t : SvmState), SolanaM.bind (SolanaM.bind m g) f t =
    SolanaM.bind m (fun x => SolanaM.bind (g x) f) t := by
    intro _ _ _ m g f t; unfold SolanaM.bind; cases m t <;> rfl
  have aIte : ∀ {α : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (t : SvmState),
    (if c then A else B) t = if c then A t else B t := by
    intros; split <;> rfl
  unfold Geppetto.AccountView.close at h
  simp only [Geppetto.AccountView.requireWritable, LeanSVM.requireWritable,
    LeanSVM.AccountView.requireWritable, LeanSVM.AccountView.isWritable] at h
  simp only [bind, pure, SolanaM.require, AccountView.lamports,
    AccountView.setLamports, AccountView.dataLen, checkedAdd64,
    bPK, bLoad8, bLoad64, bStore64, aStore64, bPure, bFail, bIte, bAssoc, aIte] at h
  -- Address arithmetic: nothing below wraps past 2^64.
  have toNatAdd : ∀ a c : UInt64, a.toNat + c.toNat < 2 ^ 64 → (a + c).toNat = a.toNat + c.toNat := by
    intro a c hac; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hac
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hRL : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 :=
    toNatAdd _ _ (by have : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl; omega)
  have h80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 :=
    toNatAdd _ _ (by have : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl; omega)
  have h88 : (AccountView.dataPtr target).toNat = target.toNat + 88 :=
    toNatAdd _ _ (by have : (ABI.accDataOffset : UInt64).toNat = 88 := rfl; omega)
  have h40 : (AccountView.ownerPtr target).toNat = target.toNat + 40 :=
    toNatAdd _ _ (by have : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl; omega)
  have h48 : (AccountView.ownerPtr target + 8).toNat = target.toNat + 48 := by
    rw [toNatAdd _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega), h40]; rfl
  have h56 : (AccountView.ownerPtr target + 16).toNat = target.toNat + 56 := by
    rw [toNatAdd _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega), h40]; rfl
  have h64 : (AccountView.ownerPtr target + 24).toNat = target.toNat + 64 := by
    rw [toNatAdd _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega), h40]; rfl
  have hD : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
    target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have := UInt64.le_iff_toNat_le.mp hd
      rw [toNatAdd _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega)] at this
      have h40' : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := h40
      rw [h40'] at this; exact this
    · right
      have := UInt64.le_iff_toNat_le.mp hd
      have h96 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        have h88' : (target + ABI.accDataOffset).toNat = target.toNat + 88 := h88
        rw [toNatAdd _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega), h88']; rfl
      rw [h96] at this; exact this
  -- Read-over-write for disjoint 8-byte words, and byte frames for the owner words.
  have rdD : ∀ (t : SvmState) (a b v : UInt64), a.toNat ≤ 2 ^ 64 - 9 → b.toNat ≤ 2 ^ 64 - 9 →
    (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) → (t.writeU64 a v).readU64 b = t.readU64 b := by
    intro t a b v ha hb hab
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine SvmState.readU64_writeU64_disjoint t a b v ?_ (UInt64.le_iff_toNat_le.mpr (by omega))
      (UInt64.le_iff_toNat_le.mpr (by omega))
    rcases hab with hab | hab
    · left; apply UInt64.le_iff_toNat_le.mpr; rw [toNatAdd _ _ (by omega)]; omega
    · right; apply UInt64.le_iff_toNat_le.mpr; rw [toNatAdd _ _ (by omega)]; omega
  have memOut : ∀ (t : SvmState) (a x v : UInt64), a.toNat ≤ 2 ^ 64 - 9 →
    (x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) → (t.writeU64 a v).mem x = t.mem x := by
    intro t a x v ha hx
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine SvmState.mem_writeU64_outside t a x v (UInt64.le_iff_toNat_le.mpr (by omega)) ?_
    rcases hx with hx | hx
    · left; exact UInt64.lt_iff_toNat_lt.mpr hx
    · right; apply UInt64.le_iff_toNat_le.mpr; rw [toNatAdd _ _ (by omega)]; omega
  -- The last five writes (data_len and the four owner words) keep both lamport words and zero the rest.
  have key : ∀ (S : SvmState) (sum : UInt64),
    S.readU64 (target + ABI.accLamportsOffset) = 0 →
    S.readU64 (recipient + ABI.accLamportsOffset) = sum →
    let F := ((((S.writeU64 (target + ABI.accDataLenOffset) 0).writeU64 (AccountView.ownerPtr target) 0).writeU64
      (AccountView.ownerPtr target + 8) 0).writeU64 (AccountView.ownerPtr target + 16) 0).writeU64
      (AccountView.ownerPtr target + 24) 0
    F.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    F.readU64 (recipient + ABI.accLamportsOffset) = sum ∧
    F.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → F.mem (target + ABI.accOwnerOffset + k) = 0 := by
    intro S sum hS0 hS1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        rdD _ _ _ _ (by omega) (by omega) (by omega), hS0]
    · rw [rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        rdD _ _ _ _ (by omega) (by omega) (by omega), hS1]
    · rw [rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        rdD _ _ _ _ (by omega) (by omega) (by omega), rdD _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]
    · intro k hk
      have hk' : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
      have hX : (target + ABI.accOwnerOffset + k).toNat = target.toNat + 40 + k.toNat := by
        have h40' : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := h40
        rw [toNatAdd _ _ (by omega), h40']
      have zin : ∀ (t : SvmState) (a : UInt64), a.toNat ≤ 2 ^ 64 - 9 →
        a.toNat ≤ (target + ABI.accOwnerOffset + k).toNat →
        (target + ABI.accOwnerOffset + k).toNat < a.toNat + 8 →
        (t.writeU64 a 0).mem (target + ABI.accOwnerOffset + k) = 0 := by
        intro t a ha h1 h2
        exact LeanSVM.CPI.mem_writeU64_zero_inside t a _ (by omega) h1 h2
      by_cases k0 : k.toNat < 8
      · rw [memOut _ _ _ _ (by omega) (by omega), memOut _ _ _ _ (by omega) (by omega),
          memOut _ _ _ _ (by omega) (by omega), zin _ _ (by omega) (by omega) (by omega)]
      by_cases k1 : k.toNat < 16
      · rw [memOut _ _ _ _ (by omega) (by omega), memOut _ _ _ _ (by omega) (by omega),
          zin _ _ (by omega) (by omega) (by omega)]
      by_cases k2 : k.toNat < 24
      · rw [memOut _ _ _ _ (by omega) (by omega), zin _ _ (by omega) (by omega) (by omega)]
      · rw [zin _ _ (by omega) (by omega) (by omega)]
  -- The first two writes: target lamports := 0, recipient lamports := sum.
  have sumRead : ∀ (sum : UInt64),
    let S2 := (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64 (recipient + ABI.accLamportsOffset) sum
    S2.readU64 (target + ABI.accLamportsOffset) = 0 ∧ S2.readU64 (recipient + ABI.accLamportsOffset) = sum := by
    intro sum
    refine ⟨?_, SvmState.readU64_writeU64_same _ _ _⟩
    rw [rdD _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  have iteImp : ∀ {α : Type} (c : Prop) (inst : Decidable c) (A B X : α) (Q : Prop),
    (A = X → Q) → (B = X → Q) → @ite _ c inst A B = X → Q := by
    intro _ c inst A B X Q hA hB h
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at h; exact hA h
    · simp only [hc, ↓reduceIte] at h; exact hB h
  revert h
  repeat' (refine iteImp _ _ _ _ _ _ ?_ ?_)
  all_goals (intro h; cases h)
  · -- dlen ≥ 8: the discriminator word is zeroed too
    obtain ⟨a0, a1⟩ := sumRead (s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset))
    exact key _ _ (by rw [rdD _ _ _ _ (by omega) (by omega) (by omega)]; exact a0)
      (by rw [rdD _ _ _ _ (by omega) (by omega) (by omega)]; exact a1)
  · obtain ⟨a0, a1⟩ := sumRead (s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset))
    exact key _ _ a0 a1
