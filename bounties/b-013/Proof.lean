import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have skipOk : ∀ (n : Nat) (c : Ptr) (r : UInt64), r.toNat = n →
    ∃ q, Input.skipAccounts c r state = .ok q state := by
    intro n
    induction n with
    | zero =>
      intro c r hr
      have hr0 : r = 0 := UInt64.toNat_inj.mp hr
      subst hr0
      exact ⟨c, by unfold Input.skipAccounts; rfl⟩
    | succ k ih =>
      intro c r hr
      have hne : r ≠ 0 := fun h0 => by subst h0; cases hr
      have hsub : (r - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      obtain ⟨q, hq⟩ := ih _ (r - 1) hsub
      refine ⟨q, ?_⟩
      rw [Input.skipAccounts]
      simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind]
      rw [AccountView.nextCursor_exact]
      exact hq
  obtain ⟨acc1, hnc0⟩ : ∃ q, AccountView.nextCursor (Input.firstAccount input) state = .ok q state :=
    ⟨_, AccountView.nextCursor_exact _ _⟩
  obtain ⟨after1, hnc1⟩ : ∃ q, AccountView.nextCursor acc1 state = .ok q state :=
    ⟨_, AccountView.nextCursor_exact _ _⟩
  obtain ⟨after, hsk⟩ := skipOk _ after1 (state.readU64 input - 2) rfl
  have bNC0 : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (AccountView.nextCursor (Input.firstAccount input)) f state = f acc1 state := by
    intro _ f; unfold SolanaM.bind; rw [hnc0]
  have bNC1 : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (AccountView.nextCursor acc1) f state = f after1 state := by
    intro _ f; unfold SolanaM.bind; rw [hnc1]
  have bSK : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (Input.skipAccounts after1 (state.readU64 input - 2)) f state = f after state := by
    intro _ f; unfold SolanaM.bind; rw [hsk]
  have bPK : ∀ {β : Type} (p1 p2 : Ptr) (f : Bool → SolanaM β),
    SolanaM.bind (pubkeyEq p1 p2) f state =
    f (decide (readPubkey state p1 = readPubkey state p2)) state := by
    intro _ p1 p2 f; unfold SolanaM.bind
    rw [(pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩]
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
  have aFail : ∀ {α : Type} (e : UInt64) (t : SvmState), (SolanaM.fail e : SolanaM α) t = .err e t :=
    fun _ _ => rfl
  have aIte : ∀ {α : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (t : SvmState),
    (if c then A else B) t = if c then A t else B t := by
    intros; split <;> rfl
  -- Pushes an implication through one `if` of the decoded tree.
  have iteImp : ∀ {α : Type} (c : Prop) (inst : Decidable c) (A B X : α) (Q : Prop),
    (A = X → Q) → (B = X → Q) → @ite _ c inst A B = X → Q := by
    intro _ c inst A B X Q hA hB h
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at h; exact hA h
    · simp only [hc, ↓reduceIte] at h; exact hB h
  -- A u64 write inside the quota's 72 data bytes leaves `addr` untouched.
  have frameW : ∀ (t : SvmState) (a v : UInt64) (k : Nat), k + 8 ≤ 72 →
    a.toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + k →
    (t.writeU64 a v).readU8 addr = t.readU8 addr := by
    intro t a v k hk ha
    have hne : ∀ c : UInt64, c.toNat < 8 → addr ≠ a + c := by
      intro c hc heq
      have h1 : addr.toNat = a.toNat + c.toNat := by
        rw [heq, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hne0 : addr ≠ a := by
      intro heq; have := hne 0 (by decide); rw [UInt64.add_zero] at this; exact this heq
    unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
    simp only [UInt64.add_assoc, UInt64.reduceAdd, beq_iff_eq, hne0, hne 1 (by decide), hne 2 (by decide),
      hne 3 (by decide), hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      ↓reduceIte]
  have frameData : ∀ (t : SvmState) (v off : UInt64), off.toNat + 8 ≤ 72 →
    (t.writeU64 (Input.firstAccount input + (ABI.accDataOffset + off)) v).readU8 addr = t.readU8 addr := by
    intro t v off hoff
    refine frameW t _ v off.toNat hoff ?_
    rw [← UInt64.add_assoc]
    change (AccountView.dataPtr (Input.firstAccount input) + off).toNat = _
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have frameKey : ∀ (t : SvmState) (v j : UInt64), j.toNat + 8 ≤ 32 →
    (t.writeU64 ((Input.firstAccount input).dataPtr + authorityOffset + j) v).readU8 addr =
    t.readU8 addr := by
    intro t v j hj
    refine frameW t _ v (8 + j.toNat) (by omega) ?_
    have h8 : (authorityOffset : UInt64).toNat = 8 := rfl
    have hD8 : ((Input.firstAccount input).dataPtr + authorityOffset).toNat =
      (Input.firstAccount input).dataPtr.toNat + 8 := by
      rw [UInt64.toNat_add, h8]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, hD8, Nat.mod_eq_of_lt (by omega)]
    omega
  have frameKey0 : ∀ (t : SvmState) (v : UInt64),
    (t.writeU64 ((Input.firstAccount input).dataPtr + authorityOffset) v).readU8 addr =
    t.readU8 addr := by
    intro t v
    have := frameKey t v 0 (by decide)
    rwa [UInt64.add_zero] at this
  cases hE : entrypoint input state with
  | err c s' =>
    have hc0 : c ≠ 0 := by
      unfold entrypoint at hE
      simp only [bind, pure, Input.numAccounts, Input.parse2, SolanaM.require, loadU64,
        AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
        AccountView.requireSigner, AccountView.isSigner, requireKeyEq, AccountView.dataLen,
        initializeQuota, reserveQuota, AccountView.readDataU64, AccountView.writeDataU64, pubkeyCopy,
        reserve, bNC0, bNC1, bSK, bPK, bLoad8, bLoad64, bStore64, aStore64, bPure, bFail, bIte, bAssoc,
        aFail, aIte] at hE
      revert hE
      repeat' (refine iteImp _ _ _ _ _ _ ?_ ?_)
      all_goals (intro h; cases h)
      all_goals decide
    unfold SolanaM.runEntry at accepted
    rw [hE] at accepted
    exact absurd (congrArg Prod.fst accepted) hc0
  | ok u s' =>
    unfold SolanaM.runEntry at accepted
    rw [hE] at accepted
    have hres : s' = result := congrArg Prod.snd accepted
    subst hres
    unfold entrypoint at hE
    simp only [bind, pure, Input.numAccounts, Input.parse2, SolanaM.require, loadU64,
      AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
      AccountView.requireSigner, AccountView.isSigner, requireKeyEq, AccountView.dataLen,
      initializeQuota, reserveQuota, AccountView.readDataU64, AccountView.writeDataU64, pubkeyCopy,
      reserve, bNC0, bNC1, bSK, bPK, bLoad8, bLoad64, bStore64, aStore64, bPure, bFail, bIte, bAssoc,
      aFail, aIte] at hE
    revert hE
    repeat' (refine iteImp _ _ _ _ _ _ ?_ ?_)
    all_goals (intro h; cases h)
    all_goals simp (disch := decide) only [frameData, frameKey, frameKey0]
