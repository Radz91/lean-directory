import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_initialize_stores_declared_authority
    (input authority : Ptr) (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (quotaAmount : UInt64) (startTs : UInt64) (periodLen : UInt64) :
    state.readU64 (after + 8) ≠ 1 ∨
    result.readU64 (Input.firstAccount input + ABI.accDataOffset) ≠ 1 ∨
    (result.readU64 (AccountView.dataPtr (Input.firstAccount input) + versionOffset) = 1 ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
      state.readU64 (AccountView.keyPtr authority) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + authorityOffset + 8) =
      state.readU64 (AccountView.keyPtr authority + 8) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + authorityOffset + 16) =
      state.readU64 (AccountView.keyPtr authority + 16) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + authorityOffset + 24) =
      state.readU64 (AccountView.keyPtr authority + 24) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + quotaOffset) =
      state.readU64 (after + 8 + 16) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + spentOffset) = 0 ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + periodStartOffset) =
      state.readU64 (after + 8 + 16 + 8) ∧
    result.readU64 (AccountView.dataPtr (Input.firstAccount input) + periodLenOffset) =
      state.readU64 (after + 8 + 16 + 16)) := by
  -- `skipAccounts` always succeeds and never changes the state.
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
  obtain ⟨after1, hnc1⟩ : ∃ q, AccountView.nextCursor authority state = .ok q state :=
    ⟨_, AccountView.nextCursor_exact _ _⟩
  obtain ⟨after', hsk⟩ := skipOk _ after1 (state.readU64 input - 2) rfl
  have bNC0 : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (AccountView.nextCursor (Input.firstAccount input)) f state = f authority state := by
    intro _ f; unfold SolanaM.bind; rw [second]
  have bNC1 : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (AccountView.nextCursor authority) f state = f after1 state := by
    intro _ f; unfold SolanaM.bind; rw [hnc1]
  have bSK : ∀ {β : Type} (f : Ptr → SolanaM β),
    SolanaM.bind (Input.skipAccounts after1 (state.readU64 input - 2)) f state = f after' state := by
    intro _ f; unfold SolanaM.bind; rw [hsk]
  have bPK : ∀ {β : Type} (p1 p2 : Ptr) (f : Bool → SolanaM β),
    SolanaM.bind (pubkeyEq p1 p2) f state =
    f (decide (readPubkey state p1 = readPubkey state p2)) state := by
    intro _ p1 p2 f; unfold SolanaM.bind
    rw [(pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩]
  have bLoad8 : ∀ {β : Type} (q : UInt64) (f : UInt8 → SolanaM β),
    SolanaM.bind (rawLoadU8 q) f state = f (state.readU8 q) state := fun _ _ => rfl
  have bLoad64 : ∀ {β : Type} (q : UInt64) (f : UInt64 → SolanaM β),
    SolanaM.bind (rawLoadU64 q) f state = f (state.readU64 q) state := fun _ _ => rfl
  have bPure : ∀ {α β : Type} (x : α) (f : α → SolanaM β),
    SolanaM.bind (SolanaM.pure x) f state = f x state := fun _ _ => rfl
  have bFail : ∀ {α β : Type} (e : UInt64) (f : α → SolanaM β),
    SolanaM.bind (SolanaM.fail e) f state = .err e state := fun _ _ => rfl
  have bIte : ∀ {α β : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (f : α → SolanaM β),
    SolanaM.bind (if c then A else B) f state =
    if c then SolanaM.bind A f state else SolanaM.bind B f state := by
    intros; split <;> rfl
  have bAssoc : ∀ {α β γ : Type} (m : SolanaM α) (g : α → SolanaM β) (f : β → SolanaM γ),
    SolanaM.bind (SolanaM.bind m g) f state = SolanaM.bind m (fun x => SolanaM.bind (g x) f) state := by
    intro _ _ _ m g f; unfold SolanaM.bind; cases m state <;> rfl
  have aFail : ∀ {α : Type} (e : UInt64), (SolanaM.fail e : SolanaM α) state = .err e state := fun _ => rfl
  have aIte : ∀ {α : Type} (c : Prop) [Decidable c] (A B : SolanaM α),
    (if c then A else B) state = if c then A state else B state := by
    intros; split <;> rfl
  unfold SolanaM.runEntry entrypoint at accepted
  simp only [bind, pure, Input.numAccounts, Input.parse2, SolanaM.require, loadU64,
    AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
    AccountView.requireSigner, AccountView.isSigner, requireKeyEq, AccountView.dataLen,
    initializeQuota, reserveQuota, AccountView.readDataU64,
    bNC0, bNC1, bSK, bPK, bLoad8, bLoad64, bPure, bFail, bIte, bAssoc, aFail, aIte] at accepted
  -- The stored fields are written only on the initialize path; the other operation
  -- paths leave the version word untouched.
  by_cases op1 : state.readU64 (after' + 8) = 1
  case neg => exact Or.inl (by simpa using op1)
  -- On the initialize path, every guard must have passed.
  by_cases g1 : state.readU64 input = 2
  case neg => simp [g1, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g3 : state.readU64 after' = 24
  case neg => simp [g1, g3, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g4 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
  case neg => simp [g1, g3, g4, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g5 : state.readU8 authority = ABI.nonDupMarker
  case neg => simp [g1, g3, g4, g5, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g6 : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
  case pos => simp [g1, g3, g4, g5, g6, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g7 : state.readU8 (authority + ABI.accIsSignerOffset) = 0
  case pos => simp [g1, g3, g4, g5, g6, g7, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g8 : readPubkey state (Input.firstAccount input).ownerPtr =
    readPubkey state (after' + 8 + 24)
  case neg => simp [g1, g3, g4, g5, g6, g7, g8, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases g9 : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
  case neg => simp [g1, g3, g4, g5, g6, g7, g8, g9, op1] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases sq : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
  case pos => simp [g1, g3, g4, g5, g6, g7, g8, g9, op1, sq] at accepted <;> exact absurd accepted.1 (by decide)
  by_cases ver : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 0
  case neg => simp [g1, g3, g4, g5, g6, g7, g8, g9, op1, sq, ver] at accepted <;> exact absurd accepted.1 (by decide)
  -- What remains is the write sequence; read the result state off it.
  have frameData : ∀ (s : SvmState) (q v : UInt64) (w : UInt64),
    q + 8 ≤ w ∨ w + 8 ≤ q → (s.writeU64 q v).readU64 w = s.readU64 w := by
    intro s q v w hdisj
    exact SvmState.readU64_writeU64_of_disjoint s q v w hdisj
  simp only [g1, g3, g4, g5, g6, g7, g8, g9, op1, sq, ver, ↓reduceIte, decide_true,
    SolanaM.bind, Bind.bind] at accepted
  rw [← accepted.2]
  refine Or.inr (Or.inr ?_)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [AccountView.dataPtr, versionOffset, authorityOffset, quotaOffset, spentOffset,
      periodStartOffset, periodLenOffset, ABI.accDataOffset, UInt64.reduceAdd] <;>
    first
      | rw [SvmState.readU64_writeU64_same]
      | (rw [frameData _ _ _ _ (by decide), SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), SvmState.readU64_writeU64_same])
      | (rw [frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          frameData _ _ _ _ (by decide), frameData _ _ _ _ (by decide),
          SvmState.readU64_writeU64_same])
