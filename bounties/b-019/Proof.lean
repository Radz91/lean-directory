import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have bLoad8 : ∀ {β : Type} (q : UInt64) (f : UInt8 → SolanaM β) (t : SvmState),
    SolanaM.bind (rawLoadU8 q) f t = f (t.readU8 q) t := fun _ _ _ => rfl
  have bLoad64 : ∀ {β : Type} (q : UInt64) (f : UInt64 → SolanaM β) (t : SvmState),
    SolanaM.bind (rawLoadU64 q) f t = f (t.readU64 q) t := fun _ _ _ => rfl
  have bPure : ∀ {α β : Type} (x : α) (f : α → SolanaM β) (t : SvmState),
    SolanaM.bind (SolanaM.pure x) f t = f x t := fun _ _ _ => rfl
  have bFail : ∀ {α β : Type} (e : UInt64) (f : α → SolanaM β) (t : SvmState),
    SolanaM.bind (SolanaM.fail e) f t = .err e t := fun _ _ _ => rfl
  have bIte : ∀ {α β : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (f : α → SolanaM β) (t : SvmState),
    SolanaM.bind (if c then A else B) f t = if c then SolanaM.bind A f t else SolanaM.bind B f t := by
    intros; split <;> rfl
  have bAssoc : ∀ {α β γ : Type} (m : SolanaM α) (g : α → SolanaM β) (f : β → SolanaM γ) (t : SvmState),
    SolanaM.bind (SolanaM.bind m g) f t = SolanaM.bind m (fun x => SolanaM.bind (g x) f) t := by
    intro _ _ _ m g f t; unfold SolanaM.bind; cases m t <;> rfl
  have aPure : ∀ {α : Type} (x : α) (t : SvmState), SolanaM.pure x t = .ok x t := fun _ _ => rfl
  have aFail : ∀ {α : Type} (e : UInt64) (t : SvmState), (SolanaM.fail e : SolanaM α) t = .err e t := fun _ _ => rfl
  have aIte : ∀ {α : Type} (c : Prop) [Decidable c] (A B : SolanaM α) (t : SvmState),
    (if c then A else B) t = if c then A t else B t := by
    intros; split <;> rfl
  unfold LeanBunker.Action.decode LeanBunker.Action.takeOpt at h
  simp only [bind, pure, SolanaM.require, loadU8, loadU64, bLoad8, bLoad64, bPure, bFail, bIte, bAssoc,
    aPure, aFail, aIte] at h
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_true, UInt64.reduceAdd, UInt64.add_zero, LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY, LeanBunker.Action.TAG_SET_THRESHOLD, LeanBunker.Action.WITHDRAW_LEN, LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN, LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.Action.SET_THRESHOLD_LEN, LeanBunker.RAW_PUBKEY_LEN] at h
  -- Walk the decoder's branch tree. Failing branches give `.err _ = .ok _`.
  by_cases c0 : len ≥ 1
  case neg => rw [ite_eq_right c0] at h; cases h
  rw [ite_eq_left c0] at h
  by_cases t0 : s.readU8 p = 0
  · rw [ite_eq_left t0] at h
    by_cases l : len = 73
    · rw [ite_eq_left l] at h; cases h; exact Or.inl ⟨t0, l⟩
    · rw [ite_eq_right l] at h; cases h
  rw [ite_eq_right t0] at h
  by_cases t1 : s.readU8 p = 1
  · rw [ite_eq_left t1] at h
    by_cases l : len = 65
    · rw [ite_eq_left l] at h; cases h; exact Or.inr (Or.inl ⟨t1, l⟩)
    · rw [ite_eq_right l] at h; cases h
  rw [ite_eq_right t1] at h
  by_cases t2 : s.readU8 p = 2
  case neg =>
    rw [ite_eq_right t2] at h
    by_cases t3 : s.readU8 p = 3
    · rw [ite_eq_left t3] at h
      by_cases l : len = 899
      · rw [ite_eq_left l] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t3, l⟩)))
      · rw [ite_eq_right l] at h; cases h
    rw [ite_eq_right t3] at h
    by_cases t4 : s.readU8 p = 4
    · rw [ite_eq_left t4] at h
      by_cases l : len = 2
      · rw [ite_eq_left l] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t4, l⟩)))
      · rw [ite_eq_right l] at h; cases h
    rw [ite_eq_right t4] at h; cases h
  -- SetLockup.
  rw [ite_eq_left t2] at h
  refine Or.inr (Or.inr (Or.inl ?_))
  by_cases g33 : (33 : UInt64) < len
  case neg => rw [ite_eq_right g33] at h; cases h
  rw [ite_eq_left g33] at h
  by_cases f33 : s.readU8 (p + 33) = 0
  · rw [ite_eq_left f33] at h
    by_cases g34 : (34 : UInt64) < len
    case neg => rw [ite_eq_right g34] at h; cases h
    rw [ite_eq_left g34] at h
    by_cases f34 : s.readU8 (p + 34) = 0
    · rw [ite_eq_left f34] at h
      by_cases g35 : (35 : UInt64) < len
      case neg => rw [ite_eq_right g35] at h; cases h
      rw [ite_eq_left g35] at h
      by_cases f35 : s.readU8 (p + 35) = 0
      · rw [ite_eq_left f35] at h
        by_cases l : (36 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33, f34, f35, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, true_and]
      · rw [ite_eq_right f35] at h
        by_cases f35' : s.readU8 (p + 35) = 1 ∧ (68 : UInt64) ≤ len
        case neg => rw [ite_eq_right f35'] at h; cases h
        rw [ite_eq_left f35'] at h
        by_cases l : (68 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33, f34, f35'.1, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.reduceAdd, true_and]
    · rw [ite_eq_right f34] at h
      by_cases f34' : s.readU8 (p + 34) = 1 ∧ (43 : UInt64) ≤ len
      case neg => rw [ite_eq_right f34'] at h; cases h
      rw [ite_eq_left f34'] at h
      by_cases g43 : (43 : UInt64) < len
      case neg => rw [ite_eq_right g43] at h; cases h
      rw [ite_eq_left g43] at h
      by_cases f43 : s.readU8 (p + 43) = 0
      · rw [ite_eq_left f43] at h
        by_cases l : (44 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33, f34'.1, f43, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
      · rw [ite_eq_right f43] at h
        by_cases f43' : s.readU8 (p + 43) = 1 ∧ (76 : UInt64) ≤ len
        case neg => rw [ite_eq_right f43'] at h; cases h
        rw [ite_eq_left f43'] at h
        by_cases l : (76 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33, f34'.1, f43'.1, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
  · rw [ite_eq_right f33] at h
    by_cases f33' : s.readU8 (p + 33) = 1 ∧ (42 : UInt64) ≤ len
    case neg => rw [ite_eq_right f33'] at h; cases h
    rw [ite_eq_left f33'] at h
    by_cases g42 : (42 : UInt64) < len
    case neg => rw [ite_eq_right g42] at h; cases h
    rw [ite_eq_left g42] at h
    by_cases f42 : s.readU8 (p + 42) = 0
    · rw [ite_eq_left f42] at h
      by_cases g43 : (43 : UInt64) < len
      case neg => rw [ite_eq_right g43] at h; cases h
      rw [ite_eq_left g43] at h
      by_cases f43 : s.readU8 (p + 43) = 0
      · rw [ite_eq_left f43] at h
        by_cases l : (44 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33'.1, f42, f43, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
      · rw [ite_eq_right f43] at h
        by_cases f43' : s.readU8 (p + 43) = 1 ∧ (76 : UInt64) ≤ len
        case neg => rw [ite_eq_right f43'] at h; cases h
        rw [ite_eq_left f43'] at h
        by_cases l : (76 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33'.1, f42, f43'.1, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
    · rw [ite_eq_right f42] at h
      by_cases f42' : s.readU8 (p + 42) = 1 ∧ (51 : UInt64) ≤ len
      case neg => rw [ite_eq_right f42'] at h; cases h
      rw [ite_eq_left f42'] at h
      by_cases g51 : (51 : UInt64) < len
      case neg => rw [ite_eq_right g51] at h; cases h
      rw [ite_eq_left g51] at h
      by_cases f51 : s.readU8 (p + 51) = 0
      · rw [ite_eq_left f51] at h
        by_cases l : (52 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33'.1, f42'.1, f51, ← l, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
      · rw [ite_eq_right f51] at h
        by_cases f51' : s.readU8 (p + 51) = 1 ∧ (84 : UInt64) ≤ len
        case neg => rw [ite_eq_right f51'] at h; cases h
        rw [ite_eq_left f51'] at h
        by_cases l : (84 : UInt64) = len
        case neg => rw [ite_eq_right l] at h; cases h
        rw [ite_eq_left l] at h; cases h
        simp only [t2, f33'.1, f42'.1, f51'.1, ← l, ↓reduceIte,
          UInt64.add_assoc, UInt64.reduceAdd, true_and]
