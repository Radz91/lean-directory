import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
      if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
    p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
    ms.threshold ≤ p.approved.length := by
  -- Invariant carried through the vote fold.
  have inv_step : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
    (q.approved.Nodup ∧ ∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
    (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) = .ok q' →
    (q'.approved.Nodup ∧ ∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) := by
    intro q q' v ⟨hnd, hperm⟩ hstep
    cases hv : v.1
    · -- reject: approved' = removeKey member approved
      rw [hv] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      unfold proposalReject at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      cases hst : q.status with
      | active _ =>
        rw [hst] at hstep
        dsimp only at hstep
        split at hstep; · cases hstep
        split at hstep; · cases hstep
        cases hstep
        exact ⟨Proofs.nodup_removeKey _ _ hnd,
          fun k hk => hperm k (Proofs.mem_removeKey_imp _ _ _ hk)⟩
      | _ => rw [hst] at hstep; cases hstep
    · -- approve: approved' = insertKeySorted member approved, member has vote permission
      rw [hv] at hstep
      simp only [↓reduceIte] at hstep
      unfold proposalApprove at hstep
      split at hstep; · cases hstep
      split at hstep; · cases hstep
      rename_i _ hvote
      have hvote' : ms.memberHasPermission v.2.1 .vote = true := by simpa using hvote
      cases hst : q.status with
      | active _ =>
        rw [hst] at hstep
        dsimp only at hstep
        split at hstep; · cases hstep
        split at hstep; · cases hstep
        rename_i hnotA
        have hnotMem : v.2.1 ∉ q.approved := fun hmem => hnotA (List.contains_iff_mem.mpr hmem)
        cases hstep
        refine ⟨Proofs.nodup_insertKeySorted_of_not_mem _ _ hnd hnotMem, fun k hk => ?_⟩
        rcases (Proofs.mem_insertKeySorted _ _ _).mp hk with rfl | hk'
        · exact hvote'
        · exact hperm k hk'
      | _ => rw [hst] at hstep; cases hstep
  -- Generalised fold: the invariant holds at the end, and an Approved end state came from an
  -- approve step that reached the threshold (nothing can follow an Approved status).
  have fold : ∀ (vs : List (Bool × Pubkey × Int)) (q : Proposal),
    (q.approved.Nodup ∧ ∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
    (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) →
    vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
      if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) q = .ok p →
    (p.approved.Nodup ∧ ∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t, p.status = .approved t → ms.threshold ≤ p.approved.length) := by
    intro vs
    induction vs with
    | nil =>
      intro q hq hthr hf
      simp only [List.foldlM_nil] at hf
      cases hf
      exact ⟨hq, hthr⟩
    | cons v vs ih =>
      intro q hq hthr hf
      rw [List.foldlM_cons] at hf
      cases hs : (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
        rw [hs] at hf
        cases hf
      | ok q' =>
        rw [hs] at hf
        refine ih q' (inv_step q q' v hq hs) ?_ hf
        intro t ht
        cases hv : v.1
        · -- a reject step never produces Approved
          rw [hv] at hs
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          unfold proposalReject at hs
          split at hs; · cases hs
          split at hs; · cases hs
          cases hst : q.status with
          | active _ =>
            rw [hst] at hs
            dsimp only at hs
            split at hs; · cases hs
            split at hs; · cases hs
            cases hs
            dsimp only at ht
            split at ht
            · cases ht
            · cases ht
          | _ => rw [hst] at hs; cases hs
        · rw [hv] at hs
          simp only [↓reduceIte] at hs
          exact Proofs.proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 t hs ht
  -- The created proposal is Active with no approvals.
  have h0 : p0.approved = [] ∧ ∀ t, p0.status ≠ .approved t := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, fun t h => by cases h⟩
  have res := fold votes p0
    ⟨by rw [h0.1]; exact List.nodup_nil, by rw [h0.1]; intro k hk; cases hk⟩
    (fun t ht => absurd ht (h0.2 t)) hrun
  exact ⟨res.1.1, res.1.2, res.2 ts happ⟩
