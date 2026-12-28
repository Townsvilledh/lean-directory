import LeanMultisig.Model.Proofs

open LeanMultisig.Model

/-- Invariant maintained by every vote step: the approval list is duplicate-free
    and disjoint from the rejection list, every approver holds the vote
    permission, and an approved status implies the threshold is met. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_approved_eq (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalApprove ms q member now = .ok q') :
    q'.approved = insertKeySorted member q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_approved_eq (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalReject ms q member now = .ok q') :
    q'.approved = removeKey member q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_status_ne_approved (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now ts : Int)
    (h : proposalReject ms q member now = .ok q') :
    q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only
      split
      · intro happ; cases happ
      · intro happ; cases happ
  | _ => rw [hst] at h; cases h

private theorem approve_preserves_inv (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : VoteInv ms q)
    (h : proposalApprove ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' member now
      hndA hndR hdisj h
  have hvote : ms.memberHasPermission member .vote = true :=
    (Proofs.proposalApprove_requires_vote ms q q' member now h).2
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [approve_approved_eq ms q q' member now h,
      Proofs.mem_insertKeySorted] at hk
    cases hk with
    | inl hkm => subst hkm; exact hvote
    | inr hkq => exact hperm k hkq
  · intro ts happ
    exact Proofs.proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem reject_preserves_inv (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : VoteInv ms q)
    (h : proposalReject ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' member now
      hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [reject_approved_eq ms q q' member now h] at hk
    exact hperm k (Proofs.mem_removeKey_imp member k q.approved hk)
  · intro ts happ
    exact absurd happ (reject_status_ne_approved ms q q' member now ts h)

private theorem run_preserves_inv (ms : Multisig)
    (votes : List (Bool × Pubkey × Int)) :
    ∀ (q p : Proposal), VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      VoteInv ms p := by
  induction votes with
  | nil =>
      intro q p hinv h
      simp only [List.foldlM_nil, pure, Except.pure] at h
      cases h
      exact hinv
  | cons v vs ih =>
      intro q p hinv h
      rw [List.foldlM_cons] at h
      cases hvb : v.1 with
      | true =>
          simp only [hvb, ite_true] at h
          cases hstep : proposalApprove ms q v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at h
              cases h
          | ok q' =>
              rw [hstep] at h
              dsimp only [bind, Except.bind] at h
              exact ih q' p (approve_preserves_inv ms q q' v.2.1 v.2.2 hinv hstep) h
      | false =>
          simp only [hvb] at h
          cases hstep : proposalReject ms q v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at h
              cases h
          | ok q' =>
              rw [hstep] at h
              dsimp only [bind, Except.bind] at h
              exact ih q' p (reject_preserves_inv ms q q' v.2.1 v.2.2 hinv hstep) h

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
  have hinv0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' happ'
    simp at happ'
  have hinv := run_preserves_inv ms votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩
