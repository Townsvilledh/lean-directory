import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def ErrNe {α : Type} (m : SolanaM α) (s : SvmState) : Prop :=
  ∀ code s', m s = .err code s' → code ≠ 0

private theorem bind_errNe {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : ErrNe m s) (hf : ∀ a s1, ErrNe (f a) s1) : ErrNe (m >>= f) s := by
  intro code s' h
  cases hm' : m s with
  | err c s1 =>
    have he : (m >>= f) s = .err c s1 := by simp [Bind.bind, SolanaM.bind, hm']
    rw [he] at h
    cases h
    exact hm code s' hm'
  | ok a s1 =>
    have he : (m >>= f) s = f a s1 := by simp [Bind.bind, SolanaM.bind, hm']
    rw [he] at h
    exact hf a s1 code s' h

private theorem require_errNe {cond : Bool} {code0 : UInt64} (h0 : code0 ≠ 0) (s : SvmState) :
    ErrNe (SolanaM.require cond code0) s := by
  intro code s' h
  unfold SolanaM.require at h
  cases cond <;> simp [SolanaM.pure, SolanaM.fail] at h
  obtain ⟨rfl, -⟩ := h
  exact h0

private theorem fail_errNe {α : Type} {code0 : UInt64} (h0 : code0 ≠ 0) (s : SvmState) :
    ErrNe (SolanaM.fail code0 : SolanaM α) s := by
  intro code s' h
  simp [SolanaM.fail] at h
  obtain ⟨rfl, -⟩ := h
  exact h0

private theorem pure_errNe {α : Type} (a : α) (s : SvmState) :
    ErrNe (Pure.pure a : SolanaM α) s := by
  intro code s' h
  simp [Pure.pure, SolanaM.pure] at h

private theorem rawLoadU8_errNe (ptr : Ptr) (s : SvmState) : ErrNe (rawLoadU8 ptr) s := by
  intro code s' h
  simp [rawLoadU8] at h

private theorem rawLoadU64_errNe (ptr : Ptr) (s : SvmState) : ErrNe (rawLoadU64 ptr) s := by
  intro code s' h
  simp [rawLoadU64] at h

private theorem rawStoreU64_errNe (ptr v : UInt64) (s : SvmState) :
    ErrNe (rawStoreU64 ptr v) s := by
  intro code s' h
  simp [rawStoreU64] at h

private theorem loadU64_errNe (ptr off : UInt64) (s : SvmState) : ErrNe (loadU64 ptr off) s :=
  rawLoadU64_errNe (ptr + off) s

private theorem numAccounts_errNe (input : Ptr) (s : SvmState) :
    ErrNe (Input.numAccounts input) s :=
  rawLoadU64_errNe input s

private theorem dataLen_errNe (acc : AccountView) (s : SvmState) :
    ErrNe (AccountView.dataLen acc) s :=
  rawLoadU64_errNe (acc + ABI.accDataLenOffset) s

private theorem readDataU64_errNe (acc : AccountView) (off : UInt64) (s : SvmState) :
    ErrNe (AccountView.readDataU64 acc off) s :=
  rawLoadU64_errNe (acc + (ABI.accDataOffset + off)) s

private theorem writeDataU64_errNe (acc : AccountView) (off v : UInt64) (s : SvmState) :
    ErrNe (AccountView.writeDataU64 acc off v) s :=
  rawStoreU64_errNe (acc + (ABI.accDataOffset + off)) v s

private theorem pubkeyEq_errNe (p1 p2 : Ptr) (s : SvmState) : ErrNe (pubkeyEq p1 p2) s := by
  intro code s' h
  have hok := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩
  rw [hok] at h
  cases h

private theorem pubkeyCopy_errNe (dst src : Ptr) (s : SvmState) :
    ErrNe (pubkeyCopy dst src) s := by
  unfold pubkeyCopy
  refine bind_errNe (rawLoadU64_errNe src s) ?_
  intro _ s1
  refine bind_errNe (rawStoreU64_errNe dst _ s1) ?_
  intro _ s2
  refine bind_errNe (rawLoadU64_errNe (src + 8) s2) ?_
  intro _ s3
  refine bind_errNe (rawStoreU64_errNe (dst + 8) _ s3) ?_
  intro _ s4
  refine bind_errNe (rawLoadU64_errNe (src + 16) s4) ?_
  intro _ s5
  refine bind_errNe (rawStoreU64_errNe (dst + 16) _ s5) ?_
  intro _ s6
  refine bind_errNe (rawLoadU64_errNe (src + 24) s6) ?_
  intro _ s7
  exact rawStoreU64_errNe (dst + 24) _ s7

private theorem nextCursor_errNe (acc : AccountView) (s : SvmState) :
    ErrNe (AccountView.nextCursor acc) s := by
  intro code s' h
  rw [AccountView.nextCursor_exact] at h
  cases h

private theorem skipAccounts_errNe (cursor : Ptr) (rem : UInt64) (s : SvmState) :
    ErrNe (Input.skipAccounts cursor rem) s := by
  suffices ∀ (n : Nat) (c : Ptr) (r : UInt64) (s : SvmState), r.toNat = n →
      ErrNe (Input.skipAccounts c r) s from this rem.toNat cursor rem s rfl
  intro n
  induction n with
  | zero =>
    intro c r s hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    intro code s' h
    rw [Input.skipAccounts] at h
    simp [Pure.pure, SolanaM.pure] at h
  | succ k ih =>
    intro c r s hr
    have hne : r ≠ 0 := fun h0 => by subst h0; cases hr
    intro code s' h
    rw [Input.skipAccounts] at h
    simp only [hne, ↓reduceDIte] at h
    have hsub : (r - 1).toNat = k := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
      omega
    exact bind_errNe (nextCursor_errNe c s) (fun next s1 => ih next (r - 1) s1 hsub) code s' h

private theorem parse2_errNe (input : Ptr) (s : SvmState) : ErrNe (Input.parse2 input) s := by
  unfold Input.parse2
  refine bind_errNe (numAccounts_errNe input s) ?_
  intro _ s1
  refine bind_errNe (require_errNe (by decide) s1) ?_
  intro _ s2
  refine bind_errNe (nextCursor_errNe (Input.firstAccount input) s2) ?_
  intro _ s3
  refine bind_errNe (nextCursor_errNe _ s3) ?_
  intro _ s4
  refine bind_errNe (skipAccounts_errNe _ _ s4) ?_
  intro _ s5
  refine bind_errNe (rawLoadU64_errNe _ s5) ?_
  intro _ s6
  exact pure_errNe _ s6

private theorem requireNonDup_errNe (acc : AccountView) (s : SvmState) :
    ErrNe (AccountView.requireNonDup acc) s := by
  unfold AccountView.requireNonDup
  refine bind_errNe (rawLoadU8_errNe acc s) ?_
  intro _ s1
  exact require_errNe (by decide) s1

private theorem requireWritable_errNe (acc : AccountView) (s : SvmState) :
    ErrNe (AccountView.requireWritable acc) s := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine bind_errNe ?_ ?_
  · refine bind_errNe (rawLoadU8_errNe _ s) ?_
    intro _ s1
    exact pure_errNe _ s1
  · intro _ s1
    exact require_errNe (by decide) s1

private theorem requireSigner_errNe (acc : AccountView) (s : SvmState) :
    ErrNe (AccountView.requireSigner acc) s := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine bind_errNe ?_ ?_
  · refine bind_errNe (rawLoadU8_errNe _ s) ?_
    intro _ s1
    exact pure_errNe _ s1
  · intro _ s1
    exact require_errNe (by decide) s1

private theorem requireKeyEq_errNe (p1 p2 : Ptr) (err : UInt64) (h0 : err ≠ 0) (s : SvmState) :
    ErrNe (requireKeyEq p1 p2 err) s := by
  unfold requireKeyEq
  refine bind_errNe (pubkeyEq_errNe p1 p2 s) ?_
  intro _ s1
  exact require_errNe h0 s1

private theorem reserve_errNe (budget perRequest reserved expected sequence amount : UInt64)
    (s : SvmState) :
    ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) s := by
  intro code s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · simp [SolanaM.fail, Foundra.SpendQuota.unexpectedSequence] at h
    obtain ⟨rfl, -⟩ := h
    decide
  · split at h
    · simp [SolanaM.fail, Foundra.SpendQuota.invalidAmount] at h
      obtain ⟨rfl, -⟩ := h
      decide
    · split at h
      · simp [SolanaM.fail] at h
        obtain ⟨rfl, -⟩ := h
        decide
      · split at h
        · simp [SolanaM.fail, Foundra.SpendQuota.budgetExceeded] at h
          obtain ⟨rfl, -⟩ := h
          decide
        · simp [SolanaM.pure] at h

private theorem initializeQuota_errNe (quota authority : AccountView) (budget perRequest : UInt64)
    (s : SvmState) :
    ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) s := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind_errNe (requireSigner_errNe quota s) ?_
  intro _ s1
  refine bind_errNe (readDataU64_errNe quota 0 s1) ?_
  intro _ s2
  refine bind_errNe (require_errNe (by decide) s2) ?_
  intro _ s3
  refine bind_errNe (require_errNe (by decide) s3) ?_
  intro _ s4
  refine bind_errNe (pubkeyCopy_errNe _ _ s4) ?_
  intro _ s5
  refine bind_errNe (writeDataU64_errNe quota _ _ s5) ?_
  intro _ s6
  refine bind_errNe (writeDataU64_errNe quota _ _ s6) ?_
  intro _ s7
  refine bind_errNe (writeDataU64_errNe quota _ _ s7) ?_
  intro _ s8
  refine bind_errNe (writeDataU64_errNe quota _ _ s8) ?_
  intro _ s9
  exact writeDataU64_errNe quota _ _ s9

private theorem reserveQuota_errNe (quota authority : AccountView) (sequence amount : UInt64)
    (s : SvmState) :
    ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) s := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind_errNe (readDataU64_errNe quota 0 s) ?_
  intro _ s1
  refine bind_errNe (require_errNe (by decide) s1) ?_
  intro _ s2
  refine bind_errNe (requireKeyEq_errNe _ _ _ (by decide) s2) ?_
  intro _ s3
  refine bind_errNe (readDataU64_errNe quota _ s3) ?_
  intro _ s4
  refine bind_errNe (readDataU64_errNe quota _ s4) ?_
  intro _ s5
  refine bind_errNe (readDataU64_errNe quota _ s5) ?_
  intro _ s6
  refine bind_errNe (readDataU64_errNe quota _ s6) ?_
  intro _ s7
  refine bind_errNe (reserve_errNe _ _ _ _ _ _ s7) ?_
  intro ⟨_, _⟩ s8
  refine bind_errNe (writeDataU64_errNe quota _ _ s8) ?_
  intro _ s9
  exact writeDataU64_errNe quota _ _ s9

private theorem entrypoint_errNe (input : Ptr) (s : SvmState) :
    ErrNe (Foundra.SpendQuota.entrypoint input) s := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind_errNe (numAccounts_errNe input s) ?_
  intro _ s1
  refine bind_errNe (require_errNe (by decide) s1) ?_
  intro _ s2
  refine bind_errNe (parse2_errNe input s2) ?_
  intro ⟨quota, authority, ix, programId⟩ s3
  refine bind_errNe (require_errNe (by decide) s3) ?_
  intro _ s4
  refine bind_errNe (requireNonDup_errNe quota s4) ?_
  intro _ s5
  refine bind_errNe (requireNonDup_errNe authority s5) ?_
  intro _ s6
  refine bind_errNe (requireWritable_errNe quota s6) ?_
  intro _ s7
  refine bind_errNe (requireSigner_errNe authority s7) ?_
  intro _ s8
  refine bind_errNe (requireKeyEq_errNe _ _ _ (by decide) s8) ?_
  intro _ s9
  refine bind_errNe (dataLen_errNe quota s9) ?_
  intro _ s10
  refine bind_errNe (require_errNe (by decide) s10) ?_
  intro _ s11
  refine bind_errNe (loadU64_errNe ix.ptr 0 s11) ?_
  intro operation s12
  refine bind_errNe (loadU64_errNe ix.ptr 8 s12) ?_
  intro first s13
  refine bind_errNe (loadU64_errNe ix.ptr 16 s13) ?_
  intro secondArg s14
  intro code s' h
  split at h
  · exact initializeQuota_errNe quota authority first secondArg s14 code s' h
  · split at h
    · exact reserveQuota_errNe quota authority first secondArg s14 code s' h
    · exact fail_errNe (by decide) s14 code s' h

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : entrypoint input state = .ok () result := by
    cases h : entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      cases accepted
      rfl
    | err code s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      exact absurd rfl (entrypoint_errNe input state 0 s' h)
  unfold Foundra.SpendQuota.entrypoint at hok
  simp only [bind_ok_iff] at hok
  rcases hok with ⟨count, s1, hcount, hok⟩
  obtain ⟨rfl, hseq⟩ : count = state.readU64 input ∧ s1 = state :=
    (rawLoadU64_ok_iff input count state s1).mp hcount
  subst s1
  rcases hok with ⟨_, s2, hcountReq, hok⟩
  obtain ⟨hcount2, hseq⟩ := (require_ok_iff _ _ () state s2).mp hcountReq
  subst s2
  have hcountEq : state.readU64 input = 2 := by
    have := beq_iff_eq.mp hcount2
    exact this
  rcases hok with ⟨⟨quota, authority', ix, programId⟩, s3, hparse, hok⟩
  -- Identify quota, authority' and s3 from parse2.
  have hquota : quota = Input.firstAccount input ∧ authority' = authority ∧ s3 = state := by
    unfold Input.parse2 at hparse
    simp only [bind_ok_iff] at hparse
    rcases hparse with ⟨n, t1, hn, hparse⟩
    obtain ⟨rfl, hseq⟩ : n = state.readU64 input ∧ t1 = state :=
      (rawLoadU64_ok_iff input n state t1).mp hn
    subst t1
    rcases hparse with ⟨_, t2, hnReq, hparse⟩
    obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () state t2).mp hnReq
    subst t2
    rcases hparse with ⟨acc1, t3, hacc1, hparse⟩
    rw [second] at hacc1
    cases hacc1
    rcases hparse with ⟨after1, t4, hafter1, hparse⟩
    rw [AccountView.nextCursor_exact] at hafter1
    cases hafter1
    rcases hparse with ⟨after, t5, hskip, hparse⟩
    have ht5 : t5 = state := Input.skipAccounts_preserves_state _ _ _ _ _ hskip
    subst t5
    rcases hparse with ⟨ixLen, t6, hixLen, hparse⟩
    obtain ⟨-, hseq⟩ : ixLen = state.readU64 after ∧ t6 = state :=
      (rawLoadU64_ok_iff after ixLen state t6).mp hixLen
    subst t6
    simp only [pure_ok_iff] at hparse
    obtain ⟨hret, hseq⟩ := hparse
    subst s3
    cases hret
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, hseq⟩ := hquota
  subst s3
  rcases hok with ⟨_, s4, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () state s4).mp hstep
  subst s4
  rcases hok with ⟨_, s5, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (AccountView.requireNonDup_ok_iff _ _ state s5).mp hstep
  subst s5
  rcases hok with ⟨_, s6, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (AccountView.requireNonDup_ok_iff _ _ state s6).mp hstep
  subst s6
  rcases hok with ⟨_, s7, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (requireWritable_ok_iff _ _ state s7).mp hstep
  subst s7
  rcases hok with ⟨_, s8, hstep, hok⟩
  obtain ⟨hsigner, hseq⟩ := (requireSigner_ok_iff _ _ state s8).mp hstep
  subst s8
  rcases hok with ⟨_, s9, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (requireKeyEq_ok_iff _ _ _ state s9).mp hstep
  subst s9
  rcases hok with ⟨size, s10, hstep, hok⟩
  obtain ⟨-, hseq⟩ : size = state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) ∧
      s10 = state := (rawLoadU64_ok_iff _ size state s10).mp hstep
  subst s10
  rcases hok with ⟨_, s11, hstep, hok⟩
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () state s11).mp hstep
  subst s11
  rcases hok with ⟨operation, s12, hstep, hok⟩
  obtain ⟨-, hseq⟩ : operation = state.readU64 (ix.ptr + 0) ∧ s12 = state :=
    (rawLoadU64_ok_iff _ operation state s12).mp hstep
  subst s12
  rcases hok with ⟨first, s13, hstep, hok⟩
  obtain ⟨-, hseq⟩ : first = state.readU64 (ix.ptr + 8) ∧ s13 = state :=
    (rawLoadU64_ok_iff _ first state s13).mp hstep
  subst s13
  rcases hok with ⟨secondArg, s14, hstep, hok⟩
  obtain ⟨-, hseq⟩ : secondArg = state.readU64 (ix.ptr + 16) ∧ s14 = state :=
    (rawLoadU64_ok_iff _ secondArg state s14).mp hstep
  subst s14
  by_cases hop1 : operation = 1
  · subst hop1
    simp only [beq_self_eq_true, ↓reduceIte] at hok
    unfold Foundra.SpendQuota.initializeQuota at hok
    simp only [bind_ok_iff] at hok
    rcases hok with ⟨_, t1, hstep, hok⟩
    obtain ⟨-, hseq⟩ := (requireSigner_ok_iff _ _ state t1).mp hstep
    subst t1
    rcases hok with ⟨version, t2, hstep, hok⟩
    obtain ⟨hver, hseq⟩ : version =
        state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) ∧ t2 = state :=
      (rawLoadU64_ok_iff _ version state t2).mp hstep
    subst t2
    rcases hok with ⟨_, t3, hstep, -⟩
    obtain ⟨hvreq, -⟩ := (require_ok_iff _ _ () state t3).mp hstep
    have hv0 : version = 0 := beq_iff_eq.mp hvreq
    have hv1 : version = 1 := by
      rw [hver]
      simpa [AccountView.dataPtr] using initialized
    rw [hv0] at hv1
    exact absurd hv1 (by decide)
  by_cases hop2 : operation = 2
  · subst hop2
    have hne1 : ((2 : UInt64) == 1) = false := by decide
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hok
    unfold Foundra.SpendQuota.reserveQuota at hok
    simp only [bind_ok_iff] at hok
    rcases hok with ⟨version, t1, hstep, hok⟩
    obtain ⟨-, hseq⟩ : version =
        state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) ∧ t1 = state :=
      (rawLoadU64_ok_iff _ version state t1).mp hstep
    subst t1
    rcases hok with ⟨_, t2, hstep, hok⟩
    obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () state t2).mp hstep
    subst t2
    rcases hok with ⟨_, t3, hstep, -⟩
    obtain ⟨hkey, -⟩ := (requireKeyEq_ok_iff _ _ _ state t3).mp hstep
    exact ⟨hsigner, hkey⟩
  · have e1 : (operation == 1) = false := beq_false_of_ne hop1
    have e2 : (operation == 2) = false := beq_false_of_ne hop2
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at hok
    simp [SolanaM.fail] at hok
