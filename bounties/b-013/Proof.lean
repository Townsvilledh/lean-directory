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

private theorem writeU64_frame {base addr off v : UInt64} {s : SvmState}
    (fits : base.toNat + 72 ≤ 2 ^ 64) (hoff : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have haddr : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span s (base + off) addr v (by rw [haddr]; omega)
    (by unfold inSpan; rw [haddr, h8]; omega)

private theorem rawStoreU64_ok_frame {base addr off v : UInt64} {s s' : SvmState}
    (fits : base.toNat + 72 ≤ 2 ^ 64) (hoff : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    (h : rawStoreU64 (base + off) v s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  have hs : s' = s.writeU64 (base + off) v := (rawStoreU64_ok_iff _ v () s s').mp h
  rw [hs]
  exact writeU64_frame fits hoff outside

private theorem writeDataU64_ok_frame {quota : AccountView} {off v addr : UInt64}
    {s s' : SvmState}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : AccountView.writeDataU64 quota off v s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  have hs : s' = s.writeU64 (AccountView.dataPtr quota + off) v := by
    have h2 := (rawStoreU64_ok_iff (quota + (ABI.accDataOffset + off)) v () s s').mp h
    rw [h2]
    unfold AccountView.dataPtr
    rw [← UInt64.add_assoc]
  rw [hs]
  exact writeU64_frame fits hoff outside

private theorem pubkeyCopy_frame {quota authority : AccountView} {addr : UInt64}
    {s s' : SvmState}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
      (AccountView.keyPtr authority) s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨w0, t1, hstep, h⟩
  obtain ⟨-, hseq⟩ : w0 = s.readU64 (AccountView.keyPtr authority) ∧ t1 = s :=
    (rawLoadU64_ok_iff _ w0 s t1).mp hstep
  subst t1
  rcases h with ⟨_, t2, hstore0, h⟩
  rcases h with ⟨w1, t3, hstep, h⟩
  obtain ⟨-, hseq⟩ : w1 = t2.readU64 (AccountView.keyPtr authority + 8) ∧ t3 = t2 :=
    (rawLoadU64_ok_iff _ w1 t2 t3).mp hstep
  subst t3
  rcases h with ⟨_, t4, hstore1, h⟩
  rcases h with ⟨w2, t5, hstep, h⟩
  obtain ⟨-, hseq⟩ : w2 = t4.readU64 (AccountView.keyPtr authority + 16) ∧ t5 = t4 :=
    (rawLoadU64_ok_iff _ w2 t4 t5).mp hstep
  subst t5
  rcases h with ⟨_, t6, hstore2, h⟩
  rcases h with ⟨w3, t7, hstep, h⟩
  obtain ⟨-, hseq⟩ : w3 = t6.readU64 (AccountView.keyPtr authority + 24) ∧ t7 = t6 :=
    (rawLoadU64_ok_iff _ w3 t6 t7).mp hstep
  subst t7
  have e16 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 8 =
      AccountView.dataPtr quota + 16 := by
    unfold Foundra.SpendQuota.authorityOffset
    rw [UInt64.add_assoc]
    congr 1
  have e24 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 16 =
      AccountView.dataPtr quota + 24 := by
    unfold Foundra.SpendQuota.authorityOffset
    rw [UInt64.add_assoc]
    congr 1
  have e32 : AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset + 24 =
      AccountView.dataPtr quota + 32 := by
    unfold Foundra.SpendQuota.authorityOffset
    rw [UInt64.add_assoc]
    congr 1
  rw [e16] at hstore1
  rw [e24] at hstore2
  rw [e32] at h
  calc s'.readU8 addr = t6.readU8 addr :=
        rawStoreU64_ok_frame fits (by decide) outside h
    _ = t4.readU8 addr := rawStoreU64_ok_frame fits (by decide) outside hstore2
    _ = t2.readU8 addr := rawStoreU64_ok_frame fits (by decide) outside hstore1
    _ = s.readU8 addr := rawStoreU64_ok_frame fits (by decide) outside hstore0

private theorem initializeQuota_frame {quota authority : AccountView}
    {budget perRequest addr : UInt64} {s s' : SvmState}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.initializeQuota quota authority budget perRequest s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  unfold Foundra.SpendQuota.initializeQuota at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨_, t1, hstep, h⟩
  obtain ⟨-, hseq⟩ := (requireSigner_ok_iff _ _ s t1).mp hstep
  subst t1
  rcases h with ⟨version, t2, hstep, h⟩
  obtain ⟨-, hseq⟩ : version = s.readU64 (quota + (ABI.accDataOffset + 0)) ∧ t2 = s :=
    (rawLoadU64_ok_iff _ version s t2).mp hstep
  subst t2
  rcases h with ⟨_, t3, hstep, h⟩
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () s t3).mp hstep
  subst t3
  rcases h with ⟨_, t4, hstep, h⟩
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () s t4).mp hstep
  subst t4
  rcases h with ⟨_, t5, hcopy, h⟩
  rcases h with ⟨_, t6, hstore1, h⟩
  rcases h with ⟨_, t7, hstore2, h⟩
  rcases h with ⟨_, t8, hstore3, h⟩
  rcases h with ⟨_, t9, hstore4, hstore5⟩
  calc s'.readU8 addr = t9.readU8 addr :=
        writeDataU64_ok_frame fits (by decide) outside hstore5
    _ = t8.readU8 addr := writeDataU64_ok_frame fits (by decide) outside hstore4
    _ = t7.readU8 addr := writeDataU64_ok_frame fits (by decide) outside hstore3
    _ = t6.readU8 addr := writeDataU64_ok_frame fits (by decide) outside hstore2
    _ = t5.readU8 addr := writeDataU64_ok_frame fits (by decide) outside hstore1
    _ = s.readU8 addr := pubkeyCopy_frame fits outside hcopy

private theorem reserveQuota_frame {quota authority : AccountView}
    {sequence amount addr : UInt64} {s s' : SvmState}
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount s = .ok () s') :
    s'.readU8 addr = s.readU8 addr := by
  unfold Foundra.SpendQuota.reserveQuota at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨version, t1, hstep, h⟩
  obtain ⟨-, hseq⟩ : version = s.readU64 (quota + (ABI.accDataOffset + 0)) ∧ t1 = s :=
    (rawLoadU64_ok_iff _ version s t1).mp hstep
  subst t1
  rcases h with ⟨_, t2, hstep, h⟩
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () s t2).mp hstep
  subst t2
  rcases h with ⟨_, t3, hstep, h⟩
  obtain ⟨-, hseq⟩ := (requireKeyEq_ok_iff _ _ _ s t3).mp hstep
  subst t3
  rcases h with ⟨budget, t4, hstep, h⟩
  obtain ⟨-, hseq⟩ : budget = s.readU64 (quota + (ABI.accDataOffset +
      Foundra.SpendQuota.budgetOffset)) ∧ t4 = s :=
    (rawLoadU64_ok_iff _ budget s t4).mp hstep
  subst t4
  rcases h with ⟨perRequest, t5, hstep, h⟩
  obtain ⟨-, hseq⟩ : perRequest = s.readU64 (quota + (ABI.accDataOffset +
      Foundra.SpendQuota.perRequestOffset)) ∧ t5 = s :=
    (rawLoadU64_ok_iff _ perRequest s t5).mp hstep
  subst t5
  rcases h with ⟨reserved, t6, hstep, h⟩
  obtain ⟨-, hseq⟩ : reserved = s.readU64 (quota + (ABI.accDataOffset +
      Foundra.SpendQuota.reservedOffset)) ∧ t6 = s :=
    (rawLoadU64_ok_iff _ reserved s t6).mp hstep
  subst t6
  rcases h with ⟨expected, t7, hstep, h⟩
  obtain ⟨-, hseq⟩ : expected = s.readU64 (quota + (ABI.accDataOffset +
      Foundra.SpendQuota.sequenceOffset)) ∧ t7 = s :=
    (rawLoadU64_ok_iff _ expected s t7).mp hstep
  subst t7
  rcases h with ⟨⟨total, following⟩, t8, hreserve, h⟩
  obtain ⟨-, -, -, -, -, -, -, ht8⟩ :=
    Foundra.SpendQuota.successfulReservation _ _ _ _ _ _ _ _ _ _ hreserve
  subst t8
  rcases h with ⟨_, t9, hstore1, hstore2⟩
  calc s'.readU8 addr = t9.readU8 addr :=
        writeDataU64_ok_frame fits (by decide) outside hstore2
    _ = s.readU8 addr := writeDataU64_ok_frame fits (by decide) outside hstore1

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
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
  obtain ⟨-, hseq⟩ := (require_ok_iff _ _ () state s2).mp hcountReq
  subst s2
  rcases hok with ⟨⟨quota, authority', ix, programId⟩, s3, hparse, hok⟩
  have hquota : quota = Input.firstAccount input ∧ s3 = state := by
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
    rw [AccountView.nextCursor_exact] at hacc1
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
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hseq⟩ := hquota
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
  obtain ⟨-, hseq⟩ := (requireSigner_ok_iff _ _ state s8).mp hstep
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
    exact initializeQuota_frame fits outside hok
  by_cases hop2 : operation = 2
  · subst hop2
    have hne1 : ((2 : UInt64) == 1) = false := by decide
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hok
    exact reserveQuota_frame fits outside hok
  · have e1 : (operation == 1) = false := beq_false_of_ne hop1
    have e2 : (operation == 2) = false := beq_false_of_ne hop2
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at hok
    simp [SolanaM.fail] at hok
