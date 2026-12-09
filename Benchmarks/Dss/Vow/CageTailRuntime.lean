import Benchmarks.Dss.Vow.CageRuntime

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Benchmarks.Dss.Vow

/-! ## `cage()` tail runtime helpers -/

theorem cageSourceSecondDaiNoCode
    {σ σ₀ A I} {g flapperDai : UInt256}
    {evmDai evmFlap evmFlop : EVM.State} {outDai outFlap outFlop : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatNoCode :
      (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat = 0)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  let locals : Store := ∅
  let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmLive := evm0.setStorage
    (evm0.storage.store ⟨12⟩ ⟨0⟩)
  let evmSin := evm0.setStorage
    ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
  let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
  have hclear :
      ExecBlock config { contract := contract, locals := locals } evm0
        (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ])
        (.ok { contract := contract, locals := locals } evmAsh) := by
    simpa [locals, evm0, evmLive, evmSin, evmAsh] using
      vowCageSourceClearPrefix (hperm := hperm) (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hauth hlive
  have hfirst :
      ExecBlock config { contract := contract, locals := locals } evmAsh
        (cageFirstVatDaiStmts ++ cageFlapperCageStmts)
        (.ok { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
          evmFlap) := by
    exact cageFirstDaiFlapperCageSuccess (evm := evmAsh) (evmDai := evmDai)
      (evmFlap := evmFlap) (outDai := outDai) (outFlap := outFlap)
      (flapperDai := flapperDai)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hvatCode)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hcallDai)
      hdecDai hflapperCode hcallFlap
  have hflopper :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
        evmFlap cageFlopperCageStmts
        (.ok { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
          evmFlop) := by
    exact cageFlopperCageSuccess (evm := evmFlap) (evmFlop := evmFlop)
      (outFlop := outFlop) (flapperDai := flapperDai) hflopperCode hcallFlop
  have hsecond :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
        evmFlop cageVatDaiStmts .reverted :=
    cageVatDaiNoCode (evm := evmFlop) (flapperDai := flapperDai) hvatNoCode
  have hprefix := execBlock_append
    (Reasoning.Theory.execBlock_append
      (Reasoning.Theory.execBlock_append hclear hfirst) hflopper) hsecond
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0
        ((((.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ] ++
          cageFirstVatDaiStmts ++ cageFlapperCageStmts) ++
          cageFlopperCageStmts) ++ cageVatDaiStmts) ++
          cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
        .reverted :=
   execBlock_append_term
      (s2 := cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
      (by simpa [List.append_assoc] using hprefix)
      (by intro f e h; cases h)
  have hbody := ExecFuncBody.execBlockRevert hblock
  simpa [ExecTransitionBody, cageTransition, cageAfterAuth, cageAfterLive, nonpayable, auth,
    cageFirstVatDaiStmts, cageFlapperCageStmts, cageAfterFlapperStmts, cageFlopperCageStmts,
    cageVatDaiStmts, cageVatSinStmts, cageMinStmts, cageVatHealStmts, locals, evm0,
    List.append_assoc] using hbody

theorem cageSourceSecondDaiCallFailure
    {σ σ₀ A I} {g flapperDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {outDai outFlap outFlop outDai2 : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (false, evmDai2, outDai2)
        false)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  let locals : Store := ∅
  let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmLive := evm0.setStorage
    (evm0.storage.store ⟨12⟩ ⟨0⟩)
  let evmSin := evm0.setStorage
    ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
  let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
  have hclear :
      ExecBlock config { contract := contract, locals := locals } evm0
        (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ])
        (.ok { contract := contract, locals := locals } evmAsh) := by
    simpa [locals, evm0, evmLive, evmSin, evmAsh] using
      vowCageSourceClearPrefix (hperm := hperm) (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hauth hlive
  have hfirst :
      ExecBlock config { contract := contract, locals := locals } evmAsh
        (cageFirstVatDaiStmts ++ cageFlapperCageStmts)
        (.ok { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
          evmFlap) := by
    exact cageFirstDaiFlapperCageSuccess (evm := evmAsh) (evmDai := evmDai)
      (evmFlap := evmFlap) (outDai := outDai) (outFlap := outFlap)
      (flapperDai := flapperDai)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hvatCode)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hcallDai)
      hdecDai hflapperCode hcallFlap
  have hflopper :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
        evmFlap cageFlopperCageStmts
        (.ok { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
          evmFlop) := by
    exact cageFlopperCageSuccess (evm := evmFlap) (evmFlop := evmFlop)
      (outFlop := outFlop) (flapperDai := flapperDai) hflopperCode hcallFlop
  have hsecond :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
        evmFlop cageVatDaiStmts .reverted :=
    cageVatDaiCallFailure (evm := evmFlop) (evmDai := evmDai2)
      (outDai := outDai2) (flapperDai := flapperDai) hvatCode2 hcallDai2
  have hprefix := execBlock_append
    (Reasoning.Theory.execBlock_append
      (Reasoning.Theory.execBlock_append hclear hfirst) hflopper) hsecond
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0
        ((((.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ] ++
          cageFirstVatDaiStmts ++ cageFlapperCageStmts) ++
          cageFlopperCageStmts) ++ cageVatDaiStmts) ++
          cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
        .reverted :=
   execBlock_append_term
      (s2 := cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
      (by simpa [List.append_assoc] using hprefix)
      (by intro f e h; cases h)
  have hbody := ExecFuncBody.execBlockRevert hblock
  simpa [ExecTransitionBody, cageTransition, cageAfterAuth, cageAfterLive, nonpayable, auth,
    cageFirstVatDaiStmts, cageFlapperCageStmts, cageAfterFlapperStmts, cageFlopperCageStmts,
    cageVatDaiStmts, cageVatSinStmts, cageMinStmts, cageVatHealStmts, locals, evm0,
    List.append_assoc] using hbody

theorem cageSourceSecondDaiReturnDecodeFailure
    {σ σ₀ A I} {g flapperDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {outDai outFlap outFlop outDai2 : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 : config.externalABI.decode? "dai" outDai2 = none)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  let locals : Store := ∅
  let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmLive := evm0.setStorage
    (evm0.storage.store ⟨12⟩ ⟨0⟩)
  let evmSin := evm0.setStorage
    ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
  let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
  have hclear :
      ExecBlock config { contract := contract, locals := locals } evm0
        (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ])
        (.ok { contract := contract, locals := locals } evmAsh) := by
    simpa [locals, evm0, evmLive, evmSin, evmAsh] using
      vowCageSourceClearPrefix (hperm := hperm) (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hauth hlive
  have hfirst :
      ExecBlock config { contract := contract, locals := locals } evmAsh
        (cageFirstVatDaiStmts ++ cageFlapperCageStmts)
        (.ok { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
          evmFlap) := by
    exact cageFirstDaiFlapperCageSuccess (evm := evmAsh) (evmDai := evmDai)
      (evmFlap := evmFlap) (outDai := outDai) (outFlap := outFlap)
      (flapperDai := flapperDai)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hvatCode)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hcallDai)
      hdecDai hflapperCode hcallFlap
  have hflopper :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
        evmFlap cageFlopperCageStmts
        (.ok { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
          evmFlop) := by
    exact cageFlopperCageSuccess (evm := evmFlap) (evmFlop := evmFlop)
      (outFlop := outFlop) (flapperDai := flapperDai) hflopperCode hcallFlop
  have hsecond :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
        evmFlop cageVatDaiStmts .reverted :=
    cageVatDaiReturnDecodeFailure (evm := evmFlop) (evmDai := evmDai2)
      (outDai := outDai2) (flapperDai := flapperDai) hvatCode2 hcallDai2 hdecDai2
  have hprefix := execBlock_append
    (Reasoning.Theory.execBlock_append
      (Reasoning.Theory.execBlock_append hclear hfirst) hflopper) hsecond
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0
        ((((.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ] ++
          cageFirstVatDaiStmts ++ cageFlapperCageStmts) ++
          cageFlopperCageStmts) ++ cageVatDaiStmts) ++
          cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
        .reverted :=
   execBlock_append_term
      (s2 := cageVatSinStmts ++ cageMinStmts ++ cageVatHealStmts)
      (by simpa [List.append_assoc] using hprefix)
      (by intro f e h; cases h)
  have hbody := ExecFuncBody.execBlockRevert hblock
  simpa [ExecTransitionBody, cageTransition, cageAfterAuth, cageAfterLive, nonpayable, auth,
    cageFirstVatDaiStmts, cageFlapperCageStmts, cageAfterFlapperStmts, cageFlopperCageStmts,
    cageVatDaiStmts, cageVatSinStmts, cageMinStmts, cageVatHealStmts, locals, evm0,
    List.append_assoc] using hbody

theorem cageSourceVatSinNoCode
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {outDai outFlap outFlop outDai2 : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hvatNoCode :
      (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat = 0)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  let locals : Store := ∅
  let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmLive := evm0.setStorage
    (evm0.storage.store ⟨12⟩ ⟨0⟩)
  let evmSin := evm0.setStorage
    ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
  let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
  have hclear :
      ExecBlock config { contract := contract, locals := locals } evm0
        (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ])
        (.ok { contract := contract, locals := locals } evmAsh) := by
    simpa [locals, evm0, evmLive, evmSin, evmAsh] using
      vowCageSourceClearPrefix (hperm := hperm) (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hauth hlive
  have hfirst :
      ExecBlock config { contract := contract, locals := locals } evmAsh
        (cageFirstVatDaiStmts ++ cageFlapperCageStmts)
        (.ok { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
          evmFlap) := by
    exact cageFirstDaiFlapperCageSuccess (evm := evmAsh) (evmDai := evmDai)
      (evmFlap := evmFlap) (outDai := outDai) (outFlap := outFlap)
      (flapperDai := flapperDai)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hvatCode)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hcallDai)
      hdecDai hflapperCode hcallFlap
  have hflopper :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
        evmFlap cageFlopperCageStmts
        (.ok { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
          evmFlop) := by
    exact cageFlopperCageSuccess (evm := evmFlap) (evmFlop := evmFlop)
      (outFlop := outFlop) (flapperDai := flapperDai) hflopperCode hcallFlop
  have hsecond :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
        evmFlop cageVatDaiStmts
        (.ok { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
          evmDai2) := by
    exact cageVatDaiSuccess (evm := evmFlop) (evmDai := evmDai2)
      (outDai := outDai2) (flapperDai := flapperDai) (vatDai := vatDai)
      hvatCode2 hcallDai2 hdecDai2
  have hsin :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
        evmDai2 cageVatSinStmts .reverted :=
    cageVatSinNoCode (evm := evmDai2) (flapperDai := flapperDai)
      (vatDai := vatDai) hvatNoCode
  have hprefix := execBlock_append
    (Reasoning.Theory.execBlock_append
      (Reasoning.Theory.execBlock_append
        (Reasoning.Theory.execBlock_append hclear hfirst) hflopper) hsecond) hsin
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0
        (((((.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ] ++
          cageFirstVatDaiStmts ++ cageFlapperCageStmts) ++
          cageFlopperCageStmts) ++ cageVatDaiStmts) ++ cageVatSinStmts) ++
          cageMinStmts ++ cageVatHealStmts)
        .reverted :=
   execBlock_append_term
      (s2 := cageMinStmts ++ cageVatHealStmts)
      (by simpa [List.append_assoc] using hprefix)
      (by intro f e h; cases h)
  have hbody := ExecFuncBody.execBlockRevert hblock
  simpa [ExecTransitionBody, cageTransition, cageAfterAuth, cageAfterLive, nonpayable, auth,
    cageFirstVatDaiStmts, cageFlapperCageStmts, cageAfterFlapperStmts, cageFlopperCageStmts,
    cageVatDaiStmts, cageVatSinStmts, cageMinStmts, cageVatHealStmts, locals, evm0,
    List.append_assoc] using hbody

theorem cageSourceVatSinRevertFromBlock
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {outDai outFlap outFlop outDai2 : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hsin :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
        evmDai2 cageVatSinStmts .reverted)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  let locals : Store := ∅
  let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmLive := evm0.setStorage
    (evm0.storage.store ⟨12⟩ ⟨0⟩)
  let evmSin := evm0.setStorage
    ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
  let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
  have hclear :
      ExecBlock config { contract := contract, locals := locals } evm0
        (.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ])
        (.ok { contract := contract, locals := locals } evmAsh) := by
    simpa [locals, evm0, evmLive, evmSin, evmAsh] using
      vowCageSourceClearPrefix (hperm := hperm) (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hauth hlive
  have hfirst :
      ExecBlock config { contract := contract, locals := locals } evmAsh
        (cageFirstVatDaiStmts ++ cageFlapperCageStmts)
        (.ok { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
          evmFlap) := by
    exact cageFirstDaiFlapperCageSuccess (evm := evmAsh) (evmDai := evmDai)
      (evmFlap := evmFlap) (outDai := outDai) (outFlap := outFlap)
      (flapperDai := flapperDai)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hvatCode)
      (by simpa [evm0, evmLive, evmSin, evmAsh] using hcallDai)
      hdecDai hflapperCode hcallFlap
  have hflopper :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlapCage flapperDai }
        evmFlap cageFlopperCageStmts
        (.ok { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
          evmFlop) := by
    exact cageFlopperCageSuccess (evm := evmFlap) (evmFlop := evmFlop)
      (outFlop := outFlop) (flapperDai := flapperDai) hflopperCode hcallFlop
  have hsecond :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterFlopCage flapperDai }
        evmFlop cageVatDaiStmts
        (.ok { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
          evmDai2) := by
    exact cageVatDaiSuccess (evm := evmFlop) (evmDai := evmDai2)
      (outDai := outDai2) (flapperDai := flapperDai) (vatDai := vatDai)
      hvatCode2 hcallDai2 hdecDai2
  have hprefix := execBlock_append
    (Reasoning.Theory.execBlock_append
      (Reasoning.Theory.execBlock_append
        (Reasoning.Theory.execBlock_append hclear hfirst) hflopper) hsecond) hsin
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0
        (((((.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
          .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) ::
          .require (.binary .eq (.storage liveRef) (.intLit 1)) ::
          [ .assign .storage liveRef (.intLit 0),
            .assign .storage SinRef (.intLit 0),
            .assign .storage AshRef (.intLit 0) ] ++
          cageFirstVatDaiStmts ++ cageFlapperCageStmts) ++
          cageFlopperCageStmts) ++ cageVatDaiStmts) ++ cageVatSinStmts) ++
          cageMinStmts ++ cageVatHealStmts)
        .reverted :=
   execBlock_append_term
      (s2 := cageMinStmts ++ cageVatHealStmts)
      (by simpa [List.append_assoc] using hprefix)
      (by intro f e h; cases h)
  have hbody := ExecFuncBody.execBlockRevert hblock
  simpa [ExecTransitionBody, cageTransition, cageAfterAuth, cageAfterLive, nonpayable, auth,
    cageFirstVatDaiStmts, cageFlapperCageStmts, cageAfterFlapperStmts, cageFlopperCageStmts,
    cageVatDaiStmts, cageVatSinStmts, cageMinStmts, cageVatHealStmts, locals, evm0,
    List.append_assoc] using hbody

theorem cageSourceVatSinCallFailure
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 evmSin : EVM.State}
    {outDai outFlap outFlop outDai2 outSin : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hvatCodeSin :
      0 < (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallSin :
      typedCallViaEVM config evmDai2 (EVM.address (cageVatAddressOf evmDai2))
        "sin" 0 [.address evmDai2.executionEnv.codeOwner] (false, evmSin, outSin)
        false)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  have hsin :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
        evmDai2 cageVatSinStmts .reverted :=
    cageVatSinCallFailure (evm := evmDai2) (evmSin := evmSin) (outSin := outSin)
      (flapperDai := flapperDai) (vatDai := vatDai) hvatCodeSin hcallSin
  exact cageSourceVatSinRevertFromBlock (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) (flapperDai := flapperDai)
    (vatDai := vatDai) (evmDai := evmDai) (evmFlap := evmFlap)
    (evmFlop := evmFlop) (evmDai2 := evmDai2) (outDai := outDai)
    (outFlap := outFlap) (outFlop := outFlop) (outDai2 := outDai2)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2 hdecDai2 hsin

theorem cageSourceVatSinReturnDecodeFailure
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {evmDai evmFlap evmFlop evmDai2 evmSin : EVM.State}
    {outDai outFlap outFlop outDai2 outSin : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hvatCodeSin :
      0 < (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallSin :
      typedCallViaEVM config evmDai2 (EVM.address (cageVatAddressOf evmDai2))
        "sin" 0 [.address evmDai2.executionEnv.codeOwner] (true, evmSin, outSin)
        false)
    (hdecSin : config.externalABI.decode? "sin" outSin = none)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
      cageTransition.body .reverted := by
  have hsin :
      ExecBlock config
        { contract := contract, locals := cageLocalsAfterVatDai flapperDai vatDai }
        evmDai2 cageVatSinStmts .reverted :=
    cageVatSinReturnDecodeFailure (evm := evmDai2) (evmSin := evmSin)
      (outSin := outSin) (flapperDai := flapperDai) (vatDai := vatDai)
      hvatCodeSin hcallSin hdecSin
  exact cageSourceVatSinRevertFromBlock (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) (flapperDai := flapperDai)
    (vatDai := vatDai) (evmDai := evmDai) (evmFlap := evmFlap)
    (evmFlop := evmFlop) (evmDai2 := evmDai2) (outDai := outDai)
    (outFlap := outFlap) (outFlop := outFlop) (outDai2 := outDai2)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2 hdecDai2 hsin

theorem vowCageSecondDaiNoCodeBodyCore
    {σ σ₀ A I} {g flapperDai d1 d2 : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop : EVM.State} {mem outDai outFlap outFlop rdata : ByteArray}
    {k C : ℕ} {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd2983 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨2983⟩
      (d1 :: d2 :: R) mem (UInt256.ofNat 6) rdata acc k C)
    (hmem : mem.size = 164)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hcodeSize :
      Reasoning.Theory.extCodeSizeWord acc (kissDaiTargetWord acc I) =
        ⟨0⟩)
    (hov : R.length + 16 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatNoCode :
      (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat = 0)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageSecondDaiNoCode rd2983 hmem hread64 hcodeSize hov
  have hbody := cageSourceSecondDaiNoCode (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (evmDai := evmDai) (evmFlap := evmFlap)
    (evmFlop := evmFlop) (outDai := outDai) (outFlap := outFlap)
    (outFlop := outFlop) hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode
    hcallFlap hflopperCode hcallFlop hvatNoCode
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem vowCageSecondDaiCallFailureBodyCore
    {σ σ₀ A I} {g flapperDai target : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {mem outDai outFlap outFlop outDai2 rdata : ByteArray} {aw : UInt256}
    {k C : ℕ} {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd3074 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3074⟩
      (⟨0⟩ :: ⟨164⟩ :: ⟨1814410054⟩ :: target :: ⟨3238⟩ ::
        ⟨4084909596⟩ :: target :: R)
      mem aw rdata acc k C)
    (hrdataSize : rdata.size < UInt256.size)
    (hov : R.length + 11 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (false, evmDai2, outDai2)
        false)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageSecondDaiCallFailure rd3074 hrdataSize (by simp; omega)
  have hbody := cageSourceSecondDaiCallFailure (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (evmDai := evmDai) (evmFlap := evmFlap)
    (evmFlop := evmFlop) (evmDai2 := evmDai2) (outDai := outDai)
    (outFlap := outFlap) (outFlop := outFlop) (outDai2 := outDai2)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem vowCageSecondDaiDecodeShortBodyCore
    {σ σ₀ A I} {g flapperDai target : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {base outDai outFlap outFlop outDai2 : ByteArray} {k C : ℕ}
    {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd3074 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3074⟩
      (⟨1⟩ :: ⟨164⟩ :: ⟨1814410054⟩ :: target :: ⟨3238⟩ ::
        ⟨4084909596⟩ :: target :: R)
      (outDai2.write 0 base 128
        (min (⟨32⟩ : UInt256) (UInt256.ofNat outDai2.size)).toNat)
      (UInt256.ofNat 6) outDai2 acc k C)
    (hbase : base.size = 164)
    (hbaseRead64 : base.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hosz : outDai2.size < UInt256.size)
    (hshort : outDai2.size < 32)
    (hov : R.length + 12 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hmin :
      (min (⟨32⟩ : UInt256) (UInt256.ofNat outDai2.size)).toNat = outDai2.size :=
    ctorMin32_toNat_of_lt hshort
  have rd3074Short := rd3074
  rw [hmin] at rd3074Short
  obtain ⟨_, _, rd3092⟩ :=
    RD.vowCageSecondDaiCallSuccessToDecode rd3074Short (by simp; omega)
  have hmemWrite :
      (outDai2.write 0 base 128 outDai2.size).size = 164 :=
    returnWrite_size_164 outDai2 outDai2.size hbase (by omega) (by omega)
  have hread64Write :
      (outDai2.write 0 base 128 outDai2.size).readWithPadding 64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    returnWrite_read64 outDai2 outDai2.size hbase hbaseRead64 (by omega) (by omega)
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (outDai2.write 0 base 128 outDai2.size).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((outDai2.write 0 base 128 outDai2.size).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ :=
    mloadFreePtrValue (by rw [hmemWrite]; decide) hread64Write
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageSecondDaiReturnDecodeShortReverts rd3092 hshort hosz hmload64
      (by simp; omega)
  have hdecDai2 : config.externalABI.decode? "dai" outDai2 = none :=
    kissDaiDecode_none_short hshort
  have hbody := cageSourceSecondDaiReturnDecodeFailure (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (evmDai := evmDai) (evmFlap := evmFlap)
    (evmFlop := evmFlop) (evmDai2 := evmDai2) (outDai := outDai)
    (outFlap := outFlap) (outFlop := outFlop) (outDai2 := outDai2)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2 hdecDai2
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem vowCageVatSinNoCodeBodyCore
    {σ σ₀ A I} {g flapperDai : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop evmDai2 : EVM.State}
    {base outDai outFlap outFlop outDai2 : ByteArray} {k C : ℕ}
    {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd3074 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3074⟩
      (⟨1⟩ :: ⟨164⟩ :: ⟨1814410054⟩ :: kissDaiTargetWord acc I ::
        ⟨3238⟩ :: ⟨4084909596⟩ :: kissDaiTargetWord acc I :: R)
      (outDai2.write 0 base 128
        (min (⟨32⟩ : UInt256) (UInt256.ofNat outDai2.size)).toNat)
      (UInt256.ofNat 6) outDai2 acc k C)
    (hbase : base.size = 164)
    (hbaseRead64 : base.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (ho32 : 32 ≤ outDai2.size)
    (hosz : outDai2.size < UInt256.size)
    (hcodeSize :
      Reasoning.Theory.extCodeSizeWord acc (kissDaiTargetWord acc I) =
        ⟨0⟩)
    (hov : R.length + 18 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hvatNoCode :
      (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat = 0)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  let vatDai := UInt256.ofNat (fromByteArrayBigEndian (outDai2.extract 0 32))
  have hmin :
      (min (⟨32⟩ : UInt256) (UInt256.ofNat outDai2.size)).toNat = 32 :=
    ctorMin32_toNat_of_ge ho32 hosz
  have rd3074Write := rd3074
  rw [hmin] at rd3074Write
  obtain ⟨_, _, rd3092⟩ :=
    RD.vowCageSecondDaiCallSuccessToDecode rd3074Write (by simp; omega)
  have hmemWrite :
      (outDai2.write 0 base 128 32).size = 164 :=
    returnWrite_size_164 outDai2 32 hbase (by omega) ho32
  have hread64Write :
      (outDai2.write 0 base 128 32).readWithPadding 64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    returnWrite_read64 outDai2 32 hbase hbaseRead64 (by omega) ho32
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (outDai2.write 0 base 128 32).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((outDai2.write 0 base 128 32).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ :=
    mloadFreePtrValue (by rw [hmemWrite]; decide) hread64Write
  have hmload128 :
      (if (⟨128⟩ : UInt256).toNat ≥ (outDai2.write 0 base 128 32).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((outDai2.write 0 base 128 32).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) =
        UInt256.ofNat (fromByteArrayBigEndian (outDai2.extract 0 32)) := by
    have hnot :
        ¬ ((⟨128⟩ : UInt256).toNat ≥ (outDai2.write 0 base 128 32).size) := by
      rw [hmemWrite]
      native_decide
    rw [if_neg hnot, show (⟨128⟩ : UInt256).toNat = 128 from by decide,
      returnWrite_read128_32 outDai2 hbase ho32]
  obtain ⟨_, _, rd3115⟩ :=
    RD.vowCageSecondDaiReturnDecodeOk
      (retWord := UInt256.ofNat (fromByteArrayBigEndian (outDai2.extract 0 32)))
      rd3092 ho32 hosz hmload64 hmload128 (by simp; omega)
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageVatSinNoCode (by simpa [vatDai] using rd3115)
      hmemWrite hread64Write hcodeSize (by simp; omega)
  have hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)] := by
    simpa [vatDai] using kissDaiDecode_ok (o := outDai2) ho32
  have hbody := cageSourceVatSinNoCode (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (vatDai := vatDai) (evmDai := evmDai)
    (evmFlap := evmFlap) (evmFlop := evmFlop) (evmDai2 := evmDai2)
    (outDai := outDai) (outFlap := outFlap) (outFlop := outFlop)
    (outDai2 := outDai2) hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode
    hcallFlap hflopperCode hcallFlop hvatCode2 hcallDai2 hdecDai2 hvatNoCode
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem vowCageVatSinCallFailureBodyCore
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop evmDai2 evmSin : EVM.State}
    {mem outDai outFlap outFlop outDai2 outSin : ByteArray} {aw : UInt256}
    {k C : ℕ} {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd3193 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3193⟩
      (⟨0⟩ :: healSinEndPtr :: healSinSelector :: kissDaiTargetWord acc I ::
        vatDai :: ⟨3238⟩ :: ⟨4084909596⟩ :: kissDaiTargetWord acc I :: R)
      mem aw outSin acc k C)
    (houtSinSize : outSin.size < UInt256.size)
    (hov : R.length + 12 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hvatCodeSin :
      0 < (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallSin :
      typedCallViaEVM config evmDai2 (EVM.address (cageVatAddressOf evmDai2))
        "sin" 0 [.address evmDai2.executionEnv.codeOwner] (false, evmSin, outSin)
        false)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageVatSinCallFailure rd3193 houtSinSize (by simp; omega)
  have hbody := cageSourceVatSinCallFailure (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (vatDai := vatDai) (evmDai := evmDai)
    (evmFlap := evmFlap) (evmFlop := evmFlop) (evmDai2 := evmDai2)
    (evmSin := evmSin) (outDai := outDai) (outFlap := outFlap)
    (outFlop := outFlop) (outDai2 := outDai2) (outSin := outSin)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2 hdecDai2 hvatCodeSin hcallSin
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem vowCageVatSinDecodeShortBodyCore
    {σ σ₀ A I} {g flapperDai vatDai : UInt256}
    {acc : AccountMap}
    {evmDai evmFlap evmFlop evmDai2 evmSin : EVM.State}
    {base outDai outFlap outFlop outDai2 outSin : ByteArray}
    {k C : ℕ} {R : List UInt256}
    (hcode : I.code = vowBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (vowCallerWardsSlot I) σ I = ⟨1⟩)
    (hlive : solcSlotWordAt ⟨12⟩ σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (rd3193 : RD vowBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3193⟩
      (⟨1⟩ :: healSinEndPtr :: healSinSelector :: kissDaiTargetWord acc I ::
        vatDai :: ⟨3238⟩ :: ⟨4084909596⟩ :: kissDaiTargetWord acc I :: R)
      (outSin.write 0 base 128
        (min (⟨32⟩ : UInt256) (UInt256.ofNat outSin.size)).toNat)
      (UInt256.ofNat 6) outSin acc k C)
    (hbase : base.size = 164)
    (hbaseRead64 : base.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hosz : outSin.size < UInt256.size)
    (hshort : outSin.size < 32)
    (hov : R.length + 13 ≤ 1024)
    (hvatCode :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      0 < (UInt256.ofNat
        ((evmAsh.lookupAccount (cageVatAddressOf evmAsh)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai :
      let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmLive := evm0.setStorage
        (evm0.storage.store ⟨12⟩ ⟨0⟩)
      let evmSin := evm0.setStorage
        ((evm0.storage.store ⟨12⟩ ⟨0⟩).store ⟨5⟩ ⟨0⟩)
      let evmAsh := evm0.setStorage (vowCageClearedSlots evm0.storage)
      typedCallViaEVM config evmAsh (EVM.address (cageVatAddressOf evmAsh))
        "dai" 0 [.address (flapFlapperAddressOf evmAsh)] (true, evmDai, outDai)
        false)
    (hdecDai :
      config.externalABI.decode? "dai" outDai =
        some [.int (Int.ofNat flapperDai.toNat)])
    (hflapperCode :
      0 < (UInt256.ofNat
        ((evmDai.lookupAccount (flapFlapperAddressOf evmDai)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlap :
      typedCallViaEVM config evmDai (EVM.address (flapFlapperAddressOf evmDai))
        "cage" 0 [.int (Int.ofNat flapperDai.toNat)] (true, evmFlap, outFlap)
        true)
    (hflopperCode :
      0 < (UInt256.ofNat
        ((evmFlap.lookupAccount (flopFlopperAddressOf evmFlap)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallFlop :
      typedCallViaEVM config evmFlap (EVM.address (flopFlopperAddressOf evmFlap))
        "cage" 0 [] (true, evmFlop, outFlop) true)
    (hvatCode2 :
      0 < (UInt256.ofNat
        ((evmFlop.lookupAccount (cageVatAddressOf evmFlop)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallDai2 :
      typedCallViaEVM config evmFlop (EVM.address (cageVatAddressOf evmFlop))
        "dai" 0 [.address evmFlop.executionEnv.codeOwner] (true, evmDai2, outDai2)
        false)
    (hdecDai2 :
      config.externalABI.decode? "dai" outDai2 =
        some [.int (Int.ofNat vatDai.toNat)])
    (hvatCodeSin :
      0 < (UInt256.ofNat
        ((evmDai2.lookupAccount (cageVatAddressOf evmDai2)).option 0
          (fun acc => acc.code.size))).toNat)
    (hcallSin :
      typedCallViaEVM config evmDai2 (EVM.address (cageVatAddressOf evmDai2))
        "sin" 0 [.address evmDai2.executionEnv.codeOwner] (true, evmSin, outSin)
        false)
    (hperm : I.perm = true) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hmin :
      (min (⟨32⟩ : UInt256) (UInt256.ofNat outSin.size)).toNat = outSin.size :=
    ctorMin32_toNat_of_lt hshort
  have rd3193Short := rd3193
  rw [hmin] at rd3193Short
  obtain ⟨_, _, rd3211⟩ :=
    RD.vowCageVatSinCallSuccessToDecode rd3193Short (by simp; omega)
  have hmemWrite :
      (outSin.write 0 base 128 outSin.size).size = 164 :=
    returnWrite_size_164 outSin outSin.size hbase (by omega) (by omega)
  have hread64Write :
      (outSin.write 0 base 128 outSin.size).readWithPadding 64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    returnWrite_read64 outSin outSin.size hbase hbaseRead64 (by omega) (by omega)
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (outSin.write 0 base 128 outSin.size).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((outSin.write 0 base 128 outSin.size).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ :=
    mloadFreePtrValue (by rw [hmemWrite]; decide) hread64Write
  have hrev : RDrev vowBytecode (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
    RD.vowCageVatSinReturnDecodeShortReverts rd3211 hshort hosz hmload64
      (by simp; omega)
  have hdecSin : config.externalABI.decode? "sin" outSin = none :=
    vatSinDecode_none_short hshort
  have hbody := cageSourceVatSinReturnDecodeFailure (hperm := hperm)
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    (flapperDai := flapperDai) (vatDai := vatDai) (evmDai := evmDai)
    (evmFlap := evmFlap) (evmFlop := evmFlop) (evmDai2 := evmDai2)
    (evmSin := evmSin) (outDai := outDai) (outFlap := outFlap)
    (outFlop := outFlop) (outDai2 := outDai2) (outSin := outSin)
    hwv hauth hlive hvatCode hcallDai hdecDai hflapperCode hcallFlap hflopperCode
    hcallFlop hvatCode2 hcallDai2 hdecDai2 hvatCodeSin hcallSin hdecSin
  exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

end Benchmarks.Dss.Vow
