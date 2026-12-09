import Benchmarks.Dss.Clipper.Active
import Benchmarks.Dss.Clipper.Buf
import Benchmarks.Dss.Clipper.Calc
import Benchmarks.Dss.Clipper.Chip
import Benchmarks.Dss.Clipper.Chost
import Benchmarks.Dss.Clipper.Constructor
import Benchmarks.Dss.Clipper.Count
import Benchmarks.Dss.Clipper.Cusp
import Benchmarks.Dss.Clipper.Deny
import Benchmarks.Dss.Clipper.Dog
import Benchmarks.Dss.Clipper.Fallback
import Benchmarks.Dss.Clipper.FileAddress
import Benchmarks.Dss.Clipper.FileUint
import Benchmarks.Dss.Clipper.GetStatus
import Benchmarks.Dss.Clipper.Ilk
import Benchmarks.Dss.Clipper.Kick
import Benchmarks.Dss.Clipper.Kicks
import Benchmarks.Dss.Clipper.List
import Benchmarks.Dss.Clipper.RedoBody
import Benchmarks.Dss.Clipper.Rely
import Benchmarks.Dss.Clipper.Sales
import Benchmarks.Dss.Clipper.Spotter
import Benchmarks.Dss.Clipper.Stopped
import Benchmarks.Dss.Clipper.Tail
import Benchmarks.Dss.Clipper.TakeBody
import Benchmarks.Dss.Clipper.Tip
import Benchmarks.Dss.Clipper.Upchost
import Benchmarks.Dss.Clipper.Vat
import Benchmarks.Dss.Clipper.Vow
import Benchmarks.Dss.Clipper.Wards
import Benchmarks.Dss.Clipper.Yank
import Stele.Refine

/-!
# MakerDAO/Sky DSS Clipper benchmark correctness

This file proves runtime equivalence and exposes the whole-contract wrapper combining it with
constructor equivalence.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

set_option maxRecDepth 2000000

namespace Benchmarks.Dss.Clipper

theorem clipperCorrect (v : ClipperImmutables) {code : ByteArray}
    (hcode : patchRuntime clipperBytecode (patches v) = some code) :
    runtimeRefinementWithWF clipperStorageWF noGasBound config code contract (immStore v) := by
  refine runtimeRefinementWithWF.intro ?_
  intro σ σ₀ g A I hIcode hsize hStorageWF _ hexists
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hactive : selIs I (clipperSelBytes 0)
    · exact clipperActiveBody v hcode hIcode hsize hwv hactive
    · by_cases hbuf : selIs I (clipperSelBytes 1)
      · exact clipperBufBody v hcode hIcode hsize hwv hbuf
      · by_cases hcalc : selIs I (clipperSelBytes 2)
        · exact clipperCalcBody v hcode hIcode hsize hwv hcalc
        · by_cases hchip : selIs I (clipperSelBytes 3)
          · exact clipperChipBody v hcode hIcode hsize hwv hchip
          · by_cases hchost : selIs I (clipperSelBytes 4)
            · exact clipperChostBody v hcode hIcode hsize hwv hchost
            · by_cases hcount : selIs I (clipperSelBytes 5)
              · exact clipperCountBody v hcode hIcode hsize hwv hcount
              · by_cases hcusp : selIs I (clipperSelBytes 6)
                · exact clipperCuspBody v hcode hIcode hsize hwv hcusp
                · by_cases hdeny : selIs I (clipperSelBytes 7)
                  · exact clipperDenyBodyAnyPerm v hcode hIcode hsize hwv hdeny hexists
                  · by_cases hdog : selIs I (clipperSelBytes 8)
                    · exact clipperDogBody v hcode hIcode hsize hwv hdog
                    · by_cases hfileUint : selIs I (clipperSelBytes 9)
                      · exact clipperFileUintBody v hcode hIcode hsize hwv hfileUint
                          hexists

                      · by_cases hfileAddress : selIs I (clipperSelBytes 10)
                        · exact clipperFileAddressBody v hcode hIcode hsize hwv
                            hfileAddress hexists
                        · by_cases hgetStatus : selIs I (clipperSelBytes 11)
                          · exact clipperGetStatusBody v hcode hIcode hsize hwv
                              hgetStatus
                          · by_cases hilk : selIs I (clipperSelBytes 12)
                            · exact clipperIlkBody v hcode hIcode hsize hwv hilk
                            · by_cases hkick : selIs I (clipperSelBytes 13)
                              · exact clipperKickBody v hcode hIcode hsize hwv hkick
                                  hStorageWF
                              · by_cases hkicks : selIs I (clipperSelBytes 14)
                                · exact clipperKicksBody v hcode hIcode hsize hwv
                                    hkicks
                                · by_cases hlist : selIs I (clipperSelBytes 15)
                                  · exact clipperListBody v hcode hIcode hsize hwv
                                      hlist hStorageWF
                                  · by_cases hredo : selIs I (clipperSelBytes 16)
                                    · exact clipperRedoBody v hcode hIcode hsize hwv
                                        hredo
                                    · by_cases hrely : selIs I (clipperSelBytes 17)
                                      · exact clipperRelyBodyAnyPerm v hcode hIcode hsize
                                          hwv hrely hexists
                                      · by_cases hsales : selIs I (clipperSelBytes 18)
                                        · exact clipperSalesBody v hcode hIcode hsize
                                            hwv hsales
                                        · by_cases hspotter : selIs I (clipperSelBytes 19)
                                          · exact clipperSpotterBody v hcode hIcode hsize
                                              hwv hspotter
                                          · by_cases hstopped : selIs I (clipperSelBytes 20)
                                            · exact clipperStoppedBody v hcode hIcode hsize
                                                hwv hstopped
                                            · by_cases htail : selIs I (clipperSelBytes 21)
                                              · exact clipperTailBody v hcode hIcode hsize
                                                  hwv htail
                                              · by_cases htake : selIs I (clipperSelBytes 22)
                                                · exact clipperTakeBody v hcode hIcode hsize
                                                    hwv htake hStorageWF
                                                · by_cases htip : selIs I (clipperSelBytes 23)
                                                  · exact clipperTipBody v hcode hIcode hsize
                                                      hwv htip
                                                  · by_cases hupchost :
                                                        selIs I (clipperSelBytes 24)
                                                    · exact clipperUpchostBody v hcode hIcode
                                                        hsize hwv hupchost
                                                    · by_cases hvat :
                                                          selIs I (clipperSelBytes 25)
                                                      · exact clipperVatBody v hcode hIcode
                                                          hsize hwv hvat
                                                      · by_cases hvow :
                                                            selIs I (clipperSelBytes 26)
                                                        · exact clipperVowBody v hcode hIcode
                                                            hsize hwv hvow
                                                        · by_cases hwards :
                                                              selIs I (clipperSelBytes 27)
                                                          · exact clipperWardsBody v hcode
                                                              hIcode hsize hwv hwards
                                                          · by_cases hyank :
                                                                selIs I (clipperSelBytes 28)
                                                            · exact clipperYankBody v hcode
                                                                hIcode hsize hwv hyank

                                                            · exact clipperNoDispatch v hcode
                                                                hIcode hsize hwv
                                                                (clipperNoSelectorMatches
                                                                  hactive hbuf hcalc hchip
                                                                  hchost hcount hcusp hdeny
                                                                  hdog hfileUint hfileAddress
                                                                  hgetStatus hilk hkick hkicks
                                                                  hlist hredo hrely hsales
                                                                  hspotter hstopped htail htake
                                                                  htip hupchost hvat hvow hwards
                                                                  hyank)
  · exact clipperNonPayable v hcode hIcode hwv

/-- A well-typed immutables store runs as the store of the immutables some deployment sets. -/
theorem restrictImmutables_of_fit {imms : Store} (hfit : immutablesFit contract imms) :
    ∃ vat ilk hlen,
      restrictImmutables contract imms = immStore (clipperCtorImmutables vat ilk hlen) := by
  obtain ⟨vv, hvv, hfv⟩ := hfit ⟨"vat", .address⟩ (by simp [contract])
  obtain ⟨vi, hvi, hfi⟩ := hfit ⟨"ilk", .bytes ⟨31, by decide⟩⟩ (by simp [contract])
  simp only at hvv hvi
  cases vv <;> simp [elemValueFits] at hfv
  cases vi <;> simp [elemValueFits] at hfi
  rename_i vat n ilk
  obtain ⟨hn, hlen⟩ := hfi
  have hilk : n = bytes32Width := by rw [bytes32Width]; exact hn.symm
  subst hilk
  rw [Std.HashMap.get?_eq_getElem?] at hvv hvi
  exact ⟨vat, ilk, hlen,
    by simp [restrictImmutables, contract, immStore, clipperCtorImmutables, hvv, hvi]⟩

/-- The runtime half for every well-typed immutables store. -/
theorem clipperRuntimeCorrect (imms : Store) (hfit : immutablesFit contract imms) :
    runtimeRefinementWithWF clipperStorageWF noGasBound config
      (immutableLayout.deployed clipperBytecode imms) contract
      (restrictImmutables contract imms) := by
  obtain ⟨vat, ilk, hlen, hv⟩ := restrictImmutables_of_fit hfit
  rw [← Reasoning.Immutables.Layout.deployed_restrict immutableLayout_keys, hv,
    clipperDeployed_eq (vat := vat) (immStore_get_vat _) (immStore_get_ilk _) hlen]
  exact clipperCorrect _ (clipperPatchRuntime_eq_ctorPatchedRuntime vat ilk hlen)

theorem clipperContractCorrect :
    contractRefinementWF clipperStorageWF noGasBound config clipperCreationBytecode contract :=
  .of_runtime clipperConstructorCorrect clipperRuntimeCorrect

end Benchmarks.Dss.Clipper
