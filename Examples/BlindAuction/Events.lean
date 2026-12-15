import Examples.BlindAuction.Spec
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace BlindAuction

/-! ## BlindAuction events -/

/-- `keccak("AuctionEnded(address,uint256)")`. -/
def auctionEndedTopic : UInt256 :=
  ⟨0xdaec4582d5d9595688c8c98545fdd1c696d41c6aeaeb636737e84ed2f5c00eda⟩

theorem auctionEndedEventTopic :
    eventSignatureTopic ⟨"AuctionEnded", [.elem .address, .elem (.int uint256Int)]⟩ =
      auctionEndedTopic := by
  unfold uint256Int
  event_topic

/-- The log of `AuctionEnded(winner, highestBid)` emitted by `emitter`. -/
def auctionEndedLog (emitter : AccountAddress) (winner highestBid : UInt256) : LogEntry :=
  ⟨emitter, #[auctionEndedTopic], wordsBytes [winner, highestBid]⟩

theorem emitLog?_auctionEnded (emitter a : AccountAddress) (v : UInt256) :
    emitLog? blindAuctionContract emitter "AuctionEnded"
        [.address a, .int (Int.ofNat v.toNat)] =
      some (auctionEndedLog emitter (UInt256.ofNat a.val) v) :=
  emitLog?_words emitter
    [(.address, false, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    auctionEndedEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 v⟩

theorem auctionEndedLog_eq_logEntry (ee : ExecutionEnv) {winner highestBid : UInt256}
    {mem : ByteArray} {a : UInt256}
    (hwinner : mem.readWithPadding a.toNat 32 = UInt256.toByteArray winner)
    (hhighestBid : mem.readWithPadding (a.toNat + 32) 32 = UInt256.toByteArray highestBid) :
    auctionEndedLog ee.codeOwner winner highestBid =
      logEntry ee #[auctionEndedTopic] mem a ⟨64⟩ :=
  (logEntry_words [winner, highestBid] ⟨hwinner, hhighestBid, trivial⟩).symm

end BlindAuction
