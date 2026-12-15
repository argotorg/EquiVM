import Examples.SimpleAuction.Spec
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace SimpleAuction

/-! ## SimpleAuction events -/

/-- `keccak("HighestBidIncreased(address,uint256)")`. -/
def bidHighestBidIncreasedTopic : UInt256 :=
  ⟨0xf4757a49b326036464bec6fe419a4ae38c8a02ce3e68bf0809674f6aab8ad300⟩

/-- `keccak("AuctionEnded(address,uint256)")`. -/
def auctionEndedTopic : UInt256 :=
  ⟨0xdaec4582d5d9595688c8c98545fdd1c696d41c6aeaeb636737e84ed2f5c00eda⟩

theorem highestBidIncreasedEventTopic :
    eventSignatureTopic ⟨"HighestBidIncreased", [.elem .address, .elem (.int uint256Int)]⟩ =
      bidHighestBidIncreasedTopic := by
  unfold uint256Int
  event_topic

theorem auctionEndedEventTopic :
    eventSignatureTopic ⟨"AuctionEnded", [.elem .address, .elem (.int uint256Int)]⟩ =
      auctionEndedTopic := by
  unfold uint256Int
  event_topic

/-- The log of `HighestBidIncreased(bidder, amount)` emitted by `emitter`. -/
def highestBidIncreasedLog (emitter : AccountAddress) (bidder amount : UInt256) : LogEntry :=
  ⟨emitter, #[bidHighestBidIncreasedTopic], wordsBytes [bidder, amount]⟩

/-- The log of `AuctionEnded(winner, amount)` emitted by `emitter`. -/
def auctionEndedLog (emitter : AccountAddress) (winner amount : UInt256) : LogEntry :=
  ⟨emitter, #[auctionEndedTopic], wordsBytes [winner, amount]⟩

theorem emitLog?_highestBidIncreased (emitter a : AccountAddress) (v : UInt256) :
    emitLog? simpleAuctionContract emitter "HighestBidIncreased"
        [.address a, .int (Int.ofNat v.toNat)] =
      some (highestBidIncreasedLog emitter (UInt256.ofNat a.val) v) :=
  emitLog?_words emitter
    [(.address, false, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    highestBidIncreasedEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 v⟩

theorem emitLog?_auctionEnded (emitter a : AccountAddress) (v : UInt256) :
    emitLog? simpleAuctionContract emitter "AuctionEnded"
        [.address a, .int (Int.ofNat v.toNat)] =
      some (auctionEndedLog emitter (UInt256.ofNat a.val) v) :=
  emitLog?_words emitter
    [(.address, false, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    auctionEndedEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 v⟩

theorem highestBidIncreasedLog_eq_logEntry (ee : ExecutionEnv) {bidder amount : UInt256}
    {mem : ByteArray} {a : UInt256}
    (hbidder : mem.readWithPadding a.toNat 32 = UInt256.toByteArray bidder)
    (hamount : mem.readWithPadding (a.toNat + 32) 32 = UInt256.toByteArray amount) :
    highestBidIncreasedLog ee.codeOwner bidder amount =
      logEntry ee #[bidHighestBidIncreasedTopic] mem a ⟨64⟩ :=
  (logEntry_words [bidder, amount] ⟨hbidder, hamount, trivial⟩).symm

theorem auctionEndedLog_eq_logEntry (ee : ExecutionEnv) {winner amount : UInt256}
    {mem : ByteArray} {a : UInt256}
    (hwinner : mem.readWithPadding a.toNat 32 = UInt256.toByteArray winner)
    (hamount : mem.readWithPadding (a.toNat + 32) 32 = UInt256.toByteArray amount) :
    auctionEndedLog ee.codeOwner winner amount =
      logEntry ee #[auctionEndedTopic] mem a ⟨64⟩ :=
  (logEntry_words [winner, amount] ⟨hwinner, hamount, trivial⟩).symm

end SimpleAuction
