import Profile
import HighProof
namespace H17Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def block0 : List Profile := [
  [(1,2),(11,2),(13,2),(23,2),(25,1),(35,2),(47,2),(57,2),(59,2)],
  [(1,2),(11,2),(13,2),(23,2),(35,2),(37,1),(47,2),(57,2),(59,2)],
  [(1,2),(11,2),(13,2),(23,2),(35,2),(45,1),(47,2),(57,2),(59,2)],
  [(1,2),(11,1),(13,2),(25,2),(27,2),(37,2),(39,2),(51,2),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(63,2)],
  [(1,2),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(11,2),(21,2),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(13,2),(15,1),(25,2),(27,2),(37,2),(39,2),(51,2),(63,2)],
  [(1,2),(13,2),(15,2),(27,2),(29,2),(31,1),(41,2),(43,2),(57,2)],
  [(1,2),(13,2),(15,2),(27,2),(29,2),(41,2),(43,2),(55,1),(57,2)],
  [(1,2),(13,2),(15,2),(27,2),(29,2),(41,2),(43,2),(57,2),(59,1)],
  [(1,2),(13,2),(25,2),(27,2),(37,2),(39,2),(49,1),(51,2),(63,2)],
  [(1,2),(13,2),(25,2),(27,2),(37,2),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(15,1),(17,2),(19,2),(35,2),(37,2),(53,2),(55,2),(57,2)],
  [(1,2),(17,2),(19,2),(21,1),(35,2),(37,2),(53,2),(55,2),(57,2)],
  [(1,2),(17,2),(19,2),(35,2),(37,2),(39,1),(53,2),(55,2),(57,2)],
  [(1,2),(19,2),(21,2),(23,2),(25,1),(41,2),(43,2),(45,2),(63,2)],
  [(1,2),(19,2),(21,2),(23,2),(39,1),(41,2),(43,2),(45,2),(63,2)],
  [(1,2),(19,2),(21,2),(23,2),(41,2),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(41,2),(43,2),(45,2),(63,2)]]
theorem block0OK : AllSolved block0 := by
  unfold block0
  refine addSolved (solveProfile witness0 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness1 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness2 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness3 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness4 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness5 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness6 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness8 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness9 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness10 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness11 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness12 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness13 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness14 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness15 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness19 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block20 : List Profile := [
  [(1,2),(3,2),(21,1),(23,2),(25,2),(27,2),(49,2),(51,2),(53,2)],
  [(1,2),(3,2),(23,2),(25,2),(27,2),(29,1),(49,2),(51,2),(53,2)],
  [(1,2),(3,2),(23,2),(25,2),(27,2),(49,2),(51,2),(53,2),(55,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(61,2),(63,2)],
  [(1,2),(3,2),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(35,1),(39,2),(41,2),(43,2),(45,2),(47,2)],
  [(1,2),(3,2),(5,2),(37,1),(39,2),(41,2),(43,2),(45,2),(47,2)],
  [(1,2),(3,2),(5,2),(39,2),(41,2),(43,2),(45,2),(47,2),(49,1)],
  [(1,2),(3,2),(5,2),(7,2),(11,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(53,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(55,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,2),(17,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,2),(19,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,2),(23,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(7,1),(9,2),(17,2),(25,2),(35,2),(43,2),(51,2),(59,2)],
  [(1,2),(9,2),(11,2),(19,2),(21,1),(29,2),(39,2),(49,2),(59,2)],
  [(1,2),(9,2),(11,2),(19,2),(29,2),(31,1),(39,2),(49,2),(59,2)]]
theorem block20OK : AllSolved block20 := by
  unfold block20
  refine addSolved (solveProfile witness20 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness21 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness22 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness23 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness24 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness25 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness26 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness28 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness29 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness30 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness31 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness32 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness33 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness34 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness35 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness36 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness37 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness38 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness39 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block40 : List Profile := [
  [(1,2),(9,2),(11,2),(19,2),(29,2),(39,2),(49,2),(51,1),(59,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(43,2),(53,2),(63,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,2),(17,2),(25,2),(33,1),(35,2),(43,2),(51,2),(59,2)],
  [(1,2),(9,2),(17,2),(25,2),(35,2),(43,2),(51,2),(59,2),(61,1)],
  [(1,2),(9,2),(19,2),(27,2),(29,1),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,2),(19,2),(27,2),(35,1),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,2),(19,2),(27,2),(37,2),(45,2),(47,1),(55,2),(63,2)],
  [(1,2),(11,1),(13,2),(15,1),(25,2),(27,2),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(11,2),(13,1),(23,2),(25,1),(33,1),(35,2),(47,2),(57,2),(59,2)],
  [(1,2),(11,2),(13,1),(23,2),(25,1),(35,2),(45,1),(47,2),(57,2),(59,2)],
  [(1,2),(11,1),(13,2),(25,2),(27,2),(37,2),(39,2),(51,2),(53,1),(63,1)],
  [(1,2),(11,1),(13,2),(25,2),(27,2),(37,2),(39,2),(51,1),(53,1),(63,2)],
  [(1,2),(11,1),(13,2),(25,2),(27,2),(37,2),(39,1),(51,2),(53,1),(63,2)],
  [(1,2),(11,1),(13,2),(25,2),(27,2),(37,1),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(11,1),(13,2),(25,2),(27,1),(37,2),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(11,1),(13,2),(25,1),(27,2),(37,2),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(11,1),(13,1),(25,2),(27,2),(37,2),(39,2),(51,2),(53,1),(63,2)],
  [(1,2),(11,1),(13,2),(25,2),(37,2),(39,2),(49,1),(51,2),(53,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1)]]
theorem block40OK : AllSolved block40 := by
  unfold block40
  refine addSolved (solveProfile witness40 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness41 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness43 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness44 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness45 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness46 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness47 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness48 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness49 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness50 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness52 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness52 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness53 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block60 : List Profile := [
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)]]
theorem block60OK : AllSolved block60 := by
  unfold block60
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness56 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness57 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness58 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness60 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block80 : List Profile := [
  [(1,2),(11,2),(21,2),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(13,2),(15,1),(25,2),(27,2),(37,2),(39,2),(49,1),(51,2),(63,1)],
  [(1,2),(13,2),(15,1),(25,2),(27,2),(37,2),(39,2),(49,1),(51,1),(63,2)],
  [(1,2),(13,2),(15,1),(25,2),(27,2),(37,2),(39,1),(49,1),(51,2),(63,2)],
  [(1,2),(13,2),(15,1),(25,2),(27,2),(37,1),(39,2),(49,1),(51,2),(63,2)],
  [(1,2),(13,2),(15,1),(25,2),(27,1),(37,2),(39,2),(49,1),(51,2),(63,2)],
  [(1,2),(13,2),(15,1),(25,1),(27,2),(37,2),(39,2),(49,1),(51,2),(63,2)],
  [(1,2),(13,1),(15,1),(25,2),(27,2),(37,2),(39,2),(49,1),(51,2),(63,2)],
  [(1,2),(13,1),(15,2),(27,2),(29,2),(31,1),(41,2),(43,2),(55,1),(57,2)],
  [(1,2),(13,2),(15,2),(27,2),(29,2),(41,1),(43,2),(45,1),(57,2),(59,1)],
  [(1,2),(13,2),(15,2),(27,2),(29,2),(41,1),(43,2),(55,1),(57,2),(59,1)],
  [(1,2),(15,1),(17,2),(19,2),(35,1),(37,2),(39,1),(53,2),(55,2),(57,2)],
  [(1,2),(17,2),(19,2),(21,1),(35,2),(37,2),(39,1),(53,2),(55,2),(57,1)],
  [(1,2),(19,2),(21,2),(23,2),(25,1),(39,1),(41,2),(43,2),(45,2),(63,1)],
  [(1,2),(19,2),(21,2),(23,2),(25,1),(39,1),(41,2),(43,2),(45,1),(63,2)]]
theorem block80OK : AllSolved block80 := by
  unfold block80
  refine addSolved (solveProfile witness60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness61 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness62 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness63 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness64 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness65 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness66 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness67 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness68 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness69 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness70 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness16 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block100 : List Profile := [
  [(1,2),(19,2),(21,2),(23,2),(25,1),(39,1),(41,2),(43,1),(45,2),(63,2)],
  [(1,2),(19,2),(21,2),(23,2),(25,1),(39,1),(41,1),(43,2),(45,2),(63,2)],
  [(1,2),(19,2),(21,2),(23,1),(25,1),(39,1),(41,2),(43,2),(45,2),(63,2)],
  [(1,2),(19,2),(21,1),(23,2),(25,1),(39,1),(41,2),(43,2),(45,2),(63,2)],
  [(1,2),(19,1),(21,2),(23,2),(25,1),(39,1),(41,2),(43,2),(45,2),(63,2)],
  [(1,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(17,2),(19,2),(21,1),(35,2),(37,2),(53,2),(55,2),(57,1)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(39,1),(41,2),(43,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(41,2),(43,2),(45,2),(61,1),(63,1)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(41,2),(43,2),(45,1),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(41,2),(43,1),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,2),(23,2),(41,1),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,2),(23,1),(41,2),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,2),(21,1),(23,2),(41,2),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(19,1),(21,2),(23,2),(41,2),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,2),(21,1),(23,2),(25,2),(27,2),(29,1),(49,1),(51,2),(53,2)],
  [(1,2),(3,1),(21,2),(23,2),(25,1),(41,2),(43,2),(45,2),(61,1),(63,2)],
  [(1,2),(3,1),(23,2),(25,2),(27,2),(29,1),(49,2),(51,2),(53,2),(55,1)],
  [(1,2),(3,1),(23,2),(25,2),(27,2),(47,1),(49,2),(51,2),(53,2),(55,1)]]
theorem block100OK : AllSolved block100 := by
  unfold block100
  refine addSolved (solveProfile witness16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness71 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness72 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness73 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness74 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness76 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness77 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness79 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness80 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness79 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness20 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness81 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness82 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness83 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block120 : List Profile := [
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,1),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)]]
theorem block120OK : AllSolved block120 := by
  unfold block120
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness85 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness86 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness87 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness90 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness91 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block140 : List Profile := [
  [(1,2),(3,2),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(59,1),(61,2),(63,2)]]
theorem block140OK : AllSolved block140 := by
  unfold block140
  refine addSolved (solveProfile witness92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness93 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness94 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness97 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block160 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,1),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,1),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,2),(35,2),(59,1),(61,2),(63,2)]]
theorem block160OK : AllSolved block160 := by
  unfold block160
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness101 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness104 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block180 : List Profile := [
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(35,1),(37,1),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,2),(3,2),(5,1),(37,1),(39,2),(41,2),(43,2),(45,2),(47,2),(49,1)],
  [(1,2),(3,2),(5,2),(7,2),(11,1),(53,1),(57,2),(59,2),(61,2),(63,1)],
  [(1,2),(3,2),(5,2),(7,2),(11,1),(53,1),(57,2),(59,2),(61,1),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(11,1),(53,1),(57,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(11,1),(53,1),(57,1),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,1),(11,1),(53,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(7,2),(11,1),(53,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,1),(5,2),(7,2),(11,1),(53,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(7,1),(39,2),(41,2),(43,2),(45,2),(47,2),(49,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,1),(17,1),(19,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,1),(13,2),(15,2),(17,1),(23,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,1),(19,1),(21,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,1),(53,1),(55,1),(59,2),(61,2),(63,2)]]
theorem block180OK : AllSolved block180 := by
  unfold block180
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness108 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness109 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness111 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness112 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness113 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness114 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness115 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness116 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness117 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block200 : List Profile := [
  [(1,2),(3,2),(5,2),(7,2),(9,1),(55,1),(57,2),(59,2),(61,2),(63,1)],
  [(1,2),(3,2),(5,2),(7,2),(9,1),(55,1),(57,2),(59,2),(61,1),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(9,1),(55,1),(57,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,2),(9,1),(55,1),(57,1),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(7,1),(9,1),(55,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(7,2),(9,1),(55,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,1),(5,2),(7,2),(9,1),(55,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(3,2),(5,2),(9,1),(11,1),(55,1),(57,2),(59,2),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(7,1),(9,2),(17,2),(25,2),(33,1),(35,2),(43,2),(51,2),(59,1)],
  [(1,2),(9,2),(11,1),(19,2),(21,1),(29,2),(31,1),(39,2),(49,2),(59,2)],
  [(1,2),(9,1),(11,2),(19,2),(21,1),(29,2),(39,2),(49,2),(51,1),(59,2)],
  [(1,2),(9,2),(11,1),(19,2),(29,2),(31,1),(39,2),(41,1),(49,2),(59,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(63,1)]]
theorem block200OK : AllSolved block200 := by
  unfold block200
  refine addSolved (solveProfile witness118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness119 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness120 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness121 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness122 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness124 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness125 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness127 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness128 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block220 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,1),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)]]
theorem block220OK : AllSolved block220 := by
  unfold block220
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness136 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block240 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(29,1),(37,2),(45,2),(47,1),(55,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(37,2),(45,2),(47,1),(55,2),(63,1)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(37,2),(45,2),(47,1),(55,1),(63,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(37,2),(45,1),(47,1),(55,2),(63,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,2),(37,1),(45,2),(47,1),(55,2),(63,2)],
  [(1,2),(9,2),(17,1),(19,2),(27,1),(37,2),(45,2),(47,1),(55,2),(63,2)]]
theorem block240OK : AllSolved block240 := by
  unfold block240
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness139 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness140 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness141 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness143 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness144 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block260 : List Profile := [
  [(1,2),(9,2),(17,1),(19,1),(27,2),(37,2),(45,2),(47,1),(55,2),(63,2)],
  [(1,2),(9,1),(17,1),(19,2),(27,2),(37,2),(45,2),(47,1),(55,2),(63,2)],
  [(1,2),(9,2),(19,2),(27,2),(29,1),(35,1),(37,2),(45,2),(55,2),(63,1)],
  [(1,2),(9,2),(19,2),(27,2),(29,1),(35,1),(37,2),(45,2),(55,1),(63,2)],
  [(1,2),(9,2),(19,2),(27,2),(29,1),(35,1),(37,2),(45,1),(55,2),(63,2)],
  [(1,2),(9,2),(19,2),(27,2),(29,1),(35,1),(37,1),(45,2),(55,2),(63,2)],
  [(1,2),(9,2),(19,2),(27,1),(29,1),(35,1),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,2),(19,1),(27,2),(29,1),(35,1),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,1),(19,2),(27,2),(29,1),(35,1),(37,2),(45,2),(55,2),(63,2)],
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)]]
theorem block260OK : AllSolved block260 := by
  unfold block260
  refine addSolved (solveProfile witness146 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness149 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness150 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness58 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness58 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block280 : List Profile := [
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)]]
theorem block280OK : AllSolved block280 := by
  unfold block280
  refine addSolved (solveProfile witness58 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness58 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness57 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block300 : List Profile := [
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2)]]
theorem block300OK : AllSolved block300 := by
  unfold block300
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness91 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness153 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block320 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(61,2),(63,2)]]
theorem block320OK : AllSolved block320 := by
  unfold block320
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block340 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(59,1),(61,2),(63,2)]]
theorem block340OK : AllSolved block340 := by
  unfold block340
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness154 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness97 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block360 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(35,2),(37,1),(59,1),(61,2),(63,2)]]
theorem block360OK : AllSolved block360 := by
  unfold block360
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block380 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)]]
theorem block380OK : AllSolved block380 := by
  unfold block380
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness156 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness157 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block400 : List Profile := [
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1)]]
theorem block400OK : AllSolved block400 := by
  unfold block400
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness157 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness124 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness122 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block420 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(63,2)]]
theorem block420OK : AllSolved block420 := by
  unfold block420
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block440 : List Profile := [
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,1),(53,2),(55,1),(63,1)]]
theorem block440OK : AllSolved block440 := by
  unfold block440
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness158 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block460 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(41,1),(43,2),(53,2),(55,1),(63,1)]]
theorem block460OK : AllSolved block460 := by
  unfold block460
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block480 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)]]
theorem block480OK : AllSolved block480 := by
  unfold block480
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block500 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)]]
theorem block500OK : AllSolved block500 := by
  unfold block500
  refine addSolved (solveProfile witness134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness136 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness141 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness162 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block520 : List Profile := [
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)]]
theorem block520OK : AllSolved block520 := by
  unfold block520
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness150 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness95 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block540 : List Profile := [
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,2),(5,1),(27,1),(29,1),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,2),(3,1),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,1)]]
theorem block540OK : AllSolved block540 := by
  unfold block540
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness156 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness163 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness75 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block560 : List Profile := [
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,1)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,1),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,2),(33,1),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,1),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,2),(31,1),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,1),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,1),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,1),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,2),(5,1),(27,1),(29,1),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,1)],
  [(1,1),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,2),(37,1),(59,1),(61,1),(63,2)],
  [(1,1),(3,1),(5,1),(27,1),(29,2),(31,2),(33,2),(35,1),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,1),(5,1),(27,1),(29,2),(31,2),(33,1),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,1),(5,1),(27,1),(29,2),(31,1),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)],
  [(1,1),(3,1),(5,1),(27,1),(29,1),(31,2),(33,2),(35,2),(37,1),(59,1),(61,2),(63,2)]]
theorem block560OK : AllSolved block560 := by
  unfold block560
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness165 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness165 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness167 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness168 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness169 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness170 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness167 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness170 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness169 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness165 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness170 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block580 : List Profile := [
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,2),(21,1),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)]]
theorem block580OK : AllSolved block580 := by
  unfold block580
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness131 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block600 : List Profile := [
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,2),(9,1),(11,1),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,1)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,1)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,1),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,1),(55,1),(63,2)]]
theorem block600OK : AllSolved block600 := by
  unfold block600
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness158 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness162 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness171 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness139 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block620 : List Profile := [
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,2),(33,1),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,1),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,2),(23,1),(31,1),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,1),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,1),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,1),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,2),(21,1),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,1)],
  [(1,1),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,2),(53,1),(55,1),(63,2)],
  [(1,1),(9,1),(11,1),(21,2),(23,1),(31,2),(33,2),(41,1),(43,1),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,1),(21,2),(23,1),(31,2),(33,1),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,1),(21,2),(23,1),(31,1),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,1),(9,1),(11,1),(21,1),(23,1),(31,2),(33,2),(41,1),(43,2),(53,2),(55,1),(63,2)],
  [(1,9),(3,1),(5,1),(7,1),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,8),(3,2),(5,1),(7,1),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,8),(3,1),(5,2),(7,1),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,8),(3,1),(5,1),(7,2),(39,1),(41,1),(43,1),(45,1),(47,1)]]
theorem block620OK : AllSolved block620 := by
  unfold block620
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness140 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness173 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness173 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness173 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness175 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness175 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness177 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness175 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness178 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block640 : List Profile := [
  [(1,8),(3,1),(5,1),(7,1),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,8),(3,1),(5,1),(7,1),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,8),(3,1),(5,1),(7,1),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,8),(3,1),(5,1),(7,1),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,8),(3,1),(5,1),(7,1),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,7),(3,2),(5,2),(7,1),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,2),(5,1),(7,2),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,2),(5,1),(7,1),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,2),(5,1),(7,1),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,7),(3,2),(5,1),(7,1),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,7),(3,2),(5,1),(7,1),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,7),(3,2),(5,1),(7,1),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,7),(3,1),(5,2),(7,2),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,1),(5,2),(7,1),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,1),(5,2),(7,1),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,7),(3,1),(5,2),(7,1),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,7),(3,1),(5,2),(7,1),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,7),(3,1),(5,2),(7,1),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,7),(3,1),(5,1),(7,2),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,7),(3,1),(5,1),(7,2),(39,1),(41,2),(43,1),(45,1),(47,1)]]
theorem block640OK : AllSolved block640 := by
  unfold block640
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness183 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness183 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block660 : List Profile := [
  [(1,7),(3,1),(5,1),(7,2),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,7),(3,1),(5,1),(7,2),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,7),(3,1),(5,1),(7,2),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,7),(3,1),(5,1),(7,1),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,7),(3,1),(5,1),(7,1),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,6),(3,2),(5,2),(7,2),(39,1),(41,1),(43,1),(45,1),(47,1)],
  [(1,6),(3,2),(5,2),(7,1),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,6),(3,2),(5,2),(7,1),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,6),(3,2),(5,2),(7,1),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,2),(5,2),(7,1),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,2),(5,2),(7,1),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,2),(5,1),(7,2),(39,2),(41,1),(43,1),(45,1),(47,1)]]
theorem block660OK : AllSolved block660 := by
  unfold block660
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness186 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness188 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness183 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block680 : List Profile := [
  [(1,6),(3,2),(5,1),(7,2),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,6),(3,2),(5,1),(7,2),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,2),(5,1),(7,2),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,2),(5,1),(7,2),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,2),(5,1),(7,1),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,6),(3,2),(5,1),(7,1),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,6),(3,1),(5,2),(7,2),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,6),(3,1),(5,2),(7,2),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,6),(3,1),(5,2),(7,2),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,1),(5,2),(7,2),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,2),(7,2),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,2),(7,1),(39,2),(41,2),(43,1),(45,1),(47,1)]]
theorem block680OK : AllSolved block680 := by
  unfold block680
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness186 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness188 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block700 : List Profile := [
  [(1,6),(3,1),(5,2),(7,1),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,1),(5,2),(7,1),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,2),(7,1),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,6),(3,1),(5,2),(7,1),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,6),(3,1),(5,1),(7,2),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,2),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,2),(43,2),(45,1),(47,1)]]
theorem block700OK : AllSolved block700 := by
  unfold block700
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness186 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block720 : List Profile := [
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,2),(41,1),(43,1),(45,2),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,6),(3,1),(5,1),(7,1),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,6),(3,1),(5,1),(7,1),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,5),(3,2),(5,2),(7,2),(39,2),(41,1),(43,1),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,2),(39,1),(41,2),(43,1),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,2),(39,1),(41,1),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,2),(39,1),(41,1),(43,1),(45,2),(47,1)],
  [(1,5),(3,2),(5,2),(7,2),(39,1),(41,1),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,2),(7,1),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,1),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,1),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,5),(3,2),(5,2),(7,1),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,2),(43,1),(45,2),(47,1)]]
theorem block720OK : AllSolved block720 := by
  unfold block720
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness188 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block740 : List Profile := [
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,2),(5,2),(7,1),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,5),(3,2),(5,1),(7,2),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,2),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,1),(39,2),(41,1),(43,1),(45,2),(47,2)]]
theorem block740OK : AllSolved block740 := by
  unfold block740
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness188 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block760 : List Profile := [
  [(1,5),(3,2),(5,1),(7,1),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,5),(3,2),(5,1),(7,1),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,5),(3,2),(5,1),(7,1),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,5),(3,2),(5,1),(7,1),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,5),(3,1),(5,2),(7,2),(39,2),(41,2),(43,1),(45,1),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,2),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,1),(39,2),(41,1),(43,1),(45,2),(47,2)]]
theorem block760OK : AllSolved block760 := by
  unfold block760
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block780 : List Profile := [
  [(1,5),(3,1),(5,2),(7,1),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,2),(7,1),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,2),(7,1),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,5),(3,1),(5,2),(7,1),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,2),(41,1),(43,1),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,1),(7,2),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,2),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,1),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,5),(3,1),(5,1),(7,1),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,5),(3,1),(5,1),(7,1),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,1),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,5),(3,1),(5,1),(7,1),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,4),(3,2),(5,2),(7,2),(39,2),(41,2),(43,1),(45,1),(47,1)]]
theorem block780OK : AllSolved block780 := by
  unfold block780
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block800 : List Profile := [
  [(1,4),(3,2),(5,2),(7,2),(39,2),(41,1),(43,2),(45,1),(47,1)],
  [(1,4),(3,2),(5,2),(7,2),(39,2),(41,1),(43,1),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,2),(39,2),(41,1),(43,1),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,2),(43,2),(45,1),(47,1)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,2),(43,1),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,2),(43,1),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,1),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,1),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,2),(39,1),(41,1),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,2),(41,1),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,2),(7,1),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,2),(7,1),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,2),(43,2),(45,1),(47,1)]]
theorem block800OK : AllSolved block800 := by
  unfold block800
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block820 : List Profile := [
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,2),(41,1),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(7,2),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,2),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,1),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(7,1),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,2),(5,1),(7,1),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,1),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,2),(5,1),(7,1),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,1),(43,2),(45,1),(47,2)],
  [(1,4),(3,1),(5,2),(7,2),(39,2),(41,1),(43,1),(45,2),(47,2)]]
theorem block820OK : AllSolved block820 := by
  unfold block820
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block840 : List Profile := [
  [(1,4),(3,1),(5,2),(7,2),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,1),(5,2),(7,2),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,1),(5,2),(7,2),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,1),(5,2),(7,2),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,2),(7,1),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,1),(5,2),(7,1),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,1),(5,2),(7,1),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,1),(5,2),(7,1),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,2),(7,1),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,1),(7,2),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,4),(3,1),(5,1),(7,2),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,4),(3,1),(5,1),(7,2),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,4),(3,1),(5,1),(7,2),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,1),(7,2),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,4),(3,1),(5,1),(7,1),(39,2),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,2),(43,2),(45,1),(47,1)],
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,2),(43,1),(45,2),(47,1)],
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,2),(43,1),(45,1),(47,2)],
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,1),(43,2),(45,2),(47,1)],
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,1),(43,2),(45,1),(47,2)]]
theorem block840OK : AllSolved block840 := by
  unfold block840
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block860 : List Profile := [
  [(1,3),(3,2),(5,2),(7,2),(39,2),(41,1),(43,1),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,2),(39,1),(41,2),(43,2),(45,2),(47,1)],
  [(1,3),(3,2),(5,2),(7,2),(39,1),(41,2),(43,2),(45,1),(47,2)],
  [(1,3),(3,2),(5,2),(7,2),(39,1),(41,2),(43,1),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,2),(39,1),(41,1),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,1),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,3),(3,2),(5,2),(7,1),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,3),(3,2),(5,2),(7,1),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,1),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,2),(7,1),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,1),(7,2),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,3),(3,2),(5,1),(7,2),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,3),(3,2),(5,1),(7,2),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,3),(3,2),(5,1),(7,2),(39,2),(41,1),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,1),(7,2),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,2),(5,1),(7,1),(39,2),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,1),(5,2),(7,2),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,3),(3,1),(5,2),(7,2),(39,2),(41,2),(43,2),(45,1),(47,2)],
  [(1,3),(3,1),(5,2),(7,2),(39,2),(41,2),(43,1),(45,2),(47,2)],
  [(1,3),(3,1),(5,2),(7,2),(39,2),(41,1),(43,2),(45,2),(47,2)]]
theorem block860OK : AllSolved block860 := by
  unfold block860
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def block880 : List Profile := [
  [(1,3),(3,1),(5,2),(7,2),(39,1),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,1),(5,2),(7,1),(39,2),(41,2),(43,2),(45,2),(47,2)],
  [(1,3),(3,1),(5,1),(7,2),(39,2),(41,2),(43,2),(45,2),(47,2)]]
theorem block880OK : AllSolved block880 := by
  unfold block880
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile witness181 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def highTable : List Profile := (((((block0 ++ block20) ++ (block40 ++ (block60 ++ block80))) ++ ((block100 ++ (block120 ++ block140)) ++ (block160 ++ (block180 ++ block200)))) ++ (((block220 ++ block240) ++ (block260 ++ (block280 ++ block300))) ++ ((block320 ++ (block340 ++ block360)) ++ (block380 ++ (block400 ++ block420))))) ++ ((((block440 ++ block460) ++ (block480 ++ (block500 ++ block520))) ++ ((block540 ++ (block560 ++ block580)) ++ (block600 ++ (block620 ++ block640)))) ++ (((block660 ++ (block680 ++ block700)) ++ (block720 ++ (block740 ++ block760))) ++ ((block780 ++ (block800 ++ block820)) ++ (block840 ++ (block860 ++ block880))))))
theorem highSolved : AllSolved highTable :=
  (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved block0OK block20OK) (joinSolved block40OK (joinSolved block60OK block80OK))) (joinSolved (joinSolved block100OK (joinSolved block120OK block140OK)) (joinSolved block160OK (joinSolved block180OK block200OK)))) (joinSolved (joinSolved (joinSolved block220OK block240OK) (joinSolved block260OK (joinSolved block280OK block300OK))) (joinSolved (joinSolved block320OK (joinSolved block340OK block360OK)) (joinSolved block380OK (joinSolved block400OK block420OK))))) (joinSolved (joinSolved (joinSolved (joinSolved block440OK block460OK) (joinSolved block480OK (joinSolved block500OK block520OK))) (joinSolved (joinSolved block540OK (joinSolved block560OK block580OK)) (joinSolved block600OK (joinSolved block620OK block640OK)))) (joinSolved (joinSolved (joinSolved block660OK (joinSolved block680OK block700OK)) (joinSolved block720OK (joinSolved block740OK block760OK))) (joinSolved (joinSolved block780OK (joinSolved block800OK block820OK)) (joinSolved block840OK (joinSolved block860OK block880OK))))))
theorem highTable_size : highTable.length = 883 := by decide +kernel
theorem highCases (A : Finset ℕ) (u : ℤ) (p : Profile) (hp : p ∈ highTable)
    (h : Present A u p) : Goal A := highSolved p hp A u h
#print axioms highCases
end H17Proof
